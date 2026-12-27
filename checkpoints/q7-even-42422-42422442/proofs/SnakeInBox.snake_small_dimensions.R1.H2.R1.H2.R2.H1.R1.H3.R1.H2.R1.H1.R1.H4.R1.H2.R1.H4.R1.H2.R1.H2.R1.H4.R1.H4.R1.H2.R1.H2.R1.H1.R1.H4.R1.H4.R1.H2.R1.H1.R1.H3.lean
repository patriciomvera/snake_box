import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s22951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314860) (lf 57349) (lf 57349)) (node (lf 1368229) (lf 1130537656016338952) (lf 1368229) (lf 1368229)) (node (lf 6510223377) (lf 1062930883168501780) (lf 6510223377) (lf 6510223377)) (lf 140753462198480)) (node (node (lf 40133852274697) (lf 83565970915344) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 2056296) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 129755660517446) (lf 135804116164759) (lf 135804116164759)) (lf 3547567)) (node (node (lf 29139004465171) (lf 123155503644696) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592303) (lf 1130538760896692312) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 9003074076237361938520) (lf 6241820749) (lf 6241820749)) (lf 3211577)) (node (node (lf 84122774184073) (lf 12214255662) (lf 84122774184073) (lf 84122774184073)) (node (lf 57730333745161) (lf 82472767504396) (lf 57730333745161) (lf 57730333745161)) (lf 7315726437) (lf 3162487))) (node (node (node (lf 1597579) (lf 918833290969448500) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059428) (lf 1130494775464869902) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8929188018558074372242) (lf 891795196571336726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443547829)) (node (node (lf 13624270987) (lf 918821190502694928) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558581) (lf 1130534359360454692) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 16375513192) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 117110136316053) (lf 112160655638556) (lf 117110136316053) (lf 117110136316053)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (lf 6510338079) (lf 3342661)) (node (node (lf 1286299) (lf 7896161325630509187124) (lf 1286299) (lf 1286299)) (node (lf 972891882211803272) (lf 7969885229540465754124) (lf 972891882211803272) (lf 972891882211803272)) (lf 1099008066820014244) (lf 86865915133968))) (node (node (node (lf 10000343173) (lf 918844280247222339) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 137998642249748) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 140748495257636) (lf 117112149942421) (lf 117112149942421)) (lf 17249001657)) (node (node (lf 112160656171146) (lf 954862082686615568) (lf 112160656171146) (lf 112160656171146)) (node (lf 516147) (lf 1130522266074546232) (lf 516147) (lf 516147)) (node (lf 14564368537) (lf 882806689014251576) (lf 14564368537) (lf 14564368537)) (lf 3522847)) (node (node (lf 47830836371475) (lf 954849988058808350) (lf 47830836371475) (lf 47830836371475)) (node (lf 8412634141899923931268) (lf 9127657480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141302345490649) (lf 3490133)) (node (node (lf 10551816850382935736334) (lf 14227767360) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 100344827939109294114947084) (lf 129751902421006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1621353597059760200) (lf 918817891968114712))) (node (node (node (lf 4764917767) (lf 13691543628) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447573) (lf 1130538756467507222) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 12348883000) (lf 65426915254343) (lf 65426915254343)) (lf 1711431637323710524)) (node (node (lf 44531361898509) (lf 10200907800) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056347) (lf 1130522267014070342) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 9445705851019532632132) (lf 1810635) (lf 1810635)) (lf 3506477)) (node (node (lf 7896026205551489900678) (lf 12214255660) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729259987013) (lf 8707745983091911983112) (lf 57729259987013) (lf 57729259987013)) (lf 1892581) (lf 3539297)) (node (node (lf 1466531) (lf 1130480481410842632) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898083468) (lf 108861583835156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315497005) (lf 10469531676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156241842220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 10403020812) (lf 1368201) (lf 1368201)) (node (lf 123709085556937) (lf 107762206408726) (lf 123709085556937) (lf 123709085556937)) (lf 16443662547)) (node (node (lf 9740205143287027277830) (lf 85764859985936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 93696104730989123407855654) (lf 16375832692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 118761215164496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 46732801187861) (lf 7822131141761518780444) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 1130537662727225452) (lf 4228243487) (lf 4228243487)) (lf 6241755165) (lf 3506491)) (node (node (lf 119307280490633) (lf 13422362670) (lf 119307280490633) (lf 119307280490633)) (node (lf 110514274869385) (lf 107761535320076) (lf 110514274869385) (lf 110514274869385)) (lf 7852630117) (lf 3449251))) (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 1130534357884059662) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933972254741) (lf 1062931982680129558) (lf 48933972254741) (lf 48933972254741)) (lf 1684411689229664310)) (node (node (lf 15944059559941) (lf 4295327760) (lf 15944059559941) (lf 15944059559941)) (node (lf 1405154423445291032) (lf 1130511269750145062) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311441764553) (lf 134156257230956) (lf 119311441764553) (lf 119311441764553)) (lf 3424537)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1613893) (lf 6124994647185017716744) (lf 1613893) (lf 1613893)) (lf 15101321431) (lf 3408201)) (node (node (lf 1286173) (lf 1008906378532094006) (lf 1286173) (lf 1286173)) (node (lf 13758980235) (lf 8707836057283482812428) (lf 13758980235) (lf 13758980235)) (lf 7047274567) (lf 116561319460880))) (node (node (node (lf 13221601413) (lf 963880282359513160) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 10403102742) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 114360350015526) (lf 119311307415701) (lf 119311307415701)) (lf 16443449529)) (node (node (lf 2080514063) (lf 112155286831120) (lf 2080514063) (lf 2080514063)) (node (lf 11584834534455200006170) (lf 1071957873766367259) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564270233) (lf 7969930289725995352120) (lf 14564270233) (lf 14564270233)) (lf 3260709)) (node (node (lf 118207768879251) (lf 7896125284738862252062) (lf 118207768879251) (lf 118207768879251)) (node (lf 5839069255) (lf 135249057988616) (lf 5839069255) (lf 5839069255)) (lf 141302345474257) (lf 3277145)) (node (node (lf 122606218043535) (lf 116561655005256) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912724082829) (lf 7305739393590442262542) (lf 114912724082829) (lf 114912724082829)) (lf 197919140266056) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 16845684774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 140749837434936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162371)) (node (node (lf 10035389073414974177288) (lf 8264952076524132401176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362575917) (lf 1130537660177088582) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 9445669823322025230406) (lf 1827019) (lf 1827019)) (lf 3457327)) (node (node (lf 31337759301653) (lf 123151745286188) (lf 31337759301653) (lf 31337759301653)) (node (lf 44535120453641) (lf 8707754990291166740488) (lf 44535120453641) (lf 44535120453641)) (lf 1876131) (lf 3211625)) (node (node (lf 12148056197) (lf 10402988040) (lf 12148056197) (lf 12148056197)) (node (lf 5436399631) (lf 129752305074196) (lf 5436399631) (lf 5436399631)) (lf 130307833233612) (lf 810737553727979550)))) (node (node (node (node (lf 1335429) (lf 98966985670702) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 1130512367516958732) (lf 1515657) (lf 1515657)) (node (lf 123159329734856) (lf 129752439291926) (lf 123159329734856) (lf 123159329734856)) (lf 7852679253)) (node (node (lf 110511187370117) (lf 954848888546885648) (lf 110511187370117) (lf 110511187370117)) (node (lf 101717107859607) (lf 16846340214) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 134154378182736) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 117108257235091) (lf 7527082315773431414812) (lf 117108257235091) (lf 117108257235091)) (node (lf 11806492703664705601592) (lf 76974940848136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15101304989) (lf 3440961)) (node (node (lf 972878684850667668) (lf 15033172014) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 119311039013061) (lf 9396092940) (lf 119311039013061) (lf 119311039013061)) (lf 7852564517) (lf 3391869))) (node (node (node (lf 4630585349) (lf 109962102112320) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 16845537300) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762089264516544363790356) (lf 108862657576996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781975)) (node (node (lf 42334217707533) (lf 4295344144) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 137999850209318) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 140753998184566) (lf 123709622509721) (lf 123709622509721)) (lf 3473693)) (node (node (lf 7822230220957683957892) (lf 1008893184392413214) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97926681115943859833552900) (lf 675614717875765256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 70925010280529) (lf 3457357)) (node (node (lf 103914386137229) (lf 8265105215404137693238) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710733) (lf 90169483231246) (lf 59928551710733) (lf 59928551710733)) (lf 7986798631) (lf 548880))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 1130504671606538262) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 130853024677926) (lf 134704470204565) (lf 134704470204565)) (lf 135256306548920)) (node (node (lf 81604190059559036492267526) (lf 13690830864) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548443) (lf 1130538758749208632) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 9445795916415010439224) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 118207768879239) (lf 117658348077086) (lf 118207768879239) (lf 118207768879239)) (node (lf 1035945575462789314) (lf 8707610875103090622472) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1153045214564942040) (lf 3473755)) (node (node (lf 999903581552459918) (lf 123158993305676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912724033677) (lf 9445705821332718682126) (lf 114912724033677) (lf 114912724033677)) (lf 7315742763) (lf 734173611149213724))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 13154607172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 13154189380) (lf 119311441748119) (lf 119311441748119)) (lf 3260675)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 4094074909) (lf 1130522267685158992) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1153030364848783430) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 48932092846103) (lf 13690830892) (lf 48932092846103) (lf 48932092846103)) (node (lf 57729796874309) (lf 9445669789237164769288) (lf 57729796874309) (lf 57729796874309)) (lf 1892515) (lf 3178861)) (node (node (lf 30239724199943) (lf 1130504670667014152) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322848423588385046542) (lf 7969876226739257507860) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1958125) (lf 918821190502998046)))) (node (node (node (node (lf 1335431) (lf 548910) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 1130538755796418572) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150867) (lf 7674674279463350894614) (lf 14430150867) (lf 14430150867)) (lf 13724904574675183108148)) (node (node (lf 1006739467) (lf 810734797835190288) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 1130504672546062372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 129756868477016) (lf 53332287348809) (lf 53332287348809)) (lf 3490065)) (node (node (lf 86321931657349) (lf 1008892084880932892) (lf 86321931657349) (lf 86321931657349)) (node (lf 565315) (lf 630578721601978376) (lf 565315) (lf 565315)) (lf 1008927826794610844) (lf 3547567)) (node (node (lf 237595) (lf 12080119860) (lf 237595) (lf 237595)) (node (lf 972891882211819716) (lf 140746884644876) (lf 972891882211819716) (lf 972891882211819716)) (lf 15906676901) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 3691405331) (lf 1130511268542185492) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400518164) (lf 129753378816036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249001717)) (node (node (lf 112710479093893) (lf 819754091852234768) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515673) (lf 1130538757541249062) (lf 1515673) (lf 1515673)) (node (lf 15101272277) (lf 1062940778773151782) (lf 15101272277) (lf 15101272277)) (lf 3408159)) (node (node (lf 30238247673875) (lf 7527091324072197799966) (lf 30238247673875) (lf 30238247673875)) (node (lf 125908377247941) (lf 107761266884616) (lf 125908377247941) (lf 125908377247941)) (lf 12987084341976450695248) (lf 3375445)) (node (node (lf 990895282651873428) (lf 13422362688) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 59928551661581) (lf 108861181181966) (lf 59928551661581) (lf 59928551661581)) (lf 16577781959) (lf 89620398735384))) (node (node (node (lf 4764803079) (lf 963882476215304259) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 1130522263792844822) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 107764488110136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056427)) (node (node (lf 10604372106) (lf 85772107743256) (lf 10604372106) (lf 10604372106)) (node (lf 2056383) (lf 1130522266879852612) (lf 2056383) (lf 2056383)) (node (lf 614427) (lf 7969930296323065118788) (lf 614427) (lf 614427)) (lf 3326247)) (node (node (lf 118209782210711) (lf 98960341893164) (lf 118209782210711) (lf 118209782210711)) (node (lf 1035945575395639430) (lf 828737105206640648) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 843877) (lf 3408225)) (node (node (lf 417827) (lf 137998775836694) (lf 417827) (lf 417827)) (node (lf 8117504253868195217548) (lf 90169885884436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224444023324234301610) (lf 900827138327379996))) (node (node (node (lf 13745036271623) (lf 15033172035) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339772698647) (lf 13959913552) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 140750642741316) (lf 119311441649815) (lf 119311441649815)) (lf 3350935)) (node (node (lf 14161191059) (lf 112160387203096) (lf 14161191059) (lf 14161191059)) (node (lf 499741) (lf 1130538760359821392) (lf 499741) (lf 499741)) (node (lf 6510321749) (lf 1153035862406922320) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 48932092846089) (lf 14362001452) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729259970569) (lf 1152996279988322312) (lf 57729259970569) (lf 57729259970569)) (lf 1990851) (lf 3424627)) (node (node (lf 88859811120685952352403462) (lf 1130522262853320712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223437) (lf 936830093333495828) (lf 6510223437) (lf 6510223437)) (lf 17248919761) (lf 10940039198))))) (node (node (node (node (node (lf 155653) (lf 10939269164) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 1130538755527983112) (lf 12416508069) (lf 12416508069)) (node (lf 44535388905489) (lf 90170020102166) (lf 44535388905489) (lf 44535388905489)) (lf 7986913395)) (node (node (lf 9739988966106397196292) (lf 810731499300257808) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65425170161703) (lf 15838961772) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 134153707094086) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 29139004497941) (lf 711654505984540700) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592287) (lf 138004547862632) (lf 4362592287) (lf 4362592287)) (node (lf 761941) (lf 1099008059235991656) (lf 761941) (lf 761941)) (lf 3277113)) (node (node (lf 101715094462613) (lf 112155286831150) (lf 101715094462613) (lf 101715094462613)) (node (lf 99135164195684672269221896) (lf 90169349013516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7852597349) (lf 3252619))) (node (node (node (lf 1335443) (lf 954862087988478004) (lf 1335443) (lf 1335443)) (node (lf 11068532857727317475340) (lf 1130512367651176462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 936831192845123606) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 7453250302387237781643) (lf 954849988058529808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813337) (lf 1130537657895387172) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 16509747304) (lf 53332287234073) (lf 53332287234073)) (lf 3277079)) (node (node (lf 99516339626117) (lf 7896161312436369653788) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630403) (lf 666607518621007880) (lf 1630403) (lf 1630403)) (lf 778327) (lf 3162439)) (node (node (lf 1302683) (lf 117659824472116) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 891789699013197836) (lf 1663051) (lf 1663051)) (lf 1892455) (lf 13086588944))) (node (node (node (lf 13221568645) (lf 918844288233209928) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1130534358286712852) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 101166210285606) (lf 121510599237829) (lf 121510599237829)) (lf 16577667257)) (node (node (lf 112160656171140) (lf 12080021520) (lf 112160656171140) (lf 112160656171140)) (node (lf 516139) (lf 101162049536027) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 7969885253729721565240) (lf 15101272265) (lf 15101272265)) (lf 3178789)) (node (node (lf 47832447049751) (lf 1008893184392560670) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670170696942895236) (lf 129751499767816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 141302345490641) (lf 3539285)) (node (node (lf 10551960965571011592206) (lf 14362001472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939107644646129676) (lf 130851414065166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 197919140266084) (lf 918841536568459288))) (node (node (node (lf 4765048839) (lf 13690830915) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 11007123492) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 129754720993336) (lf 48934106488855) (lf 48934106488855)) (lf 2105473)) (node (node (lf 44531361898505) (lf 10200924184) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150015983770) (lf 138001997692998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1062957271447568452) (lf 2056413) (lf 2056413)) (lf 3522861)) (node (node (lf 7896026205551422750854) (lf 109955995140140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 40136939708425) (lf 7674737322161552801800) (lf 40136939708425) (lf 40136939708425)) (lf 1925349) (lf 3195235)) (node (node (lf 1351717) (lf 1130481580922486792) (lf 1351717) (lf 1351717)) (node (lf 5436432455) (lf 114359142055956) (lf 5436432455) (lf 5436432455)) (lf 13429720636300764741676) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 123158389325868) (lf 1106053) (lf 1106053)) (node (lf 1515685) (lf 16845471756) (lf 1515685) (lf 1515685)) (node (lf 14027432137) (lf 108861718052886) (lf 14027432137) (lf 14027432137)) (lf 16577880275)) (node (node (lf 9740205143287027277828) (lf 810733698323546128) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93696104730989123407855638) (lf 16846323828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 13959495760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 83418980840614172431630340) (lf 86871887822876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292319) (lf 1130537662861443182) (lf 12819292319) (lf 12819292319)) (lf 761885) (lf 3350935)) (node (node (lf 119309428007061) (lf 13690830894) (lf 119309428007061) (lf 119309428007061)) (node (lf 119311039013063) (lf 108861046964236) (lf 119311039013063) (lf 119311039013063)) (lf 7315693637) (lf 3187075))) (node (node (node (lf 872488965) (lf 13087703092) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 1130538755930636302) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610133) (lf 91270471270436) (lf 64327403610133) (lf 64327403610133)) (lf 13798700558169410289718)) (node (node (lf 24740152582149) (lf 109955994976272) (lf 24740152582149) (lf 24740152582149)) (node (lf 101717107974297) (lf 1130512369261789222) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384981) (lf 135255768875116) (lf 14564384981) (lf 14564384981)) (lf 3375389)) (node (node (lf 7822122132367603810436) (lf 918821190502809630) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 46734412161093) (lf 7231799291609604079624) (lf 46734412161093) (lf 46734412161093)) (lf 15101321375) (lf 3457353)) (node (node (lf 10478020865789331144716) (lf 12214337590) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1053954476615417994) (lf 9445705820233207054348) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7047274535) (lf 117653516083216))) (node (node (node (lf 11074183301) (lf 963880284506996808) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 16845553686) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 118758396592166) (lf 134704738771093) (lf 134704738771093)) (lf 17248755897)) (node (node (lf 3154255887) (lf 116553870213136) (lf 3154255887) (lf 3154255887)) (node (lf 1564861) (lf 1130534360702631992) (lf 1564861) (lf 1564861)) (node (lf 8265118743802991411352) (lf 936849884542795832) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3309861)) (node (node (lf 87421443301511) (lf 112160789856286) (lf 87421443301511) (lf 87421443301511)) (node (lf 6912925767) (lf 140746616209416) (lf 6912925767) (lf 6912925767)) (lf 141302345441489) (lf 3359067)) (node (node (lf 855771350710796430) (lf 117661166649416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 112713566560397) (lf 7969876223440722624526) (lf 112713566560397) (lf 112713566560397)) (lf 197919140249672) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 12348489755) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 108864805060676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195139)) (node (node (lf 1225023080250851340) (lf 98966247473176) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362575901) (lf 1130538759688732742) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 972886378143219782) (lf 2056415) (lf 2056415)) (lf 3506479)) (node (node (lf 48929945346069) (lf 524332) (lf 48929945346069) (lf 48929945346069)) (node (lf 57730333745223) (lf 9445624753240890982408) (lf 57730333745223) (lf 57730333745223)) (lf 1925351) (lf 3260777)) (node (node (lf 15369412773) (lf 16845438984) (lf 15369412773) (lf 15369412773)) (node (lf 7449747471) (lf 134150351650836) (lf 7449747471) (lf 7449747471)) (lf 1957999) (lf 89620801388574)))) (node (node (node (node (lf 1597573) (lf 100066497314862) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 972862741059141644) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728595) (lf 135249997512726) (lf 1728595) (lf 1728595)) (lf 7852679221)) (node (node (lf 13490135177) (lf 10469212176) (lf 13490135177) (lf 13490135177)) (node (lf 135801968320663) (lf 17180917787) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 135253889826896) (lf 53332287348821) (lf 53332287348821)) (lf 3375377)) (node (node (lf 99516339626131) (lf 7896017197248293535772) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441222253865320508) (lf 7231754255613330292744) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 14832804045) (lf 3473729)) (node (node (lf 7969822186296669536392) (lf 8264961099116549947444) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 114912455598217) (lf 129751768203276) (lf 114912455598217) (lf 114912455598217)) (lf 6778560549) (lf 3416479))) (node (node (node (lf 1409392645) (lf 112161125400640) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 1130493676355878932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632852) (lf 114360215797796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 24740957888517) (lf 112155286683664) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416622745) (lf 1130533259983028262) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1062939679261524004) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 7822230220957885309060) (lf 10603577374) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 117111747322053) (lf 8707538817509052563464) (lf 117111747322053) (lf 117111747322053)) (lf 106390194929471084095537232) (lf 3490125)) (node (node (lf 121506572181645) (lf 117659958689846) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928820162629) (lf 91268994875406) (lf 59928820162629) (lf 59928820162629)) (lf 6912794663) (lf 734172511369134104))) (node (node (node (lf 1006706695) (lf 954875282128011340) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 1130511268676403222) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 134151559610406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753998905528)) (node (node (lf 86871016292486) (lf 14227767312) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056381) (lf 1130512371275055172) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 9445831945212029468728) (lf 761883) (lf 761883)) (lf 3227943)) (node (node (lf 118209782161559) (lf 123155906297886) (lf 118209782161559) (lf 118209782161559)) (node (lf 963880284776317062) (lf 7231952413996934955016) (lf 963880284776317062) (lf 963880284776317062)) (lf 1153045214564942032) (lf 3539291)) (node (node (lf 303139) (lf 123159530176596) (lf 303139) (lf 303139)) (node (lf 121509793800333) (lf 1062927584633618446) (lf 121509793800333) (lf 121509793800333)) (lf 15906726059) (lf 819744752848519196))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 16845930564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 129755526299716) (lf 122610110881991) (lf 122610110881991)) (lf 3285391)) (node (node (lf 1543675923) (lf 1008889885857677336) (lf 1543675923) (lf 1543675923)) (node (lf 499765) (lf 138002668781648) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 972891875701358672) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 31337759285257) (lf 963886874261880876) (lf 31337759285257) (lf 31337759285257)) (node (lf 44535120437257) (lf 972852293282758664) (lf 44535120437257) (lf 44535120437257)) (lf 1990891) (lf 3244397)) (node (node (lf 10846928735012479320070) (lf 1130511267736879112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879407054862) (lf 7674737328758622568468) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17248936145) (lf 963859941058854942)))) (node (node (node (node (lf 1597575) (lf 1597486) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 1130484879860072462) (lf 59927477723173) (lf 59927477723173)) (node (lf 16309199059) (lf 7674728322658879438870) (lf 16309199059) (lf 16309199059)) (lf 16443662549)) (node (node (lf 80396297311661228071944203) (lf 819741997224149008) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076626847213796245654) (lf 891802896575283236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 135254426697816) (lf 53332287348761) (lf 53332287348761)) (lf 3522833)) (node (node (lf 99516339658901) (lf 10469507100) (lf 99516339658901) (lf 99516339658901)) (node (lf 581699) (lf 78074452492296) (lf 581699) (lf 581699)) (lf 1826911) (lf 3195205)) (node (node (lf 253979) (lf 109963242962996) (lf 253979) (lf 253979)) (node (lf 936859236700815496) (lf 7305793435686459179020) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443547845) (lf 3539325))) (node (node (node (lf 4630683653) (lf 548928) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 1130512368053829652) (lf 7717969971) (lf 7717969971)) (node (lf 119311307530437) (lf 130852890460196) (lf 119311307530437) (lf 119311307530437)) (lf 16577896665)) (node (node (lf 85771370446980) (lf 98960341893136) (lf 85771370446980) (lf 85771370446980)) (node (lf 516157) (lf 1130511270958104632) (lf 516157) (lf 516157)) (node (lf 123709622493337) (lf 7305793459875714990136) (lf 123709622493337) (lf 123709622493337)) (lf 3440927)) (node (node (lf 30238650343447) (lf 8264961087021922041886) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289221) (lf 108860778528776) (lf 117111747289221) (lf 117111747289221)) (lf 12987084341976450662480) (lf 3391829)) (node (node (lf 990895282651873420) (lf 1008918473160097856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100344827939109294114947140) (lf 114358739402766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577781927) (lf 900809545872900120))) (node (node (node (lf 1543626759) (lf 963882483530252364) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337364) (lf 137998776467478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 108863999754296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8658002029)) (node (node (lf 10604372102) (lf 6641539518842936737816) (lf 10604372102) (lf 10604372102)) (node (lf 1466523) (lf 138001863475268) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 972885278631592004) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3375405)) (node (node (lf 7895918115861830975622) (lf 918833285130780716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1646665) (lf 7305793433487435923464) (lf 1646665) (lf 1646665)) (lf 942181) (lf 3473761)) (node (node (lf 1351843) (lf 137999849668635) (lf 1351843) (lf 1351843)) (node (lf 8707800064226900869260) (lf 91269397528596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941613) (lf 918823944650850332))) (node (node (node (lf 40133315338247) (lf 15033983072) (lf 40133315338247) (lf 40133315338247)) (node (lf 65424767508519) (lf 16846028880) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 114362497499206) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 138003205652568) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1062968266563846232) (lf 6510321741) (lf 6510321741)) (lf 3408183)) (node (node (lf 10330428896601853558792) (lf 15033172012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57730333810761) (lf 9003074032256896827400) (lf 57730333810761) (lf 57730333810761)) (lf 1990819) (lf 3195253)) (node (node (lf 12282290311) (lf 137997836943368) (lf 12282290311) (lf 12282290311)) (node (lf 5436448785) (lf 8707800032884510294036) (lf 5436448785) (lf 5436448785)) (lf 2105581) (lf 10603749406))))) (node (node (node (node (node (lf 286727) (lf 109962102112300) (lf 286727) (lf 286727)) (node (lf 11208532105) (lf 1130484879725854732) (lf 11208532105) (lf 11208532105)) (node (lf 53331750395921) (lf 91269531746326) (lf 53331750395921) (lf 53331750395921)) (lf 13651122103080490516530)) (node (node (lf 9740205138888510980100) (lf 954846689523597328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 16846258284) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 135253218738246) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 46731190542357) (lf 711654507326717980) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309039) (lf 138005084799080) (lf 4228309039) (lf 4228309039)) (lf 6241820701) (lf 3359035)) (node (node (lf 119307280507029) (lf 123151745286190) (lf 119307280507029) (lf 119307280507029)) (node (lf 114912455614661) (lf 91268860657676) (lf 114912455614661) (lf 114912455614661)) (lf 7047258181) (lf 3277175))) (node (node (node (lf 1597587) (lf 1008913530995081268) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059404) (lf 1130517865209397262) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135158293) (lf 8707800033984021921814) (lf 64327135158293) (lf 64327135158293)) (lf 1103514964915290292)) (node (node (lf 1155085) (lf 10603446288) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 1130538757407031332) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691760790363645214744) (lf 17180917864) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375385)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1663171) (lf 8707529810309797806088) (lf 1663171) (lf 1663171)) (lf 6376054815) (lf 3260743)) (node (node (lf 1269907) (lf 123157382692916) (lf 1269907) (lf 1269907)) (node (lf 630859) (lf 7969930265536739541004) (lf 630859) (lf 630859)) (lf 7449944167) (lf 109955995164688))) (node (node (node (lf 10000375941) (lf 954873083104755784) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 1130537656821645332) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 107763280150566) (lf 121510599237781) (lf 121510599237781)) (lf 17248985305)) (node (node (lf 1171471) (lf 12214255632) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 138001058168888) (lf 417835) (lf 417835)) (node (lf 123709622395033) (lf 891813888269008952) (lf 123709622395033) (lf 123709622395033)) (lf 3195173)) (node (node (lf 84023517546404981246148614) (lf 10603724830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8412670172895966150788) (lf 130851011411976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123709890961617) (lf 3359063)) (node (node (lf 10551960982613777399830) (lf 15033172032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827939109294114897932) (lf 134149948997646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1621353597059760200) (lf 963859940656201752))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460757) (lf 16845668388) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 134152767569976) (lf 65426915254295) (lf 65426915254295)) (lf 8657838145)) (node (node (lf 44531361882121) (lf 6715425574329711493144) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 1130533262130511942) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 7969930297422576746566) (lf 1810587) (lf 1810587)) (lf 3359023)) (node (node (lf 1253401) (lf 116553870213164) (lf 1253401) (lf 1253401)) (node (lf 48933703852103) (lf 7969885227341442498568) (lf 48933703852103) (lf 48933703852103)) (lf 1990885) (lf 3309923)) (node (node (lf 10773348923200854310916) (lf 1130484879457419272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449747531) (lf 118757188632596) (lf 7449747531) (lf 7449747531)) (lf 15906726093) (lf 89620801224734)))) (node (node (node (node (lf 1138821) (lf 360483) (lf 1138821) (lf 1138821)) (node (lf 1351817) (lf 1130494775330652172) (lf 1351817) (lf 1351817)) (node (lf 15101206733) (lf 118757322850326) (lf 15101206733) (lf 15101206733)) (lf 9224480056519836713138)) (node (node (lf 110511187370119) (lf 85766202163216) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104703966975552176150) (lf 16509747227) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 129756331606096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3358987)) (node (node (lf 86321931657363) (lf 10469343260) (lf 86321931657363) (lf 86321931657363)) (node (lf 1441187619047702584) (lf 1130538762373087342) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15101305045) (lf 3375425)) (node (node (lf 119309428007049) (lf 14227767342) (lf 119309428007049) (lf 119309428007049)) (node (lf 114912455614601) (lf 114358605185036) (lf 114912455614601) (lf 114912455614601)) (lf 7315693605) (lf 3219847))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 1130485979774369812) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 101166076067876) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279)) (node (node (lf 24740957921293) (lf 112155286667280) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 1130517866820010022) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 135255903092846) (lf 119311441764505) (lf 119311441764505)) (lf 3391773)) (node (node (lf 7822230220957885309074) (lf 10603560990) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97926681079912863791333380) (lf 7305586267904576503816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 14967038111) (lf 3375437)) (node (node (lf 10478164998020038606868) (lf 109963377180726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1679437) (lf 1062926485121990668) (lf 1679437) (lf 1679437)) (lf 7449927719) (lf 123158389325840))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 1130493676490096662) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 11140923430) (lf 134705007206597) (lf 134705007206597)) (lf 140753999134936)) (node (node (lf 25840603750411) (lf 524304) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548467) (lf 1098979471933243419) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 972878681561825336) (lf 778333) (lf 778333)) (lf 3326245)) (node (node (lf 100615985504407) (lf 116558836432926) (lf 100615985504407) (lf 100615985504407)) (node (lf 5839052807) (lf 8707601867903835865096) (lf 5839052807) (lf 5839052807)) (lf 9445746397716005191888) (lf 3391835)) (node (node (lf 999886538786652302) (lf 123158724870216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 121510062301381) (lf 972855591817641998) (lf 121510062301381) (lf 121510062301381)) (lf 7449976939) (lf 10201096216))) (node (node (node (lf 11208351879) (lf 1008923977362178134) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 12349300792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 114362363281476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847)) (node (node (lf 1225023080250851336) (lf 7379517368183718068248) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 532541) (lf 1153059506604736582) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 8707836089169320017990) (lf 1826971) (lf 1826971)) (lf 3277107)) (node (node (lf 31337759301641) (lf 13422362668) (lf 31337759301641) (lf 31337759301641)) (node (lf 48933166964745) (lf 7969930263337716285448) (lf 48933166964745) (lf 48933166964745)) (lf 1990887) (lf 3309929)) (node (node (lf 1026919682161262724) (lf 1130493675550572552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449698375) (lf 135249863294996) (lf 7449698375) (lf 7449698375)) (lf 7449960495) (lf 900809546275553310)))) (node (node (node (node (lf 1138823) (lf 109962102112302) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1130522263121756172) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 7305658333195195957270) (lf 5839167571) (lf 5839167571)) (lf 7852564565)) (node (node (lf 900803497552822404) (lf 86864371630096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7010591510958326464662) (lf 17181139072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 140751448047696) (lf 48934106603593) (lf 48934106603593)) (lf 3408145)) (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441222253865320504) (lf 7305541231908302716936) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 14832803997) (lf 3506497)) (node (node (lf 972878684850667656) (lf 100067638165556) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 119310502109321) (lf 134149814779916) (lf 119310502109321) (lf 119310502109321)) (lf 16443613413) (lf 3441021))) (node (node (node (lf 2483134469) (lf 116559171977280) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 1130494775867523092) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 118758262374436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577650871)) (node (node (lf 42334217805837) (lf 116553870065680) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515701) (lf 1130534359494672422) (lf 1515701) (lf 1515701)) (node (lf 14564384921) (lf 8707800042780114944038) (lf 14564384921) (lf 14564384921)) (lf 3522845)) (node (node (lf 1237015) (lf 8264952079822667284510) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 90169080578056) (lf 125907840344261) (lf 125907840344261)) (lf 12986944728738600517712) (lf 3539277)) (node (node (lf 846763051944411276) (lf 123157516910646) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388872717) (lf 101164599672846) (lf 44535388872717) (lf 44535388872717)) (lf 16577847527) (lf 734173610880778264))) (node (node (node (lf 1543577607) (lf 954875276826345539) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864341) (lf 1130512368188047382) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 135251071254566) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753864687800)) (node (node (lf 86871016292486) (lf 14362001424) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564851) (lf 1130517868833275972) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 7969885260326791331908) (lf 778323) (lf 778323)) (lf 3260711)) (node (node (lf 100615985488019) (lf 4295344172) (lf 100615985488019) (lf 100615985488019)) (node (lf 1035937878814244998) (lf 7305739390291907379208) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1153045214564909264) (lf 3318163)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 82473304375316) (lf 130305886822541) (lf 130305886822541)) (lf 16040943819) (lf 89620667170844))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 13288824902) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 134153572876356) (lf 122610110881943) (lf 122610110881943)) (lf 3293443)) (node (node (lf 82814444134824463330082835) (lf 10201071640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009373) (lf 1130534362313244752) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 8707836094666878156880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506485)) (node (node (lf 48929945329673) (lf 1008922871206674476) (lf 48929945329673) (lf 48929945329673)) (node (lf 57730333745221) (lf 8707836055084459556872) (lf 57730333745221) (lf 57730333745221)) (lf 1925315) (lf 3285391)) (node (node (lf 10847144907794593103878) (lf 1130512367248523272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 7969885233938512265236) (lf 1712209) (lf 1712209)) (lf 2105583) (lf 963857187447791646)))) (node (node (node (node (lf 1204363) (lf 819754099167117364) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1130485979371716622) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 882787997316579350) (lf 14295916691) (lf 14295916691)) (lf 16443662517)) (node (node (lf 9597722763) (lf 86865713807376) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 1130512369127571492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 140751984918616) (lf 48934106505241) (lf 48934106505241)) (lf 3522835)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (node (lf 614467) (lf 81372987424776) (lf 614467) (lf 614467)) (lf 6510338135) (lf 3260741)) (node (node (lf 221203) (lf 7822338320538517733428) (lf 221203) (lf 221203)) (node (lf 972888033719779464) (lf 7969876222341210996748) (lf 972888033719779464) (lf 972888033719779464)) (lf 16443547813) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1597504) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 1130517865612050452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 134151425392676) (lf 119311307530389) (lf 119311307530389)) (lf 16577896633)) (node (node (lf 918820095354028164) (lf 900818886352863248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499763) (lf 1130512370469748792) (lf 499763) (lf 499763)) (node (lf 14564368585) (lf 7674728341350577111096) (lf 14564368585) (lf 14564368585)) (lf 3473695)) (node (node (lf 47830836387863) (lf 900806791725056030) (lf 47830836387863) (lf 47830836387863)) (node (lf 8412670172896167502018) (lf 114358336749576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 12987084341976316444752) (lf 3424597)) (node (node (lf 8117414155484147122316) (lf 13690830912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100344237589254090412032012) (lf 118756785979406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15503777959) (lf 900827138058944536))) (node (node (node (lf 2617368583) (lf 1008918477656555596) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593222676) (lf 1130534358420930582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 114361557975096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1711438234930348092)) (node (node (lf 86871016292486) (lf 8264852997332330070040) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056371) (lf 1130538759554515012) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 8707836088069808390212) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 7896026205551489900690) (lf 1008905279020367916) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 44535120453701) (lf 7969876220142187741192) (lf 44535120453701) (lf 44535120453701)) (lf 942183) (lf 3490145)) (node (node (lf 1368227) (lf 138005084799003) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132620) (lf 101165002326036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315742765) (lf 918841536836894748))) (node (node (node (lf 40133852209159) (lf 702645106632753168) (lf 40133852209159) (lf 40133852209159)) (node (lf 65424767508503) (lf 14496784472) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 118760544075846) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 8265105198911463276568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1130533263338471512) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 1071975465952804952) (lf 794717) (lf 794717)) (lf 3424567)) (node (node (lf 10330573028832560988180) (lf 819754091852234798) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 48933703852041) (lf 78074720927756) (lf 48933703852041) (lf 48933703852041)) (lf 8929278100447367282850) (lf 3277173)) (node (node (lf 15503646887) (lf 1130533257969762312) (lf 15503646887) (lf 15503646887)) (node (lf 6510223433) (lf 972858890352525332) (lf 6510223433) (lf 6510223433)) (lf 1941713) (lf 10939121708))))) (node (node (node (node (node (lf 548871) (lf 112161125400620) (lf 548871) (lf 548871)) (node (lf 1515687) (lf 1130485979237498892) (lf 1515687) (lf 1515687)) (node (lf 53331750363153) (lf 101165136543766) (lf 53331750363153) (lf 53331750363153)) (lf 16577896691)) (node (node (lf 9740205143286557491204) (lf 10200743952) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93694038668630720082395158) (lf 16846274670) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 140750776959046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529)) (node (node (lf 46732801155093) (lf 7526983236581629083676) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309023) (lf 138005219033192) (lf 4228309023) (lf 4228309023)) (lf 761933) (lf 3391803)) (node (node (lf 119307280507017) (lf 524334) (lf 119307280507017) (lf 119307280507017)) (node (lf 119310502125765) (lf 101164465455116) (lf 119310502125765) (lf 119310502125765)) (lf 7047258149) (lf 3342711))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 1130522263255973902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610181) (lf 8707836062781040951318) (lf 64327403610181) (lf 64327403610181)) (lf 2023543)) (node (node (lf 15944059559947) (lf 98959536521232) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737953542169) (lf 1130504672680280102) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 130857722298476) (lf 123709622509781) (lf 123709622509781)) (lf 3408153)) (node (node (lf 117110136348821) (lf 117658213859356) (lf 117110136348821) (lf 117110136348821)) (node (lf 1728707) (lf 82472499068936) (lf 1728707) (lf 1728707)) (lf 778271) (lf 3293511)) (node (node (lf 1269899) (lf 954863182198341686) (lf 1269899) (lf 1269899)) (node (lf 15772262603) (lf 972854492306014220) (lf 15772262603) (lf 15772262603)) (lf 7986815079) (lf 112155286855696))) (node (node (node (lf 11074117765) (lf 954873085252239432) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1130538756333289492) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 108862791794726) (lf 134704738771141) (lf 134704738771141)) (lf 17248985273)) (node (node (lf 25840603766799) (lf 109955995140112) (lf 25840603766799) (lf 25840603766799)) (node (lf 352283) (lf 1062950674377408539) (lf 352283) (lf 352283)) (node (lf 15101272217) (lf 9002902921859335503928) (lf 15101272217) (lf 15101272217)) (lf 3227941)) (node (node (lf 87421443301523) (lf 109961766567966) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630279) (lf 134149546344456) (lf 1630279) (lf 1630279)) (lf 141302345474265) (lf 3424599)) (node (node (lf 10551960982613777399822) (lf 112163608428616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912724082885) (lf 135249460641806) (lf 114912724082885) (lf 114912724082885)) (lf 1621353597059760200) (lf 1008913529116033048))) (node (node (node (lf 10134560903) (lf 1008922877850550356) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 11141341222) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 135252279214136) (lf 65426780905495) (lf 65426780905495)) (lf 2105569)) (node (node (lf 1224988445433233416) (lf 7896017195049270280216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362575925) (lf 1130534361642156102) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 9002947965552190685254) (lf 1827027) (lf 1827027)) (lf 3408175)) (node (node (lf 13745439023113) (lf 117653516058668) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874311) (lf 891787499989942280) (lf 57729796874311) (lf 57729796874311)) (lf 1876163) (lf 3178857)) (node (node (lf 10773348927598900822020) (lf 1130485978969063432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449747527) (lf 9932963860) (lf 7449747527) (lf 7449747527)) (lf 15906676941) (lf 89620801241118)))) (node (node (node (node (lf 1204357) (lf 1335340) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 1130504670935449612) (lf 12416491657) (lf 12416491657)) (node (lf 15101206729) (lf 10067181590) (lf 15101206729) (lf 15101206729)) (lf 2007157)) (node (node (lf 10268778629) (lf 918820090991050768) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123407757334) (lf 16510050422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 130855843250256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 99516071190675) (lf 10469359644) (lf 99516071190675) (lf 99516071190675)) (node (lf 11806492703664705601592) (lf 1130538762775740532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15101305037) (lf 3408193)) (node (node (lf 972861642219094152) (lf 14362001454) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 119310502125705) (lf 118756651761676) (lf 119310502125705) (lf 119310502125705)) (lf 7852564549) (lf 3375485))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 10403086356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632900) (lf 107763145932836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880247)) (node (node (lf 42333143965709) (lf 360464) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515703) (lf 1130522264866586662) (lf 1515703) (lf 1515703)) (node (lf 15101272279) (lf 135256305746036) (lf 15101272279) (lf 15101272279)) (lf 3440925)) (node (node (lf 7822230218758660702340) (lf 86865713938462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97926681115941660810297348) (lf 7674521149379438624776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1843297) (lf 3391821)) (node (node (lf 10478164998020038606860) (lf 7896125297933001785398) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 59928551710789) (lf 82472901722126) (lf 59928551710789) (lf 59928551710789)) (lf 7986798663) (lf 1335312))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 1130494776001740822) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 129753513033766) (lf 121510330671253) (lf 121510330671253)) (lf 140753999134904)) (node (node (lf 3154370575) (lf 13422362640) (lf 3154370575) (lf 3154370575)) (node (lf 1548459) (lf 1130537659237564472) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1153022668267388984) (lf 761939) (lf 761939)) (lf 3162407)) (node (node (lf 118208171548823) (lf 8265105202209998159902) (lf 118208171548823) (lf 118208171548823)) (node (lf 98531217821732469624815622) (lf 7305658325498614562824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1013431976714764496) (lf 3440987)) (node (node (lf 999903581552459926) (lf 117661435084876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130306155323589) (lf 8707836058382994440206) (lf 130306155323589) (lf 130306155323589)) (lf 7315742795) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 16845832248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 118760409858116) (lf 119311441748167) (lf 119311441748167)) (lf 3227907)) (node (node (lf 1225023080250834952) (lf 8264961083723387158552) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4094074925) (lf 972891874627551259) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1062958370959196230) (lf 1728715) (lf 1728715)) (lf 3375413)) (node (node (lf 48929945346057) (lf 1008918473160097836) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259986953) (lf 8707800026287440527368) (lf 57729259986953) (lf 57729259986953)) (lf 1892547) (lf 3342697)) (node (node (lf 1368103) (lf 1130494775062216712) (lf 1368103) (lf 1368103)) (node (lf 7449665551) (lf 7674674278363839266836) (lf 7449665551) (lf 7449665551)) (lf 16040935654) (lf 918823944785068062)))) (node (node (node (node (lf 1204359) (lf 1335342) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 1130537656284774412) (lf 7181017131) (lf 7181017131)) (node (lf 7718232147) (lf 7305739397988488773654) (lf 7718232147) (lf 7718232147)) (lf 7852433461)) (node (node (lf 1138699) (lf 86864505847824) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 17181925504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 14496366680) (lf 48934106603545) (lf 48934106603545)) (lf 3457297)) (node (node (lf 117110136283283) (lf 918820090991345692) (lf 117110136283283) (lf 117110136283283)) (node (lf 1441222253865304120) (lf 7969624018563054534664) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 14832738461) (lf 3522881)) (node (node (lf 972878684850651272) (lf 1008905279020466228) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 119311039013001) (lf 135249326424076) (lf 119311039013001) (lf 119311039013001)) (lf 15906676933) (lf 3473789))) (node (node (node (lf 4630618117) (lf 117658683621440) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1130504671472320532) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 11006705700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1112522164304265398)) (node (node (lf 112710479093899) (lf 376848) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622745) (lf 1130537658029604902) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 8707836071577133973542) (lf 123709622493385) (lf 123709622493385)) (lf 3359007)) (node (node (lf 17044108140563) (lf 98966650126366) (lf 17044108140563) (lf 17044108140563)) (node (lf 112713432342661) (lf 101164197019656) (lf 112713432342661) (lf 112713432342661)) (lf 12987084341976450695256) (lf 3457359)) (node (node (lf 990878240020267148) (lf 1008916274136809536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928820162573) (lf 107761669537806) (lf 59928820162573) (lf 59928820162573)) (lf 16040911047) (lf 89620398571544))) (node (node (node (lf 2617319431) (lf 954875284275494988) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299813) (lf 1130517865746268182) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 140748629475366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056435)) (node (node (lf 9597698182) (lf 15033171984) (lf 9597698182) (lf 9597698182)) (node (lf 1564827) (lf 972885282054144068) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 891820485338775620) (lf 679963) (lf 679963)) (lf 3309863)) (node (node (lf 100615985488007) (lf 376876) (lf 100615985488007) (lf 100615985488007)) (node (lf 8486466154191170060422) (lf 7674674271766769500168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1153045214430691536) (lf 3375457)) (node (node (lf 352291) (lf 137997836312584) (lf 352291) (lf 352291)) (node (lf 8707854109071898132676) (lf 7674521155976508391444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943787) (lf 900805692213452828))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 16845946950) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 135253084520516) (lf 135804250415303) (lf 135804250415303)) (lf 3318163)) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (node (lf 499757) (lf 1130537660848177232) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 1062963868517335120) (lf 1810525) (lf 1810525)) (lf 3522869)) (node (node (lf 48932092846101) (lf 14227767340) (lf 48932092846101) (lf 48932092846101)) (node (lf 48933166948361) (lf 1062924286098735112) (lf 48933166948361) (lf 48933166948361)) (lf 1925283) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 1130517864806744072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436448841) (lf 891794097059708948) (lf 5436448841) (lf 5436448841)) (lf 1958097) (lf 1008895937332641822)))) (node (node (node (node (lf 1335435) (lf 900818892459933748) (lf 1335435) (lf 1335435)) (node (lf 11068316684945203691532) (lf 16845488142) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134419) (lf 7674737329858134196246) (lf 14430134419) (lf 14430134419)) (lf 16443547861)) (node (node (lf 13624254603) (lf 900806791724777488) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 1130522264732368932) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 15838576744) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 117108257235077) (lf 7822338307344378200092) (lf 117108257235077) (lf 117108257235077)) (node (lf 680003) (lf 7305577260705321746440) (lf 680003) (lf 680003)) (lf 794719) (lf 3293509)) (node (node (lf 221195) (lf 112162266251316) (lf 221195) (lf 221195)) (node (lf 972891882211819656) (lf 882782499758440460) (lf 972891882211819656) (lf 972891882211819656)) (lf 15369543845) (lf 83567380201488))) (node (node (node (lf 9463472261) (lf 918844286085726280) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 1130522263658627092) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 135250937036836) (lf 134704470319301) (lf 134704470319301)) (lf 17249001689)) (node (node (lf 112159649513604) (lf 918833285130780688) (lf 112159649513604) (lf 112159649513604)) (node (lf 499755) (lf 1130517868027969592) (lf 499755) (lf 499755)) (node (lf 119311307448473) (lf 7969876246530466807864) (lf 119311307448473) (lf 119311307448473)) (lf 3490079)) (node (node (lf 47832447000599) (lf 918821190502973470) (lf 47832447000599) (lf 47832447000599)) (node (lf 7822338331541218279556) (lf 118756383326216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123710025179345) (lf 3473749)) (node (node (lf 1302559) (lf 1008922871206674496) (lf 1302559) (lf 1302559)) (node (lf 100344827885064449117683724) (lf 9530310670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1108016365720617126) (lf 918823944382414872))) (node (node (node (lf 2617434119) (lf 1008918479804039244) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573461) (lf 1130537656955863062) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 118759604551736) (lf 1761367) (lf 1761367)) (lf 1711438234393477180)) (node (node (lf 9346855575561) (lf 86871619387416) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400987) (lf 1130517868967493702) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 8781623064364780814404) (lf 1810643) (lf 1810643)) (lf 3457325)) (node (node (lf 7896026202252887867526) (lf 12080021548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933166964805) (lf 882780300735184904) (lf 48933166964805) (lf 48933166964805)) (lf 106994141370981130044981282) (lf 3514795)) (node (node (lf 1400995) (lf 138005219033115) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 107762072190996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315693613) (lf 10940022812))) (node (node (node (lf 40133852209157) (lf 711652306021711888) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239992635415) (lf 16846094424) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 13288407110) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 1130537661385048152) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 8781713147352444665944) (lf 6510321693) (lf 6510321693)) (lf 3178809)) (node (node (lf 10330573028832560988168) (lf 12080021550) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874249) (lf 81373255860236) (lf 57729796874249) (lf 57729796874249)) (lf 1876069) (lf 3309941)) (node (node (lf 1035927981061849222) (lf 1130534357481406472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416017) (lf 8707836061681529323540) (lf 5436416017) (lf 5436416017)) (lf 2105553) (lf 98966985670700))))))
set_option maxRecDepth 524288 in
private def p22951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51400180869bb70a143c1476f8e161dbc2e14dd99b7601646ebc76d010e1a263aa8688853b16e4034835685370a6c16a829c9bab00fc6d44d7583a635d23c1c1d51ba11b4e0ea827b03ee36542e4469181a21b4c3c186909ba7002c0ad4dd18b56017c0fb435186460d426e7c1d501e605a413c81f7028a373636a86a38eea1a8a139c06f06a909be13982cd04dd372e08e851508ad256623b835082c30bb417b895882bb058400b815c9b932c745a382591669371e181852118b9371607b81289b87103c2618dae9b83007405b8d2a9b7f141c0588a670bc208946dec7970dbf1ddc36f46e38e321b8a6ddc5a90b8d36e610a82329b6f167c0f64441888213d26dac09d0175074616882cb0a5607426d9c3210b3e07b40898127004e02dc1a24db181ee056a6d7c6670aa936b6385876e83cb074c01a821d03c936ae04e80d69b53027405f455783ba07fe2dd81fe8aab155c26e85548dfb1e2437e41bb834206ea306c41b0c191dee3c6877a9b4f027406a4da584f607da6d1c0190af9368618d8063069d367e364877d8eea1df26cec04d0255366e68f86849b3303ec23884208d8b1b146cbc78d0d0d365668f87669b271c8c3c586849b230dfc1b389f4948b2b3c1288a448e7b1e2439e4d8f86420e5402183429b1b15f432b860b09e9362e164870d0f3a1c126c4c3190659361e3c587229b0b074c0f24d8380ce0252304c6570c11360618c858506e20cb2304c60909e935d612885870072079a6b9c58506ea171a37fc2a90d9e1e2c37f40c381ee04aa060c0c1001a030a6b1c40501d5348e1858d2298bb134429b4c518a260ccc1ec4c0583360c2406781c68e930c043a44a6785ee178432f48ed85da13f428e86cd8a72134618983c58eba1d7c38a41cf8346073a1dfc3bf09a20f12354c525033604f40e1866d88da19ae33d86ba8267066429b842b035904b6096800f02650f26026833e81b70024336866a813f027c1e480be80a301cc028407b8f121aa2028c323090a16e41ac400580aa015c02c807b01ca036c63d8c0b188e01442d18004889b161c0f2400598fe001400082011ae901460288c7f03ba001400081ff04020a4c6188c850b0e169c6b940db80aa015c0298051064611345248baf180a16f406d83591aae14b418581ce889b0c8c072805700a601442268bbb189216f46c08d56889b113403d805700a601443668c510b6e358c6b0838518891b360288d830bee2f0a226c0e500f6015c0288005000211346248d5719160a4414982010b4a317461985870d9a171c63687690cda1b140f381e5048e0944129821d17c6324464680f7009a114409785fb030a194a226c05700a601442268c4d1b062efa226c32314ce01e403d805700a601442268bb31ac6036c622838506a605640a788ec889b01442de844d1b07355c2de83231b03036c0ac8358889b35841c28bb70d9a08045d8443f887e113427a4d698b4a1722003c007000235a26bfc51307b935f631186509af708fc14b4d79809a04ba3a4c2ed06251c066b687008ce71e2c3b344a58ce61d242524d7781ee057a381c7750e05299e02a805700a209d46bb8a671aae30126bbc27501ca01ec02b805900a200140008c7b188e07740ff85a3040231fc6bacc310b0e35ce2e387690cda1b140f2821d0bfa3202533c0e500f6015c0298051064635cc6248a67176629a406d80d7039200340508d63188a0e146b083530ac211fc1a083cd09e935ae1918d6a9ac7014462683231aea0d642dc8d629aeb31342428d6398aa358c1dc85fd189d35ce13a80511aad1dfe6b885c68cef19dc3bf4d719ada1da26b7c59f009e0d026b6c78d0d8935ae23c838b06a535560258267025d1b362d28585000a00046aa85c701621dbc0f286798cf21b32051c1a7014535a62c285c71a860cba6b3c32306a5358619183549abb0c8c6b046818d8214e434087608d6f357435b4d6587e219f435e4d638b4e351a6b0c5bd06a9357e0ee81fe9abb1e743ab4125824a0454013411f8222047c01341b98a2a06e26adc51308a9356619183589aaf07742de81fe9aab16946a34d53899214f238ec10b0e3a1a7e3ba869e8ee71e0c3b94d518a1e0f6237bc6810ded353e3c6871a8e8b1e743a247378d5a1d6233ec67d0e6d1b763c986dc9a9b1e443ac467b8cf61d1a6a5c71f0eaa1b2a6a4c6f30f121aba6a3c007000216141968d458b8e350e38d878d0ed1350668787989a7f02e40dd4d3d83be078417146838d061be41454d2985fe34a269dc67d0d2e03aa69cc70f0d5b1e4c35646999a5e0c3a33fc67f0d311bc612d870f0f261bc269bc325064e13d269ac41508d934ce07f860f08ad34c60cc850b035934be3c8870e9a5b0bec08d83149a5706ec0db82fb025d34a611b828a9a4f142c32e4d258242065a691c1a3029a073a690c59b0685347e3c586ce81b3036400a80da8e2f1a0438b46e98eee1ba2372c79d0dc9347607b80269a37068c0e84d198832115a3c8c7930f21345e3868d158f3a1ada35fc75f0d7d344e1808d1185d6066418980ad0e2a06bc687c67f0d6534360cc80ad035e03ac685c6ad0f261a5218bc51f0a7106e60d0811d03710c560d081b885770c5c15d83149a13066427f82eb0359341e0cd85210606071229ec093032d14ee29e84cd0a75341615282ff06290b7e2ec82df09e9) (ReplayFast.packedGroup 6 0x3622739c59103cd17661d385d88e031c041544e718b5a07d26c1c1871b0539be6a28d889cdb01946d54e6b80be09e47074e6988f22a7272fc03d06c2397c0f34e679cae1da2732c4dd0915398e2b08d609cc3052407e4e5f9ada1da46dd4721807a164c72e82510cf31c8433c81e69cbb10a419747258b2636146a5832e894b1b4c23184a50e49396e2d58e599aea161c3bf4e579ada079a72acd751ca735b43b485c29ca309e47184e4f82360bec726c5170629375601e85870b8a1da46a78d89075a3752725c5870b8d1c8e01e832f03ce108c3914e498b5607d2723c2c90df60a2a1f0c0571c150f6e1ed84e107c138b668f80d71bda00747164e459a8634aa222c7691a9e0fec6c0443d888a10f2369c0610da5390e07b8d789c8308fc1344e3f88ca18aa694c1891a5138f622883449c77188c2294e3987663602694c42302550fae5d88d2907d62ec26f2c05f1bc90fae0348c3307d635642db8c3a9c6f1da42ac4e3584ea07da719c76d0ab138c62c281f69c5f353c3b48d729c5b09d40af4e2b82ee30d2714c11701f934ae01b8d2a9c4f163c1974e25827e0d3a70fc7671a3e383a70ac449068537ee27485529bf3145c0db4dd988aa13bc1ec45cb85620a6a2e4c341067e166c22b45598b9615642e44dbf8a560732694cd29186536ce2288d20953b01a46b34a9b95362a7427a4d439a8634fa6d6cd3f0b0a00ec3b48d4f065d34fe2c285c49a570ed46c046078caa181c3294d2987d230c2686c30b11db14ac68d479d8616346a3c9c511036d1e2e2c28dba8f1316042e1469f8d3e00223c2c5bd06ad04ce27f8132889f34dc227477986de37623bbc1db1b651dd633288ec8ecb0684695475f85ea3432196c31906591d762d58e148eab015c6fd475385ee36fa16fc65905bd1d461908e1e8e9f0dac6d6470b84f61c2a226c0631bf1074e0e9844c835b06640d641c1833607020e3c19b038d1d3628b8d3e83cf074c0f341af833206ba0d5c19903550cc618c83308e330a8469441c5833607120e1c19b038507e60ea81f883e707540f9434f86360d3a0fac1d503e903d638c80f48d831c6436046b58e321ad234dc7190d351d2e3af875c8e831d7c3a047338ebe1cca33ac7550ce91c9e3aa87268e631ddc398472b8eee1caa34bc7770d2d18163c486048de71e2437946718f2619c2164c79305911cbe3c9872e8d1b1e74346409b8f3a026a37cc79d0df108f63ba823c8e0f1dd43c246698f1619a2302c7790c09157e3b2855e89b71d4c26d46ed8e9e136a34ec75109b51a363a584da8ce31d3426d42c98e0e0b2211ec6ed047903d634e80f481371a3404d40098ce20022337c66f001119a633480088ceb19d40044df3834237ca711c5b706a137b60318dec853b0c8c14e476386da1d8a139c32304e536de0ed8db68c1b195c30641e58b1a07926ccc3271b3130162938c0487930c841e44d6b80e635aa07ec1a501f90eae19283aa836b06840da41b7834206da0dec1a1037907b60ed81ec867f0c8419f434586420d122ecc6590bb10d5e191835688430c9c21041cd834607320e5c1a30395349e17c8d2686830c841a0433d86420cf2700c5b91c01355e03a8d569adf0c846b74e218b56385a70fc3d1068138760a380269c2f0dd470b41f78b5607546ca81f69bcf03dc6f34e03871235826e8c0691ab1373602f81d51c0637346e84ddd86ea37721a9c32308be0d4a1acc32306b1386e094801d01751c2603486cf8b6e3582339c5a90d9e19cc6dd46b38d660b243af87088e47091c09746cf83aa0c6c367872303ee0d3c13a845f02bd38661d483dc865b00dc058832c8b83160c2e04e17807635cc6a18ddc8e8f136c3a3846c9c2b022c6cacd950b8d370628b8dc092b316e44ac4e138eb21cee3c9873a9bbb0c642c28ddc9c23015c2e38e051c15382669c830c8da70c6c70446098b561b4a227c60909ea03ec2104441889e1102197c319065d383e0ea81f69bcb07542d58de49c1b037c04241ff80e2077414981fe9c1700b40ba80869c13118c1a74e0789b61d1e3a387890e9d36b62c18dba8d171a2c6d685c49c0b36b43454e0381e605ac0a2447d890611f221ec43d09e938061918073090a0d5a6e7c05f1b9d37fe289845686ab0c8c03483548e17015c2d8870a9bfb163c21686189bf709ec37f808a81bb007406e47058f3a1c141644df984f237b26fbc1891beb010404a470b8116180c36cc62b0e161b6222ec6350535116622c84df08b916be03185ae86870c841a14df38a2a06da350c78b0d41379613c81f68b5f16bc1e9808b83aa022a3c6c5cd0bc51e1e079814487a7379439343cb87a60f2c27a447d88fa13d23b1c0590b5d1c2e38587868e3f1e343b1855e8cef19dc38f47818f161e021acc63506b136960ea8057011716c46d24089811200040454d77863200c41974183830635da6cbc6ad0d711c6e6cb871a9be300c42474def83aa16c414281f69bdb07542d981f68b5f0c6c2d78461069d1dbe3b786d88f0709e412a86ff0f0537ae2d582790f0636542b94de9889204aa6f3c263025d37963aa86d69bc70f5405f45738b02171a23ac5b50c6e15cc2f7447188ea11c427a4de19b0e1d9a247c3190b1e109c197448d891a139c2474d5d80ea35726efc41909153776214832e9b1f166c2238d8e9a430c84690400380aa)) (q (ReplayFast.packedGroup 6 0x3e643298635136a0a941864f99853e0c325a7c309169d3a4e2cd8e928eef013c3bb428f86c20a3a1e9c5b307a53d262d58572814306840504efb864a3bea7a3c0571e8d3cf61b68f489cbf00d479e471b86ea1c6a2c9c5931cbd3e5e1ba8e309b8300346e04f5d8c463d727c6c5151f193e162c18f4e9eb316447ac4f0d88323c32794c3f91e513d060168f409d9b0bec7664ec385e23b0a752c02b1d490f861c083e09cf7015c73d4725807a1c926f1c0491bc503d60ce80f48137067c04d423d83b208f23c1c1690f053cd617a8f349ea30be47c24e75807a39d2770c0731ea1389e2818ee09be30ddc6f8403b8076389a777c2f71ddd3afe28a8ebe9c2b013470a4e8380e63a0a4acc32312b11d360d0874c9c7b166c71e478580ea1e126dbc04f1b6d3cd62848f349c1314247048f349ebb08fc0938f5c9f2b140c08282f903593e4e31786330bcd1536287840d0a993e46174830c9f1f14147854f818a123e027c6c1270c46115a50ac51d09fe14da509ca15142613d2336c66d0389042e0e38b2901d900ce04c803302153e2e292813d03893e261d2850109b53b563118ed49f0f053418582949f0b142c0d7455780da155a7c1c51703753e0605781ae858309dc117428f806216143bc85a90b0a36ec01887690ece353c6c3832f092e3d5a146c28f05820a327bfc02f0b0e1de2724c0571c911c8e6a78d6d0e4538f60268e3c9efb019c07b818102bd0f4e36983d31cd53d6612c81e68b2f165c7ac4f7b841609b27bccd9503e9368e13c81f694fb29c453e835f14e9361601e85931b09220e00d8da290fb21f44418105111521f6084810710f91a8636186a102893dde2c28e989eeb16146c44f53870a3d4a7b9c385079e35ba6f4c04d1bd119de33b8dfc8a9f130c2a74f7188a23d52362c6c51ae93dbe45380b5117d3db62d68e44898b131425883509ed7142c17c865e9cff0dfc2c38e7e9ed31b7c3894de9834a06846f4469f8cca2a52085c69f02153d9e0b784631b253d2e2cb804307263d2a3c5c3610f153d960828a2e9ec70e246ee4f61834a069c1908043004d3d7e538836314e93d76156826c9e5b012c7964f5b88be3d5a7acc391079e111c19e4e8780b23a1a7abc059069d3d5613381309ea7165c7a54f51834a068c23c815a9e9f169c2e34f4d8b2e0e447a5c3cf068139161b88e449e9301647a3c179010d3d162b585e89e7b3cf40f24f4387161b3a7a0c05502ce020a79fc3b906f2362279ec6cb0d123a9279dc521057d1e1e02a81670f0d3ce67028d3e9e6f0c0c1884f35816a06ba2f3c5e50bce15f2245c52d0c6a05642454f338dfa1c42798c6590baa13d2050c5150142027427a82d303753cbe27f8ec2866f102c19b83a09e5b099c77f4f2b86420c941eb4f2989f63ba2793c30b0a5a05640e74f258a3a270a791c30b029a072a790c52d029e073278fc52d029e073a78ec30b02ae072a78dc4ff1e153c6627f8f0b0e6e14da78bc4010a3e3c5627f8f0b1e271cdc29c4f118a7603ac34dc69b0ec13c3e05c81bc857f071c114c6b70a6d088e11482bf04453c362568ef89e170bd405681ae9e1314844a24f0783f60a6a782c415092e10ca756c5071d5a3bba781c4b90aa93c061748efc9dff16740f64df3823a37ca3a0c2fb0e81299e27d853314cd3bf610a82249df7009c2bb83aa9df3047422a4ef78a2234b277ac6670aa13bce10a87529de3185c12d40fd821a107c07e4ee59dca1e5275bc0a5043d1d0608d81b48deb08cc35fc6bf0dd51bbe2868eb689af096c37786f50e0a1d0426b84329ddf178428386609ddb141c5334eeb8582096a774c3a507813b9e26385509dcb1cf42194ee38cea157a770c2f30c2e197276fc23f04d93b762cb83429db707ec14a4ed985da1a6432e4ed79a5e197a76ac12108ad3b4e2cd83409da3107407e4ecf8d6a1d0a766c11b04d93b2e20c84889d9314a425885508a671e643a585329d8f14ac6914ec58b720d42761c10303593b0620c84529d7f049c18a4ebd8a5212bc2a84eb78a523ada75aceb507793aee25c8eb98a1a154275bc4a70aa13ad639886b09d6716e41aa4eb18e661e62757c3ab09e93ab63cb87310781358e28881ba982b01cc6b34b4f8162031c0e38d6316531a5c35e4061982a2d3c031806116512d3e60a8b4f00be2cb260ac05500ae016460a4d9380ae0db42d980871b260d3a755ce7304a61c026a5c03d1ce6352c2474d1d80d63472754c76d0b81037603580dd02c53a9e2c3802f0d0e1a146b68d1f03a6079c72482ef042a3a82752c087000a0222750c5ab00ae39247078237060a3a82751c5ab1c953a8616486e70465377603786ce8e3700b4705871b1bb9389e2168e269d3f00c43bc4e9d8b3e0e443a84e9b8d121db474cc5ab0b8d3a5e22f83509d2b1c1436d82249cbb00b41bb8e5c9d03167c74047238b261c8a749c045064211440138345016e04c2748c70305513a3e024833e9c2b0e1c70a4e8d82e61de2744c02b1d113a2e2cf804f06893a2671980849d0f16a41b7802f0b0e39f2742c031010d38ce3448e329c1b00ac0298e0c9d0711e41c387849d03013c1a14e7f805616940728e7d8d160212239c47308de13d273dc22d1c911dde3bb80ba9cf3059c0434e7788920f226d9c04d1b651d4602487508d3b0f04398869c9ce7094c7394e758b26) (q (ReplayFast.packedGroup 6 0x85417b85070bc202c430e86e10e662b0a13fc22f04fe07027cdc2f70a162b346a0865e9f1f145c0de4ef98d5a2b325c9c12117253b3618a8ecd03753ba618182ff12753b3602280be9d7f0c8419183989ba31dcc3634d1b839e346c03580d699a700740af4cd1874237441cc4ccf86660f5a631c0c90a4e071a5c9c333097e1162564c12703792b1e0588ac387f63ba23cec4c901260e8230ec5e10c391bae25e86ea8ea7349c07f860f08b11aa625f8ef88ba714940e34599818e04ec0e0428d9a2a08c6386830c8367269414681b309ee27144bd822313a2145c563422385da3bb43a9879b05861c5c18941b3851a139427189c505da21ec43b8663056a06cc2ed897b046219543278491097a132425989d3120227547d48223054a26d411f8f9313a214644c880b105f60854112826b0db6166468a86831f16174c4a9830b05c508c64bd85db05da3eb43cb87990dbe343c56689290a2e274405886a883670a3433189c5056a13dc26e81b3125225ec56680ad0d621abc36f873d0462195425e84c90966274c48089d5020a3c1432d86a99e022642118c92912f62b34356870f0d561b940cc89c505da183c7d08601132217ac1808215061a08c4382823304ee031406389b50f3a254a0d9c51705f627444bd85e101621aa432a84c91202318c15289b5047e09b40d98b928d530bb47d6879713221b7c780462185f63afa2eac1430a4a07122d0c4ef07ad0cde0908458851b271417685a1051a176c2ea83370d52197a19bc5070a16140c4e889290f2a274a146c2b5138a0bb443d88770baa25ec14684c90bae024c4da82ff06261c3c3568791159a3bb449489d105f63b3408d840b066e09040de8193073e02dc0398026851b271415a85d512f60a34176887910ea0d6c4808621136a0bfc68282a50e1a1c3c35686dd0f222b34776892913a20bec3ca89d30a06197c32e85dd0bbe18445618ac904d6078c6674ac992f608d4382821513212b0e56185f50ab22b243b485a50e3d1e5625e81270dd518864e2897b0c4224a428587948c4308fc4e282b50baa0bec13581e319a21c3c3104cd192f6271417686dd199f264410a821f014a06ea566c50b1e15175e2ea823f1d9a24a4285879512f50a364e285d510f221d41ad864f0caa189c25e84c90966274c48089d50a0625ec56685d7136a3414152813f0e1a333c6698cd10df216042ac86110bba0a343b485ab0e3d2b364e28ac792521e5668989908baf1754327823f0caa12f44e984c9120212cc4ea897b0922189c43d887703420bec13581eb0d06264418082150bae1d4c300840b13a11bae19984588dcf032c4c845d585da1754354c79b0e2e18863a489908bab183c3118fab0cb916864e286631f360ad42d085d51f5212f44e984b313aa105426489010bb621ec43b897b0d52193c11182a5136a08fc7c989d10162264478086db0dc234546878f8b1f2a254c49481a306160bec13585990d0619642e982e28447189c176830d0e1a1c3c38886f90d5a1b7403d8f9512520bec11189b5027e05f4310828a8447176c43d8877047e3e4c13589d103c602c411146a98a060bb43078fad0f2a1e5c3cc879b0e7a1b7c687871708663e5418680ff12520a9417d89b5037a08fc052826903c6088a341c62f0c6615f22eac6631f52175230ec0b10449175617685db0caa3eb43cd87170f32343c3cb86df0c46274c329887b10ee25ec7c88f8f12520bec4c88f01014a02c40de89d102363e4c48082a5136916864e28fa90cc63e6c15a861d0caa12cc4ea84c9120212f44e989c50dd6189c176897b0b4218bc4da813f054a0c34563870d058a1a0a2d0c9c50cc63e6c15a861d0caa12cc4bd86eb0baa158431b823f03d609ac2d082fb066a24a406089d1015e17845c945d585da198c32a84c9120212cc4ea897b097a274c20a85030dd6189c43d88771322085456382a5136a18cc2be85d50cb62a0c2eb860107ea102c4e880b1074a08941e087330dc1175e32c823f082a17ac2eb80cb04661aa437389530d5a0c2c7ca8f9d05c517567d085d50c012b1e28182ed061a1c3c35686dd1f2a24a417d8acd0cb62b1c11082c903c63e6611a826a959b1cec5668f050592188607f823504d918764e282b50dd60bb443d88770c1e18ec31186210c3a274c4c8830112f63e9410a8fa1120218042f585b50afa175420a89d501963e6411986e50e191bae32786530c1e188c26484b313a624044ea899106020bb44c8850312f608547d086010bd6032c11986e70dd61ba4356873b0cfe1c4c7ca8f05061a24a407f817305f63e9c0de45d5842a140c2f585d5019608cc373873b0f2210bc777832913a2102c1eb4fad8c1e188c3308fab8a06274a7cdc663138a3e6c7d4c30113213e6e24889c505da3e6c15b86550c1e188c4e9850313223ea42ed86610f2e1e6436f8d0f12f608541128f8f014a24a408d82fb03793ea64c882b70922195431189d30c1e0bb44bd8fa59f4a18047d0c3f508163e827d2c2150bd6032c11986e70d5a3e927d3c0a501cd3e967c78d2d12513e8e17d83149f43274405885e1074a3ab27cdc4911f360ad432a4f9f819608ba7cec2fb12513e6e4808491138a0bb4307862313a6125c28189d51f321c3438786e50f2219842ed89911f36180420589d11dde25ea7cdc5eb019608cc10a897a9f33) (ReplayFast.packedGroup 6 0x46481c503d82a201940ca4ddf8a5a377a0bdc17b038940ee38681b2a07302e40db4f31829a064216fcf3105bd40de176865ea06718b481950359f323f62819c6310bcd36362dc8d8ca063041c78250218ac24082817c21505de0b22816c3971bed40ae179866084b70a8c12d4f338dba0b24127822089a7134c32f43c1846e0f02144c23705fe403479982888a7b12fc29e40d3803e00640695029803a005c06b4d499a923b0a813c04502513bc6178900f1a923bc222bc45508ae187c1a04fbb803a003c05e4d3185d63eea697cd311a4e03fc6975025a01e35047135023854e3fdc76150218ac617ba80fc6350ca540761218298a0370bfc4da50198a122b0a80bc6b303550936126821e9a5f183c6975011854226d270dc0451c350b1617c901084930b14124821ea02b183c327460d848a186c3064fad88163eb2809cd5b09de3142808c6ad0f2234c412a8d269de30424778500f85e2141408481aca01b0bfc18845d5860e1752805c6ad0359402602080170251401e6a4825a9ff7187c2be4fd5803e004405e4fcb864e0c842294fc3820a2c727bdcf7b04e13e7e005812a9f33005400580be9db734e47c84e5385fe0c321e1c3290785253e09f813b129d36f625484191ab70ccc6ad4239937608e47774a6b883212a4289833308a521760ab8155004d1d361838c628e7f0114023826e8dcf394c0f346db8016035a03cc2b500f1048e28b82fb024506ce174831281371aec03d817c80f3264403c8663048e27140d9809b0e9227347e18fd482b30c2c0ac45ad90ba217c013425f8c46145480341c186160a5a03cc6e705f6091c4c88079138a25ec0d982ed01360c0410a8fc303820c345358b370e1a08347cc87048383240417d82a5136a3d7432786550c6a132a089c07302bd01e64c880790dce0bec0d082470c1e16b44bd82150c42271443b887b036624047e181c105ee0c044e685171b821d3418a825f0226009c2cc8fcb136a1a5c1528f9e844b0bdc1128dbd0cc116661858eda80f3254c4c88ffb0dce25ec03c86db1202031c17d85990e7e029405881bb0a2e27422ccc5d30b32275431a864e8e7f085435c86bd0dba1a5c37480eb04660fd42f586010bb60bdc11246db8136271203cc9530c1e1b9c2d689911ff625ec10a80c7120201e42cc86bd0d2e1ba411985eb0e7e183c4c880c71ff625ec10a82fb0376029407583f50c02176c36d40798c1e16b43738991120225ec10a80790e7f145c0e0d00113a101e613a8ffb0dce188430782fb062a06ec07f8f2d014a03640638bb5177e2ec42c380790d7a1cfc0e381c113a6133426a8171086501e634b86e901ce08bc03c808103ed16b6373809b130a25a410a90010b59401e0938d2e82f71aec03d817a8db70bdc11286db0dbe34543cb81c7099a1982802c40b0c0116662cc89b4a007085480043c1844a3a5437084d90e660f027eac7130d2e3f2a768c215043d34be2558d188dcf1b9c49449b79a5e0c4a373c9b712f61b9c05682471f863f524dbc247013626144b4850b036626dc0658ed0a0030bdc7778dbd0c393ffe13b87049f6b3ed456642c18d721af416486e905813ff60568fd49ff70c244a94ff987f63fd27fbcd39062119b620a85250cd93fd606580ea9a17342c0774ff18a0a3fc27f9c50505d63fc608281ac9fdf099c0de4fed820a3c127f5c013004a04aa7f4c2f91f013f9e09e8b269fcb0be46984fe3896a12327f0c36116c53f7e11f82949fbb0cac6704fd3814a3f4a7edc0cb178d3f6601f80949faf01dc0c94fd59ea2342c0734fd39a1e3d427e8c06702bd3b6e0ab8eda9f9f0ca42184d35892e34d20acc63502b20a62564c51515913f3628383b70cbd3f2e0658fc987fe03b27e3c2b518d13f1606485270215367e6cf86189f8724040d9808113993f06176865c9f7f17ac3004fbd8c4604841374fbb9f623e027dcc2eb1f01026e15b809a9f6f0194035818e9f3f1c4c1864f8f86263c3e3868d1518c53ade1818c629c3b137c27783de90eb07847d245d79a823d4204dc2ed013608fc2eb8663132225ec180821510ea1aac36d8e1d0c3a0bec08d8eb713a121d64c88d150dca21d44a98f8703de3e7a696c4f71a5921d62e989d5077f18d425a865281370bb412381b3132226d44e6897b042a0efc04d427f83363454372827f0e090efe72789d10c421784058861d0806274c370832b0e660efa04dc97b10f221d404d89289c3b25ec56689288297052c70e45df814a177a75bc2690a2e078c75b81bc9a7734ec35e467f81d619fc3704ed187fe1d7a0a3c1471da13b8e25684191b953ac618481c68bbf0bec08d8f8e8b5b393c4dd43e58a160be47da81ac84773bb411cceb1158d048e0918f0e83e3078c134409b81960c1410a82f70332142c056875f159a1aac35886e50e0a1a5c36f822f046608e411d80e7044a087c2d681f10bda0f942ef802f01363b8a2e9c0c70612174a7dacd411a4d3c060568acd1e021b7c3584ef99df21ae27d9c1130246009a7d8cd3906253ebe68b83129f5b0ccc1ed4fab9a2e071a563c5070bc22b1a7d4c7490e1a23f668a8c04866b0cd466848dd91fa050c46e49b191de26c409e893a9f4f04fc60346778cee00ea405c02d1d192026404880b0af93e9612080269f4312f432a45a18a260ccc2d084528deb301418486f49f3b)))) (q (q (ReplayFast.packedGroup 6 0xdbc5608abb157a42646db90611d0107b67c28acf1e5a28dc0168e7880c300ac2c08f3e80530ee46c44003841a000c01480611562296c02b85b11b4a05b436b868904fa2b6c018808706b642343aa824705523bfc0f68b050ac23a5c38542a98016012c52083531b9d09f6558816d1b6e091c3aa40618006169c01480610ab2170c1bf837906de156c2c0827d04f6369436a87070c5109f65568aa915563dcc55940618ece1dac3b68d1f0e061a246d28a4f00aa09f40b682a904f2091c6db8aa8805308344fd89ef13ce376c68f87670daa1c1c02f827b0b56083430485c306b6156c2c285830c5627cc50084651d02111c4fc400385ba0b6414a820d0cae000c01489fb13de279c50185ab1bca16e468f90910c6e1d9c4f984771ae627e2014c3230cb213cc32b82e109d6138c0ed80291562293c55c805502da16e46c690910c6e16745548477156e09e455780610d0d00a602b80290b4616e45838a611bca05b436b8d1f0d121d9c13c8add0b660d6c1c08e8116021124223909c84f30de4742402980ae0c8c32c865703b642442be857f0b3a00a413c86850c6e11dc22646859b462982226c5ab00ae368c2e38a5314be2964030876884f300a432b8a5b160e2b6c582816d0c6e00c404384770d0e2bec030cd4f1be100a632b8029160e2b6c31b837708ee2bea014c65707020de456e8ad908ee18da001c2dd05b20a5410686570052424400190a32142423484f8637211e117c030836f06f22b4a030c20d1ad227d2001c06104f2000c4fd89ef1ca227ca001c27900061a1213cc65714b6298452a8a53211e18dc22f834f1bc21e2a001c27902da000c2268de515c5000e32b86d50dae1a8c3448003010e117c018863715b91a165588a4f15562aa40b685851d3d00a610680610b4600a455889ef149e2aac55c836f0b6a2ad44ec86850d12361c3b686d30b822abc31d8ab693b305b41b78ea5010e2834018802d155228d47968ab70b820f9c3b38aad1b0e3a743698aae8053168c1068061005216d45838a0314c22bac1b78de502da1b5c68f86890ece16ce04385c1005a2c3c7968a468053158410680610b7e00a413c89e713b2296c52a8a5d06de0fbc50e90a70ed21d9c3b68d4f1b0e1a242d9852307ce0fb452b8d3514a6013c7038a2d1d4a281c04e83d1017d28b60bc817314b211245164e07809e0d1474083d10722281c52c81791d4934d61b78585006241fc1978d89082a34d42808e069ad30d6c10689fb13ce0d846e789f313ca112474040298b46383c68f8767005208345718ae71ad227d46c8837907022b7c5698ae1009e3d3431f863b15ca2bb6576865b15d100a62d18e0f1a3e1d9c36b86890daa1c0c2b0820d214e00a485489fb0f160dac1b385c313e642944fb8581009e3d344fe50a9841a05b41b782a9211a091c6db4029841a15644fd816d0552021c123802903d9429e4f38a5b14ba0dbc6b450a595f60dbc4fc50a394062bac1b18adca14327bc55583631551427e84f89f915c20d8c56c509fa13e27cc1b68ad2a13f0d7c1bb89f4a13b291c3c18b0ea13729fc1bd8a7aa133167c70a509788f2305284ac5b9090a18da849ca7700c629a2734c38f1cd1424632c865703b60c842cf857ca11f16a42d58aaaa11b2b8c56d836313f5422e2a28472a113166c68c467784aa19da2e6c5cd043a178a7bcc5ab1ef1421e18185210d99421606484012085420e38787150d5a1e443a590818266349a83fc0310b52375c69f507d85b60b5c14a448389063b1283dc55d0c311bfe37f8deca0f3019404a4da1805e02122d9c5b31b4134267d88d08a0ef1434229507589de13842294ecb8a523b2a839c51308a53e7e00b8f9ea0e313e428e8f051c2614d2837c5110379346628684a71a313cf67f28d9703893b9671386171dc91aa628a86a88f2b188c3ca4dc1805e3cf20a3c1a11b81044608881469ebb0bec7ae4f5980723d62797c2f11e5d41b60178c328ce7018c3394e2d80d638b2835c7f309361ed2834c635090d416e23c905aa0cf0c0417f8980a0cb09ac6d98268a0c70bdc32e4fbd8b7218da20fc2b71f79043e087841ea0c3111c136505f9a823bb282ec3031f153ac60638eb0a0b701cc1ab5059802a002c05d4ceb80920d025b9cb5306c22d525b2ccc106c633125aecceb16ba2d945b950579372127c4e0505585aa0b2c135505381f204aa7d9c4c9073d2b2617d8ac8848310741204e6185d606ba675ce6119b60d8c6754b6586c22d92730c36f06f2335239fc73f1b51107e20f8e609c13246c4de80af11990bd617a8e0890ff21fc25088a290eb0bec43a826d04d6076c7d9453d83b6077410942b38566048429e4903815e240a0e1c5210d02070a714c341002215f2120c2411c5139861208e609e8b15847a2504fa09e414c5c680df1679414e07080e31621414635b81c4a09f2eec5be80e5163508a629082290389241e05880ad120d413602f8da2a0970c044db50498ada1082823c2fb03423e9669e8fa505c5411630789b785da26dc7e050438a420c0c820c5390d6e071a81fc3091e750afe2908303057d334e00a8cd29d5b178417b8eac9ff7403c6cb85d48263005c00581308c37186c7fd4f0f8606254a786c237205d26c67878f9091bb23744d8494f8a2a3c3246ec94f11b91b6e00686da82170c2408550398a2e) (q (ReplayFast.packedGroup 6 0x36242808f890dda03d401d86048097013c5378003026a012c18d85a900b20dbc53980310b0a0a3c3c587690ece1db46a78d1f1b0e35dc6c4834f0a0210541d2852300c21bb433d846d1b4a29a2030c19d033e276c0ea86748097013c537800303b6012c5548ad300ae0184304837f07022b546b58ad880c32b4c32b8add01ba12142dc8e010afe18dc1ad8e34809729bc001858506f201840f4804b1a9e1da42e38e99211e014455c404b800629bc03081e906f216146bb842300961a243b685c71d32157455b82670cee28d2025c00314de01840f483790096049c0f58ab7007628d20f5c3790b0a195c02b81f704f209d40b9855b147611ec7de404b8b0a00c41bc8d770846000c537806103d2076c02580f704ce015c15481f704f209d40b2812f03d629dc32c84f305c213ac27183230226363423c8b0084cf03dc025865909e60b8427584e303b62aac55b8ab9064637c47008d8d155e13240f5812e83d30de42c282d905ba189c2d382970b8e1da43b38d4f1a3e36945558ab700e637c401d8aaf146a11e407b818502bd01861bc85850062196432b859d04fa169c2e387690ece1db46a78d1f0d1235dc6c48da508460eb431281e904ce17a451a8ab302e601840438a0d00a636a4510427d8b3a0de42c2865909e6195c17084eb09c6076c13e83230afa36342d185c70ed21db46a786891aee049c1eac42304ce189213ec3790b0a00c45558aeb1d321db434482a90c762b82093cab9148e015c0b9827881bb196427982e109d6138c56e8ad306463632027ca6f04fa03742268127000615cc07b836f0b5e013c01583d50b062bfc7198f4687ab00ac1b78e990ef21db40b281790d1219cc706806b144d049e2b984510b65013e02790910b02160c50b8b0907aa3d12027ca6f04fa037422685730b5e0dbc00186551b6e03dc1a3859f009e083427984e30bf617fc1cf8e810682048409383dd20b219ca2d7d091155e16bc0158a0d1b6e3cb455b874f0ece361c3b18ab90b6a2ad41f783e714422ab41e8873e8b5f2abc0bc87790b063cb455b457386de01642b98aaf146a38cc70545738ab60dbc02c90910b6e15cc1b7802d147e28f42d78a470b6a0f9c52145b78ab60dbc848804f0b6e00b43148a3f07a216bc6d48a47143616d41f78a428b6f0dbc02c85728b670d1c2cf804f041a0d14740840b073d156e0bc8173147d113613e80dd06de01642cf8a6f0006195c226855b0b6e2adc223862504ce16cc51a45b7a12216d455c85a30b3e013c27984e30b06170430187690ef616dc1a28e8107222ab41f48a2100d636ac2f883dc8b6f108c224861904aa28d22adc347212216fc55a863b156e160c1f38aad07223a747408a0d089200ac7468a34889b037413e90910006156c2da847b0c760b4c16e85b7089918a6015802d140916de1b790910b4603dc0c284491d020e442db8af515ee0fbc2c18a2500d619ca2dbc36f0b6e1d9c2e083e7161516de68f8ded07d209d41f3815f00d628a22adc27d01ba0dbc02c83472122168c537800305a60b742df855b0b6e2c3c2e087671b0e0d3c22f85f715f20fa46db8a2b04da061471645b78b3e195c223862504ce291c2d9c02d02e615ce6eb85588ab70dbc02c860881bb09f41068a6f000627bc03180dd0ab6111c740835b0c761824501455ba122083416982dd1402160c2ad8e81089211322adc06306b60e443ae89f714060f9c2da89fe81bb018c10690910b460b4c27582d909c627e41b585af140616d44ff83ef0ab2278c3b3806b1a3e361c6f6834f04ea117c1f38dab01ba27dc68d81bb1c5a00740cb855b0bfe19522adc04f1ee109f62cf8321041a29bc32c84f305c213ac27181db04fa27bc4fa8d8d140609ec2b9855b13f2194484885a3041a17ec6db8f2d13fa091c4f2878902ee3a443b5457389d6167c0ed832109c6196427982e11b1a193c3298447070e3a0213ed09104fa15cc5558ae500ae3d142fe83d515be28441bf80e51d1115ce13e8a6f0b3e0c8432c84f305c213ac27181db1b1a156c2b985fb0ca515ce5598cab15fa015c1c086088ab70b4c16e9099070e3a04223844d9ef636da13eca6f0006156c039827d212216dc275859f03b60c84271865909e60b846c680730b02168c2b9844d14d115ce2c090910b462ae45868b0100ae0e040bc85731ef21db4116868914560f847528a470c5228622adc58114de42442d180031556113457585b515ce156c3b3876d1a3e1a2473d8a2300d616cc570838102f20f847528a3b142218a604e87768b6718ec31f8aec8ab742442d18788889b1dbc6d242a987023d1a13ec479070e359a0f6c02b01ca0212001c20d0cae0b6416e8295000627c45538ac514a2015c2d581ed15a209f41548abb1a7e1db41a98689157a09e42dc816f0c6e11dc56043538b56015c3b3876d1a3e361c3448ded069e04fc13c42a9841a27c4562827d0b56015c32c84f305c213ac27181db0642167c8488d8d0b6a2af456582a90ece1db468f8d870d1237b41a786d3027e2b041f38ea5157e3a7450742a9841a27c4562827d06a60aa456743538b561702154c4eb03b60c84271865909e60b842cf8d8d157a3cb451b802d1ece18ec560427d86f20dbc55d8abd0b7242420f6c20d000627c4553805714a22b1416982dd1bb61b5c68f86890ece07b41ad838106f2) (ReplayFast.packedGroup 6 0xde1918321076200dc094c129031a061c53e8a7506ba0ed20c6c32314ee0d845404187830e0c94193818d066215042a384f486630c8c0f5418d864a0c9c2a1854909e9061e0948323190e11341af83b5193904a62048323064229cc63c8c6b14e20d942da8c6e806f0c8401b832318d60ec42478c7106d604a429d87590d5a3f941b78b3918de0d6c3c88d270662063462c818718121e0c1048c448663006c00980948253167c01b8321064631ac1d88c7106d631bc1b78b390352091c812886702520cc45ef4129804a004c0c481288663040c26087c6806f0ec4247835b003612941b1835f06c2325c5a084b718c200dc0528f511bee1ab435a8be70eb21e6c29d8d2704aa167a01bc3b1094a0d84247835b19160d7c64b8363168212dc6308ca5004a006c0098021172200dc1dc8df71b0602545f38c0f02ca03cc19887590a76167c3d685ad204a10a443343318ae60b1438e87910ae6349c2c7833087730ee42fc8c9e896f006c009818d012912961d8832318fe321c1bc8b3b06ea31f4191863f0c9619146428c5b1906180c2c281a9064612941068c30894b0c8c0128013007a094c73986c90efa37f430c8d2917c1123e1d8845b86460c8422d8c6b06ce31c222dc35d06e231fa226c323064231e41ae8c8688570de47f044298aea15bc2b385790852183c7da880888530c9419083270a26116c1ef80ff0bb6162c7f24427a0be3cd21ecc1d703b20b221d9c74910790ec61ec84290762219c812859e87630ecc1d883b5891e29e453d85b519290ec642883b508520ec41d981a90026008405e842b094a109c22644a59912152464e442b802606a40108851076a02f41d883b3094a109c2158865015e02d43d144a5802606a40108851076a02f421483b3089b215c3d480af081e2e32215c325064e284c5d28543175510a64288429096e1292214c87b07b30ecc285831707b2219442883210eb21ab43c88f511ed602942ed840b07b50f661d883d90eb21ab43c88f5107723daa1ecc3b30a160c5a1d8c3b30812214417c850b004a006c009832100420f641d884290eb20c5c2d687ad074a3e04212c0af1d690ec61ec83b10766102417c850b10ce215c28f85390eb21ab47c087a887db0c8c190809307390f662ce840b10a10ec62ce88510816108c1f683b30812214428581a903320c8428c844d0a3e14e43ab87590d5a1e447f28f511a4e3dac212842b0d1a0ec41ec8ad915ae34da1f6c59d076621442858199064a0c8426e851b089a14e43ab87590d5a1e447f28f511a4e3dac05285db07be1574212842b0d1a0ec41ec83230642338466a83ed0be6337a2aec3250642146c1d9850b09ba113429c87590f223dac2ed86ad1ea202941ef88510852215c05787a8889b0ecc204885105f2142c19083270b5e167c81288670aba3f2a214c4bd08511026204844d0642150c2a48a7314e234da2cec3b308130c8463643b58812169a1d9c85105f2142c1da83b30b3a16be24884b30986132425e886d0f8e219c20a85ae8b6b151c2a08d368b5f3fc408286af0e7a10c22cec3b50922142c2d7859d0b6916be1da84910a1616bc2dac7590b6516be1fa83210d5a3d4405287911ed6176c1ed83b50b7e0f667ca84c90f850ece42883b507660fd42d785b507b2142c2db87590f223dac19086ad1ea202942ed83db0b7f12f442b45b7892216ca2dac3b507ea12dc2d3885687b3219c42f851307b116be42883b50922142c81285730eb216bc2cf85b38a3e14da2d7c4c30769169e28783d88b3f1eb403c88248b3b0be435687911f9a3d42214c6ad0f221d4c7f243b587ea3afa1d9c3b5076610a22c5cd411ed515ce35687911fca10b469344a586420c9c28684a50abb11542adc60f01fe0f92252c321064e41da247c54b152a152c29f8545152e34da1ecc32506423cac1ec85db08eb0294214c5d71ed5109e213842907c911361908c78882f220c06b412786f2161409343d59a560dc46a2408381be020a1a7c05301c60dfc04242a980aa0aa2197cd1f1b0e389470742a9805e05b4043427d8a561542014c58b005107ae0f58c9719120d9c63e427b87d22f1a133c4c108b107ae0f58c8b06d631ea0f5c37b06ca31fa0f4c03d065d067e3698a50833b38bc2474029806e00a20b8c1710949049e3b487670eda353c6c386890b5200c46bb80631eae362420a8523074a14043a3402d80b200b40b9808681eb29dc4f5836314e503766c889f706de2b7a04bc0751e85018e02a816d04f101862ac8e0504f1000e1008002809f195c2dd82930c6d000e1058002809727dc1bd89f8807716141bc8d7680072a045378003041a0b6416e804f009627bc4f985ab0b0a00ec4fa8061000201744f18051052e280c13d85c3041a280c2c285ab0cae1da43b38d4f0f02018c22f84790c5627e430183751c2e280419789e50b3a0f52031c0730b0a083416984e300c627dc60a8d6b1b5606ec06b835b0ca2003400e8cd3065e065c2118f5480c708347228d8113c20eb4023c0471b510186106803b13ea16ac32b80610ece347c0458e0f140609d484a40618b0a16ac2e1403b841a1e2c2c2836100c61d7450183190b5607544eb81350ed21d9c3b68d4f1a3e361c0fa8e0f069e09d413b845f0a4611d44ff83ef07da17b44f1871f00d636ac06b841713c2025c01b8675065e))) (q (ReplayFast.packedGroup 6 0x67c141859b0afa36cc27884eb0b76121c0f48281061e11844e5430f957a094451d428185022b42141c04b1502161c01f81e9033e0c8c187828304aa16a46dd804d0ece1db46c386890da629bc1298dc114be28040388316861f000c16e82d3009609ac191899a83d3067c191803f1502012c0018a9f1582161c22d8ae11b761da46b68d75147e36cc57f8e73005e08244fc419f864600fc540804b152e067c56c8d5d00062a7c01e85870cae2b842c98dbb048e0c3c3b48d4f03d2108c312859515fa38e42ff8af0833f0c8c01f8a8100962a5c22d84d30b0e067c55d8ad31b761db43448dc1041227ca0cfc5a7157a16a42c3828f1b76385c4f887690ece28dc2bc8d87033d169e2c38d4b041216bc1478ae90b4e00f42c386571a9e35b40f481e70846091c312859515ca38e42ff8ade8b5f161c32b89f51402164c6dd82470ed2353c6b681e91cea361421186250b2a17844fe45a78ed23d3c31c8aea8af303dc0c080410e45134e0018a6488b7357401f4323950200fc1918d5d08b5123e2d28d710f11116e570820921490c8e1c0836b1aba08244fa403f8096000c10984e309e62a5c2ff85fb0af2012c54084d308b600fc1ee85a70646123a2d3c043091d00fe16984e3007e0c546da445b8642116a2bcca971502134c2fa85788b1f16041d94579800629945348a87143e15062c383b289a717fc84d448f94fe29a45188e2114e5116e5258a6914de37ac54244538e2e0fb6150900c861f2b041298afe851729bc1298a8a85072ba41298abc84ab000c1418a99154609545194283948a094c12c8a368503000c5528251148d085e0b488e511b6050c473418d80ae3682025ca970bfe2a5c540804b0c8e0c92025c3ed152e081c0258a8108a629a402b829f0006063474c87690ece1db46b68d1f0d1239241828641154a277c01781e703a6021c11b902f0df60a2c0b7864b160106365408207009629a40c6828305022a041038a690b56075410b871e8507012c4274281952e081c2fa804b15020fb42298a6905020a0c2d5829f0c06171c3b386471a3e277458589b91c9208ac1768d8b061d085e103804b08a629a41408283053e26e4176830f0e1a1c3c3c8896d042e1774269870488a70fb4540804b152e081c2fa800308a62a8455a858700ae07da229c3ed1502012c54b800308b6015c229844d0c822a9222dc20714d1114e2d2800300ae383c68f87671f0a11343238aa2889b161c0fb43ed84222a040258a97040e17d400189f713de27fc4f6858707ce27d41d989e3000627b42d58e4b0ed235b41f683ef80de36aa1f6c00313da27840f285fb13f90ece116805d1ef1012e54b804b0c962bcc57d837d042227ea025ca970c96084402543258006161c2c18aa28097012c1bf838115e10c8e27184f10b910c860208067062f060404a418d8ed23a620c3c401062d04a618182eb09fe3ec40d740378832129c2294025980e2cdc0b38bdc8037003c6e9401380361504009402188021b3200dc021003621ec2eb844c8043004c1f6801b10f613f400984c90bae12442d987590f22214422d85ed0036004c7278410803717e4009c0210026175c43d401387de006c009802509c613ac26180950af22142012c3ef0036004c30480250a1a143c2a28511098612bc0c68095091e0fdc2d3402587de00843318d370aa6068434386050af2130c0128847030e3d943de4021825200dc3f183b3092200842db87030765008630787cf107a0ecc24884fd0b1e1e643cd874b0e2e3414010851b0d0a0c944174021876612440108323064214e41fa85f3073216ba2f9c3f5004217cc42843b389fa16cc3b087170766206a385c4fd0b691c0e3e784a110d50c4617382a706211bd61768dc68d6f138c27585528d333154656822d178d1a1e00d8013072e0252342c51d10e519de27e84010a7118ae1b3837f16b515e6191832101ea15e469b402587de009400984c7097204aa314cdab037518663338552825304a443d460987de130c428853f08b5181625c83ee891f3fac19187dd10b6210c247834917c117e626383ee8be712cc75f45ed9056389c43545d78cca20f22bcc323064215e22dfcd3b038d16de28a8fca8b6b0bb462e45af8b5e1ef222dc45b06460c846368c7b06c2322a2d7c49b109516b627f82eb210d169e19183210b3f31ec63683631679167627e858f8cca3f021e2c3c50621162e1fc85388af33d7c4f445758ade30122b9c4ff0ebd15be35b85348acf18ec259815b05350cde31184c1066d1576180830c8a9f403c7678432896f12dc5b28b588a8f185c5f54543842a033c37a454189820fb228cc5db07bd12de5b9836f06f232ea252c2f30d32389a247c857020a1f0a085c0c70215113601b87e288531d64204c7911c4d0fb601083ed10a10fbe3338555081e008442843b98c4a19521dac0c9175d0ec6294848886cb14ac2888550804300841b2832307620dd463f43b186460c84635436586420d7c1b58c7080430c841d88365077200845e683b10bee0ed21dcc3b106c20c840108bcb0bee0fbc66f43b587de33f2010c01b0042035a1d8c32318f90d961b28cd906c233ca1b2c36706ba336a193c36d064d0cc61af836b16bd0c9e1c0837719ad0c96191832720d104a6094818d9b8621420c3c1a10fb2103c27684e50a9d04a619183210251) (q (ReplayFast.packedGroup 6 0x640ed801f09c60b4c5328a6915020c5476685870b5606041d6809506b607dc6a39093071229ca0dfc01f00220abc00c8035172a02ec54581dd18a6076c61e8c651512077c0f08275037e0c2c7c3853d19420b8c04a85ab03620d6c72c8bea837f077462981db187a034c5e2805d1942161c2d58e1f0b85037e3f480c71021035618189b0806b00d40df80d301aa0abc5da80c7102d00d601a80ad0162029400c801f01be035c3fc81a31a3623b4275851b1a7a0b9441c881710ee0c04332840109fa1b3206fc2cb06161f447c187ee806b0abc06a87fd006a0c2c3f280d3018e2ed201ac1dd01aa310c0ed8c2d03c209d414b8295006a1b0c6b68d1f0ed237b462d8e0106b63a8c6304035806a074c63040d5901e0a7c052801103be008c0f081db016202b406a858f01be15042f4875f043a29941718359081630cc1ed80e506662cd420b812b072a1d747158bd88ebf029400881df0046078454282e306b2102c64683db01ca0ccc5a1841702560e543ae8be902ee32622f4c0110032025429e454194c6087454144178022008c28b876486b31f6c3df82fb10420a9c41940df84ea035406f83590022006404a85770ae215a42bd81db003e17a42a08417176117a600c801f01ae2efa2a0c35b0156161c2ac87691a9e35b419681e71ce635d412385770ad20044011857b0bd21504097862517d5150600c801f0666035c5db435981aa0a7c2c781dd03c20a542a080e5052e15c400c85f1168a0f9c1ac8b3a8a830a7c29e80ab0162004400c809506b6077400c802303b617f46248c331916161c2d58e6f18da19cc1c48c7a81bf0294008801903b6031407080df0ebe176c3b180950a8217f461947638bfa413a3afc1dd002200640ed875f043a30ac59a8c3300ba02541cb8393186e30d47cb8c2e8ebf077400880191686313c646809500ba0e5c1c98c9f19323e5c639458f8ebe038406f81dd002200640ed876318562cd461980950bfa17dc61b835b1872163c61d4763843a0774008801903b6150404a82128a8307741ad8541189e327c6468587076617dc65345418bfa17c46248c8b0a82323a3afc30b01a60774008801903b62ec45d9821d178217f42f8853d177e2eec5e180951eda0f9c5db83891771035606a80ad0fbd035614f875f014a37cc3a0829f03ba07847c38165015602c400c81db003e09d4755876b0ec62cd406f80d517611dae410861710a51d8e0ee81e10a2e37e40dd818105960a523afc0a50e8215a42bd8df30c4a15dc0ee81e103b630f410e8ca90bd2145c6fc85fd0376324416580e5052a06045a3475d8f6602b43db4755816202bc48647538ea62cbc60c817317ad1d4e3a98b2102da2fba3a9c16902ce2d5a3a3c3f9114102f600a800b01790cde19b8d6f083d0aae11f82ab04d91cfe28186708e3f0c0c7d78eb08e3b1264381c4070a751bee09e849b04511a1e27d83030cca178432246858d3603b2341c49b0a6d196628e8594803b007400b84d28caf126c50a46479e6640aa322c2ed1dae0c4a2f6cf050bda3e2a30dc493082a14d470984328c130adc0c846058d5a1e4469745f981fe1ab47f245f59a2a341a04dc303013607122f9c6ad0f223f94699865c8a9f1414084854e8bdb1cf435d421784a2085a048c091011a009a2f3c63502a63f8a2eec585050230ba2ebc5811bd61d740fb8c03187e09d403380f71efa19cc2428c308b93161402b8e9b04f1004e04e8045002516de01c85c51b5a1da40838e568b5f01bc6b3408380a600ac04145a799262f1c0718b488b2b13e429b40339fca00cc7a84593882a1474235457d8a42414429a4013802634722bcc0131c51134e0098874890f004c7d244638026411a22dc0130c350cc6009885c8297004c0a54327802640ca192c0131f250c8e0098682823f004c08f43178026179a092c01302490c3e009857c804f004c01342d98b56015c2c3802f05b2383c18780870546399c74c430f8b0e1a2a16cc5ab0b0e3652145cd610ad60eaa141c0571d4e0632140c0691c0509562c1907b0b81044e07b818508f2044c0398db106163a0c06e82ad1af507a619383311675037622481851c85012e2248d78807f0a0412a804b1502037401f8a970bfe29a43228a6f151607a453d806f06fe27ac7348df714961e0c518428180962a0406e803f152e1914192863f14d229bc50f8a910b5601743b7808a84ab037401f8a8100962a5c12a800314d229945378a1f0b0e01743ae828084ab012c06e800304aa084a140c63f15210956032804b007e000c16982dd1bee09a45328a6f146209444cd40dd80960a0406e8a97007e191400182dd05a609a412a899a85032a5c025803f00060b4c16e8209050219141354281952e012c540803f050219146ae800314ee2994539828b0b250a066ae82d905ba013422483430ac20a046bc801701ee357c31f82988503000c0b28a7714ca3dfc4f540dd952e2a046ae82090bfe03720f4ca7706ce29ea0cfc5031dc9013e021833e807f00fc6ae801303d20c8c01f81dd1502000c32c84f30cae13ac27184f1033e2a6c2d4804f0b7615f42bf8dbb0ece361c36981ff1499013e27884f3000613ac2718a9b009e121c4e5404f8006117c2308463154a013c526419f8096067c191800305a60b741418db304d2266c009804b007e0c8c32b865903ba) (ReplayFast.packedGroup 6 0x14f6180881689ef108475742f58876366214ac359018e34ea138c493045109be17c84fd1a1209644db415389322852003c007095e203c138826f000e14a40a987de84e3001c3ef81f3055a199c14f8529105a153417f886105ea203a045c50b05d60c4c04589b684df001c25881650a52117c3ef86670aaa15442a681bf09ee3f541fa82eb03ba076c3d7826f04e22e0c5c78b85171600bc6c9427184de342c0d7426f815a02bc40340df84e21924134408b8c1e1c3c2fc826e800f07cc06f829f0116001c16587df03ba006401181e10f96203c152882d052a056c295815380220064333853d102e1ebc04a8f01098617842a688608117037c3ef84c70f5e163c763815301161fe22c7c29f0ae215ec31b84618cce194a06fc7df01be163c0a9886f0ff2149423085c3026a071435c86ad0f5e2b34407446183e60adc26384608b87076c0f982b703ba07847ef82cb102e09a407f8fe50d5634542e987ae8b1f07cc15b84c71d8e11862b8857b0c6e319c62f801910de11846ac8c5a81bf07cc3ef8571002215ec00f858f0c6e0ab440780df015a1eba2c7c1f3056a163a2cac2ff1db62b322c7c023003207cc2c7815f10de20b47d387ca8b1f077415681c10535159e27e81868a8f199c2a6454185420bfc76c447b89fa0faa231c2eb1fee3fca22ec4a10b29113617d906e882f13f44db43eb8e2a1d2c0c3439790061edc152880086b3148475842e38816333a0f9c1f30f5d07060ee8019004607840ad81c102bd0946333836483e7370c2b4801103e60a7425c8343004604bc2bd8625003202541718359010209421acc1db16722c746e48b47085a208a171c011004604bc2b4857b0c4a1eec40f8845020e151a14ec0110032370c04a86670aee15c42b4857b0aaa10340df857903d220fc00c801f0bfa201406b88150bc2032c5e041e983d22d72132c019003e035c6df42518f9607ce15c87af098e15c42b4857b0cce195432986250dde000431b41eb85e60c32045c08b1df2203a0dfc5710032103c6b041b1a00e3f920a9c3030ff1034e11b8ef08117318c3d7405d82a6117201ac2f12045001e008802303c2076c13582690c4604aa000c1dd002200640f081db003e09d401a82af000e183c045805d01a60a540d884d304de02ec0c08b83170a02541ad8591172215640fb87690002395a0d8c05d104d034e02e80070c1e0abc0ed9055104d017604580070c1e0abc01a80110046076c00f824701a6024c0df80bb017e145c02e81b103d60b2c0bb812f06663b020f5c1dd03c218d414b41b183ba004401181e1095204bc0bb82cb052e11ec14a405d8022007c0ed8035055e001c0df80bb0116034c0498019004607ac0ad830b03620e5c0d0801903b6007c06b8d1b07d613ac129825900ba34f20d8c011003e076c01a82af000e06fc05d80230032022c069809303d6056c18581a10c1e00640ed801f01ae346c2758d3d0caa06c42ff83eb04a609645ee41eb855e001c0ed81dd03c20a5418581ea837f2e0c1298b8681a70abc0f081dd000e022c0088019012a3e1c0ed80d3037e032c06487e683d7034c0df80c903b60abc00380d3037e032c3f341bf976a094c5d840df81762e1a045c2af0a7901760d88bdc800f0abc0ee81db0426017413a8035055e06fc00382cb0ae215a40ee8011003215ec00f80950116037c0c8845d1b660d5c14e81eb0176046c31241eb970a2e1c5c78b8b17022e445c4837507a5037e02e8011003202540b28275006a0abc003830b059615c40f081db0302054c134835701be05dc5c38b7f17162e0c12886fe82ef004400f80bb1c9a02fa06fc0d303ba076c6218c2b1766037c5ed408b83ba004431d8d830535017615781bf000e0c2c0ee8019004614f40498567000e0abc13a8035061614f404980d303ba00440ed801f00ba310c6158b85189631345d980ef017e2f6c205817718920e241f48c4680bb001c1578275061614f41ad80d301160e4c1c4805d177e322c1f48c7e80bb16ac2ac87671a3e37b4707805d1771022e13a8035055e001c1858dc30a7a024c1ad80d30022007c04585ab0ab21d9c68f8e0f00ba2df45db80bf075a351a045c0110046076c13a8c61192e30dc5df8c7103d6017439186d1011607cc65180c70c6a41ac3fb417786b60d6402e82e3073217f4132817686b30774008802303b630ac6268c450e4638da171c57103b616ac7078d1f0ece171472585dc853b07740088019003e02540dc818101762e045c28b8f1712017c7cb8b9084cb0174226417783ba076c6168c2b186e2ec461c805d0bad037e12880de800f06fc157803503ba00440ef81e1003e09d414b8295000e02ec5058a0905c62e1c0ed8b83002218ec5c7853d172203bc5bf826503023712077c2511aea05dc380400783ba0abc0f08295052e00d42b4801103be00642bd801f04ea068431a863b0c7214f41ac846305c6189428a8417036e02fc07781dd03b60d6c19981eb000e310c6158bdb18961c8462241eb98c2325c61b8c710e422f9a077c07703ba078414a8135052e004400c8095053a3e1c42681eb07ea0f4407784550d26139c68a855110721fe46838876800f16ac211835b066615040038e308a8331646178e5917bd105e21181dd002200640d8818108a22e145c78b91012a2e242d5835b000e3e5a1acc1dd0022))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb465741138056015c1ad81ed1e8e044a04fc075013d044e64983911935039604f8c85012e081c1008c67187e044c64d839119260fa45e38e8701ca36ac5cb411382f23dfc1008c3e813f077404b835b005a0e1c1c28c9b1926027c65685a5040230fc0178e4b0eda1a241a78bc7040e319c0bc82a91d4a304c0098b96813f1d7c04b8387193607741ad802d02f2080461f8d570b0e00bc13a8eab195e17c46558e5f0ab22e5c3b4876d1ada1a240f382a9048e304c07b8e92812f00b40268db3195e160c04f8113028e2d240c48c3f005e39cc6b6876903163b7465586ff195a025c6dd8c8500ea1b3a04bc38106de0dfc64d8c85012e324a0c5c189187e027c0168db3195e051c5a4802f1ce635b43b486c90efa094c211844904aa0e0464d4189805a36cc04f829f1d02112432841478412044e0168db3195e027c2c18c55031611247408c3f0226413416c8c13169206040a34113805a062c2248e81187e315404f8db3195e06245a4836f005e321473981130d86304c68f8de483133154016818b0892027c0c48147182637943688d6d03c9051e02683430ad203dc0338147004d0796016818b031211247408c3f009a3b7465583c903ca2e5c04a83d10719062e04f829f005a36cc328409f98ce0fbc633809f07a5051e02683c9028e030a04fcc6704c200b46d98caf0b062a342d58211169200bc02b809f19363a640fb87690ece1db46b68d1f0d12074c0f381f5010e093c12b8305042a05bc723409f84222d2402b85ab04c200b40268a8f1522062c22483c91dba32ac10d809f07a20f1c1e680f901ee2e5c2658c1303ca397c642832f0d8509860168a8f152208445a4838106de0dfc64d8c851926062c224809f079203e41e383cd0995086e5a480570b5600bc0168db3195e160c64982190eb9027e026844900960f24095826107a20f340dd402d84f632141a282bd1826086c04f8c6719462fb40168caf10161e0c5a480ef84123152016c34504f6321404f8c6701de328c5f68d8f088e2d24740836f005a1b1461f434584f6321404f8c6701de328c5f6835b072a123c5a442bd857a086e0778ca30b0e160c61f821b195d0af604f8c6719462fb413d8c8501de202c5a480431b0509ee04f8c6701de328c5f6838704f630fc1008e8118aa111c65787830507425c609427b84f6027c6338ca317da161c72a427b813e319c0778ca317da16a42d58c8518aa0e1c1008e830f0a082461f8c1308be2d246ab8d7500aa059c07982750d41027e65183e107a62fb41058c3f013e08445a4827b001a002c0248b97050632bc7ac86cb0d12383406b8bc685071924077427b841630fc651809f04222d2402b80ef151a09ec5cb8283195e166c2238343070e0e446428c9307ce0fa415e81ec8507328c2c3828317d909ee1058c3f1946027c2c38bed04f632bc141c77f1eb109ee65180ef0b36111c1a2834307a20e1c6498c85043209ea04fc20b187e027c10ec2111691027e1ad8ca303de03bc02b836f06fe3214649809f001a002c0248f43172e08743618d1f03ea035c34c421d81de2fb47ac81e5195e165c655409f81de2a3c5488f5319560a0c10e8b970ea20f442b08e8f1f32027c221847306ad0a0e7a98cab19462fb401c81ef03a61b0c3638d1f0ee607d42fb8cad0d32160414183ad0ac20d021c6c06919260d9c64240ef81de319c1f78ca301de319c1f08c9b071a2d241c08bed0b0e1d8c7088c548ec703bc3afc20718cd1d762d38e7c87c316ac1e9c20718a903be1e98c851946326c1c68b4907022fb41f08c3f05b203bc62a82751aad0f866518c9b071a2d241c08bed0402315471983e087a72fb464d838d1692328c1c083d318ce123e719802c87a7328c5f68c9b071a2d241e983ef841630fa1e9c1751efd0e3664d820d187e0e346518bed0412084462a8e5b18cd0ede6ae8c54871b328c5f6836b06f632146498f4b071a32ac656821118ce123c6ba4283870a09ca10dc4471d0108661418b97043239b45a4421985062e5c04e8de31956161c0628a8d005e0dfc7a487690ece35b468f81d303ce086c10c8ea107ce0fbc6424283818a2a341db8b4900ae0dfc0728e7f05050ede2d5858700ca0edc64283670eba0e5464d80930422319c1e98e5918262fb407b86728ebb010c04a821118ce1d7464d8d8f1b0637dc6578c130f062fb23aec5ab07a639643af43b7808601942d585871ec60e246568095076e08446558c671dba1d7464d837b1cb241343afcbed0302304a3aec389095a16ba391c01317d91c860ba816f17da004c60942458c5e091414c44db8a0e0e9426d47098016359a380c40d1b5d17361a08343079a0f1c21d84f4899713d4239853f09951636007800b02bd0ede1db858d03ca37442e646579e5e1cdc32b428985ce0a222b9c4010ae50b8e28982e28b27124c2c945818b021e32215c37108551bfe2d287888ddf14845a7405d8562017200ec00f003900de2868036871b0e3438442c1860a0b0213fc30504fd0af602b8ea685130a841444249857a092230ec2f70c391a4e2608ed4877f0ac41df463b860606ca31cc2e91f1d17e60528294878b0f1429b45e991fa1d5a2eec6ad0eb2061a2d6c51f0d99038617583030a4216b418980e11f55175e1758d088b8b10047fa4573819615ca2e1c7d3015a20022c7c2f11f01) (q (ReplayFast.packedGroup 6 0x14c15082532096204a029c0070cca1ebc27e804787d60aea003c00710ed008e0038877107213f433182ed004614f42d6402388021eba003c7af00ae0a742578057000e1ebc00c802304ca00040af4007808e001c28880570f5e15c400880190046370c25784b9012a056c1ab87651b4e014c02c87f30fda02041a48b3a80b30164424808101922c6a02cc13d0769014e00c857106ae1ed43dd87c5069203245dc404780ae1ebc03080470fd61ee400880190046370c2578095106220dc0ad80811fcd011e03080590a22015c29586190a5614440d085770ae215a40088019004615ec20681bf081e011c13280530af2025441880f509ea11c421e842080c3015c14e87ae80b3015c3d787d50f72004400c80231b860a7404a8831097202040958fc31069015e0f98ef7000e1f543d785690022076c33384c7083e370c2aa8835068620c420681bf10663f5419580af173a2e7c1b58b9a80a7004400f80bf0f25011e00880190046007c2068efa807b366427a403b85f6046c0bb8740806314ac2068618805b13f433286448053199c75e4013994600b463b801306f22d24044802918ce004c1ad802d18ee328c1b08c8501ca0de45a4806906ea326c6ae8c551bee2fb46ba86c31a3e39ac1414029994600b463b801306f20872009cca31c6600b401e801300760e841cd8c9318ee2d240188ca3069e2f1c037804700ae31542de8028808f004c016803d00760e6c1d08b49008e319c63b8ca300c6304c23c803119260d3c5e3808703da05940b98b9703821c8a023c02d007a00ec6498c77169200c46518097013e014c3b4876d1a9e1a247ba8d2b010a0eb45cb80470b4d014e016809718ee34fc651403b805a31dc651858500a632142d48d45007a2d240298c85005a31dc0188ca3051e16a42c28a8d00763dd428085c70ece049c1d28d8718ce3d5c20a85230dda19ec236835307a5014e0168c77007a2d240098ca30716326c02c85a30b560f8462a8c6700ea05e46ab8d591e4e03645e3805300c101660168c77194616146ca80130716326c651802d18ee00f45a48031033a32bc02c8bc700de01ac6d58b971d4a05940bc816f02ea319c6098bed013e098c10380f718aa383c13a80d701b2060c00681c908fe04bc0508dc480d700b463b8f3919450166009838b1936328c0168c77007a2d24018819d195e161402c803b08461a2c01e8b49194600b463b80530e362fb47068279172e05940bc816f008a319c6f38c1280b3328c0168d4318ed00a602a8d5908f2304a009c11300b23214009802d18ee00f45a4803119461da43b68d4f0d123dd41d68029172e01ac649834f178e377465685a5008f00b463b8ca30b0a027c0238da904f230fc02285b717d901ae01e8b4900b23214651802d18ee00c43b48d4f1eea0eb40148b970eda1a24009809f04f203bc3b38d1f0bee357403540ef951e2a440378273013a15c46b3841105161c848458c9a8053328c0168c770ed2353c0148d2b195617f46494059802600b463b803d169200c46518059051e1e2c64d876d0d1202142228c930c9619246588caf0cb617f46554013807a2d24651802d18ee2a3463380ef0026321414781270f1503be7198ca2802703bc6498c67005a31dc01e8b490062328c2c2834f00c62f1c6098ddd195a16942e383d50ed22e5c6a78147193639747a38bed18aa07740094147807a2d24651802d18ee11e482d87850ae2315400985c902e62fb2077cc67005a31dc01e8b490062328c54681130ed21db40778d4f190a3dd41d6868900c6304c208909708c1044e0168c77194616146dd85c701ca3212077c28f024d039665185ab076d027e02b83d2812f0f84651403d81de00f4044c20d187d00f6651803d0ed2022201ecca3005a31dc01e8d6d03a6353c7ba80970bc232aa04bcca30b5600b463b85850be217f46568c931eda0ecc5cb8dd5178d02260168f7718ed01ae62a8cad0d3239c2016cca3005a30fc0358b49012e0e4c6498089190a0fa45e3821901dd00b60168147012e0d6c0448c850b5201ac5a483951936027c60986d30e4e3aa204fc06b1692027c1028c54813f01ac5a48097005a03dc0c0809f195e160c033835b011219cc642409f88a23552044c06b16920e2404b8ca280d7328c016809706b601ac62a809f190a16a40448e3d195e044c1c88c9b01ca30fc7bf874f02f205bc3b38c671826361c03882911eb6060a072c089012e044c1c88c9b00d6315404f8c850b520d6c07282031d1601c4633842302e2304a089c189192502260358c55013e32140448113192506260358c55013e3214089c3e9178e01b40724089812e0d6c016839107a20f3c64d8b971956022461f8e5f02ca05bc0c58c1281130f341e8809707220ccc0358c5500ee00b402680e50406005c03881950eca04aa035c08907de01ac344876d0b56025c1ad8e4a80d7015c04b835b00ee00b40898c3f0b0e00bc0c6808702ca06241c88385193632140b78c1301ee062c71e8caf0e9e1d9c3398d1f00d63f6c724418b81ee013419983d1079a1d940614189992608642d341138416022604b835b005a319c16c8c3f03b606240898b971b6e3cb46578583209a304c009808907a23a2c31080c081132f1c1ad80771926169c1f48089190a05e41c38c9a831316ac04b835b005a1a243b685c1028f) (ReplayFast.packedGroup 6 0x22f21a7c4ab1bbe025e2558631012d0a76202829c84f71d643b0871704f50d164698893204a230a069c2a101a50cc643e8891110a040c46042bf819e0afa197c52120810c9e1098e8b073901762f38d5d00b906fe15681be864b221c25088d2863b0c744a7432389be399218fc3f920850c767698ee280c30ea4030431b874e0f7a18cc0cb130d0c5e342853a861f0c3c47882a111d50c3e15282a7132903d608380f48403158431240978832025c100833920e50b6617383ec829305440a442c589fa421204ac0951b0601940e642c18832144c34941498292009a15ec3f911a10aae0a4810d03210aa633288cc853b14843408358825f005c005812e80d73eb4171803b20b201aa126c6dd05ce0c0410a824d205d045620e81148523182c07d842085030b9c229427b85da0b1479b40d584ae035446a84c70cce1554206827a84fb09fc140427789fa14e46a68eec81cb365c78d40d591fe270c12b827d131e103446a830104ee032c148866312a225e463180d50a86085435e89a30bd6039434b89b300660ab44e584c30c0209e6042865284ef2354206852b04ee198c2a6818d12f2249c06584c304f109de3a4870f0d5a14ac20686670416063413b892685233ea44a8403381023f22014c02900650a3e014866e801300a40044283805219a2140c0290abd09fe014867481b700a406d427d91aa09ee4e7898f1f3a25e213ccffd0102272a13bcacd1f2a25ca137c103020a2682135c2150c3903a659480e884cb0e642dc8cd084c73a3c1e48792808b0bec0224261866612f408942598a163b0a12bc9d511aa270c200866505da13f44c7851f01ad095639b8566849f0c0401a423187d61d220dac1b50cb904a6332847b0e9103860708128843b19944e1421b85ee086a0edc3591a2a076a10dc215058101162888d63062a011404ec30b01de027447642198a220282105c4b90a8d082627e8eed1a9a162a0cfc60f033d081e27d858a822b04546ad42058b360cf2101c62314d50806318862d00b107de30782aa81ab0a9c06a41f3816e02e401341ed83720b2c78f4125881604920edc7570acd074e0a784b502361822014c83b0f6200a443c866508f600a443c86650e9220620e5c3fb0779022608e81b920720222088c3030c7102266f982cd016e04440448027059613047db81ca805300a441d40a18cce02820c4c40d0aa5060e1428dcc82e30e9c02c40318a223bd2014c02910c6143c0188183095e060c24884c703121e7c3d081710f5506266e1884f07fe076a0c1c18903a6199c0c1840d0aa9060e0148dc310821e9c3e088590306143442a849503d9060e6e180291082199c05081830fe1074e29481d2831307cc0c441d38052074a0f9c0290a56074e2a38862831300a46e181890f4a1e9c3d085470a52074c3d541898052370c0c48701108106260b280291b8602041ff81890fe210342a381f30a5212743fa41f386320c6c0f941f5807e13d20c1c30307fe060a0f9cb6d19ca072466c41ed86320c6c63e8c6f03cb0d446b3856100160d020f0c341006d074e24e8170805300a40e986670aaa0fd43d881db8ff606261818182805314ac014850d03a63bd2014cdc30052076c33381890f49076e01481d30cce0d940ed41dd867e0cf40058e628313074c6e183650aaa1f5c1fa8188830703240c140299b86213c3fd802903b71f840ee87b0805321a46e1884f0a22076c24a802910e1076e0cd88690a02370c4278319063e0c7429383f70d1a1cb439c83bd085e10c4052861701fe113441441d3897221a46e1884f095e124426386670f9a1ec428083ad06320c7c18e840303b6074c394872f0e760eec32d842e83bf189c23441dd880606220edc319063602041c141d386320c6c64381c118f107260218069012905c629281710cd641720e0c709067d06fe11f8158823f0ccc08f860f0b4241d42ed847518a106d6307865f033f176c2d0419d8a1e00c20c6c52b0a22154a0c5c4690e8a1ce20c4c319063a3ee4284842483070c6c18e85271aca071a035c3a900d505de3078a6a82e30c7c18d813d08d5057e1fa8554829710d42678438828f16e4140412b93a624a481289a4824f1cdc2c74125866612fc289811d0d52376420e80b700020e8208fc51307ca349c07f87991fa63762089c40b074103d62508e27033e1e6426a874b08b903be295808b039d03961768303054a09fc11840d786021b3205dc0b1042a19fc30e40a1898e09f2048c2590121027e3018e3e8123367c0f340018002024204bc00108b5022e0008330811300040a5408780020c9a042c001064901d6000832280df00047b0406b8002047a031c001062d0186000812480b3000418740278002009a02bc05f1bdd014e09084bf00770b8c2778d5a805f06d40db82cb09ba073a011c3fd0d99007e2618554803314a42578546802313f42998e26800f08dc164400190721ebc000802303b6001c3328c4103ba315c008801f00321f7c05d8b990b860bfc1378827005e0a7c04540198f5e000401181db000e199462081dd18ae2a5c549869f05da13f4029803b005e0a7c00c8811103a0c0410a874904ee362a00cc01103be00640f081db003e0bec243826b05fa4112017cc6904222d2c652802f0b56161c373403b8ffe00ec1cb8fc680a71ebc000802303b6001c3328c4109fa))) (q (ReplayFast.packedGroup 6 0xcc4e08795137103ae20a84010632126c27e82310eb61a5c3ac873b0dba118410a82f7006603ac05280ab037a03fc1f284310cb618541968679044106fe27e851705f60aa433181bf04be11844d589c1042a0c1418c84a1080208c43ab875b0dca1a5c117803301d603b40f789b9014a01dc15a821309663fbc32a425791ea087429788cd123613f417f8257037e097c4b589ab1382085417b83050942147c18c853708020c5c3ab80810dca0ad44dc822f081612cc6648aef1ffd0bfe46684fd09961d6c34b87590f221cec24d851705f625ac17b865f0bb60c6417f8033014a26e456481bd0816270407f83db082a3f3a17fc40108a5090600e8223919a15cc4b541d38936124c47d4117880e3c5207dc241022e03ec6ff412985d23b42029c4bd03690076094801d12fe199445b81d301aa147411189571c9e243c78c8f9b0932124c2ed898900a626320e9c4fd037e074c83389571a22243a143c62f0c1904ce08f88ce825304a446181290cca007409981d305f603540dc84fd05da0c0428e8c5d0926234a099c8af005a234418084fd136e183c17683130e2a1d2c38786ad1126175c28f80ff0d9a04cc1fe88d30dd6233a118c401050d007600e823111c5007618788b7061e0bfc4bf8665043a13f429782ad047e06fc12b84cb09361d64356873b0f220d2c2ce85db0c1e255c5668599121e3d7417d81230a2e0074269898d1dbe07cc1d4841501fe3f3c1ef430f85fe199427e852f0e921c543a584cb1e4e095a17fc2ff1302199427e87490e2a1d2c0c388c485ff0c3c19283ed05fe0bb433284d087db22043328566864b199427e8d050e2a1d2c0c388b6861f0c3c19282318cca13f41188886864b14bc33284fd1a0a1c543a584cb04ae1c3c152821d05fe0c940c3889308c6234c28983ec87d7128c38143258a5e199427e8d050e2a1d2c265825705fe0a9412f83eb064a147c18843eb8cca13f41f58d04861f199427e830f117208c44be430f861e0bb4332900d0e2a1d2c33284fd030e230a2afc1971e5a19522aec2f30f22191a28cc3a3065214620dbc0ff036d05c61ed8d7f067205c22adcc99168605d45f4455997ca2f540b78b1c867701341a040f781ee3672126c3db07ba0cec1d4802683571ab412681aa8a9f1afc6dc454d854e1bc40f54443869227321e1c733078508f62218c0483b340444d241d783ae07643824009847a0022163c3a50a0e17840588ac70d3a1cd416386e30c39150e30b854e8a7b0be42f9453b91f2238c4708f9d110d14262848e6081e712547ee400785e6001a014c0f3005101c6038821281231644048434d827e04f449c434b89fa40da082c1051222041c48f4105820604144ce427d86960d3413e45338cca26f210ec4fd0a661994299821d0456273c26587610e2e25c41fb898a8a6708744de44439a2e0ba42ae421d88861994221822b1e4a08741548461080a13ec24d85350eb21b7413589868a030c244c344ef8c2e40c226ac15d1819133e3118fa089971474341448f827e04f444d42098a3e0822137c26f1226041c49142078a4217a4103448d819e40fa245c2e905ce257a221c48b045613ec246851d093614dc3ac87610f221c5c3a48442891b25e4016898e891708ac06a849b1e4a23342028a6712d5121e124902e88f722a479a888c878b041c1e2447586121bea239c70d08e3345475b446d8cca23d2235c40504ed11a6332891a88c319944b544458f22111222ec6651289116e0cc86b31e15114e0658f1088a33bb4457444d8162240a222ceed1259110e77689568873237c2518946886b1d5444980b5115d109628f8206879f0ee41e744178cca105a1f2c51d07c9096e178825a883b144477343f38572354a1c4c4930cb103be18580ee83930e240e443ed85f218121f2c4f90c350f8617c9082878b126c838439f86020c0c4994387860222da188c4fd078908ae11582bd88020af2164c3f9137908ae1c38665130e0e1c332822a83d70a9c0f542878a3e14d2115c387062223d4784894509fa26f42ba84a10922198c60280cf13820e9435c86bd0d761e4433e86fd07e608ac4d586350c9a183c777896a84571ab4184819b02760e7c12f899905e60a8c11b828704560b221c3c311070e24cc29083e513150e1e27e83e106220e1c4a5802d12590f861f084fb13790f861f083111e1217a429c43e186222512016c3010059088e4c5822312ad0c461f0866507c20c444c5851f07da13f429c43ed8ec21c5c1fb897086230f84188851f07cb09dc4ab402d8bc200b2188c30109f6147c2c5875b0ec21a5c38b83ed06220fdc4af81bf07c90fde18081b287db221c1f688e087c326f428f83e10552261c1f7cf9d12d50f861f0827711510fb60588ff887d3128c4dc43e792aa02c44c143e591c234144b043e1930e0f564b58ef3137905861798160835f0be40d743d38c82192c24643c585da0f121e7c8b7019e22921e6c4a3119d0ef61de88b68403080432743bd980a22921ddc043008211521dcc0c9019624ca1dbc16d16390ed635687910eae420205ec0bd1fb10ece290856f06b10e8630383b884b708dc081825a873f246c7048f50872f033c79d43958192032c4974393856a35f21c6c0930b720e7a1c5c5dd1cc10e1e0679042870b29ac2ad8dbc86b70ff444f4357883212ac245435387fa) (q (ReplayFast.packedGroup 6 0x4428983ad001213040b081af035a029405380a91ed6197429e85db0b12104c70e806b0d1a0ca42e785e30ee2257c0808613101a25b4141827d093200141c14141921a023607d840101f6147478a891b0a3a3c54046877481f7004400480fa823f0fd408f822e80d712fc03540fb89fa144c28e88931186130407d853902a60fd409940fb89821d6407d853d118a139c6914129886a2342090c90d0476248207dc7610e2e0b6446640d7874a3ab2008c0fb003a00444c684fd05e6147c20080d7138103ee00888d2805b0ac47984011805a00444de88cd12d63bcc4c340b39e522342008c0090916004406a8f1f05fa007418984090e1d004601684150926147415e8011057a0024461895f058e267a016c0b30a2e00b47908f1f096a40a416580cd837607cc15c903c805b00b428f80d5092600740088401119900b606a84930a3e13e400e802d060216d2016c02d116d02ce06680b301f6046e78b897681f702cc46940cd924a02ce05980cd001240944cc40cd8166007480786ad0eb2042427c8187070e175a059c91b011a007417384f90a3e0084449408d8602243a02dc429071100b6200801080530ca471d400989fa091c00e8009005203ac000851d08be0c5c016805b0a6e0e2429c849109320fd44a6841f1eba2b247c681e3014a106c0948393127a0e3431b405b8ec21c5c1fb8944805b091c00e80090052000418b80eb005a1264249805b02420fcc4a3405b9282228c6898908805b147429b87590d5a089a014c009048e0074496400981d60024696805b048e03ac004811b05f6000418b81630932124c016821502360bec184819b056e188c20f8ac903c60294094808d005100b624980eb11a6174c35c8d150f221c341fb839703ee418a004c4fd00b6091c18b8309000203ac0b280fb04ea00242488499092602cc17b891b210e00b432289b707ea249448e819f124102ce12380010926126418b83090a3a03ac0b282f9084e0714693860f056603ac014c9c1137a2e4c4dc40098a3a14dc3b0871707ee246c28e85370eb21e443568757061208a40a08f3b019a085417c81af005202cc6938611001103ee12383170002016c0a1849101d60adc22f801d02ca09c409086231a4a06441f9806701f60cda138c14309260e5c49282ed04e20ace1fb8d39038d050e184851d045214dc0a187610e2e0fdc4d5405b848e0c5c07580010a3a117c15f849900b60bb438f834b02420ea202dc24700020afc24c80eb08be0acc02d42bf848e0c5c15f896a87530fcc455427184e2269a0b1c247091a0c5a014c2f9005104a61fb8f690251039607285d281f703ec0b141c58f1e1e6468a8d0f0389071e27e83030a4240ec01485f4838b0714014cd150336071c0eb802885670acc4b14397935609c6183814304e2270213bc8d1057a09da1a9d085115d0d2e4bb849312f1016e4b2849312cd002629085370eb21d5c0cd82291e760f64382805b00110cb627e8325a10a246a18fc63b11190c3e226890712550b0623d88c884bf19944e0422792162294785892c81d7091c07542038cca26e20e9d00b0eb1064e0b483b6821f1a440fc40eb8406199418b80010326080c11380eb0c4213f43e488e1021e2362075c1d301d5089e0c9801d11bd080e47a819380020c5c00e82030cca089c12f849b061204f410e84fd0a3a188c1608f3d01fe1bac0c989b88583188448d425f844e126c184813d09fa15f44e08f8b0d7619ec35c813d0336147420a859307c61cfa113c45d040713f426587610e2e1d244a281f189fa11d2046ceed05ee178404641938a4230141fe856e821f1994175852106020fdc81d870f07c23454356830f1a0d02363c787970e0a1b7c11a81f1044d00060008317003a02340c9810f011a13ec18f8202840f1a1c45742038e921114387410f811a043c0c9c45d05521bbc230410f811a081c4a2408d937a19944de8fa91295000618b808d0002270c3328fa913850006046831700021994087891b08c215cc154410f8cca097c28b82fb1382064c29884a111ea046c08782a88327301468a875709fa08c41544123855a407a087c5f903790006000808d1f520c5a000c317011a000408782c113821484602896b12361ae468a82f70769043e47a810f04060fa4192410f89fa0c241a989c080030c5c12f84fd0246145c17d89c1065a043c15b84b5023612340de849f016e05240c9800113710cb612f89c109fa23d4250848c864b13f4246408d803a117400e8951003a0c5c04682030582251421c832c811b007418b8945011a13f41a5408d8246145c17d894509fa1d2438a874b072e043c15b84b5023606f405b81f30292064c046851f129a22941928946872f16cc0c3887e865b0c04196431f819e0c7a1a9c4a1072d0d2e452890b1a2624b2196c51f0e150c9624f84070a690c5e17f83170633261c27e9085116d0c5e00e8932861f071c014c05b005206b217fc665130d03ae27e86f4803b03ac00e898684af02bc056895a836b102c25481b484831b6c83c40eb803a03ac4cc406d80da3c72117c40106a5088e16785d883df02941fa817081d70074075822303de246c72782a9137a3e7423041ef9236393c1ea88cc837f10040658685046103ae00e88f5043a007412082570552246c0df80d5093613f428b82fb063208c43ad869701d6) (ReplayFast.packedGroup 6 0x8407a84fd00122702035c0b5000a00740358020816b0084002801d016a00e400088cd0a3e03ec2518061119d02d60008005003a008407a88d280d713f40008893049e2332010c005003a0bcc07288f509fa221c004c51f060200040104005800a24cc002800901ca03ac4858001114a237c49b80391e5e03d432b86ad129a25443ac838507d6251a004c009000a039407588df00d624da039c791036901ae00080f5129a13f401c8061029e251a004c8a5000b1484093800501ca002403580b501aa01cc000890f12ae0e1408b8988816b0c5c000890f0cae238a035c133001322dc00280e5024e13f40758001016a221c449814b11860bcc08180d500120e141e64005800a000418c4005824e148400280d500d60d6468a8757000219da035c07300c2000403588ce800b049c000800502c60d6468a87570e3a000405a806103e223da0b1c001000a052e00081f1110d049e093800102660c5c4c680f5000a238a099c00103b5049e00088d301ca03ac44380f5118502d6000803911f2238c05a888681cb0004002407380020014115400180e6000400e845c8003000420082a88003039429984fb00e6049c15480eb056e0c5c00081330765039607282a8826701cc09386630932124c10184cf04bd03962308073024e000418b80eb01ca0a542ef8468823f018c20583dc822b0a9c38b86f71dd607aa089c415062a06ec07f81f3086601b439c829b0e8a077a074c74d1d6e26aa070c0c901d21d32062cac7138d01ce03982fe81770a84099407388c206bc039846d055213f405d825f0c2e041c2508039055210040a78231037e0f14101875900ee035439d84b302960ca408940bb89fa00e4030814f040501862058261066612f408a839900d207cc6288061202501ce332821505520bbc27e8073137a101405886ef017617844a280c51e4603841e089aa80e713f415481af023e2514044825f0802185c0b180a5035a01cc82b41638a2e06ec6fc82cb01fe3c7c1f280d4823f13f410a82a90cc6066c02d835902c61ae468a85eb023e15743ab83bf0bb603540c39005040506be15484610ae611a20d6c5c50d3608c20cfd0591fb1061e24c823082c70d6406383090a9d058610a845a82a7019c0ad414f894602040df414386a23b142b6820082830ae4264809307e6194c0ca811d03fe01441d083270ac2102c264833482670b9c72940fd829203f401341278cca2662092c4150a85047e4c38f0d135500b60168df281f70a9c180831081c3261c18289aa8123144c126408d8a0a3fb202ec50309dd016e18185008003091c000403982ca0872011c3910b99004601c8090801314840e98536800b00244b58209001200144de4009802200240028023084a0bb4008830309a1008e16288ac80230234004c0fb024e001410388d0800b008c4b580110046002400288cd0ace1d6c39587590f221d5c68a88cd128a266427e8e2720c62704307811d0982049477184591372035419485d513560ac424c840701920d240e18383026a3f5a011c0230ace016a011c7571a2a016c01180051d6e24b202dc8af00470384088802301aa004400488c309fa016c469811d1b7a3b8c02e860f0a82231202dc009118603841818617082d008e070801100120c0c29082e9118613f402d88d3024a008c46740e18022038407dc4010a3e13f41748005073e1b32070c0050012147c44c84fd01f6228c092835b0a7203843b040fb9c4e1e6c070c71707ee225a039c09308160ae41f984c91f660654086807303e502d627d829c811b001449640118022001404682c90a3e02d427f85390eb21ab409982c0816b2234482891709f60c92046c0050022047c05a80e10a4202340a080fb11590506070852104ed023600488a7117e0fe404640b589fe02d4187838a816b147c27f88950e8e02d208fc90b065a222444784250ec21c5c18f4011800a004408f88cd02673c5c4b5411f911a0cb44824011800a004427f811f06a624b208fc011028200240a181650982047c070852109fe09ec29c83f507fa04ca08fc4230a420bac27f811f0a721cdc0e3414381c200241a2414180223c5c093c0051149004648680110222224a090c09304c103ee13d8424816b14e43ac86ad1e6a252a059c0cf17a101ae27e8309019e0ff4197401192160016035800501aa004415e81ed0166147c093890c816701ac00280d5002207b40598f17024101ae008800500d60352059c005002222bc46a81ed112602cc15e851f016902ce008800511aa01ae0a781a30a261064296834f0bca0e9c16f402d8982047428a8dcb08aa187c675400581f60044002811d0a3a002427e80b312be01ac4b584c10a7200b43b0828112c102ce002801101f602cc6f981b9014a0b9428e800909fa0af40a081430a721b343ac876105861b743c88717043e0aec1299062828708ec4de41418476267a059c0fb000a00446f980a5115e234422887970bc21cc405940fb80220224002406b915e10144b8400580d6001415e406b81f601ac002851d024f13fc00488af12e2257c093853881f701ac48640b59e2a13fc05a406b8a3a01ac78a84ff000a02d629c87590d5a3cd4468408d9e2a13fc45f88bb016a3c4c284406b800a1474449846b1241001607d8401028213fc28e80fb0a721d6c39587590f221ab43ab8199011a)))) (q (q (ReplayFast.packedGroup 6 0x5400b84f68297058c29d4025804a064c0a541db8012008408480e483b313a42a841b5808e06d400441d385da0c320dac3030369072e1a09089067d02c6035804701ca00e4058859500c906c617881b0838f12c40c741c585da0bdc07541ab808e01aa06bc1ab01f60bac06b41ab85ce0bc4074411f816a06ac03240c98192032c08f41c3822203ec0748ffb023106fe0cc80ad042a405a0dccd4904b506d623981ea8357066417380ad035506ce1d281ca8317011c0c541af9816059c5f0417582ea0d344d741ad825a10f475c4149808e0022094c149025100de0f08037009a346208ec2a5054e04720c8c039060202d2085c0af0215062e07d80e9204a04620c4c38f153903de22480f682bf057c2cf842b0c5505e660881791685061e770812a82f3059c5f44177981e059c5f34175869a04ec4a4416b82f230320b1c55902c6059c0ba8c0c82c72cfc0b58b2682bf167c0af837306ba2d9a0afcb5f06d2335a0a8c4e11bf500d628580348117022c80e8026829f143c0c4414d8612031c2a785d282970094593817317a9052621a80ad124104ae51789e902ce2922051c0ff01450006000812a8287000446e414180023c3a099c0012035049e0008ee8823f0004498411d8002264a08dc0011351046600089be822f000449d4113800224d2088c0011285043600088f2821700044dd40fd800223a207dc001132d03d600088ee81e7000448040eb800225a2074c00112310396000892881af000448a40d380022612066c00113a102d600089908167000449489b5134a034c4e940a38a223e8a029c00111ae00c600280d5096a00c401c800501aa12d4018800501aa12d40298f211e3e40a416580890a2e0332044c065000227447ce899080a7001406a84b5016604747718419037237cc4a780531ab60b3402480b7014603f40a48069011218f47f140b38002254c0008f0f0166000405a40538002183c029823912d1014e176860f006602cc00080530cba141c088896e816b014c75b8d150e1a06cc4ae8e2712e902ce0008f0f0cc60efc05880651f221c3403acd1500e902c600081d8814740e40c78df9016e0522044c515023a10646f984ad07760c74155819102a207ca03cc3d11d1d01d600080e912a500c6294803080e700044e6406d88e600ca032c00112f5014e238878e805f0ae432a4005805e3bdc002897f005e144477b800513320284176802f000a3bdc4618053126d011e0008078805f0004002800900f201aa004c001134900160028219000226440008005007201ac004802f008e02244e940478602000417989b513a2274c4bd8237023a01ca017c001007201ac0048617005e40e4281842306020bcc123845f03b226d44bd84a5046e032c10a8663057205040a189cd092a0d2426b8bc9198e03fc8148d211bf212dc03281f2805f00044e8900312f500b600089b480130004002830b029a3c8c69182b1048a40a426e84e90a3600b404480090c4e18cc04289d3082a185c28180471b5600bc1ef811f01fe0ca44e68437092a0d240c54047800202244e98d230a3613741588f23029a01b40328f87032a0b3424884c90886044a004cd2309ba0ac4791814d06160022016c00100d627447ce897a804300044e9400980420a6403682cd0c5100160028047098e199c6e1841d0aaa0364273840d005a098c03a894d128e0ee4004894a80eb1074273802d04c6131c45180b3113e03cc4504073842a141c2f080b1200209ac74a860f0dc213641e18266808f0014019c00112a5001601984c100e600044c880330982011c00280738cce370c20e855509ce103401640058002130408e8515060614940cd82f3048e01ac063871f003a174c331829f0d721af436e86e903b225ec32a865304d636e4002861f13a217ac052807504f2088c0de4033808e0bcc0398033098e014c6e180d9131a26241dc84951779014e26383030a4a1c7c00e80530cc60a7c052841d0aaa1e4c6b184e907ea046408682cf01b2042c0518077004e06542af8070806700044c88001008e01cc181852503360bcc00e85d30d721b044e984151f12274428b897b042a40bc002824b014a00ca039c525033601ac26380b300e622d420a85031c4e1e3c3468667074a155420688b28167131c331855511a6103420780d9079e23441318009119d01ce03588d3098e199c6e180d9119e1254059406b8002235a029c0c70e3e16fc331815e808f00e433384c71b8610742aa80d909ce1034016826300a601ac4e083f50c2e011c4aa898307ce035a035c8b1118e232446584950656033c5e5405381b2227449e893f12820e54004404787de26f201cc001138900ce28186170e76157439f8519086d0076180828d0ba5002619584951795001636e8486800300cc0048005003a00044c382a709fa011c45b4033801203944714021829a172a004c005003a000401080f505e601ac004805301aa01cc01982551e5d00ce27e80390002159c3ac875b01961e4434b80330cba05dc48e40738002046c492405385e6000407a84fd0072195c26589250eb21d6c06587910d2e00cc48e840b00a500260358005003a0bcc27e8021016a03ac06a800909fa00e40008567029e1d6403989b881d702d40358005003a13f401080390002147424d80fb00c2053c4dc40b580d6001400e82f30002) (q (ReplayFast.packedGroup 6 0x90c0de80b903e602dc0ab805c80b30c2c2cc8297053207f40aa805900c607cc18d408b81a6039412381c501d6043403580ad1dfa03f42ed803a80bb3c1c0454021800206ac1ab825701ae03940358021015a0192010cf510d5a1c3c35886df0a1606440048039016a0194186824902c1007608f8008800b01141538008800306ac00480390042001400080f3020e185c05982af0322007408a82350e86056402e80d48167001401c802d026608dc00ec021008a185c083811c800b06ac00481ab00d600c4002819101ae039400e811901a6046c0848237037e03aa00ec005035601ac01880b2800b06ac0108009032206ac035803101ca035c80786ad0e1e00741898663077e035420a900f0d5e1cf408485050c2e001200ec1ab00d600c4072900f0d5e1cf408485050316185c33183bf01aa1054002c125086e081c19480fb0f3900060d5806b000a035409a8033007206d400080b3003a198c1df4135807201ac0188184800b04d40028039030b00cc03581b5003904d601c800903860394035803303b600840da8525003a061409282b1026a124410380930329070e05981ab0386046a13ac14309a909c62878e18849b16c4126426d88fa3b120fac6630a9207d2133c33b0882066e2b0819b002a3582131cb3904322d02130cb2303da2c7a12acbe317ce067c58e421d84c2095410e821916b1098665e8b57044e332a12acb53033e330211fc21d18e108a6611821d183902360468c6c803f007c1a8422599ee08745bb42218432089c5b7421b9b36020a100c201043607dc1018b7484372da40d98cec84032ddc67d820119dd077e0ef8b7516c2088c5bb41df83be33740d98ce283bf089c1148cfa8337158c19c83aa82ff095459e40ab815605fc63881df18fd05fe10c81ed18d5053e62d8c5903c631820a6c15f07e100ee25e823f0075031e104808102fd02ae63d8c6d03c6322a022c04501e6007446f852b029e14ea022c66701e50076470801d01e6011429d401d91c614ec07988f5110e23ec00c80d50cce140c20682e903360854063814d003a174c10d85eb053e1ae447886010dba1e442ed8225044219840558eaa84bf03ec20840af81f6033403580af07f603045c6407397c601cc5c6425d836a00ca07dc40b081e022403540a38146046c15180fa80f703940a482590d621cc403d80cc84b7096c5d38ba303c22e7a12dc25b173a078c5d0425b83ee088c5cd4257800a035212acc8b044e31b20f4c1e916722d040f18b3a84a731d464181e3194109465938467167507a61288c7103d231fa128c203044e31aa127c56106a9070625a81c0849b015c14286d88497002c1a142458102063c076416f966e317c0b78c06847f386c7d6812c847714440028ec901a908962ed8085202a089211cc3231d9108c61188c7f192e07846384231846207dc1118c6a846331f40f18c6e845f3b2426f83231d660ec2115c52909120f4c26f855083b3143422b407f89c20762014c07f005108a61bb8028844f0de4014422386ea00a210fc403005108761b9802884330dc4014407d80fa00a2105c37d0051082624e8028840f1254014420386de00a2100c36d005107de1b5802883e30da401441ed86ce00a20f4c3630051078e1b0802883c30d7c01441df86ba00a20d9c3810051067e1bf802883270dec014411585ce0452094c4350251031611f80c481170c2c045418586063cf207bc18501ed04fe2408290823b0b9c2a641178a221e4c020876481eb045c0da80f481d3044407d811b021a04fc07440a3823a028a040c0810051063e1ff8028825304a44b8417d8326077a033c0671fa234340ad414b831e052a0afc349005104fe08183070276149c79e40fd8052020402381a902ca040c07e8b1d1c362c4207ec19f16fe40246fa40c5855a4192051c0f5054203f2050c39b02be00a204dc1e900510236195802880f702bc80c40739f76409a022c667081a3c0a014c073005226244678529095e151c4e38f9d12d900a6014891d008a01ec310899a80f701cc014891d008a12e403d8251128d01ee05088f713720a9c05088f71396417468a870d06060782022c0a111ee272c4e489b905da01144cd81070c2e017408a8742808b272c05088f7005224744e489b905da140c20a849700e6144417d807b047e0ab402289470336149482e86b90e761e4433883a3011a03fc720826d1d02183c330842f0bb60ebc4e3840d07ad02360398667092e0c0c09e866d0c4e40542f6407b85f60bb4281849700e614444d6813f054a02344a38d63062a029407f817d0d4e01ec397873b0e223c14806865b0cc6063420689c71586233a046c9ad054a04fc03985250146026a014c9b90a160be405088f7139601cc46781ed0052266c08182a704b21aac35886af1a2a1cc4379873d20ba01744a389c90a56082c4e380c5015e06cc80c865b0e4a0972014c2f9005227247f886af0e7a023432d896d1e022622014c50b033201cc28684b903c614ac291820b138e3fa405783a50d561ac43468731082600a40d941ed919e142c4b68d13131102864e581ed137201cc17680a1033a0014467850d138e24744e48f810332105435a852309b507b64dc89cb000a233c48e81e3928e3adc35c86ad159a25b20f0cf9112d9077e44587551221064e12b8f6e82c70d442b6856b1ace) (ReplayFast.packedGroup 6 0x12c67a80330f0a32dc60a8ec503ca16bc6138cab07a22f3c02b821b175100ce0d9819f009633d457e8a83012e00cc039841909ea0f1c0cd8341001a002c145403383ba357465b80791752025c22f8afd150600fc1e384f508fa11fc6558c27050a015c36a86d70d461a243c3808317fe2f3c026803304e5012e0cf8a83020603d4043810508be022423b84791d0232ac6128c3320da357402a8587196a0a1402b86d10daa35b435181e70f0e05141238bfb01e2012a082c039015f359c0828350810f01ec04380af1ace04162b0824a820714ec04381c081eb011c04583c701ea039c2378d6706a2005c824410184c22c8207fc20303da2c8207eccf1033e2daa06dc6030499034606881370272043a068c1d504fe036c36b868f03f204ec06840f580e6022c21d80e681e7366407340ef97ce2f840f18bde81d70abc2c640e781ce13d402f800385a6000a070c1870a7502ce5978b2b04322cc2047c08f01dd024e6d98196811f023c66681e11981023e1a381e301d5017604b807b01660384049808f00f60d0419f824f00b903be0778cc481c30ae4049807b000a03843298485046103be65d8223198503ae65f81f719750366002806481a7025c21f405d81b210640c080d28003017400040e984e20002073c1f5000103960e38000803f007c00040e1845e000206fc22b00010366765800081af08e400040d383b20002067c1170001019e03380008033006400040cd9aa2000203fc07f0001032e0e58000806f00dc00040c9835a0002063c151000102ee20e8000813b027400040b9831a000205bc0ef000102d60ce80008167151c00040b186ca0002057c4c5000102b6476800081533aec00040a79b7e0002052c7930001028e0e880008137370c00040978a520002045c53f000102262538000810f12ec000407b8962000203ac4af000101ce286800080db14ac000406b881a0002032c555000101862a9800080bf154400040538a960002023c545000100fe28780008077131c000403989720002019c561068500c600084eb09c6000c2a884f305c213c407d81f4800700c400180390066000426384b9025a12bc01a840d009e06241988a411472078c51d4033800200e40018031098e12e40968035081a14ec05e8a310066041201cc0010072131c01a840d0a7602044f540398002000c01884c7097204b41988a30806b130c00040338eaa282a001c03100060b7406f8001098e12e47cf8001205a130c257840d1cee00ca018c00109c606ec0188ef70c4212bc2618079081a3e6481a80339ace07a2016c02d000100c600084b90002130c00084e3062a152c11d812f095e359c00084e3037601e418a854b047604bc81681e8805b103429d4009800200fc33186b6800f0e7404d40058cce000603580390062198c01980e5007600140998001008a00d40a440018062198c01980e5007200ec00281330a1634440cc804701ae000426082b9062634c432289b70e1a1c3c2c4860f0df2075c35686511ea2189c05480a7005a00243568fe50332040400382890e32174402f85e30ee60a3a01dc039008e00cc06b80310cc605040368312806700e40238053008a06d40198149008e014c0328005005900c6018803b000a011c0168065029100ee01881ab008a00ec15780d9019200e45da81b5015900ee01881ab008a0004051803b097a12ac06a8143018e01d4352403b8112000428980310356011405180730c9a183c01d85db038a01ec03080870cc2133412e8081023604440c7813b060e03840bd80a5036d021e3c7879b1a2a1c5c043811b0e9a0442043c12703a501ee0d5804501ca0524074850b037203d201dc04501b203245de8bbf00f6018401d407b8102088c0fb8b1b176e07245dc407380e6025c04383a705c601ea039c04501aa09d410480fb06660992018c00109820ae401786530c1e188c01880e501ae01cc2ed808b0a1619843cc8d0f1fca03fc1f9807a81170004260802f0c4600c406b860f00e6176c072850b0cc21e6c38b8005005a00e405d800880e70004260802f0c4600c415c865300e60014058802c80e701cc30080fb00f703640648bbf177a088c0fb81b3176e2ee40a38b1a80e7039400085f701b203245df8bbb177a064c09080ae80cb01940728001008a00e405a80cb01761c4c34b808900c20912032c0450352052412c82a30d621b7c039800100ca1654045407384be01140a482590d5a1c3c11b82a3020606c40d4807b015e196c0c782d9021601ca056c16501460a9c0028112812301dc0b7816d02d502160988d6080c73e7c6fb405d896208ba02cc525019e0e940a640219816007660781e3181100160358047001200e401080050a7606440f5870f0dba019405a826b019900160008021007201ac1768191000a0c4c387801d01ca018402c808101e501660028001007201ac176819106261c3c00e80e50616017402c806302ae05540f985fb0bfe0242031c2af050e0a6c14c81fd03f6090c03181f30bfe05c202ec0b5000200e403582ed0322001418987130d2e0a1c3198085019603b40f780e6803b1ab45668064800b01940358191007200840d580051f221c4c34b870d0dca1c3c3318001008a02d400e821501ca018402c8081010a032c076823307ea3efa02cc2af0a2a0a1c32786530c3e111c2258059059a))) (q (ReplayFast.packedGroup 6 0xc10880750076002c0268edd068600a42b08013003e000c01a80110019004e04c803c8023000c004864b006a012c321801300ea035432484670cb6339a005c003006a095400180090c96190c01a80750072002c30080d50022006c8108342802302bc00a400b807200d476e801b0016000c004864300ea004400b826f1ace005200dc00900ea00ec0754017807200d40248edc802b004c00681670055004615a8008801f05fc03c8262801b006c0124003806a01d401d80390116011c001800d031201ac6b3800b02c6069c0d081a501c23e7c013400d806a00ec006800f03d237a4011400f801200d401d8039056a0052006c0090c86004c324803500ea00e4006800f041e0354035804f04a603bc301801108ce0072008cc31002231aa007c00d0012190c009803500ea00ec06a8251005a06bc1018176801b00d403a803b0072003c0f4800d008e022c2c6815d06860cfc0d18565078e03ca006c2af00130024035800c802b04bc6fb400d801a00d400a80a1212e01f4019803b0089005600a8069007d005601d80351fb2002400680cd000a031a004c00d006a01d401d853b002a008400b8009008e0624019c21d02da098c59e4009802a01d40c48033011600240108017002a00ec29d803500ea00e40b18a6d02da27a2019c0050066008400b803500ea005401d853b001a00e47628785053605d406a813d091e253410f808c801300d40018008804300d484b8014802f0054006803500ea00e400b807d0116011c0018a4902c5005e00a80750311005601f8053007614ec006803503d2053c00a80ef02d2008200ac035007600e481680630082005400b80bf019d014e006803503d2003e01a80750076360c007824100cd00fe0068035015500f62c6815d0172030a012c09f1659006e02b8c21033e307a006c061006a01d401d8039007e008c006801b00d614ec02780248037000c023808b00360d0c19f8565078e00f2006c03f0006011c045805300c200d403a803900de0c2c0e7800d078e0222037c03b006a00fc045806f00860252037c03f00a600d401c8e8100ea00ec109806f014e16340ff80b280df014c01a80390aae193c36d8d20807f00ec03a803f00de01b4038858d0db60732038c039006a020c01f406f807e00d401c806f06161b6c056406f9dba0cfc05b809d01d10126024804d014900fe002806f0076021c01a80710086013401f804480e3001401a803906863b742b085630bde1802037c0750076006c01a80391d0201d401d80b51b06084a030c03500723a0403a803b1bd201840d1815d05a20b6c1348a49145e298c10b8a6c80c306940d1803500723a0403a803b00c2054c038815a80c300ec6f484ed05ae139416d8035007241f414c863f0b7603140378061025600b2062c00b06863b7419f85630bde01ac300408780ea00e401a80ae802310b4008403f807e021a05ac01b02ba0a4c059cd210c9d00fe01f875302ce05cc0f88c16813f2cc40f68b2e807f021c01f875302d22cc40f68b2c810f04040438bf703e22fe204cce8101ee037417d80c4811313d4227813f0c9d021e08080ff033e2fca041c0b5067d01f60598229044e067c60d407982fe067c11f405783e2080c6114055968207b459d404b80aa03f402581f116f1015667c8ce904062dc2025c1ed01f900fe5ab8b5503da2d62019c06d00c100ae2338b62805300a401f80328047000c023808b1cee013422483d1078e008c0738565005603e403d8420807f32041018c9e806700a4100802916d201d4019400d808e022c19f833d001a15942b182f50756039a019c15f01a900ae02680f90eca414a014ca8300520ca40ef802b0116014c023803313fa01ac03a80a902c500ce1138c9e805700a411082248053012c0148b03006601546ae8cb9150600fc043909712b230a4655828500ae1b4436a8d6d0d4601e422f809708de02243c383cb1d0230045d68cb31c2a00ac2bf856103ce3584123812e80f300fc4ac8cab1aba32e484b8c2900ae1b5c3448a8301ea33dc05785af08922f4c60080e31e8100fe6ae8cb9007e2a0c67d820b19ee0f1c03e8cab00f2305406a8465185101e62d88a8308be025c27a847f18520a1402b86d50d461c1c3c3809f180236cc68140558052338a025c02916062a0c639803783ca025c03c80cb001a002c6b0828b0ac20cf421f803680672ddc014ca8300522d844fe803316ea064c5b7804b16f636cc5928083007e0f1c03e8d5d19562d4402a845f012e13d423f81831665020e2cd82050682003400581e50516034a025c03316ea064c5b789fd1506012c655848300fa16e476280791ac2002c065407d807e0f1c136404b80662dd40c98b6f13fa2a0c301804b007e0f1c6ae8b5100aa117c04b84f508fe036c599405581aa30542328b32809727f45418d6f169a07742118011164a079404b8078806701d40824029833e31cc01980290096079454180f5015e11245fd8167212e3092025c033033e2a0c23c804b01ea3232025ce7702f100a663981b30066020403e8029033e33d4025809715fa2a0c6ae8cb700aa156c03cc2670791015604b845f0366067c67a8afd150600fc1e384f508fa11fc6558c27049a059c3018bff1b663402025c785196e16ac60a81e50b5e388c61383d1179e33fc5d4822d01320342019c19f0366) (q (ReplayFast.packedGroup 4 0x3ec0358009000e000429d8077056a00340484007800e01b4007801101f60004035853b0012020403b81a3000a02a403f80c90662052c00a8013040a2ff41138bf0802b06cc5f34013800a2ff432682031c022fd2004c0090023000c00380050161002607d80010bfe0024108820d0482000c00080fb00d602f4003806d0a76017c0e680ad014601cc19082d5009e09a43298eb304b6023c70482a702f9002600180fb00d6001c0d1812901820022007c2d30061002658c8b1713c207dc1118b15006e2c4a003c0090772001a004c007000201ac29d800901f602041fa80ed0d2a1cbc4a58ac712590026003805b000201ac29d80fb01020fd47e24007914a01ac46880010a7603ec1fa88cd115e0ef445b86bd1a2a08f433e870d054e0a9402c83f71186231446a86630006048a000c09b0006000400280090572194c32a8ec50126001a004c2b9000a00240358655001e010c769400f80022a74118400d800a194c02880071ade07fc109400180ba000400c8005013601ec04b80a9005e0ae4102865300a2001a000c0050136000403d8195000a026c15b8097017601ec05480df01ae039431880848017000c032400981b2000e01a800b00060024108800e8017002401a82110016021c02a81f1033e31fa005c03b008a00e401a80090c96) (ReplayFast.packedGroup 0 0x2800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22951 : (runProg 6 (evenMask 217) (s22951,get4 s22951 0) p22951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h62 h63 h80 h84 h88 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1246 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s22951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4322 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z6020,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u39 Z2039 39),(R Z7278 u116 116),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u120 (R Z2887 u116 116) 120)⟩,⟨⟨Z159,(R (R Z4737 u72 72) u87 87),Z159,Z159⟩,⟨Z1375,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1375,Z1375⟩,⟨Z2231,(R (R Z7456 u16 16) u80 80),Z2231,Z2231⟩,Z3339⟩,⟨⟨Z465,(R (R Z5050 u63 63) u127 127),Z465,Z465⟩,⟨(R u29 Z1555 29),Z6648,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z7824,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3582⟩,⟨⟨Z593,(R (R (R Z5531 u63 63) u87 87) u127 127),Z593,Z593⟩,⟨Z1838,(R (R Z6917 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2523 49),Z3850⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4434,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1117 u24 24),Z6120,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2133,(R Z7364 u116 116),Z2133,Z2133⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z233 65),(R Z4775 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1414,Z6388,Z1414,Z1414⟩,⟨Z2255,(R (R (R Z7476 u16 16) u80 80) u116 116),Z2255,Z2255⟩,Z3422⟩,⟨⟨Z501,(R (R Z5164 u63 63) u127 127),Z501,Z501⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6756,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u45 Z2386 45),Z3641⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5632,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1870 u116 116),Z7002,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z2574 u116 116),(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R Z6212 u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R (R Z7410 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4831 u72 72),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u29 Z1473 29),Z6508,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2284 124),(R Z7691 u116 116),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3467⟩,⟨⟨Z525,(R Z5261 u96 96),Z525,Z525⟩,⟨Z1761,(R (R (R Z6787 u16 16) u80 80) u116 116),Z1761,Z1761⟩,Z2467,Z3713⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5737 u63 63) u96 96) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1948,(R (R Z7077 u16 16) u80 80),Z1948,Z1948⟩,(R (R Z2649 u56 56) u60 60),Z4087⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4618 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1345,Z6288,Z1345,Z1345⟩,⟨Z2197,(R (R (R Z7438 u16 16) u80 80) u116 116),Z2197,Z2197⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z357,(R (R (R Z4965 u63 63) u86 86) u127 127),Z357,Z357⟩,⟨(R u93 Z1498 93),Z6576,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z7753,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3533⟩,⟨⟨Z563,(R (R (R Z5453 u63 63) u86 86) u127 127),Z563,Z563⟩,⟨Z1821,Z6843,Z1821,Z1821⟩,(R u113 Z2506 113),Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5956,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1976,(R (R Z7193 u16 16) u80 80),Z1976,Z1976⟩,(R u62 Z2754 62),(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z6042 u16 16) u80 80),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2067,(R (R Z7297 u16 16) u80 80),Z2067,Z2067⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z166 u20 20),(R (R Z4753 u72 72) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1382,(R (R Z6338 u16 16) u80 80),Z1382,Z1382⟩,⟨Z2237,(R (R Z7461 u16 16) u80 80),Z2237,Z2237⟩,Z3357⟩,⟨⟨Z478,Z5066,Z478,Z478⟩,⟨(R u29 Z1567 29),Z6680,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2338 45),Z3595⟩,⟨⟨Z606,(R (R (R Z5550 u63 63) u87 87) u127 127),Z606,Z606⟩,⟨Z1848,(R (R Z6936 u16 16) u80 80),Z1848,Z1848⟩,(R u49 Z2527 49),Z3861⟩⟩,⟨⟨⟨Z35,(R (R Z4467 u63 63) u127 127),Z35,Z35⟩,⟨(R Z1121 u24 24),Z6156,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2151,(R Z7383 u116 116),Z2151,Z2151⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z258,(R (R (R Z4802 u72 72) u86 86) u96 96),Z258,Z258⟩,⟨(R (R Z1437 u20 20) u60 60),Z6412,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2270,(R (R Z7480 u16 16) u80 80),Z2270,Z2270⟩,Z3434⟩,⟨⟨Z506,(R (R Z5186 u63 63) u127 127),Z506,Z506⟩,⟨Z1712,Z6766,Z1712,Z1712⟩,(R u109 Z2409 109),Z3653⟩,⟨⟨Z671,(R Z5658 u96 96),Z671,Z671⟩,⟨(R u109 Z1906 109),Z7017,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2578 49),(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,(R (R Z6234 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2177,(R (R Z7415 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3094 124)⟩,⟨⟨(R u39 Z309 39),(R (R Z4850 u72 72) u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6517,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2288 124),Z7705,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3493⟩,⟨⟨Z542,Z5279,Z542,Z542⟩,⟨(R u39 Z1770 39),(R (R Z6791 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2475,Z3729⟩,⟨⟨Z768,(R (R Z5773 u63 63) u127 127),Z768,Z768⟩,⟨Z1954,Z7119,Z1954,Z1954⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4671 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,(R (R Z6300 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2210,(R (R Z7443 u16 16) u80 80),Z2210,Z2210⟩,Z3317⟩,⟨⟨(R Z375 u16 16),Z4986,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1502 29),Z6592,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z7775,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3540⟩,⟨⟨Z568,(R (R Z5459 u86 86) u96 96),Z568,Z568⟩,⟨Z1825,Z6851,Z1825,Z1825⟩,(R u113 Z2510 113),Z3794⟩,⟨⟨(R u84 Z923 84),(R (R Z5970 u16 16) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1984 39),(R (R Z7197 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R Z2785 u86 86) u126 126),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4370 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6068,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7302 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u62 Z2952 62)⟩,⟨⟨Z182,(R Z4761 u72 72),Z182,Z182⟩,⟨Z1394,(R (R Z6344 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2242,(R (R Z7465 u16 16) u80 80),Z2242,Z2242⟩,Z3385⟩,⟨⟨Z489,Z5118,Z489,Z489⟩,⟨(R Z1629 u16 16),(R (R Z6716 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u109 Z2359 109),Z3616⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5580 u63 63) u87 87) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1855,(R (R (R Z6940 u16 16) u80 80) u116 116),Z1855,Z1855⟩,(R u49 Z2531 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4514 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R (R Z6176 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2158,(R (R Z7402 u16 16) u80 80),Z2158,Z2158⟩,(R u124 Z3033 124)⟩,⟨⟨Z263,(R (R (R Z4815 u72 72) u87 87) u96 96),Z263,Z263⟩,⟨(R u124 Z1449 124),(R Z6428 u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2275,(R (R Z7488 u16 16) u80 80),Z2275,Z2275⟩,Z3455⟩,⟨⟨Z510,(R Z5230 u87 87),Z510,Z510⟩,⟨Z1737,(R Z6773 u116 116),Z1737,Z1737⟩,Z2452,Z3675⟩,⟨⟨Z714,Z5693,Z714,Z714⟩,⟨Z1934,(R (R Z7068 u16 16) u80 80),Z1934,Z1934⟩,(R u49 Z2590 49),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4588 u63 63) u127 127),Z88,Z88⟩,⟨Z1321,Z6252,Z1321,Z1321⟩,⟨Z2182,(R (R Z7419 u16 16) u80 80),Z2182,Z2182⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z321,(R (R (R Z4875 u63 63) u72 72) u127 127),Z321,Z321⟩,⟨(R u93 Z1487 93),Z6528,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z7726,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨Z547,(R (R Z5302 u63 63) u127 127),Z547,Z547⟩,⟨(R Z1812 u103 103),Z6813,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2484 u80 80),Z3738⟩,⟨⟨(R Z774 u80 80),(R (R Z5810 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1963,Z7157,Z1963,Z1963⟩,(R u49 Z2688 49),Z4122⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4691 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,(R (R Z6310 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2219,(R (R (R Z7447 u16 16) u80 80) u116 116),Z2219,Z2219⟩,Z3323⟩,⟨⟨Z406,(R (R Z5001 u63 63) u127 127),Z406,Z406⟩,⟨(R u29 Z1506 29),Z6604,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R Z7786 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨Z575,(R (R (R Z5480 u63 63) u86 86) u127 127),Z575,Z575⟩,⟨Z1830,Z6862,Z1830,Z1830⟩,(R u113 Z2514 113),Z3810⟩,⟨⟨Z953,Z5988,Z953,Z953⟩,⟨(R u39 Z1999 39),Z7250,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u120 (R u88 Z2870 88) 120),Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4419 u63 63) u87 87) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z6096,Z1102,Z1102⟩,⟨(R u109 Z2110 109),Z7345,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u1 Z195 1),(R Z4771 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z6360,Z1409,Z1409⟩,⟨Z2247,(R (R Z7469 u16 16) u80 80),Z2247,Z2247⟩,Z3397⟩,⟨⟨Z496,(R Z5143 u96 96),Z496,Z496⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6725 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2381 u126 126),Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1865 u116 116),(R (R Z6945 u16 16) u80 80),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u113 Z2555 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4550 u63 63) u96 96) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1266 29),Z6196,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2162,(R (R Z7406 u16 16) u80 80),Z2162,Z2162⟩,(R u124 Z3079 124)⟩,⟨⟨Z291,(R Z4826 u72 72),Z291,Z291⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6444,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2280 124),(R Z7618 u116 116),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3462⟩,⟨⟨Z515,Z5249,Z515,Z515⟩,⟨Z1755,(R (R Z6783 u16 16) u80 80),Z1755,Z1755⟩,(R Z2459 u16 16),Z3707⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5716 u63 63) u96 96) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1943,(R (R Z7073 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2615 113),(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1327,Z6268,Z1327,Z1327⟩,⟨Z2186,(R (R Z7434 u16 16) u80 80),Z2186,Z2186⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R (R Z4920 u63 63) u127 127),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1492 93),Z6544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2310 45),Z7741,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3506⟩,⟨⟨Z557,(R (R Z5432 u86 86) u96 96),Z557,Z557⟩,⟨(R Z1817 u103 103),(R Z6833 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2490 49),Z3759⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5890,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1972,(R (R Z7188 u16 16) u80 80),Z1972,Z1972⟩,Z2731,Z4152⟩⟩,⟨⟨⟨Z146,(R (R Z4707 u63 63) u127 127),Z146,Z146⟩,⟨Z1368,(R (R Z6318 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2224,(R (R Z7452 u16 16) u80 80),Z2224,Z2224⟩,Z3328⟩,⟨⟨(R u65 Z441 65),(R (R Z5028 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6624,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2330 45),(R Z7807 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨Z585,(R (R (R Z5498 u63 63) u86 86) u127 127),Z585,Z585⟩,⟨Z1834,(R Z6873 u116 116),Z1834,Z1834⟩,(R u113 Z2518 113),Z3837⟩,⟨⟨Z962,Z6004,Z962,Z962⟩,⟨(R u39 Z2032 39),(R Z7266 u116 116),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u120 Z2880 120),(R (R Z4250 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4326 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1017 84),Z6024,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2043,(R (R Z7293 u16 16) u80 80),Z2043,Z2043⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z162 u20 20),(R Z4738 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1378,(R (R Z6330 u16 16) u80 80),Z1378,Z1378⟩,⟨Z2232,(R (R Z7458 u16 16) u80 80),Z2232,Z2232⟩,Z3341⟩,⟨⟨Z471,(R Z5058 u86 86),Z471,Z471⟩,⟨(R u29 Z1556 29),(R Z6656 u116 116),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7834 u116 116),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3585⟩,⟨⟨Z594,(R (R Z5533 u87 87) u96 96),Z594,Z594⟩,⟨Z1840,(R (R Z6932 u16 16) u80 80),Z1840,Z1840⟩,(R u49 Z2524 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4442,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1118 u24 24),Z6136,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2136,(R Z7371 u116 116),Z2136,Z2136⟩,(R u124 Z2988 124)⟩,⟨⟨Z244,(R Z4777 u72 72),Z244,Z244⟩,⟨Z1416,Z6392,Z1416,Z1416⟩,⟨Z2260,(R (R (R Z7477 u16 16) u80 80) u116 116),Z2260,Z2260⟩,Z3427⟩,⟨⟨Z502,Z5172,Z502,Z502⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6758 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u45 (R u39 Z2393 39) 45),Z3642⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5642 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1871,(R Z7003 u116 116),Z1871,Z1871⟩,Z2575,(R (R Z3992 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4556,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),Z6220,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2173,(R (R Z7412 u16 16) u80 80),Z2173,Z2173⟩,(R u124 Z3088 124)⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R (R Z4837 u63 63) u72 72) u127 127),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u29 Z1474 29),(R Z6509 u116 116),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2285 124),Z7698,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3488⟩,⟨⟨Z531,(R Z5263 u96 96),Z531,Z531⟩,⟨Z1762,(R (R Z6788 u16 16) u80 80),Z1762,Z1762⟩,Z2469,Z3715⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5742 u63 63) u96 96) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1949,(R (R Z7078 u16 16) u80 80),Z1949,Z1949⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4088⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4619 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,(R (R Z6294 u16 16) u80 80),Z1349,Z1349⟩,⟨Z2198,(R (R Z7439 u16 16) u80 80),Z2198,Z2198⟩,Z3264⟩,⟨⟨Z360,(R (R (R Z4978 u63 63) u87 87) u127 127),Z360,Z360⟩,⟨(R u93 Z1499 93),(R Z6580 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R Z7754 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3534⟩,⟨⟨Z564,(R (R Z5454 u86 86) u96 96),Z564,Z564⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,(R u113 Z2507 113),Z3767⟩,⟨⟨Z883,Z5960,Z883,Z883⟩,⟨(R u39 Z1978 39),(R (R Z7194 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R Z2757 u56 56),(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4352 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z6044 u16 16) u80 80),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u120 Z2068 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z167 u20 20),(R Z4755 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1383,(R (R Z6340 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2238,(R (R (R Z7462 u16 16) u80 80) u116 116),Z2238,Z2238⟩,Z3359⟩,⟨⟨Z483,(R (R Z5072 u63 63) u127 127),Z483,Z483⟩,⟨(R u93 Z1591 93),Z6692,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u62 (R u45 Z2339 45) 62),Z3613⟩,⟨⟨Z607,(R (R (R Z5558 u63 63) u87 87) u127 127),Z607,Z607⟩,⟨Z1849,(R (R Z6937 u16 16) u80 80),Z1849,Z1849⟩,(R u49 Z2528 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4468 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,Z6164,Z1161,Z1161⟩,⟨Z2152,(R (R Z7398 u16 16) u80 80),Z2152,Z2152⟩,(R Z3023 u60 60)⟩,⟨⟨Z259,(R (R Z4803 u72 72) u86 86),Z259,Z259⟩,⟨Z1442,Z6416,Z1442,Z1442⟩,⟨(R u124 Z2271 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3451⟩,⟨⟨Z507,(R Z5213 u86 86),Z507,Z507⟩,⟨Z1723,Z6769,Z1723,Z1723⟩,(R u109 Z2412 109),Z3656⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5662 u63 63) u96 96) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1920 u103 103),Z7021,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2579 49),(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,(R (R Z6236 u16 16) u80 80),Z1310,Z1310⟩,⟨Z2178,(R (R Z7416 u16 16) u80 80),Z2178,Z2178⟩,(R u124 Z3097 124)⟩,⟨⟨(R u39 Z310 39),(R (R Z4852 u72 72) u96 96),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1484 93),Z6520,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2290,(R Z7706 u116 116),Z2290,Z2290⟩,Z3495⟩,⟨⟨Z543,(R (R Z5284 u63 63) u127 127),Z543,Z543⟩,⟨(R u39 Z1782 39),(R (R Z6792 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2478,Z3733⟩,⟨⟨(R Z771 u80 80),(R (R Z5778 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1957,Z7130,Z1957,Z1957⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4672 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R (R Z6305 u16 16) u80 80),Z1355,Z1355⟩,⟨Z2211,(R (R Z7444 u16 16) u80 80),Z2211,Z2211⟩,Z3319⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4990 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1503 29),Z6596,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),(R Z7776 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3542⟩,⟨⟨Z569,(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127),Z569,Z569⟩,⟨Z1826,Z6855,Z1826,Z1826⟩,(R u113 Z2511 113),Z3797⟩,⟨⟨(R u84 Z924 84),(R (R Z5972 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1987 39),(R (R Z7199 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2787,(R Z4210 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4374 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z6074,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z2083,(R (R Z7305 u16 16) u80 80),Z2083,Z2083⟩,(R u62 Z2953 62)⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1406,(R (R Z6345 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2243,(R (R Z7466 u16 16) u80 80),Z2243,Z2243⟩,Z3392⟩,⟨⟨Z491,Z5121,Z491,Z491⟩,⟨(R (R Z1630 u16 16) u24 24),Z6721,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u109 Z2360 109),Z3617⟩,⟨⟨Z615,Z5593,Z615,Z615⟩,⟨Z1857,(R (R Z6941 u16 16) u80 80),Z1857,Z1857⟩,(R u49 Z2532 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4518 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1172 u24 24),Z6180,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2159,(R (R Z7403 u16 16) u80 80),Z2159,Z2159⟩,(R u124 Z3034 124)⟩,⟨⟨Z264,(R (R Z4817 u72 72) u87 87),Z264,Z264⟩,⟨(R u84 Z1453 84),Z6432,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 Z2276 124),(R Z7552 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3456⟩,⟨⟨Z511,(R (R (R Z5234 u63 63) u87 87) u127 127),Z511,Z511⟩,⟨Z1749,Z6774,Z1749,Z1749⟩,Z2456,Z3677⟩,⟨⟨Z715,(R (R Z5697 u63 63) u127 127),Z715,Z715⟩,⟨Z1936,(R (R Z7069 u16 16) u80 80),Z1936,Z1936⟩,(R u49 Z2591 49),Z4050⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4594,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1322,Z6256,Z1322,Z1322⟩,⟨Z2183,(R (R Z7420 u16 16) u80 80),Z2183,Z2183⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4888 u63 63) u72 72) u127 127),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1488 93),Z6536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z7731,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3501⟩,⟨⟨Z548,(R (R Z5306 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1813 u103 103),Z6829,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2485 u80 80),Z3741⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5846 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1968,(R Z7158 u116 116),Z1968,Z1968⟩,(R u113 Z2714 113),Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4692 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R (R Z6312 u16 16) u80 80),Z1359,Z1359⟩,⟨Z2220,(R (R Z7448 u16 16) u80 80),Z2220,Z2220⟩,Z3324⟩,⟨⟨(R u1 Z408 1),(R Z5007 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6608 u116 116),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),(R Z7797 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨Z579,(R Z5488 u86 86),Z579,Z579⟩,⟨Z1831,(R Z6863 u116 116),Z1831,Z1831⟩,(R u113 Z2515 113),Z3813⟩,⟨⟨(R Z957 u20 20),Z5992,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u39 Z2001 39),Z7257,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u120 Z2874 120),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z6104,Z1113,Z1113⟩,⟨(R u109 Z2115 109),Z7354,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2975 124)⟩,⟨⟨Z218,(R Z4772 u72 72),Z218,Z218⟩,⟨Z1410,Z6366,Z1410,Z1410⟩,⟨Z2249,(R (R Z7472 u16 16) u80 80),Z2249,Z2249⟩,Z3399⟩,⟨⟨Z497,(R (R (R Z5147 u63 63) u96 96) u127 127),Z497,Z497⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6733 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2382,Z3633⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5616 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1867 u116 116),Z6992,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u113 Z2556 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4551 u63 63) u96 96) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1267 29),Z6200,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2164,(R (R Z7407 u16 16) u80 80),Z2164,Z2164⟩,(R u124 Z3081 124)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4827 u72 72) u96 96),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u29 Z1468 29),Z6496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2281,Z7688,Z2281,Z2281⟩,Z3463⟩,⟨⟨Z518,Z5253,Z518,Z518⟩,⟨Z1756,(R (R Z6784 u16 16) u80 80),Z1756,Z1756⟩,(R Z2460 u16 16),Z3708⟩,⟨⟨(R Z721 u80 80),(R Z5720 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1945,(R (R Z7074 u16 16) u80 80),Z1945,Z1945⟩,(R u113 Z2616 113),Z4082⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4600,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1330,(R Z6272 u116 116),Z1330,Z1330⟩,⟨Z2187,(R (R Z7435 u16 16) u80 80),Z2187,Z2187⟩,(R u62 Z3169 62)⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),Z4924,(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1494 93),(R Z6548 u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7748 u116 116),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3527⟩,⟨⟨Z560,(R Z5434 u86 86),Z560,Z560⟩,⟨Z1818,Z6839,Z1818,Z1818⟩,(R u49 Z2492 49),Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5902,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1973,(R (R Z7189 u16 16) u80 80),Z1973,Z1973⟩,Z2734,Z4154⟩⟩,⟨⟨⟨Z148,(R (R Z4708 u63 63) u127 127),Z148,Z148⟩,⟨Z1369,(R (R Z6320 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2225,(R (R Z7453 u16 16) u80 80),Z2225,Z2225⟩,Z3333⟩,⟨⟨(R u65 Z447 65),(R (R Z5041 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),(R Z6632 u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),(R Z7818 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3574⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5502 u63 63) u86 86) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1835,Z6875,Z1835,Z1835⟩,(R u113 Z2519 113),Z3843⟩,⟨⟨(R u84 Z970 84),(R Z6008 u116 116),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u39 Z2034 39),Z7267,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u120 (R u88 Z2881 88) 120),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4330 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1018 84),Z6036,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2045,(R (R Z7294 u16 16) u80 80),Z2045,Z2045⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z164 u20 20),(R Z4744 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1380,(R (R Z6332 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2235,(R (R Z7459 u16 16) u80 80),Z2235,Z2235⟩,Z3351⟩,⟨⟨Z472,(R Z5062 u96 96),Z472,Z472⟩,⟨(R u29 Z1564 29),(R Z6664 u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2336 45),Z3589⟩,⟨⟨Z595,(R (R Z5537 u87 87) u96 96),Z595,Z595⟩,⟨Z1845,(R (R Z6933 u16 16) u80 80),Z1845,Z1845⟩,(R u49 Z2525 49),Z3855⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u24 24),Z6140,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2146,Z7372,Z2146,Z2146⟩,(R Z2997 u126 126)⟩,⟨⟨Z247,(R (R (R Z4783 u63 63) u72 72) u127 127),Z247,Z247⟩,⟨Z1419,Z6396,Z1419,Z1419⟩,⟨(R Z2266 u60 60),(R (R (R Z7478 u16 16) u80 80) u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3432⟩,⟨⟨Z503,(R (R Z5177 u63 63) u127 127),Z503,Z503⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6759,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u45 Z2395 45),Z3647⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5646 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7009,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2576 49),(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z6224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R (R Z7413 u16 16) u80 80),Z2175,Z2175⟩,(R u124 Z3090 124)⟩,⟨⟨Z300,(R (R (R Z4848 u63 63) u72 72) u127 127),Z300,Z300⟩,⟨(R u29 Z1477 29),(R Z6512 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2286,(R Z7699 u116 116),Z2286,Z2286⟩,Z3489⟩,⟨⟨Z536,(R (R (R Z5267 u63 63) u96 96) u127 127),Z536,Z536⟩,⟨Z1763,(R (R Z6789 u16 16) u80 80),Z1763,Z1763⟩,Z2472,Z3716⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5746 u63 63) u96 96) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1950,(R (R Z7079 u16 16) u80 80),Z1950,Z1950⟩,(R (R Z2651 u20 20) u56 56),Z4098⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4620 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1352,(R (R Z6296 u16 16) u80 80),Z1352,Z1352⟩,⟨Z2199,(R (R Z7441 u16 16) u80 80),Z2199,Z2199⟩,(R u62 Z3280 62)⟩,⟨⟨Z366,Z4979,Z366,Z366⟩,⟨Z1500,Z6584,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z7769,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3536⟩,⟨⟨Z565,(R (R Z5457 u86 86) u96 96),Z565,Z565⟩,⟨Z1823,Z6849,Z1823,Z1823⟩,(R u113 Z2508 113),Z3773⟩,⟨⟨(R Z906 u20 20),Z5964,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 Z1980 39),(R (R Z7195 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u120 Z2763 120),(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4365 u63 63) u86 86) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6052,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u120 Z2070 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2942⟩,⟨⟨Z176,(R (R Z4757 u72 72) u96 96),Z176,Z176⟩,⟨Z1384,(R (R Z6341 u16 16) u80 80),Z1384,Z1384⟩,⟨Z2239,(R (R Z7463 u16 16) u80 80),Z2239,Z2239⟩,Z3361⟩,⟨⟨Z486,(R (R (R Z5101 u63 63) u86 86) u127 127),Z486,Z486⟩,⟨(R (R Z1627 u16 16) u24 24),Z6696,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u109 Z2356 109),Z3614⟩,⟨⟨Z611,(R (R (R Z5571 u63 63) u87 87) u127 127),Z611,Z611⟩,⟨Z1851,(R (R Z6938 u16 16) u80 80),Z1851,Z1851⟩,(R u49 Z2529 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4510 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z6172,Z1167,Z1167⟩,⟨Z2156,(R (R Z7400 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z3028 124)⟩,⟨⟨Z261,(R (R Z4804 u72 72) u86 86),Z261,Z261⟩,⟨(R u124 Z1443 124),Z6420,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2272,(R (R Z7484 u16 16) u80 80),Z2272,Z2272⟩,Z3452⟩,⟨⟨Z508,(R (R (R Z5221 u63 63) u86 86) u127 127),Z508,Z508⟩,⟨Z1735,Z6770,Z1735,Z1735⟩,(R u109 Z2421 109),Z3671⟩,⟨⟨(R Z694 u16 16),(R (R Z5671 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1924,(R Z7022 u116 116),Z1924,Z1924⟩,(R u49 Z2588 49),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4586 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,Z6240,Z1315,Z1315⟩,⟨Z2179,(R (R (R Z7417 u16 16) u80 80) u116 116),Z2179,Z2179⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z314,(R (R (R (R Z4858 u63 63) u72 72) u96 96) u127 127),Z314,Z314⟩,⟨(R u93 Z1485 93),Z6521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R Z7712 u116 116),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3496⟩,⟨⟨Z544,(R (R Z5297 u63 63) u127 127),Z544,Z544⟩,⟨(R u39 Z1783 39),Z6801,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2482,Z3735⟩,⟨⟨(R Z772 u80 80),(R (R Z5782 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1961,(R Z7152 u116 116),Z1961,Z1961⟩,(R u49 Z2682 49),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4676,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R (R Z6306 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2212,(R (R Z7445 u16 16) u80 80),Z2212,Z2212⟩,Z3320⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4992,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6600,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2321 109),Z7777,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3559⟩,⟨⟨Z573,(R (R (R Z5472 u63 63) u86 86) u127 127),Z573,Z573⟩,⟨Z1827,Z6856,Z1827,Z1827⟩,(R u113 Z2512 113),Z3799⟩,⟨⟨(R Z934 u86 86),Z5976,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z1989 39),(R (R Z7200 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u39 Z2803 39),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4382 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z6076,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z7323,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u62 Z2963 62)⟩,⟨⟨(R Z189 u72 72),(R (R Z4769 u72 72) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1407,(R (R Z6346 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2244,(R (R Z7467 u16 16) u80 80),Z2244,Z2244⟩,Z3393⟩,⟨⟨Z492,Z5122,Z492,Z492⟩,⟨(R (R Z1631 u16 16) u24 24),Z6722,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u109 Z2362 109),Z3618⟩,⟨⟨(R Z616 u80 80),(R (R Z5597 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1859,(R (R Z6943 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2553 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4526 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,Z6184,Z1254,Z1254⟩,⟨Z2160,(R (R Z7404 u16 16) u80 80),Z2160,Z2160⟩,(R u124 Z3035 124)⟩,⟨⟨Z267,(R (R Z4819 u72 72) u87 87),Z267,Z267⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6436,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2278 124),Z7607,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3458⟩,⟨⟨Z512,Z5242,Z512,Z512⟩,⟨Z1750,(R (R Z6779 u16 16) u80 80),Z1750,Z1750⟩,(R Z2457 u16 16),Z3679⟩,⟨⟨(R Z718 u80 80),(R (R Z5701 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1937,(R (R Z7071 u16 16) u80 80),Z1937,Z1937⟩,(R u113 Z2612 113),Z4054⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4595,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1323,Z6260,Z1323,Z1323⟩,⟨Z2184,(R (R Z7421 u16 16) u80 80),Z2184,Z2184⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4893 u63 63) u72 72) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z6540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z7734,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3503⟩,⟨⟨Z550,(R (R (R Z5420 u86 86) u87 87) u96 96),Z550,Z550⟩,⟨(R Z1814 u103 103),Z6830,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2486 u80 80),Z3756⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5856 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1969,(R (R Z7173 u16 16) u80 80),Z1969,Z1969⟩,(R u113 Z2719 113),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4705 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z6314 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2222,(R (R Z7450 u16 16) u80 80),Z2222,Z2222⟩,Z3325⟩,⟨⟨Z429,(R (R (R Z5011 u63 63) u96 96) u127 127),Z429,Z429⟩,⟨(R u29 Z1508 29),Z6616,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z7798,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3569⟩,⟨⟨Z580,(R Z5489 u86 86),Z580,Z580⟩,⟨Z1832,Z6864,Z1832,Z1832⟩,(R u113 Z2516 113),Z3823⟩,⟨⟨(R Z959 u20 20),Z5996,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2030,Z7258,Z2030,Z2030⟩,(R u120 (R u88 Z2875 88) 120),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z6108,Z1114,Z1114⟩,⟨(R u109 Z2116 109),(R Z7356 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z4773 u72 72) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,Z6368,Z1411,Z1411⟩,⟨Z2251,(R (R Z7473 u16 16) u80 80),Z2251,Z2251⟩,Z3410⟩,⟨⟨Z498,(R (R Z5156 u63 63) u127 127),Z498,Z498⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u45 Z2383 45),Z3637⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5618,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1868 u116 116),Z6994,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u113 Z2557 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4552 u63 63) u96 96) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1278,Z6204,Z1278,Z1278⟩,⟨Z2166,(R (R Z7408 u16 16) u80 80),Z2166,Z2166⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z295 u72 72),(R Z4828 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1469 29),Z6500,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2282 124),Z7689,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3464⟩,⟨⟨Z519,(R Z5258 u96 96),Z519,Z519⟩,⟨Z1759,(R (R Z6785 u16 16) u80 80),Z1759,Z1759⟩,(R Z2461 u16 16),Z3710⟩,⟨⟨Z722,(R (R (R Z5724 u63 63) u96 96) u127 127),Z722,Z722⟩,⟨Z1946,(R (R Z7075 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2617 113),Z4084⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4602,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1333,Z6280,Z1333,Z1333⟩,⟨Z2188,(R (R Z7436 u16 16) u80 80),Z2188,Z2188⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4932,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1495 93),Z6564,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z7749,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3528⟩,⟨⟨Z561,(R Z5438 u86 86),Z561,Z561⟩,⟨Z1819,Z6841,Z1819,Z1819⟩,(R u49 Z2496 49),Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5942,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1974,(R (R Z7191 u16 16) u80 80),Z1974,Z1974⟩,(R u62 Z2743 62),Z4156⟩⟩,⟨⟨⟨Z150,(R Z4733 u72 72),Z150,Z150⟩,⟨Z1370,(R (R Z6322 u16 16) u80 80),Z1370,Z1370⟩,⟨Z2229,(R (R Z7454 u16 16) u80 80),Z2229,Z2229⟩,Z3335⟩,⟨⟨Z455,Z5042,Z455,Z455⟩,⟨Z1553,Z6636,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7819 u116 116),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3575⟩,⟨⟨(R Z588 u16 16),(R Z5509 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1836,(R (R Z6886 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2521 113),Z3847⟩,⟨⟨(R u84 Z971 84),Z6012,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u39 Z2035 39),(R Z7272 u116 116),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u120 (R u88 Z2882 88) 120),(R (R Z4314 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4334 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z6040,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2048,(R (R Z7296 u16 16) u80 80),Z2048,Z2048⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z165 u20 20),(R (R (R Z4750 u63 63) u72 72) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1381,(R (R Z6336 u16 16) u80 80),Z1381,Z1381⟩,⟨Z2236,(R (R Z7460 u16 16) u80 80),Z2236,Z2236⟩,Z3352⟩,⟨⟨Z475,Z5064,Z475,Z475⟩,⟨(R u29 Z1565 29),(R Z6668 u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u62 (R u45 Z2337 45) 62),Z3591⟩,⟨⟨Z600,(R (R (R (R Z5541 u63 63) u87 87) u96 96) u127 127),Z600,Z600⟩,⟨Z1846,(R (R Z6935 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2526 49),Z3857⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4466 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1120,Z6144,Z1120,Z1120⟩,⟨Z2150,Z7378,Z2150,Z2150⟩,Z2999⟩,⟨⟨Z249,(R (R Z4800 u72 72) u86 86),Z249,Z249⟩,⟨Z1425,Z6408,Z1425,Z1425⟩,⟨Z2269,(R (R Z7479 u16 16) u80 80),Z2269,Z2269⟩,Z3433⟩,⟨⟨Z504,(R (R Z5182 u63 63) u127 127),Z504,Z504⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6764 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u45 (R u39 Z2397 39) 45),Z3649⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5656 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1905 109),(R Z7016 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2577 49),(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z6228,Z1307,Z1307⟩,⟨Z2176,(R (R Z7414 u16 16) u80 80),Z2176,Z2176⟩,(R u124 Z3091 124)⟩,⟨⟨Z308,(R (R Z4849 u72 72) u96 96),Z308,Z308⟩,⟨(R u29 Z1480 29),Z6513,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u124 Z2287 124),Z7702,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3491⟩,⟨⟨Z539,(R (R Z5276 u63 63) u127 127),Z539,Z539⟩,⟨Z1765,(R (R Z6790 u16 16) u80 80),Z1765,Z1765⟩,Z2473,Z3719⟩,⟨⟨(R Z748 u16 16),(R (R Z5760 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1951,(R (R Z7080 u16 16) u80 80),Z1951,Z1951⟩,(R (R Z2652 u20 20) u60 60),Z4104⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,(R (R Z6298 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2209,(R (R Z7442 u16 16) u80 80),Z2209,Z2209⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4985,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z6588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z7773,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3538⟩,⟨⟨Z567,(R (R Z5458 u86 86) u96 96),Z567,Z567⟩,⟨Z1824,(R Z6850 u116 116),Z1824,Z1824⟩,(R u113 Z2509 113),Z3793⟩,⟨⟨(R Z907 u20 20),Z5968,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1983 39),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u120 Z2772 120),(R Z4198 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4366 u63 63) u86 86) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1029 84),Z6060,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u120 Z2073 120),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z2946⟩,⟨⟨(R u84 Z181 84),(R Z4759 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1385,(R (R Z6342 u16 16) u80 80),Z1385,Z1385⟩,⟨Z2240,(R (R Z7464 u16 16) u80 80),Z2240,Z2240⟩,Z3384⟩,⟨⟨Z488,(R (R (R Z5114 u63 63) u87 87) u127 127),Z488,Z488⟩,⟨(R Z1628 u24 24),Z6704,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u109 Z2357 109),Z3615⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5576 u63 63) u87 87) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1853,(R (R Z6939 u16 16) u80 80),Z1853,Z1853⟩,(R u49 Z2530 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4512 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),(R (R Z6174 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2157,(R (R Z7401 u16 16) u80 80),Z2157,Z2157⟩,(R u124 Z3029 124)⟩,⟨⟨Z262,(R (R (R (R Z4812 u63 63) u72 72) u86 86) u127 127),Z262,Z262⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6424,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 Z2274 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3454⟩,⟨⟨Z509,(R (R Z5224 u87 87) u96 96),Z509,Z509⟩,⟨Z1736,Z6771,Z1736,Z1736⟩,Z2435,Z3672⟩,⟨⟨(R Z695 u16 16),Z5674,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1930,(R (R Z7053 u16 16) u80 80),Z1930,Z1930⟩,(R u49 Z2589 49),(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4587 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z6244,Z1316,Z1316⟩,⟨Z2180,(R (R Z7418 u16 16) u80 80),Z2180,Z2180⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1486 93),Z6524,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R Z7722 u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498⟩,⟨⟨Z545,Z5298,Z545,Z545⟩,⟨Z1789,Z6809,Z1789,Z1789⟩,(R Z2483 u80 80),Z3737⟩,⟨⟨(R Z773 u80 80),(R (R Z5806 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1962,Z7153,Z1962,Z1962⟩,(R u49 Z2687 49),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4690 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R (R Z6308 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2217,(R (R Z7446 u16 16) u80 80),Z2217,Z2217⟩,Z3321⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4997,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z6601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R Z7782 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3563⟩,⟨⟨Z574,(R Z5476 u86 86),Z574,Z574⟩,⟨Z1828,Z6858,Z1828,Z1828⟩,(R u113 Z2513 113),Z3800⟩,⟨⟨Z936,Z5980,Z936,Z936⟩,⟨(R u39 Z1996 39),Z7240,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z6092,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z2095 45),Z7344,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u62 Z2965 62)⟩,⟨⟨Z194,(R (R Z4770 u72 72) u87 87),Z194,Z194⟩,⟨Z1408,(R (R Z6348 u16 16) u80 80),Z1408,Z1408⟩,⟨Z2246,(R (R (R Z7468 u16 16) u80 80) u116 116),Z2246,Z2246⟩,Z3395⟩,⟨⟨Z495,(R Z5139 u96 96),Z495,Z495⟩,⟨(R (R Z1632 u16 16) u24 24),Z6724,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u109 Z2364 109),Z3619⟩,⟨⟨(R Z617 u80 80),(R Z5603 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1862,(R (R Z6944 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2554 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4530 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z6192,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,(R (R (R Z7405 u16 16) u80 80) u116 116),Z2161,Z2161⟩,(R Z3051 u127 127)⟩,⟨⟨Z282,(R (R (R (R Z4825 u63 63) u72 72) u87 87) u127 127),Z282,Z282⟩,⟨(R u124 Z1455 124),Z6440,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2279,Z7613,Z2279,Z2279⟩,Z3460⟩,⟨⟨Z513,(R (R Z5246 u63 63) u127 127),Z513,Z513⟩,⟨Z1751,(R (R Z6782 u16 16) u80 80),Z1751,Z1751⟩,(R Z2458 u16 16),Z3684⟩,⟨⟨(R Z719 u80 80),(R Z5712 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1940,(R (R Z7072 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2613 113),(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1325,Z6264,Z1325,Z1325⟩,⟨Z2185,(R (R Z7422 u16 16) u80 80),Z2185,Z2185⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z4897 u63 63) u72 72) u127 127),(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1491 93),Z6542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),(R Z7735 u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3505⟩,⟨⟨Z555,(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),Z555,Z555⟩,⟨Z1815,Z6831,Z1815,Z1815⟩,(R Z2487 u80 80),Z3758⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5874,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1971,Z7180,Z1971,Z1971⟩,(R u113 Z2720 113),Z4151⟩⟩,⟨⟨⟨Z141,(R (R Z4706 u63 63) u127 127),Z141,Z141⟩,⟨Z1362,(R (R Z6316 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2223,(R (R Z7451 u16 16) u80 80),Z2223,Z2223⟩,Z3326⟩,⟨⟨(R u65 Z434 65),(R (R Z5020 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6620,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2329,(R Z7803 u116 116),Z2329,Z2329⟩,Z3570⟩,⟨⟨Z581,(R (R (R Z5493 u63 63) u86 86) u127 127),Z581,Z581⟩,⟨Z1833,(R Z6869 u116 116),Z1833,Z1833⟩,(R u113 Z2517 113),Z3830⟩,⟨⟨(R Z960 u20 20),Z6000,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z2031 39),(R Z7259 u116 116),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u120 (R u88 Z2876 88) 120),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4430,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1116 u24 24),(R (R Z6112 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2122 109),Z7362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z227 65),(R Z4774 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,Z6376,Z1413,Z1413⟩,⟨Z2253,(R (R (R Z7474 u16 16) u80 80) u116 116),Z2253,Z2253⟩,Z3417⟩,⟨⟨Z500,Z5158,Z500,Z500⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6755,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u45 (R u39 Z2384 39) 45),Z3639⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5624 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1869 u116 116),(R Z6995 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 Z2558 113),(R Z3975 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4554,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1281 93),Z6208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R (R Z7409 u16 16) u80 80),Z2170,Z2170⟩,(R u124 Z3084 124)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4829 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1470 29),Z6504,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2283,Z7690,Z2283,Z2283⟩,Z3465⟩,⟨⟨Z522,(R Z5259 u96 96),Z522,Z522⟩,⟨Z1760,(R (R Z6786 u16 16) u80 80),Z1760,Z1760⟩,Z2466,Z3712⟩,⟨⟨Z724,(R Z5733 u96 96),Z724,Z724⟩,⟨Z1947,(R (R (R Z7076 u16 16) u80 80) u116 116),Z1947,Z1947⟩,(R Z2626 u116 116),Z4086⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4604,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1343,Z6284,Z1343,Z1343⟩,⟨Z2189,(R (R Z7437 u16 16) u80 80),Z2189,Z2189⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z354,(R (R Z4936 u63 63) u127 127),Z354,Z354⟩,⟨(R u93 Z1496 93),Z6572,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z7750,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3531⟩,⟨⟨Z562,(R (R (R Z5442 u63 63) u86 86) u127 127),Z562,Z562⟩,⟨Z1820,(R Z6842 u116 116),Z1820,Z1820⟩,(R u49 Z2505 49),Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5946,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1975,(R (R Z7192 u16 16) u80 80),Z1975,Z1975⟩,(R u62 Z2752 62),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,(R Z4734 u72 72),Z156,Z156⟩,⟨Z1374,(R (R Z6324 u16 16) u80 80),Z1374,Z1374⟩,⟨Z2230,(R (R (R Z7455 u16 16) u80 80) u116 116),Z2230,Z2230⟩,Z3337⟩,⟨⟨Z459,(R (R Z5046 u63 63) u127 127),Z459,Z459⟩,⟨(R u29 Z1554 29),Z6644,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z7823,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3581⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5520 u63 63) u87 87) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1837,(R (R Z6902 u16 16) u80 80),Z1837,Z1837⟩,Z2522,Z3848⟩,⟨⟨(R Z988 u87 87),Z6016,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z2037 39),Z7273,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u120 (R u88 Z2886 88) 120),(R Z4318 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22951 ok22951)

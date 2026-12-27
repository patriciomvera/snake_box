import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 936849883469054008) (lf 57349)) (node (lf 11745452171) (lf 1144006672784883740) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 137998105247756) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 1062926485121859596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1122313) (lf 139646432993296) (lf 1099005860212703320) (lf 1122313)) (node (lf 12148170899) (lf 7527082322370501181480) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 1130538757541249062) (lf 16174948553) (lf 16174948553)) (node (lf 16443547829) (lf 936830092259754004) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 7379517380278345973806) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351)) (node (lf 1153061709118619886) (lf 1153012775078117412) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 30239724216359) (lf 963862685005709328) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 963880277192015936) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 1153029265873731592) (lf 16175145189) (lf 16175145189)) (node (lf 3391789) (lf 7231952430489609371686) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3178869) (lf 7674737355146901635140) (lf 1597575)) (node (lf 97318390243469) (lf 963865983540641820) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 1130494775867523092) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597722763) (lf 117658683621404) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 9298059825442386935848) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7674584207470803320854) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972877333) (lf 139648916504640) (lf 5972877333) (lf 5972877333)) (node (lf 516139) (lf 8855401021365870575662) (lf 516139) (lf 516139)) (node (lf 7852564549) (lf 792716006916276232) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 8560118002699601379364) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 900815587817930768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495621) (lf 9298077857433082495048) (lf 13490495621) (lf 13490495621)) (node (lf 68727060930667) (lf 8707908112678497615880) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 1153051258119880742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 9003056050843736145988) (lf 4630814725)) (node (lf 61026049777679) (lf 1135007169977434140) (lf 61026049777679) (lf 61026049777679)) (node (lf 936861435992506508) (lf 1130511268676403222) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8892402629997261095088) (lf 8707908115977032499214) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 918828891447050372) (lf 1134999476013858856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 8855247897879028072492) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 140754334285892) (lf 778333) (lf 778333)) (node (lf 1153056760913526968) (lf 140749300744214) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10478164998020038606860) (lf 1080976068271767619) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 8855337974269622157364) (lf 4362575917) (lf 4362575917)) (node (lf 7986815079) (lf 792724803009429512) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 891802892078989348) (lf 3211535) (lf 3211535))) (node (node (lf 101716168335525) (lf 1080963973643681808) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503777927) (lf 9372081014206750490710) (lf 15503777927) (lf 15503777927)) (node (lf 139104396091597) (lf 6125057699778824273932) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227975) (lf 1062958375522631750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 100066497314832) (lf 1153049061244076102) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 1144026463994478620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 137999715860516) (lf 62127843418185) (lf 62127843418185)) (node (lf 1675407238955417652) (lf 738671708655091732) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 44531361898509) (lf 1144009973803499566) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617327796375) (lf 7896125292435443646508) (lf 100617327796375) (lf 100617327796375)) (node (lf 2105553) (lf 138004279394392) (lf 2105553) (lf 2105553)) (node (lf 14020088513050138345532) (lf 1153035863883120662) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29139809902597) (lf 95660598853648) (lf 29139809902597) (lf 29139809902597)) (node (lf 4228309039) (lf 1144014369366474806) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 140749300629512) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 140748494929956) (lf 3490077) (lf 3490077))) (node (node (lf 128105521225897) (lf 1144026463994478608) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574767) (lf 891809492638416908) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359063) (lf 1071984266475061352) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3195245) (lf 9076734934150581715000) (lf 548871)) (node (lf 1417261) (lf 94562295316508) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 1130538755796418572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1974385) (lf 1153051256375050252) (lf 1974385) (lf 1974385))) (node (node (lf 4899282953) (lf 95668450738204) (lf 140753326932056) (lf 4899282953)) (node (lf 16308920467) (lf 9371756729744811786280) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 138001998282822) (lf 1728659) (lf 1728659)) (node (lf 69826975162455) (lf 1153035863748902932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147925125) (lf 1144014371850010678) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 900815587818078254) (lf 4362543157) (lf 4362543157)) (node (lf 1925315) (lf 140754334695542) (lf 1925315) (lf 1925315)) (node (lf 1148555360443678910) (lf 936845490522816548) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88859811084653856798556166) (lf 810742494416699408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 963882476215304256) (lf 1630403) (lf 1630403)) (node (lf 16175145129) (lf 8707754990291166740488) (lf 16175145129) (lf 16175145129)) (node (lf 3457327) (lf 882796792335859750) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3309941) (lf 1153030369411907652) (lf 1335443)) (node (lf 130304007577741) (lf 819754091852234780) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507191877809) (lf 9076536752677232869390) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1155085) (lf 131948912074780) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9371864816135868874792) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 8781388851895389683734) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825377289) (lf 963880277192015907) (lf 3825377289) (lf 3825377289)) (node (lf 1548467) (lf 9372080992216517935150) (lf 1548467) (lf 1548467)) (node (lf 16443580645) (lf 675614716802023432) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 9076626836764408348708) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 1144009971319816208) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9371909869724328706120) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 9076861008551869251592) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 936849889374634040) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 1153051260133146692) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 117653516058652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730823) (lf 1130531059885998102) (lf 16040730823) (lf 16040730823)) (node (lf 1990771) (lf 6789077440436839301140) (lf 1990771) (lf 1990771))) (node (node (lf 1215980696489771014) (lf 819749694678155308) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 65424633159703) (lf 7896026213243641315372) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 1130533262130511942) (lf 761883) (lf 761883)) (node (lf 140753864818872) (lf 8560117995003019984918) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12751913102) (lf 1144026463994478659) (lf 12751913102) (lf 12751913102)) (node (lf 4094074909) (lf 8855355988668131672116) (lf 4094074909) (lf 4094074909)) (node (lf 7449927751) (lf 747672310840082440) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 1153030367264423972) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824393) (lf 117653516058640) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964805) (lf 138005084799003) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497500845) (lf 7305649320498383061004) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424585) (lf 114361021169744) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764917767) (lf 109955994902544) (lf 1044949469739286608) (lf 4764917767)) (node (lf 132503030849709) (lf 1135039055815114780) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271052884082760) (lf 1130538757407031332) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2007283) (lf 1153011674492731412) (lf 2007283) (lf 2007283))) (node (node (lf 1225023080250851340) (lf 900818892459933748) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802505322663) (lf 8855401020266358947884) (lf 135802505322663) (lf 135802505322663)) (node (lf 942181) (lf 138005219033176) (lf 942181) (lf 942181)) (node (lf 1153060609606975724) (lf 1153049058022850582) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414891845003001860) (lf 109955994845200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 9298059833138968330294) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 828737104132898824) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 9076843009546522525732) (lf 3260709) (lf 3260709))) (node (node (lf 8560118009301034123428) (lf 1135039055815114768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194347) (lf 1062946278478807052) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 140753327489132) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1107986671322464312) (lf 1106053)) (node (lf 11068532857727317475340) (lf 1080958476085461020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175328511995280900106) (lf 138000521609230) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722695761) (lf 6051207674188580175886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 92368171745412) (lf 100066497314844) (lf 8781713156148537688168) (lf 92368171745412)) (node (lf 31339638464533) (lf 8855256902879259574312) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400389) (lf 138004279984232) (lf 16443400389) (lf 16443400389)) (node (lf 17114783987) (lf 8707908119275567382548) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 112161125400640) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 1135002771931004974) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 792714907404632072) (lf 1876069) (lf 1876069)) (node (lf 2105599) (lf 1071953479344177188) (lf 2105599) (lf 2105599))) (node (node (lf 100616656707719) (lf 918828887084204048) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940561512800755778) (lf 1080981565829988416) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449976939) (lf 8560226073697495678984) (lf 7449976939) (lf 7449976939)) (node (lf 3506485) (lf 891803991590617126) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 9002947964452679057476) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 963869282075574300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1130533258775068692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419347153) (lf 936845489046421518) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 42334217707533) (lf 139646432993308) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 9372080988917983051816) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1130512371275055172) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001705) (lf 6789149499130388987926) (lf 17249001705) (lf 17249001705))) (node (node (lf 1261038683465875464) (lf 1080973869248479299) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564843) (lf 9297978767246163886132) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 1153003977105915912) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 882795692824231972) (lf 3383707) (lf 3383707))) (node (node (lf 31338833158153) (lf 918833285130780688) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 8855401037858544992332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016382146554406048989228) (lf 6051171644292049518604) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178821) (lf 1107986675215024184) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 97318524477583) (lf 918844280247222300) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 1130538756467507222) (lf 13624729743) (lf 13624729743)) (node (lf 16443662515) (lf 8707538824106122330132) (lf 16443662515) (lf 16443662515))) (node (node (lf 1215997189164187654) (lf 1080958476085461027) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104703966975552176150) (lf 963864884029161516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 7674728322658879438870) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 1144031964036055126) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 9371909858729212428340) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 828759097586679816) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 9002947946860493013028) (lf 3375385) (lf 3375385))) (node (node (lf 128104447402121) (lf 918844280247222288) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 1130484879457419272) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855504637150434525356) (lf 8781388846397831544844) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391821) (lf 1098992670099800144) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 112155286855696) (lf 1107999865461997648) (lf 11208302727)) (node (lf 1080961229026328744) (lf 7527046293573482151976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027432137) (lf 1130511269750145062) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 1107982275289464852) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 963869287243235380) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 9372026947921477763116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 1130537662458789992) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 6789149506826970382372) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517145063557) (lf 138546786828304) (lf 99517145063557) (lf 99517145063557)) (node (lf 2089151) (lf 9371864823832450269238) (lf 2089151) (lf 2089151)) (node (lf 108807456308923179341512744) (lf 9076626821371245559816) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 1153051257985663012) (lf 3211559) (lf 3211559))) (node (node (lf 8560118009301034107016) (lf 810740295393411100) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 1130484879725854732) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192058031) (lf 7674674273965792755724) (lf 132507192058031) (lf 132507192058031)) (node (lf 3514795) (lf 882806687940509752) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 9076861034940148318264) (lf 1597573)) (node (lf 97318390292621) (lf 819750793317302300) (lf 97318390292621) (lf 97318390292621)) (node (lf 1925323) (lf 1130533258372415502) (lf 1925323) (lf 1925323)) (node (lf 132507192107241) (lf 7231862345302922264590) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 109962438189190) (lf 109955995164700) (lf 1153056760107286632) (lf 109962438189190)) (node (lf 93089501971846011145191444) (lf 1134999473396121640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16376283332) (lf 138005219508342) (lf 16376283332) (lf 16376283332)) (node (lf 17114783959) (lf 792723704437309462) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429905047) (lf 131952334995520) (lf 14429905047) (lf 14429905047)) (node (lf 516157) (lf 9371846805035894243374) (lf 516157) (lf 516157)) (node (lf 7047258149) (lf 8559955857719852957704) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 7231952429390097743908) (lf 17249050865) (lf 17249050865))) (node (node (lf 6715398561535624495238) (lf 1144008871808172048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940561512599404548) (lf 1144046255204073536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 1044909887320686600) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 140748629147686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 1062957271447437380) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 100059853537308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1130493676490096662) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419314353) (lf 8560172033800502018062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 112711552835723) (lf 92369916002344) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 9297942734051098345516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254360244374) (lf 1130533261996294212) (lf 135254360244374) (lf 135254360244374)) (node (lf 17248985273) (lf 891809493309505558) (lf 17248985273) (lf 17248985273))) (node (node (lf 237595) (lf 1135017070347386952) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 1080962874132135988) (lf 2056363) (lf 2056363)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 9002893903664964468772) (lf 3326217) (lf 3326217))) (node (node (lf 10920724715757726105608) (lf 100059853537296) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503794375) (lf 9372026965513663807564) (lf 15503794375) (lf 15503794375)) (node (lf 139104127639725) (lf 792714907673067532) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 107763951403076) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 94562496643088) (lf 1062958370959065158) (lf 1006706695)) (node (lf 131403384938639) (lf 1144024264971190300) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855844003982) (lf 1130504672546062372) (lf 130855844003982) (lf 130855844003982)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 95662008434734) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 1130534362313244752) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 1153030366324899862) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 1144052854756982908) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 900819985864589366) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 96766150770696) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 1062939679261392932) (lf 3375389) (lf 3375389))) (node (node (lf 101716168319113) (lf 1144024264971190288) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 138000521560072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 792724803277864972) (lf 1957999) (lf 1957999)) (node (lf 3539277) (lf 134152230699096) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355835527) (lf 131948912074768) (lf 9076843033735778336848) (lf 13355835527)) (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1130531060959739942) (lf 16174948553) (lf 16174948553)) (node (lf 16443547829) (lf 1153022669609173012) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 1144013272338382900) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8855247898978539700270) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (node (lf 14093884496544365527102) (lf 747687704002871332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412490009117514285188) (lf 810740295393411088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 9298239977124063477814) (lf 175926223028284) (lf 175926223028284)) (node (lf 16175145191) (lf 882780299661443080) (lf 16175145191) (lf 16175145191)) (node (lf 3326247) (lf 891809494383247398) (lf 3326247) (lf 3326247))) (node (node (lf 7181033515) (lf 918826688060915740) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 138000521592844) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 882782498684698636) (lf 17114718443) (lf 17114718443)) (node (lf 3260771) (lf 1153029269094957112) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90117) (lf 3260777) (lf 8560226100085774745656) (lf 90117)) (node (lf 15772016811) (lf 783720896249823260) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 1130531059214909452) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911023) (lf 1107962482066653196) (lf 16040911023) (lf 16040911023))) (node (node (lf 2751602697) (lf 92369915805724) (lf 1108013059601662040) (lf 2751602697)) (node (lf 16308936883) (lf 7896017203845363302440) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 140754334040102) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8560226080294565445652) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 1080963977066709046) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 7896026214343152943150) (lf 4362543159) (lf 4362543159)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887)) (node (lf 9445881521099734106302) (lf 828759099465728036) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 56628540153895) (lf 1080956277062172688) (lf 56628540153895) (lf 56628540153895)) (node (lf 614467) (lf 1080973869248479296) (lf 614467) (lf 614467)) (node (lf 15638241481) (lf 7674737322161552801800) (lf 15638241481) (lf 15638241481)) (node (lf 3457325) (lf 7674674288259443916838) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3195253) (lf 891820484265033796) (lf 1204363)) (node (lf 130304007577765) (lf 1080959575597105180) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 138000521658388) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 8707601871202370748430) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 117653516083228) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 9371846801737359360040) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 138001058037816) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421719) (lf 738672808166719510) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825393673) (lf 139646432993344) (lf 3825393673) (lf 3825393673)) (node (lf 417835) (lf 9298122879135705120814) (lf 417835) (lf 417835)) (node (lf 7852564517) (lf 6789077433839769534472) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 963865983540641808) (lf 1384489) (lf 1384489)) (node (lf 15369609413) (lf 9371864833728054919240) (lf 15369609413) (lf 15369609413)) (node (lf 62129722712141) (lf 9076842994153359736840) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375425) (lf 1153055656166457382) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9076843027138708570180) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 1144014369366392860) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062963875027697804) (lf 1130512368188047382) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818464107209818288) (lf 9076861011850404134926) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 112161729912970) (lf 1144006675268616232) (lf 112161729912970) (lf 112161729912970)) (node (lf 65424767508519) (lf 9297969755648862617644) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1130517868967493702) (lf 761939) (lf 761939)) (node (lf 140753999134904) (lf 7231952421693516349462) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1237135) (lf 1135019267223158860) (lf 1237135) (lf 1237135)) (node (lf 4362575901) (lf 9298059832039456702516) (lf 4362575901) (lf 4362575901)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303))) (node (node (lf 92919941079177) (lf 1135007169977434128) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 9372081028500401651824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 792723703766220812) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260743) (lf 1098987172541661254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 100060054863888) (lf 9076861042636729712710) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1080981565829988380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388905489) (lf 1130531060825522212) (lf 44535388905489) (lf 44535388905489)) (node (lf 1675403390463279156) (lf 8560027921910960783380) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 44531361898505) (lf 819754099167117364) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418983) (lf 8855355984270085161004) (lf 135801968418983) (lf 135801968418983)) (node (lf 2097360) (lf 138004547862616) (lf 2097360) (lf 2097360)) (node (lf 114852565098911132447113276) (lf 1044917583902081046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29140078338053) (lf 98959536390160) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341879) (lf 7527172402059630149686) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 7231952413996934955016) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707908128071660404772) (lf 3522845) (lf 3522845))) (node (node (lf 128104984289417) (lf 1080981565829988368) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933166948361) (lf 137997836812296) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 936845488912203788) (lf 69826438324271) (lf 69826438324271)) (node (lf 3490135) (lf 140753059053672) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 1153035866164822072) (lf 155659)) (node (lf 24741897609229) (lf 900814488306286620) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 140754333827084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856946281) (lf 1153055654421626892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79791760605864921497911300) (lf 95662008287260) (lf 1108016358136594520) (lf 79791760605864921497911300)) (node (lf 8929043885775664726162) (lf 7379517376979811090472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 138002669371472) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162423) (lf 1044916484390453268) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 98966046916740) (lf 109962102112320) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825639465) (lf 918829986595995694) (lf 3825639465) (lf 3825639465)) (node (lf 1925283) (lf 792710509358055432) (lf 1925283) (lf 1925283)) (node (lf 17249067261) (lf 96768029818916) (lf 17249067261) (lf 17249067261))) (node (node (lf 88859811120682653817520134) (lf 819749693805658128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1080976068271767616) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 9076689871766028861448) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375413) (lf 8560172046994641551398) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 936856480538820676) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 98960341893148) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 1130517865612050452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419347177) (lf 1153011674090078222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944059559947) (lf 138549404860444) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025317) (lf 8855401018067335692328) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1130537659237564472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001717) (lf 9002749780780306956310) (lf 17249001717) (lf 17249001717))) (node (node (lf 5972860937) (lf 963880277192015939) (lf 5972860937) (lf 5972860937)) (node (lf 1548459) (lf 7379517383576880857140) (lf 1548459) (lf 1548459)) (node (lf 15638241477) (lf 8559964864919107715080) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 1153022670682914852) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174537) (lf 819754091852234768) (lf 31338833174537) (lf 31338833174537)) (node (lf 47833655336967) (lf 9298239987019668127816) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930605) (lf 1153051256106614792) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 101166881636408) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 1153052359644790852) (lf 10000375941)) (node (lf 97318524510375) (lf 131948912050204) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027382927) (lf 1130533258909286422) (lf 14027382927) (lf 14027382927)) (node (lf 7986913395) (lf 7674521155976508391444) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961448974183116652550) (lf 94568939257900) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 8855256905078282829868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 1130534361642156102) (lf 778267) (lf 778267)) (node (lf 2056315) (lf 8707691947592964833302) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 1080981565829988419) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 9298077846437966217268) (lf 8389107765) (lf 8389107765)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 936838888352776228) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289447) (lf 131948912050192) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 138005219033115) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 7674584201973245181964) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457353) (lf 1044949474571255888) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 109955995164688) (lf 1062963868517204048) (lf 4765048839)) (node (lf 132503030849705) (lf 1144046255204073500) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513254010118275088) (lf 140754334023716) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662517) (lf 828759098391986196) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023080250851336) (lf 900827139937992756) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968320663) (lf 9298122878036193493036) (lf 135801968320663) (lf 135801968320663)) (node (lf 827459) (lf 17181925464) (lf 827459) (lf 827459)) (node (lf 9445872513900345131196) (lf 9076861016248450646038) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044026257412) (lf 112155286536208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 9371846809433940754486) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 8560117987306438590472) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 1153049058962374692) (lf 3309861) (lf 3309861))) (node (node (lf 8560081976655523119240) (lf 1144046255204073488) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 1130537656016338952) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090799) (lf 1098975075497836556) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473755) (lf 140753461706862) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 140749837107256) (lf 1138821)) (node (lf 11068532865973856059404) (lf 1135001672419213340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679563) (lf 1130504671069667342) (lf 1679563) (lf 1679563)) (node (lf 1657386792662171728) (lf 6125057700878335901710) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 109960357789828) (lf 10939269148) (lf 9003074085033454960744) (lf 109960357789828)) (node (lf 64325255864357) (lf 900812289283194920) (lf 64325255864357) (lf 64325255864357)) (node (lf 14161584277) (lf 138004548419692) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 1153049057888632852) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 112155286855744) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 1144009971319963694) (lf 12416639145) (lf 12416639145)) (node (lf 7315726437) (lf 6789068426640514777096) (lf 7315726437) (lf 7315726437)) (node (lf 17249067249) (lf 1098975077108449316) (lf 17249067249) (lf 17249067249))) (node (node (lf 127005875314855) (lf 963864884028997648) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953832472922519257092) (lf 1135024762163740736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1153030367398641702) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 9076734940747651481668) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1080962874132037660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1130537656821645332) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419347121) (lf 96766553423886) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 42334217805837) (lf 774711505823563816) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 7379481350381815316524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135254360342726) (lf 1130517868833275972) (lf 135254360342726) (lf 135254360342726)) (node (lf 17249001657) (lf 7305658333195195957270) (lf 17249001657) (lf 17249001657))) (node (node (lf 1261056277933637652) (lf 1080973874818842696) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056383) (lf 900818886352961588) (lf 2056383) (lf 2056383)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999397) (lf 963869282075574288) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824868412175078228012) (lf 792711609138135052) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3195205) (lf 140749837828152) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 10938974224) (lf 8707800060372300988486) (lf 13221666949)) (node (lf 131403519221927) (lf 963880277192015900) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 140754333909014) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 1153003977911222292) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 1135001675037114412) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 1080958476085624876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 9076680872263355498518) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1135039055815114819) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 9298239976024551850036) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 882802293115224072) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 9076734923155465437220) (lf 3408153) (lf 3408153))) (node (node (lf 101716705222821) (lf 963880277192015888) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453641) (lf 1130485978969063432) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368015970476) (lf 9002749775282748817420) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3440973) (lf 140751448440912) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355786375) (lf 117658683621392) (lf 140751447720016) (lf 13355786375)) (node (lf 131953275027628) (lf 8855211866882985787432) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712333) (lf 1130512369261789222) (lf 1712333) (lf 1712333)) (node (lf 2072821) (lf 140749300727828) (lf 2072821) (lf 2072821))) (node (node (lf 10134659219) (lf 1080962874132037667) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9372080991117006307372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942147) (lf 1130538761970434152) (lf 942147) (lf 942147)) (node (lf 2089087) (lf 7231871364596804927524) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 139646432673808) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 8855401025763917086774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282128667113555558440) (lf 1153022668803866632) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227943) (lf 1153052357497307172) (lf 3227943) (lf 3227943))) (node (node (lf 1400875) (lf 819747494782369820) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1130485979237498892) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114734831) (lf 8707691942095406694412) (lf 17114734831) (lf 17114734831)) (node (lf 3162467) (lf 8707746009480191049784) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1153051259327840312) (lf 1138823)) (node (lf 95119232770189) (lf 95661806960668) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 140754333843470) (lf 1663115) (lf 1663115)) (node (lf 141303419363565) (lf 7305649321597894688782) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 109962438189188) (lf 109964249595932) (lf 9076870070726705397868) (lf 109962438189188)) (node (lf 93091568025198314593337364) (lf 7527172394363048755240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14094467220) (lf 17181925552) (lf 14094467220) (lf 14094467220)) (node (lf 17114783927) (lf 6789140491931134230550) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870385950048390) (lf 131948912074816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 7896125293534955274286) (lf 499763) (lf 499763)) (node (lf 7852630117) (lf 8707529810309797806088) (lf 7852630117) (lf 7852630117)) (node (lf 2105585) (lf 7305739405685070168100) (lf 2105585) (lf 2105585))) (node (node (lf 8486322024707362447522) (lf 810743593928343568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758963909) (lf 1144052852273938496) (lf 13758963909) (lf 13758963909)) (node (lf 16040943787) (lf 1062924286098604040) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 8707908129171172032550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1098986069003272260) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 900819985864507420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1130494776001740822) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789224625) (lf 1153029266276384782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112711552835717) (lf 900812295390167080) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 810742495222071340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1130534361507938372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443580601) (lf 936845489583292438) (lf 16443580601) (lf 16443580601))) (node (node (lf 10478020865789331144716) (lf 1144024264971190339) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004373065187498) (lf 1135006070465888308) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9003074085041038983332) (lf 8560027915313891016712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 9076680879959936892964) (lf 3244301) (lf 3244301))) (node (node (lf 10920940896786378440712) (lf 900819985864507408) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512007) (lf 9372081008709192351820) (lf 13490512007) (lf 13490512007)) (node (lf 130307900154029) (lf 7674512144379207122956) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342661) (lf 1062957276011003972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 95662008287248) (lf 1107994367903858758) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 963882476215304220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855843971214) (lf 1130511269615927332) (lf 130855843971214) (lf 130855843971214)) (node (lf 68727329415221) (lf 7231862348601457147924) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171591) (lf 900827139535339566) (lf 1171591) (lf 1171591)) (node (lf 101717107859607) (lf 8855337969871575646252) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1130537660848177232) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 936831191771381782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 918834384642506806) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 1044931879700856840) (lf 16577847527) (lf 16577847527)) (node (lf 3391773) (lf 1071946878650351652) (lf 3391773) (lf 3391773))) (node (node (lf 128105521160357) (lf 963882476215304208) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 1130504670667014152) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 6789149493632830849036) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178833) (lf 135251742343256) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 138549404860432) (lf 9076861048134287851600) (lf 11208417415)) (node (lf 3691421747) (lf 9371729708147047514152) (lf 3691421747) (lf 3691421747)) (node (lf 1974481) (lf 1130533259983028262) (lf 1974481) (lf 1974481)) (node (lf 2007221) (lf 7674728321559367811092) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 100066497396790) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 9297969756748374245422) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 1130538762238869612) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526037914533249156) (lf 819747494782369808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028280) (lf 9372026953419035902006) (lf 175926223028280) (lf 175926223028280)) (node (lf 132506789404873) (lf 8560172030501967134728) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424553) (lf 1044931881714122790) (lf 3424553) (lf 3424553))) (node (node (lf 11745468587) (lf 963862685005709340) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1130504670935449612) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 1153029266142167052) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 9002902921859335503928) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 8707800052675719594040) (lf 155653)) (node (lf 15771984011) (lf 810742494416699420) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747652) (lf 1130533258238197772) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114718383) (lf 140746884317196) (lf 17114718383) (lf 17114718383))) (node (node (lf 4899086345) (lf 94568939094044) (lf 140753058463832) (lf 4899086345)) (node (lf 12282388627) (lf 8855247895680004816936) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 138001058758712) (lf 1761491) (lf 1761491)) (node (lf 69826975260759) (lf 8707800032884510294036) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3557007381) (lf 1080963973643788342) (lf 3557007381) (lf 3557007381)) (node (lf 3825655849) (lf 9297978763947629002798) (lf 3825655849) (lf 3825655849)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515)) (node (lf 1153061709118619838) (lf 882802294994272292) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88858040197222780681601030) (lf 1134999473395925008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 1135017065582231616) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 891787498916200456) (lf 15638241449) (lf 15638241449)) (node (lf 3506477) (lf 8560118003799113007142) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3228021) (lf 8560181070686570725444) (lf 1335435)) (node (lf 103915728511117) (lf 1135002771930857500) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625501773) (lf 1130504671472320532) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507192074417) (lf 8781388847497343172622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624254603) (lf 131948911812636) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 8855355982071061905448) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1130531062167699512) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 8560027923010472411158) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972877321) (lf 918844280247222339) (lf 5972877321) (lf 5972877321)) (node (lf 94905178124558540946620442) (lf 9371909855430677545006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6778560549) (lf 7305586267904576503816) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8781478931584518651940) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174565) (lf 1080959575597105168) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758931077) (lf 8855401035659521736776) (lf 13758931077) (lf 13758931077)) (node (lf 68726792478765) (lf 1153049057083326472) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 882806693846089784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 1153049061109858372) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 109955995140124) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1062962225558880396) (lf 1130517865746268182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818464106941382832) (lf 6051207677487115059220) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 112161729912964) (lf 810742495423397932) (lf 112161729912964) (lf 112161729912964)) (node (lf 65424633258023) (lf 7379517379178834346028) (lf 65424633258023) (lf 65424633258023)) (node (lf 761931) (lf 138001997561926) (lf 761931) (lf 761931)) (node (lf 135256306679992) (lf 7674674279463350894614) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1564823) (lf 1135019264605519939) (lf 1564823) (lf 1564823)) (node (lf 8389140541) (lf 9371846808334429126708) (lf 8389140541) (lf 8389140541)) (node (lf 7047274535) (lf 7305658325498614562824) (lf 7047274535) (lf 7047274535)) (node (lf 3293455) (lf 8707755005684329529380) (lf 3293455) (lf 3293455))) (node (node (lf 128104447402149) (lf 109955995140112) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 16845766683) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 6789140486433576091660) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293511) (lf 1107994371796418630) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 10939269136) (lf 1153051260267364422) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1135024762163740700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 1130534359360454692) (lf 62127843418129) (lf 62127843418129)) (node (lf 1675407238955302964) (lf 8707601874500905631764) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 44531361882121) (lf 98966985769012) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418967) (lf 9298077842039919706156) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 138004682096728) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 1107967979624792086) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044227608610) (lf 100059182235664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 7896107283534492270646) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 7305739390291907379208) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 8781695104366632828964) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160329) (lf 1135024762163740688) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 96766419206156) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3211609) (lf 1071986465498316908) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3260781) (lf 1044936275599753272) (lf 548875)) (node (lf 59926403915789) (lf 918828887084204060) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 1130493675953225742) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856946257) (lf 6051198666989325418510) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 110512261111943) (lf 98966985670684) (lf 140753461166168) (lf 110512261111943)) (node (lf 1482805) (lf 7527091329569755938856) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 16845766744) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 1107966880113164308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 109955995164736) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 963865983540789294) (lf 4362543145) (lf 4362543145)) (node (lf 1990819) (lf 792711608869699592) (lf 1990819) (lf 1990819)) (node (lf 17249067261) (lf 1044931881579905060) (lf 17249067261) (lf 17249067261))) (node (node (lf 88859811120685952352403462) (lf 94562295316496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1135019264605519936) (lf 1728707) (lf 1728707)) (node (lf 15638012073) (lf 1153030365385375752) (lf 15638012073) (lf 15638012073)) (node (lf 3391797) (lf 9002893904764476096550) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3277175) (lf 8560226106682844512324) (lf 1089541)) (node (lf 130304812884133) (lf 900818886352863260) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 137998642118676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057856721) (lf 7231871352502177021966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 24740957921293) (lf 138546787147804) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996881045) (lf 9371909852132142661672) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130538758749208632) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896681) (lf 9076536757075279380502) (lf 16577896681) (lf 16577896681))) (node (node (lf 5973155861) (lf 963880284506996808) (lf 5973155861) (lf 5973155861)) (node (lf 2056381) (lf 7527091336166825705524) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 8707538817509052563464) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999399) (lf 98960341893136) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504451858498) (lf 9372026963314640552008) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129722466349) (lf 1153055654153191432) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 1044936280431722552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 1153055658179723332) (lf 11074117765)) (node (lf 131403519221931) (lf 138546787123228) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040730767) (lf 1130534358420930582) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 675621313871790100) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215997189231337482) (lf 900827139401121836) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 93696104730989123407855654) (lf 900814488306450476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007691) (lf 1130537660177088582) (lf 1007691) (lf 1007691)) (node (lf 1024123) (lf 9076626829067826954262) (lf 1024123) (lf 1024123))) (node (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 9371864822732938641460) (lf 4094009373) (lf 4094009373)) (node (lf 7986798663) (lf 8707610875103090622472) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 8560226089090658467876) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335497) (lf 138546787123216) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 738667310608580620) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293515) (lf 1062963873080770640) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597689991) (lf 109964249595920) (lf 1071971067906162768) (lf 9597689991)) (node (lf 132503030833321) (lf 1144052852273938460) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226405969936) (lf 138000521805862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549875) (lf 936845489449074708) (lf 16980549875) (lf 16980549875))) (node (node (lf 1225023080250834952) (lf 918833285130780707) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 7010591510958326464662) (lf 9371909854331165917228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827427) (lf 1130533264412213352) (lf 827427) (lf 827427)) (node (lf 1153060609606975676) (lf 1153051257046138902) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99517413531813) (lf 117653515763728) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564847) (lf 8855355989767643299894) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040712) (lf 8707691939896383438856) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245))) (node (node (lf 8560118005452542083208) (lf 1144052852273938448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735783) (lf 140749300662284) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539291) (lf 140753998577782) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1153049060304551992) (lf 1204357)) (node (lf 11068532865973856010252) (lf 1144008871808172060) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 137998239465486) (lf 15772262603) (lf 15772262603)) (node (lf 1657386792662138960) (lf 792723703900438542) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 900812293645844612) (lf 4496818204) (lf 9076861061328427384936) (lf 900812293645844612)) (node (lf 64325255864341) (lf 918826688061112360) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400341) (lf 138004682637422) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 9076861015148939018260) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 117658683621440) (lf 12282159239) (lf 12282159239)) (node (lf 12416622761) (lf 8855337970971087274030) (lf 12416622761) (lf 12416622761)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1107982276363206692) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005875364007) (lf 1080958476085461008) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 1144031961552699456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 9076734907762302648328) (lf 15906726091) (lf 15906726091)) (node (lf 3408183) (lf 8560226090190170095654) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 1153035866970128452) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1135006070465789980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 1130538756333289492) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057660081) (lf 140749300678670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81000833945388945089052676) (lf 810740302842593320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857885867424759972) (lf 7527055302971760164908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211594469526) (lf 138001863344196) (lf 118211594469526) (lf 118211594469526)) (node (lf 16577798329) (lf 9076545764274534137878) (lf 16577798329) (lf 16577798329))) (node (node (lf 1261056277933637640) (lf 1135017068199903304) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1466539) (lf 918833285130879028) (lf 1466539) (lf 1466539)) (node (lf 16443547845) (lf 792723703497785352) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 8707745998485074772004) (lf 3211529) (lf 3211529))) (node (node (lf 57727112224777) (lf 1080962874132037648) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 9371909871923351961676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 6789041407241773760524) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227973) (lf 891820490170613828) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 4496523280) (lf 9076734941847163109446) (lf 13221798021)) (node (lf 131404458762415) (lf 1080973869248479260) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855844004038) (lf 1130494776941264932) (lf 130855844004038) (lf 130855844004038)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171595) (lf 1144008874291871788) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 1135001672419377196) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 1130531063778312272) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 1153029266813255702) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 16577798375) (lf 891809492369981448) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 1153035864822644772) (lf 3424537) (lf 3424537))) (node (node (lf 97318121808009) (lf 1080973869248479248) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745223) (lf 1130493675550572552) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298226494919463764140) (lf 9076536751577721241612) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3457357) (lf 127555160834136) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 117653516083216) (lf 8707908152260916215888) (lf 10134610055)) (node (lf 131953275027624) (lf 9297933724652820332584) (lf 131953275027624) (lf 131953275027624)) (node (lf 16174948557) (lf 1130517866820010022) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 828743701202665492) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 1135006073083625524) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 7379508373079091216430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 140754334580840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529086) (lf 7305658340891777351716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 774711497837576208) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 9298122883533751631926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960348811304) (lf 7305793433487435923464) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260711) (lf 828759099599945766) (lf 3260711) (lf 3260711))) (node (node (lf 3154485291) (lf 92363272028188) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 1130493675819008012) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735727) (lf 9002839847275296391180) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195235) (lf 9002893914660080746552) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1153052358839484472) (lf 1204359)) (node (lf 130303739125925) (lf 900815587817930780) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 1130485979774369812) (lf 15772246155) (lf 15772246155)) (node (lf 132507192107217) (lf 7674584203072756809742) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1138699) (lf 112161125400604) (lf 9076897092324469669996) (lf 1138699)) (node (lf 101716973740197) (lf 7896107275837910876200) (lf 101716973740197) (lf 101716973740197)) (node (lf 16376283284) (lf 1130511270958104632) (lf 16376283284) (lf 16376283284)) (node (lf 16577781975) (lf 7231862349700968775702) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675913) (lf 138549404860480) (lf 1543675913) (lf 1543675913)) (node (lf 499755) (lf 9298077843139431333934) (lf 499755) (lf 499755)) (node (lf 7315693637) (lf 1153002877594271752) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 7674674287159932289060) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 819750793317302288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 7896125307828606435400) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 1107960283043397640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 1153049059096592422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 1107993268392230980) (lf 2483200005)) (node (lf 1433647) (lf 918834384642424860) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 138000521674774) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419117745) (lf 936826793724870670) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 94567463469188) (lf 900827139132686376) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 1130537660042870852) (lf 5973401673) (lf 5973401673)) (node (lf 17248886969) (lf 96767090294806) (lf 17248886969) (lf 17248886969))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 7527172400960118521908) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1153029267752779812) (lf 3326221) (lf 3326221))) (node (node (lf 10920940896786378424328) (lf 918834384642424848) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15503909063) (lf 9298239994716249522262) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091621) (lf 6051207673089068548108) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 140750643134532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 98966985670672) (lf 140750776631366) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 1080976068271767580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855441318030) (lf 1130512369127571492) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727329300533) (lf 7305649324896429572116) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1433743) (lf 963865983540813870) (lf 1433743) (lf 1433743)) (node (lf 135802102669479) (lf 9298059827641410191404) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 1130538760359821392) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 8560226081394077073430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 92361661317136) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1080963973643763766) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 1062946278210371592) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 1098968476817227812) (lf 3440925) (lf 3440925))) (node (node (lf 128104447385737) (lf 1080976068271767568) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 828759097855115276) (lf 62129856929839) (lf 62129856929839)) (node (lf 3211601) (lf 17181311064) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 138546787147792) (lf 1153055658985029712) (lf 13355901063)) (node (lf 7717969971) (lf 6715425583125804515368) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 1130534359494672422) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 9076680871163843870740) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 900827140072210486) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 9371756733043346669614) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163)) (node (lf 141304358953199) (lf 8707610890496253411364) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526040113556504708) (lf 900812289282998288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223011896) (lf 9372080996614564446262) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257865) (lf 8707745983091911983112) (lf 15638257865) (lf 15638257865)) (node (lf 3457321) (lf 1062946280223637542) (lf 3457321) (lf 3457321))) (node (node (lf 11611234443) (lf 1080956277062172700) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1130511268005314572) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943791) (lf 936825694213242892) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 9076689898154307928120) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 9002947957855609290808) (lf 90119)) (node (lf 8633859947400709554314) (lf 819749693805658140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 1130537656284774412) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9372026984762366017710) (lf 9076861010750892507148) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 40134926016521) (lf 94562496643100) (lf 1108015258624950360) (lf 40134926016521)) (node (lf 16308953267) (lf 9297969753449839362088) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 138001864065092) (lf 1990867) (lf 1990867)) (node (lf 69826975260727) (lf 9076734914359372414996) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 9371765740242601426990) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891)) (node (lf 1153061709118554302) (lf 891809494249029668) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88859811120685952419553314) (lf 783720896249823248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1144024264971190336) (lf 1614019) (lf 1614019)) (node (lf 16175145161) (lf 8560181037701221892104) (lf 16175145161) (lf 16175145161)) (node (lf 3359023) (lf 1153022670817132582) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3277173) (lf 9076689904751377694788) (lf 1597579)) (node (lf 130304812916909) (lf 1144009971319816220) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 1130511268542185492) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363505) (lf 9002749776382260445198) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 909820592747806859) (lf 131952334995484) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103916265447573) (lf 9298077839840896450600) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1130533261190987832) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 8707601875600417259542) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155863) (lf 918844288233209928) (lf 5973155863) (lf 5973155863)) (node (lf 1564861) (lf 9372026949020989390894) (lf 1564861) (lf 1564861)) (node (lf 15906709733) (lf 7674521149379438624776) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 9002839860469435924516) (lf 3326211) (lf 3326211))) (node (node (lf 22542605918217) (lf 1135002771930857488) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 9298122893429356281928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722662989) (lf 9003074032256896827400) (lf 62129722662989) (lf 62129722662989)) (node (lf 3440961) (lf 891813893100847160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 9076861041537218084932) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 112155286831132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415751) (lf 137998776336406) (lf 14027415751) (lf 14027415751)) (node (lf 9445818463007429755056) (lf 792716007721582612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 7527091331768779194412) (lf 65425170161703) (lf 65425170161703)) (node (lf 1007709) (lf 1130531063107223622) (lf 1007709) (lf 1007709)) (node (lf 140753999036600) (lf 828744800714293270) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1564815) (lf 1144026466477916236) (lf 1564815) (lf 1564815)) (node (lf 4094074925) (lf 7896125296833490157620) (lf 4094074925) (lf 4094074925)) (node (lf 7986864231) (lf 7674593206973476683784) (lf 7986864231) (lf 7986864231)) (node (lf 3375377) (lf 9002902910864219226148) (lf 3375377) (lf 3375377))) (node (node (lf 101716705222823) (lf 112155286831120) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120453701) (lf 138004682096667) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 7231862344203410636812) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 140750777352262) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 4496818192) (lf 1153055658313941062) (lf 2617434119)) (node (lf 97318524526761) (lf 1144031961552699420) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843385361) (lf 1130537657895387172) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549875) (lf 8781388850795878055956) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224988445433233416) (lf 98960543318068) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642742935) (lf 9371864818334892130348) (lf 105015642742935) (lf 105015642742935)) (node (lf 876645) (lf 138005084799064) (lf 876645) (lf 876645)) (node (lf 141304224653501) (lf 140747555405846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274378863047984037892) (lf 4295196688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 8855337975369133785142) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 7674674271766769500168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 9003056033251550101540) (lf 3195173) (lf 3195173))) (node (node (lf 6789194545579406164104) (lf 1144031961552699408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57730333810761) (lf 1130533257969762312) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203907735787) (lf 1044931879969292300) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277145) (lf 1108015262517346412) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 1098979471933505592) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 963864884028997660) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249731208) (lf 1130494775464869902) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856913489) (lf 792714907807285262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 110512261111941) (lf 98960543219740) (lf 140753863868504) (lf 110512261111941)) (node (lf 64324987412517) (lf 7896026211044618059816) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 127555160834075) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 140747421188116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838921751) (lf 109964249595968) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974313) (lf 1080959575597252654) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929278100447367282850) (lf 5534689829625983565832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067249) (lf 1062946280089419812) (lf 17249067249) (lf 17249067249))) (node (node (lf 100617059377319) (lf 900814488306286608) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 1144026463994478656) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 936823495189987336) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424565) (lf 1153029267886997542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3342711) (lf 8707800059272789360708) (lf 872488965)) (node (lf 130303739076749) (lf 918833285130780700) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1130531059751780372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057856689) (lf 828759097989333006) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 42333143965709) (lf 139648916504604) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460757) (lf 9298239969427482083368) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 140754334187576) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896633) (lf 1153011674626949142) (lf 16577896633) (lf 16577896633))) (node (node (lf 5973155849) (lf 1080973872671359048) (lf 5973155849) (lf 5973155849)) (node (lf 1564851) (lf 8855256909476329340980) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 9076473698983914684424) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 900818886352863248) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027664485213765386246) (lf 9372081006510169096264) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792233005) (lf 1153056753664835592) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 1062950678941237304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 936857580050448454) (lf 13221601413)) (node (lf 105015240155303) (lf 139646432968732) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681671) (lf 1130537656955863062) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 8559964871516177481748) (lf 16443662547) (lf 16443662547))) (node (node (lf 1215997189231337478) (lf 963864889196724268) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93696104730989123407855638) (lf 918828887084367916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1130538759688732742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 1153022669743390742) (lf 1040507) (lf 1040507))) (node (node (lf 352291) (lf 1135024762163740739) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 8855401024664405458996) (lf 8389107757) (lf 8389107757)) (node (lf 7986798631) (lf 1153012773199069192) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 8781587017975575740452) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 139646432968720) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852103) (lf 1130481580922486792) (lf 48933703852103) (lf 48933703852103)) (node (lf 9298240007368016167084) (lf 8560027917512914272268) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375437) (lf 1071971072335528016) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 112155286593552) (lf 1098992666073038928) (lf 10134560903)) (node (lf 97318457409704) (lf 6641602578033813061672) (lf 97318457409704) (lf 97318457409704)) (node (lf 1513271052884049936) (lf 1130504672680280102) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16443662517) (lf 96766956077076) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 918833290969448500) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9298239971626505338924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 1130534363923857512) (lf 942183) (lf 942183)) (node (lf 1153060609606910140) (lf 792724804888477732) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 95119098552453) (lf 131948911755280) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 9298077847537477845046) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040680) (lf 9002839845076273135624) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 9076861023945032040484) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034123400) (lf 783718697226534940) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135164195684672269221896) (lf 140754333794312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175194343) (lf 7231952416195958210572) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 9003074058645175894072) (lf 1335429)) (node (lf 97318390292645) (lf 810743593928343580) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1130531059349127182) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792527921232) (lf 6789140487533087719438) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 900812293645844612) (lf 109962102112284) (lf 1153055660595642472) (lf 900812293645844612)) (node (lf 64324987297813) (lf 1080956277062369320) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443285653) (lf 138005085290612) (lf 16443285653) (lf 16443285653)) (node (lf 17114783975) (lf 6125057705276382412822) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429642887) (lf 117653516083264) (lf 14429642887) (lf 14429642887)) (node (lf 101717040857256) (lf 9298059828740921819182) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047258181) (lf 666607517547266056) (lf 7047258181) (lf 7047258181)) (node (lf 2105597) (lf 140749300858916) (lf 2105597) (lf 2105597))) (node (node (lf 127005338427527) (lf 1135001672419213328) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940559313576148996) (lf 1135039055815114816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 1153035862943596552) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 1107976775717814310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1044942872669519940) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1144013269854748700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 140754333892628) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419314385) (lf 1153022669206519822) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 81000834017446539126980612) (lf 819747502097350696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759956) (lf 7895990184446622285868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342678) (lf 1130531062973005892) (lf 135254360342678) (lf 135254360342678)) (node (lf 17248985321) (lf 828759098526203926) (lf 17248985321) (lf 17248985321))) (node (node (lf 1261056277933621256) (lf 1135017065582231619) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056371) (lf 963869282075672628) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 6789140484234552836104) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 8781532974780047196196) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999369) (lf 1135006070465789968) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 9298239989218691383372) (lf 14430052551) (lf 14430052551)) (node (lf 139104127639757) (lf 6051198665889813790732) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260741) (lf 936856486444400708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 94568939094032) (lf 1044943972181147718) (lf 1105927)) (node (lf 131403519221903) (lf 1135017065582231580) (lf 131403519221903) (lf 131403519221903)) (node (lf 114362766901390) (lf 138000521789476) (lf 114362766901390) (lf 114362766901390)) (node (lf 9224480056519836713138) (lf 792723704303091732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 95668450885678) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 1144008871808335916) (lf 101717107957911) (lf 101717107957911)) (node (lf 16778936522) (lf 1130533262801600592) (lf 16778936522) (lf 16778936522)) (node (lf 2056427) (lf 7674737329858134196246) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 1144046255204073539) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 936845488643768328) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 1044925280483475492) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 1135017065582231568) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 9298240007367613317292) (lf 1153011673955860492) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3490125) (lf 129754184122456) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 131952334995472) (lf 9003056057440805912656) (lf 11208351879)) (node (lf 131953275011240) (lf 7379481348182792060968) (lf 131953275011240) (lf 131953275011240)) (node (lf 1712329) (lf 137999850078246) (lf 1712329) (lf 1712329)) (node (lf 2007269) (lf 8707691946493453205524) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1135006070465912884) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7527082325669036064814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902398014) (lf 7674593222366639472676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6641602578041397330052) (lf 783718697226534928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 9371909859828724056118) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960214593576) (lf 7674728314962298044424) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309863) (lf 882802295128490022) (lf 3309863) (lf 3309863))) (node (node (lf 7181017131) (lf 900812289282998300) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 1130494775330652172) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194287) (lf 1153022669072302092) (lf 16175194287) (lf 16175194287)) (node (lf 3228003) (lf 9076680890955053170744) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1153055657374416952) (lf 1335431)) (node (lf 103915728511141) (lf 918829986595848220) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1130493676355878932) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 738668410120208398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1006739467) (lf 112155286855708) (lf 1153056760375722092) (lf 1006739467)) (node (lf 101716973740181) (lf 8855337967672552390696) (lf 101716973740181) (lf 101716973740181)) (node (lf 16376168596) (lf 1130512370469748792) (lf 16376168596) (lf 16376168596)) (node (lf 16577781943) (lf 7305649325995941199894) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825393685) (lf 138546787147840) (lf 3825393685) (lf 3825393685)) (node (lf 516147) (lf 9371864819434403758126) (lf 516147) (lf 516147)) (node (lf 7315693605) (lf 6124994647185017716744) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 828752497295687716) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 95661806960656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369576645) (lf 8855355999663247949896) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 140746615881736) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 9076861025044543668262) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 140750642413636) (lf 4630683653)) (node (lf 61026049810471) (lf 1080963973643681820) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027697860) (lf 1130504671606538262) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9445818464107210014928) (lf 1107963581578280974) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 112159649513604) (lf 918826688060915747) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 189121973370952) (lf 1130538759554515012) (lf 189121973370952) (lf 189121973370952)) (node (lf 140753999134952) (lf 1107982275423682582) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10478164998020038606868) (lf 963882476215304259) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 7896107282434980642868) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 1153011673687425032) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 7674737337554715590692) (lf 3162383) (lf 3162383))) (node (node (lf 97318121824421) (lf 963870381587218448) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430036103) (lf 9372026971011221946454) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823917) (lf 792716007184711692) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211591) (lf 108863463030854) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 98960543219728) (lf 9076843028238220197958) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1135019264605519900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1130517866685792292) (lf 1712209) (lf 1712209)) (node (lf 1675407238955417700) (lf 7674584206371291693076) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 9371846803936382615596) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 140754334384208) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 9076734915458884042774) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 24741763391493) (lf 94560953008144) (lf 24741763391493) (lf 24741763391493)) (node (lf 8523358271) (lf 1135007169977516086) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 1098975075229401096) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 1107975676206186532) (lf 3473693) (lf 3473693))) (node (node (lf 101716705222793) (lf 1135019264605519888) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 882802293383659532) (lf 69826572574823) (lf 69826572574823)) (node (lf 3244369) (lf 1062977067220303976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 139648916504592) (lf 1062977062656868440) (lf 13356032135)) (node (lf 12282405043) (lf 7379508369780556333096) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 1130537658029604902) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 1153029266679037972) (lf 16980549813) (lf 16980549813))) (node (node (lf 945853788350218387) (lf 918834384642531382) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825655861) (lf 819750793988456494) (lf 3825655861) (lf 3825655861)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 9002758795676143108132) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 918826688060915728) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 918844280247222336) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 9076680864566774104072) (lf 15638257833) (lf 15638257833)) (node (lf 3375405) (lf 140749300875302) (lf 3375405) (lf 3375405))) (node (node (lf 15772000427) (lf 1134999473395925020) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1130512367516958732) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 8707800028486463782924) (lf 17114718439) (lf 17114718439)) (node (lf 3211625) (lf 1153030368606601272) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p32629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135a8f4d1e90ef148561bf83969e9f3d3c909c5490761484602580bea41f20d43d991b6a36b46d43bc520d8d22143a905c05f23c9482617182e9067547de8fb8f4ca40f0fcc2c7482f8f4220ba3fac8350fea13d2902c155033d1c9639287b8a3ef3d2c09791f6a4071efc8ab40a38096028c10c80bca40304947a551ff829a01748adc54f22b547f62c985d085bb0b740cf51fb894247e615f811aa3ef3d5478e51f586fe47ce01a8396a3c7478c7a94f558d7a3d528f8c035236d47be0a6854f0592062a8f6c14d0aa2062a894c559225147ae3e291cf031147a63d087c722ad479e0928ea0a3cb0e042a684a30765478e3588f54a3c3094c89151df9e12094c0ce51dd83be02628edc64b0d1d47660a6860904ea3d5411e818d05921acc7a951aba3561de28ebc22504320cea8eac12b1cbd474e08783b2a3a343bc3df51af906a46ba8e7c7ef0eed46f63e291bd0ad947368b887b0a3971fbc3bb8805031a47262b691c7847a182413a51c58a0e181a8e1c229087a03028e0c5130ae546fe8dc8572a37b1fbc40251bb876246e689f87fca36f0dfc2908396a36b1e843e383b0a36704bc7a543af87020eba8d8c485096d193632685350a1d46be3d98396a2cb012c8b251ad859246528d5c7a1100e15ba8d4c033005e372a8d3c54d09520eca8d2c04b0046028c8af833a8e6f1fbc39b51a380de025a17ac56100e60f0a179c2f3065e0bd28d0c04322dd44d60a59134a32b05348ca519f808e46760398096a337053416181ad0316453c2ba51998ee6465e4158742a32b1514033818a857b05c408482b9857a0ca415c5193876e12ca876c07f21d943de1b790f6a323010c048801b0181463e0a9804d02ed463620984568baf03cc08545d38bae13e42e9518b865a0c9c3868706a3131b3426c80b1086216bc1099187907e1e0e40f8782a30b150c2b951838a7205f28c0c2eb05be07a28bfc49309ad45f605080bc83430da41b681a0a2f70d9c176517989ee13e430351778a6210f42eb474f8e9e10bc3d787d8a2eb41b4834860b20d542d612386cf216945ce3d08806a2e320cc3de83b082cf052c01c820d02cd45be05080c0a2db436419d865505153f3e7e68fcf0c163f2a8b5c563034145a6167916790961e5e4188796a2cb028405f5163890e195a8b0c7bf104720d4411515f853e042a8aec15703fa00aa8a6c05f2299456e161818aa2b3007c28751578aa20ec61c083b08dff095437f8606a2ab0e0403583b28ed31da4413c815104d454e0aa855f0a1d45463f98732a29f1fcc3fe514d87020ec404587bd10661cca8a5c3eb07a22f7a619ccab052230ca858c6cd2161452628786d50ca6135a8a3c3250f46211c3cd5145829643ac0b55143868a1b721cac37f072945061c083aca27f20cc3de513d85862a2a89dc14b02cd1b7636686dca27301bc04946db8d9a1b6a327c6d50c9d44de1bf851707ba0e52327c64f09ad44d61488519007a05a2899c51707c215ca898c67f0dd903161b887068187030c00980c4a23b0e6c220466d86ba4472262c67d0cda143a218c34f0b5e1b82217c42f098a10c2897c4d90b5242c2377c4190dae17e438383310b39002e36886ed0dde1934297850e800b002c00284230169026e0a980470a6e0aac0ec817a8133026c00880988e4701bc04c4721801e1c8c390512d8da61a44382475590621d52895c36f0e1144a60aa82db039e067a893c51902cd449624884d6a24705542ac81cb0339443600480012219448633d86c4a23f09fc177511d868a0de288dc8330ff94466079811a8e131b4c3845117890a135a414d1130ae5203e419880e8e4b1c944145115888e12bc26b51138ece1ffa888c53900aa0e9a85cc7ef0f711db631d90b88ecf20d43b347298e521db2887c24f04960cea886c5170ae6442e8738396a21320543f35107882611cc22051058896112413051038da606842af85630e1144062b1819ea1ff05540d050fd83f6099c13050fb81ba098287cc0dd03f6098287bc6d30c0a1c1a87ac1550aca0682879c47d08811cee415873a901720ac40550f18da21bba877c8350f6543b62b2819e8f0320ec3c047e38fe21f8a875c7b90fde1daa3f2c7b3106a1f923c7c78f10621d72381c6d30e0543a62b990e78f6620d43ff50e58b26173a422c8450c2520f63c788311079438e0fd825ca1c3125426b50df86fa210286ec0a90b3e435a422c845108e206240ec6130e571cac40e50c9869a432286dc33504c943660ab81590675435e0fd8236a1ab1dbc41987b0a1771b3485d50bd86b642f2869c7a50eb720ec3ad474d8fc20dd2396c72d0e9943461a2834115b9433e3d2878d90761e32866c38b071a135a40dc81b0c2d432e08086590939432626e85ab0dc1431e13f90c2a18b0d141a18a56a18707ec1a9833aa18304e426e813e8fc320e43d247318e621f8425550bf86ba0d6c58050bd84f60b3a85dc4dd0dbd42e60f08274a16f1d943f9c8330edd1eb642883750e5f1cbc3d6471f8e3e1fcc27a50b58df221343c4c81f0f111e1e4238786a167121424e50b18c261b8440dc81b107320ec41c50af908e2112856c0a9046d42ae1a98232a1530de4853c845108e1e8a852c35d0ec30d0c09c8379015a1eac0a0837d8e5a1d821bdc75b10761d2218cc37d06320dea851c30306b60dea850c41908a9) (ReplayFast.packedGroup 6 0x490c7a581211cbe015c03387b300e601148f98f08a50f182c2b6527387c20e5a935cf0923ba015a934c04907ea025a930c09f0195486e01f8396a403042c01180bca3f7150469c91aca3b3164c2e651d380e248023d9c057053e15a47a58f0923a63a8403787b31cbe04b478e81df01320244885c04908091ece14f910b23a63a840798057008a01bc14f8f3f1e960f543d9911b23ab068c048511b8a8647ec88d9184a3a70a7c79f8f4b07aa150c1c080570ad2129409091d30766397c0d187c50fde0264402840523aa49ac2b651d59e96474c0d18f09053e3cfc2a1838107aa12941d987c50fde1ddc0938f1d23b21eca8e9c29f1e7e3d2c1ea87b302421ef472f910b8a2a145c8ea50c78a62486a3dec14d0a860e048c287fd10661dbc3de91d30315372e1b390c68f670a7c79f80571dee01c43d983c507963cbc0249283012d1ece77b87b300ae397c022807124c120d607992688f67015c77b8071053e49cc0e6910b0f7e20d43d992311b9600dc1cb8f2f234f0124048510b80ae49b47a981cd00e20a7c79f854307020ecc8d384a11d420b6c885528383923c22939cf1d025a3d2a936c071039a0b723bcc7a10ef148b60d6922ca3f705341c0876f0f7a062c8fd83b2a4d30bac08d52619e1248060e48090a3e7077c04851e78826110a8dac049236701b404951afa29e15c2850c593214146a62a191b4a217015c880c11b002a02427a8c03f235e44ca7a7c1ad22b634e68a7857298bf055417591008e8746ec2b8424fa37215c202bc29f1a72015c0d181b71e3a093c02f92611e7d093e02b81a31a720a7c0db8f1d035e3bdc12791e71e95093e14f8d3900ae06bc77b8155036e3c740d18f3f0702150c1ec824f09420ecc3e0882b0e863d2c09280831d420b6c03d814303323874403c23d019d093e14f8d391e7e0f6402b81af1dee05540db8f1d03463c2490082db00f606647a787c110561d0c784829f1a72015c0d78ef7034601ec0aa81b71e3a0b6c0cc82511c3a093c11e8c5f0236008c00a80f9019e037c9428dca85ab104c22a419f82aa067c0ce82d5221d0b760aa82dc80af34e414f805707da3d2a02bc29f1ea23bdc2a2805709423d2c69c92831cbe442c797880710061f9e40a87e7097d442e14f837f0a2e00d488591329ea33d448d98f4b1e1234e40e391e6872f0dfc28b83969ea3015c2508f4b1a720a7c79f83810a86017c1d987bf0f8a20d43f787b3100a49747a8812b1cbe0a7c24b91f31e5d201e14f926b0ae5015e7a58f091a720a7c8d9920100ae3d4c2a091a924d201f48af91191dee0afc0a6805d03161de43d0880724d949a68d4829f00ae3d4c2a08f4b1a723cfc02f91e50f8a1fbc402913324ba47569348f2ea35334e48ea8f4aa2bf071c92f4057a40246cc7848d3918be0b7c9418e5f01e6446400d801100ae01f403a81451e7e387493991a922be4a168eb80bca5073d2c0958d38a503434c1b952638702498a8bbc22922ed49fe1148276a4fb05341208188a35f1ffc1bf8517235d49ee22784d6a3e7145c8f95279829a062a916c14d0a8a48b293bc25322d547ae0a69213048247aa8d4cdcb235249d606f808aa2d701ec0aa82eb22d53d3e1298f4ea4e71ce43d087c7053e49c62a183b0a3cf497c8f3526f89ce15c2936d1330ae63cbc935c51524d3125c7a8525f82aa497a933c0d70055499621e85cca4c712941d9526180ba49840aa8ef6a1db055417590eca4c3017402d8ef71d42497e16d90eca4bb14548c252578a8646ea16ec56305b945ce2ca84d6a2570dfc01a910a9eab1ce48b985709e9b1814895429f9e9a3d5414f5253871201f425883c2853f3c7414f91b300e63d2c0969253008a397a417c1ab00ba20ba14fcf4d1e7e0e0492e8057053e34e403780711d423bdc2a8925f1e3a1ad435d8f4b1ea63d4425282c924ad497e14f8d3924be3d2a92bc64b0d1e495c416429f9e7e0a7c1eb8f4aa4bf497403781271d41202641a8808a4bb3cfc14f83c51e9a3d2c1eb83c91a723cbc0248f0903c6025292dc41309ad49660248096a4af20543e183b4a4ab20cc39f48139056204a929c29f24a30f14049524f808a025a40bc5e50ef21e8440b523f8092024a3cdc8470f360c92900cea1240234e28f1c5850a1d0a7e7a691e31eaa48fa12ac317053e0a9c13a8255049a0cea91ad235242548fe78e91b300de48fa926c1a3013146ce78e91b31a71491e1cd80bea48b13941d8521d9e96491c04951f780d603cc90e811aa3c747dc69c8f4d23c63d54922524b82aa43b2922c3fb1e964914924c045012549169228f1ca4873c7491fd2431d4120be2a7915b0c961a3c4178778a3c747dc69c8f4d1eaa3c748f1858d247d48e604f9238a3c73cfc78e8f4b24963bdc9248f1d1e96068c8f1922780d6489a925cf4b03a2492604b9247808a49160968e5ea3d347a48ad5243824e3d2a91ec121247949060f28098a47f3d2c096923d9cbe48ee0228090a47348d48f25237876248d60659233a32e1f02901c7b3106a01ac901523180860242917c043012513b627684e5245b0b040c5522b8286115c914c4d10965486e1c3804f2435489e8f291cf22b548962098458a2b705348ad52238b2216c2910c2512245487e1c082c9234e47b48e7d1cf0f89487615f91e923d9486e21e83a6a43310dc26b5217895a)) (q (ReplayFast.packedGroup 6 0x4a3e62e84d6a5130b041618eac816b02d404c528380ca473c9358c5f0ab2067411e80cf0e82465c87787c1076213942a68f3b1baa108c1ca526b80ca37047798e5d013e0324922c741232e43bc3e09245072948f629386190b1d02d605a81d103c644e40d1806f002a046c15f923d108e010c02480571e0e472c70992531cba46344e8523d80de02d442391390092432402b522181c2370a05ac0b501311dbe3b780c8a39f01949108f1c816b44e40218049005a005403780570346046c15f91cf016a388470d8db11c3246243d887f31e96384c8c1c1c91c2902d68e7805700de44e402480430346005408d82bf2306011405a91cb24a6463491e525381c2370c0e48dc0a47b068c03782bf2306472c03289d11cba07247868543076248863e091970192027c6e14e5d9b82108c77940b5805a3d0c6e48f2d1cba038404f842323121ed439d80b5020a26bc187867b0579473e02b806f2272012402181a3002a046c15f918306d200b41e18ea11e9e477c29e84590826473c7108db11c4a386430791892437439c8f451cf80de068c15f9183239e03846e78dc11ba2371c03192790c1e453c8f451cf80de068c15f918313a2473c18991d59e32108c6e251cf85f20bbc13f89af061227128c1d1d52436038404f91cf23063d0c1ee8f2ca39f0f0c7a7853d239e018c93c921f8ee648768cb80c8a437373c1ee8dc6a4270f9c1ed8f32a41743bc90a47279dde1c9c8e58e5724030afc88c47278e460e0470a8eef1b86053478e91cb013e00dc3e382bf0e4e03bc08d51ed81e600ac8f5c41b08b147a628b8570a3bf15741e151d59c420f7470c51cf9df60f7477951cb9e3a473c7a5519ba33206128c4c423226d460e1e883c71e65458e77c91e91ebd455e01b8423072544d629883a6a26304b4731512f825a395a894cf41025a3972893c4d108ad444662f8e28a1d3108c01d851721d244da85ed0bd1e820f447ab510b9e1a06b4777510384a643d62af819ca19343247a083c71e6143261ed83cf1e5942f61f383cf1e853d3e2b283c2908f155c1e1419f838e067a41dc545233520ce366912e9063012c900482f8a8a3d3a416c54923d520ae1a79188903f0554881429f870e0a7a40ac04323e51fee1ea925c8ff30b0c41744ed80ce13b2326c3870c991fde035921e8dff189c37f47f18296449a218c6cd08611fbe3689130827f04e409f46e38d9a1b8a0b2c14b02c905ae0a5816a82d3052c0b441418272050209dc139027504f609c813c87230dfc1c8439386fe0e4a1ccc37f07311fb617d90bc831b05340c64185829a06121d9c381076506260a68188830f05340c346f58d9e1bd237dc6cf0df51bde36786f68faf1b3486446df8d9a1b7a1dac38107691b8636686e08df31b3c37c47af87c2486a3b1c7af0ec51e863f887d68eaf1fc43ab47278f421c9a39ec7a10e791ce63d0873888231fbc20847c58fde1f123a2c7ef0e891f5640f87d48f97207c3e5477d903e1df23a5c81f0e951f2641887c88ef720c43bd471d90761c723e8c83b0fa11e76423879c8f27211c3c947eb902a20b23efc82b0fbd003e419800e89eb1fec27a47e98ff213d23e6c7f709e9133e3f684ce8f3f1fac267479d8fd2133a208c7cd08210c963cf83248e3b1e74192400f8e3a003a393c727001d42ee03292129ea701bc9184f4b80d647b217ac38905e93cfe1eb920a834305540d04f2f82a6460a28fc6d522c5059e28f81669e3b01ac8ab4f09836644d232bc6d50cad081e0ab82068e031b4c38047058da61c12383c6d30e0d06760aa819c833705540cd417d82a605f20bdc15302f505e60a98178833305540cc459d8dae1672376c6d10dd91bae36886ea8dd31b4437443c387120f0a145c159051505de0a981768de31b443784ef786a242ea1d3c387074d317e03d8c5e9d4315849294e5f80f644a270ec0772441031636980c4906b01fc87a47b9870e44423d9c5451ea11c8e032806b1c250a7e21d83a683170cd419882ee80af015c750806f0f66024414f87230316015c2b4910a8f67062c79f87b300d63bdc9418056875b150c1c091bf07591c8e02b8ea103163cfc3d9806b1dee1c8c784473f890a12ca391c1c90e45062e02b8ea100de0e240c5928b1e3a1ee47a5812d1cbe03cc0aa80450056027414f83f51e5e145c1e28565076e106c41a8f530286150470e845923be15cc3fe88330e7e472c068823d2511472e14f80571d42062c9458f1d0f723d2c0968e5f00de0edc41a8f530a820f141fa8f2f0aca0e240798155008a00ac20d814308b2477c88647b980ae3a849458f1d00de48723b7d2550f61062e77b818b1e12068c02b926b07ea3cbc1e28ea1247a475472f928f053e145c2a2814d2436472c3dc418b853e015c93583f51e5e3d2c77b854522661ff4419876f053e15140a68ea1247a062c947c14300c63872935d28f24d63c72947cea11e960a7c77b854500ae01bc0d68093009201147978e5f1ea30f847a8528d89ce1792945c1cd24bd4a26941819ca3bf055402b8ea100de068c8ef52438a8a053469c818aa3ab015c750806f008a475291ec05707ea3cbc7a583c5076e0a7c2a282bf00ae3a84037811b002a03cc72f91d51ea13a867509242847701c40aa81c904a2067211ac235065608ea750cf4b00ae4a240e68071247a3a82944cea11dee) (ReplayFast.packedGroup 6 0x44348fc402383be068c05a805700463a5c74d84950dfb0f1474f8f1d227e1ff48e592891d4a3a8c3fd8eab0d563aba24acea51d2e151403181df1872068c1e283f51d464a6474e856123f23d4415f8e4524de029622784d70ca61aa437e84950d91008e05a80a50046101272ac5430762145c8df47b38a2e15ca077c03f2429008e05280ef03be02d4046808f03460f143d98c631e863bec7908f5700ca489c78e882d2192472c7b487c71eca0afc2ad87790236062401180f901f608f48c684d70182166413691d706e2181a3d9c1df011a023c0d183c500ae1ecc78d8ef10a863c748e5913f057e1ff408d80232386395479147b383460f143d98ef51df201942a183b1227e1ff43fd857723823bfc3048efd22ee1b9478047b3811a023c0d183c500ae43243d98f411e3a472c89f82bf0ffa046c01191c31eb2395628986110ae11ece04681a3078a1ecc15f8e5502351ece031924324f21ecc28a87770fe61f143fe8f1d0aee3d1c30491770dca3d2272ac08f03460f1401180f923861ecc1618e551e3a44fc3fe91c10ff63dbc7b686ab1ee1395662e814525091ece031924324f2144c3bb8f450f8a3c72052c0ef03be02d4046808f03460f141fa80a51de23c8478c80630a2e040c079811b055f0afc92141039e42151495840a58712068c02b810318c63bec7ab8f3300c604b473180f30216028c08d814504fe0cec15f912923ae0abc05280c309c63d9c22c841f0c4e14841c882730f6208f495b41038206315477c8ef3025a145c72a80f30216028c08d8145051a09fc19d91d7055e030c77f841f07221edc87788270ffe198c27791328207018c2a281031e62145c8fc82bf023615cc01180f30ffe399c73090ef007e44da081c54500c604b408191f90f6644ca081c1032402396a894c02b02b24a12733c41f084203041148f588f670afc3fe811b0fe603cc07d8189183e090493d8e668207490c08185151e71040e2a2924324f2144428987f31e6a1ff411485770c12183c79b8f3d0b261b942e740ef83be02d404681a3078a015c081921d24a61ecc89480ef1dea4a7c77940ef829a484c077837f1e5944a66e48dc11b8e3c7428b913f0ffa4612077c09f00c643249098f2d007603ba3d9c3c503464874046921f025a1ecc6e48dc123ee36da3d9c0e1013e44a477a80650a861ecc1d8512980c6484c89480f302360afc9218515092e3d1a929cf1b1de2484c6e2521f9e823be49098dcca43b3d0c77d8dcf2427018c04f80e11e3a1ece90e87c08207077c05a808d03460f1402b83f5257e0014079811b057e068c90f810301c2484c929410382063bec6e78063013e00ec0648741232e43bc3b9839509ca49e2081d29d25423702002c005259a3bc479087b31cb100161bf8ef91cc237347ab814d00c600dc070809f23121ec43da800f0e76040c00252cd825a39546db8e6321d3151487452bf9e323cc40968e5b01e64a9608d82bf21794a8603191f8a43f3974211921380c6373c8fcc517248542f67998ef31b8e018c2a2927901c2027c90f40efa3121ec43f9800f24f203bc8fc40b580ae02d485e921300e23d3c9508e111c36460c04b80490086011470c8db1254a4b3471052a580d24a92950d213257e4a82966d2c10d76127a960d2c11cb2048478f52cb9d3e3a746de8065013e108c922d24501954a869508098a593396c0908f30a543015c05a90bd24264a840e681c9259a3c0a07fc10701fd4b1628a8572a31300ec8c452a180e23d3c96280970092010c95052c583923a628edc6b51c520b248ed5213a42642f405a92c50132068c0f292c91d324b2c77892cd824e3c2a965d2b31e054b269498f06a58b4ae4909d2131c2a484c71080b5217a015c04c8e111c264b1470d81a303be4acc70b52c580ce01cc17a91df1c523894307883b23ba385a909c099242642f405a92c51d3207a40d18f0d1e0e3bbc78e87f7227e3c543fe86af1e261fec78552c5a42642f405a92c903be42f405a8057258a4b2c02180930036463405f52cb81c2068c9298dc925663712964c1df0346015c74f8ea51d2e3a6c78e8543239644fc3fe92c901c236f48c291c10a2e3a9c8638e9ca5930c0c4e25213a4260262963cf0b094e3c52909c073078614f48ef90bd016a015c0d1926f258e01cc8ef83c30a7a068c937806105ea0bcc917809300924b2407092531b9e371c6ea92131b894b264e9810f13754b1e0ef80730126010c91092c593a6043c4dd92c386d20522960c11f024e3982937cea51d2e3aa403182410c1e06243b987f310261ff493785e4a57f074404c52bd80924abe29583a6a337466c06750c98a8a15447a150bd80ae432485e92b9255d4aee0938f40a573078c04c52b78fe60612864d0c9256b01240398092a5670b048e552b19e3239647908f511e3d4abe78583cf1e0d4ab60e8807101294aae14280fea217442c78152a98936134422052a788261102952c03b2312150c8e652a3839201c488152a19b7a3a9474f8e9d253f150c032803b239a462294ec03b231211ac94dc7df0f694a667528e9b1d3a3ab474b851700c620ba909c517105d43268648073108e484c79883dd1ead4a5e1d38535093915de2bb84e50ae91c866de84a51b9913ae0a682c1245a06b4921877109d61c8294acf1f1eae06b477c529380e6211a948c417014d))) (q (q (ReplayFast.packedGroup 6 0x396605a84011e6215a40408e591d3a3976252876f824e1dba72ccf530c3e371a714c2292321388e11e8270844f02d400283fb0046089c7a98e9f25763c6c710c6bd09c5201e05e80bf04520956209843e844f02d400283fb08023cb41e280571b9200ec0318f18800b089c70f8227000a008c05a805704aa101230fc09f01910b5e304827684ab0f140248ef91eae3d0486480631e3a09543e0913f23e6465c3fe801b05ae3d648e18dcd01c2027c065823d048209d430f8f5a8ef7189c13a42559df23c7489f87fd00c63d5c94a8f1f0ae6458c28a8f610d563d72113c005004602d41e28057080a01241138e131c42386c86487230dfe384425283b30f8e44fc3bc87fd05ae388c9168e17181a0484706845b0c3e09d411e818d057e0952113c0b5000a10140248023078a015c1138efb1dea01942a183b1227e1ff416b8efd0dfe3a5c3bd80e11b8208a421e91908ef73bd425280230102260409381b90ef61e9c18c89c88dff01bc0484227816a001420280490046020402b90c9044e0be437f8f4323e6006c0378ea5094a1dbc07092471b9d1dbe4c089c9037a1dec3d383188dff012405a91f3003601bc1e280570dfe0384403876f1e3a129440ac7e70f85201e74f88151e3a144c30891bc8dff018c1e280570dfe3c743e091970fbe201c23748159b7a470c75346ff878a3a7c37f876fa48e372237fc057013e1bfc22d918d08ae138c4ed85990e361c5c2138f450a62173237fc063021e032492a91970fb61dcc23791c70319089e00280b5080a012401182271e4202440378efe844f02d400284050092008c048806f078a089c78d8e9b1e3a129437ec7c32212093216bc5130c2215b2126c3c5097d089e1e281ad1c521bf2081d0a70df1001601180b5078a015c03983f5000a384c77d92311b8203847798dc11cba4a72002c0b507ea01cc01183c500ae00147108e1f1c32151428b81031c2e20546d8918921de1ffc2b686090c1e18447128e2b1c4615742c986ff044e3ce47064227981a47cc13a8277002a0934113833b05ae048470842d785ae046a081c545035a44cc3ff90ef231248c46d8400f80ce48b2002c0b507ea01cc011805700c600140078f571e6220546e680e10929003e05a8073078a015c0818e591e7201cc40a8063029a1dbc7528e63001e373a3b7c0630a8a1dbc0708dbd1e4b04846db476f9e46145c3b74f238f5e3c9a403c609100e09d272cc0731e7201cc40a80631e52151428b8e5901c202446db80150f5e046c3d890ef057e1fcc3ff91c90319396628b8815092a36dc3d7876f8f6243bc92a87ff2392033a24ac09f0ede4622081c0b507ea01cc1e280571e66125403988151b8e038403988151b8e027c2a280630122005408d82bf019249548cb87fd0ee6063411e82411e6e09d4304861f0ada144c79a4005800a018c05a83f500e6008c1e28057252a040c72c92311e513c66070809f1e453966031814d035a024402180451b8a396478c800f1d353c6628b8545035a396401f87af0f6a43bc39d87ff0ada18247a98dc523aa09dc070809f041202da007c03f013e108c00741039e6606b478c4005816a0fd403983c500ae001440a81031eae3cc48748dcc820701cc40a8063029a040c24a8f471d4a373c04f803b0846003c79c8e62801f0dfc078800f1e493d1e039854522663d443ff90ef23123ce46db4495892a3ce602291f2892b4b2474e410380e620540318103092a3ca66e780e1013e00ec791c4231e463c963d883929e47495406444958a8a145c8998f5124861ffc15f90ef22323c9a081c073102a4a9400a91f2800b018c05a83f500460f1402b80051eae3c7c7918f310a8a0b0428b8ea30ae61ffc87791891ea63732002c057016a0f141fa8023000a3c9403980630122011408184951dff049c75244958a8a12548a78efe9e4f46246db4f25800a4a640938f191e523c8472dc51723f500160398091002a010c022811b057e001485e44958a8a040c9168e9d1ea23912011c0b50b1a008a046c12d1c19008e0118f0d004607a405a808d03460f1472d8eef1e0e1fdc24a4e5b83460f141fa8eef1e0a145c8fd84959e2a1acc78b408d8046023405a40a59e2a3c4c3558f16811b02340d183c5014a125470a47279d5615da24ace991dde018c2a28f071e3a20b4393913f1e221ff42bb85732382182428885150a2e3c3c78b8f131e0a164c3729264814b02340d183c507ea02947088e131c3e38642a28494814b068c7778f0b1e0a151403185171ea2490c15f8e992232395a011c023014a077c79081271ead029601181df034602d41e280a51c26385c0338545245a0b043bb87c524860f1428b8e1907ea387c9318e1a814b008c05a80a51cb5093e1d8860f049d396e0ef8ef1024e3be2052ce5b1e4e077c78c851718b2151403081a3078a15cc92191fb0ffa0afc79487f3227e062478e82411e363c94081856101493c9e03081a3078a0b040938f23a3f23cc277fc5730a2a145c79c86ab1e79396e0ef81a3078a0fd47148f1b1e3e1fdc78e8f29227e1ff43fd8f270d563caa714c061245a1ddc3e28f1d2575008e05a80231c22384c71081df1c2e396c70d81a3078a387c7148eab8ffa398689f8f1c9c53489c71487fb1c4e1aac7154e5b8a8a02340d183c507ea387c70c84959ea23834079811b057e) (ReplayFast.packedGroup 6 0x6bc0c4446d8b861902066c2590abe43fa05ac25921e90296088802a811b486c8c4400786d20bc2002c005000e029470d8071011a384470f80b5012201140908e0c816b0734066408da516385c0388e1f23060232052c007000a01c405a83c500ae0294048802d0092010c70c8db1084638548818e250a92387c1c987b1227e450406784a322223842067c06924c503360938e16811b48ec04640a5800e460c0024007800a01c405a83c500ae02941fd81d10ab210040ce823d2462001c0709221012237246e3880f005a152485d87bf0f8243bc4098393242a11949464007800a02940e88071246215640ce823d016a10041fd83c500ae12540328007019a033c6e6809f084600ec92240cf80e207442ac819d047a48c40668065019e1c846de83af0f7e1f0487791970196000c8db8dd3024e1aec6e240cf80ca027c01d80cb2596465c25287c1075d033603280cd08da48cc1d74007892a019402b8005014a074403892310ab2067411e80b508020f1462f80cf23c2001c6e68f5f013e153491b400780ca139c0039283232e00ec3e091e51ba9139e0328dc724723cea24ac005014a02d41fd807108b6478478340cf816a02941fd845a819b3cc42528e9c814b033c06680650752001403880b5078a10140248f0d1e16150c1d887c3227e44243fe809103461fec05284a3097d089e3078f10819f03341d4800500e20724881845a819b015c1138005019e07340389231016a024402484050aca067491080cd1e1911be143851e819f089c7838227019e3c2a236ce9d1b8e018493040cd847a3c146e180cd2311033e0678227000a01c491d912f1e050b8e2688458819f02d4047800500e20fd41138f0b092a068c1c481551e1a3c1462b851705c6113c0678f150a823d448998e570ffe03cc87088231e26042c325828d0cc50b8e8f68f111cae14fc7a840cf8aca113c175916b0236181407d86a90daa135a066c7b124aa001e06780070199089e0028071016a072411391f3009210148af924b05b20522113c00500e2072402b822701c20b8c9188dcc85c7015c11380e105c6001402b80e100e207249188dbd024e3712171c00500e2072491d80b5078a015c7a9880f1b92373c6db853f0c1e1f6c114c7af0a2e008a113c0050392089c2368061045237047a0422988da01840038227000a01c40e4923b220602d41e2805704523ab47528e9f1d52158c1fa924b0fb614fc171819c88db001405a8057100e39747338227000a01c40e4910308b6001403881c9220602d41e2805707ea159492587db033a48c48e980451e461ec492a861f1ba2375429f82e385c60d9c11e85170392183c273856d08da1ffc21090ef0f5e11bc7328c1f1cd2475c40a4227800a01c40e49103016a0f1402b82271cc6001c030822908b63a9475485650fb6183c0ce823d09ce11b421192311b7908a60028071039202d41e280571ea61bfc0248045080a15940ce823d019a1d048778e58844f072403883c5044e384c7a08e450aca067411e82291ec1398e72e800500e20724881845b1cc6399e77f8f209cc700148e98045039201c49188565033a02d41fa9103078a015c2a087db08de145c3d890ef24aa1ffc30f856d0c1e374272ec005039201c405a83c500ae1bfc02484050aca067472e8807844e201c7094e5d83921bfc11e80cf0e8243bc02280491ea6396623791311e4111be791846e9c8b3c2c8818f5a9c4f14042e6480f80e2440c9188dd08fb700140388565016a0fd41e280571e0a07240ce846f01c248c46e3446f80e207248818f37047a183c23784e78a7e1f6c3ef880f10021794273856c9c273d041fd8f56900f01c41e28f0b0392440c9188f5b100e37326e0cf5f21da3a8a114c60f0a7e145c2b687ff0ffa43bc40791890bca37342c88f59045220563198276900f183c8c484230a39008e873856c800b001470a800500463bba24ace99024e3c0a011c0051e16001405a83c5092a015c01188071d3212941e288151e39201e7a99221239d12560028eef00ae02d401180051e0e0fec03983f5246248840318f051b861254786476f80e60242391c421226d147694d846c844f3d041fa8f30800b008c05a83c500ae00141fd8401044e384c70f8e1b1c321c8c2a8851d1c2212941d987c30fd6049c70b91db0d76389a28ecf530dfe36c4016842324060e4a113c0b5000a10041fd8023078a015c1138ef51df2147474b81271c423bc228ecf530dfe370401680e124d5089e05a800500460f1402b8063044e3c743df87c121de465c72c876f0c3e373402192310036399c05e8229072214747ac461f81c2187a3b7c057016a0f1472c8f1d0f821f7c8cb87bf21de018c2008ef30ede038472280450122006c4038dbd024e371435e8dd69c8b015c03180b5078a3c743df90ef0f82465c3ef8e5908023bcc3b780e11cc6391409092c10d7a39a23b7c057016a15a41e280810c3e3974022809100361dbc05f841f08d51dbe6de87210edd397605a8569078a020402b8e631cba3916722803f0726107c210919104523a9a731cf251cc53bce3e091970f7e43bc0318f530dfe00b402291b71de603846db8dd3072604b435d91d49de746dc30f8dd30d6e375a731cdbd22ae391272cc0b5078a015c78e87c322121f048cb806308023cc472c80e11b8e3d4c74e84a5097d)) (q (ReplayFast.packedGroup 6 0x387e095908685b300dc6d48123023a40641548e9482ef00dc6d481a319f606bc0db81b51f3e40647f38f6f02ee007403d8eeb023a3a540cfc2a9021505de0bb819f09ee05ec0bc829d042e443c19d82d9033105de10f82a502ed386e1f983a69c331af484f4e178aca0672709c217067538467758dbd806e36a427cc125210d081e6de822102f2463c27b84f9053a067c887801b0336081c16c833a9b7b0a946de4e0d872a439c2b84dd59cc23e7a01fc03f052205a26e9c4ef0cc5374629b817a9b9f0d4c86b4dcd8a5a05e26e4c7bb0e5205a201bc0371fcd371e73087649b8b125c84e4dbd845605da6d8c0470125203e02382348a3b149489d90eb2429139e2ac852d047748140ce817b1b9605e2114c53902f503c61988236806f00dc1e280f11f3e072404c403781e23e7c951909b00e208ec721822920c6019485d87bf0f8243bc8cb851d1c0e027c01b907b01c2032c11e9123212a4624823804923a500de84380f11f3e01c40e487c3208e139c74a851d1c0e00dc11d8e432546426c114906321761efc8779273242a425428885590806201e31d858e8f8701241ff80948a3b08ec72180f11f3e4a8c84d822920c642ec3df90ef039201c42738e950086025428e840307fe425484387af208d14760788f9f04764a8c114845a89d714e40bc422981e23e7c951909b039201c42738e9509d6381c021809507ea0fec1fc9047210e425483d853f0c1e08a2275c0f11f3e072427583f9013113ae0788f9f2546426c0e484e71d2a08ec721907b01c202641fa83fb208e421c84a87af0846183c28e40f1900e1f0c2738e9501e24254275806f1b8a411c01f880f08060fec83d90631e3a1efc87792150726144429284231ede381c023822102f113ae2758eea90530fec04c44eb89ce3a5416bc121210d03c6403908709ce3a5407881a91ede011c37f81211dd503c62a28807210e1f0c11d8e4300c6139c74a82d71ede011c41490191ea2411c29c81790442381c04f80370dfe3bac07884ea905308ec72184e71d2a1f0c40382d71ede15142b480630136427428a85730ffa1fcc0c4823d0482426c3bd86be85af1514031803d0a32204c3f8820905ae1ff43f98189047a09ba16bc2d70ae1204e2a28828900f1f0c2738e950346078c0ef81d5212a40647b785451e12444c403480f8132477480c87c309ce3a540d181e303aa42547b785451e12146441447c38f8641ec1e2823b1c86018c2738e95210e203c84a83d50a8a0f84831904700e6012404a81a303be075480c8f6f1e121d943f981890482112484d480f878a4ae23e1c3c501320f140f1909507a20f7483192b5208d139e27390868c3f0b0492144e7808a08ec721861f1dd601bc07984e720c601940498091078a068c0f181c903aa42547cf8f6f0a32446a390c76702d1139e03791d30dfe024c7cf81e3078a0fd4273461f808a474c7cf861f20c601cc04983c507ea0fec273c3f909ce425230fc04523a63e7c25285510c3e077c04c83c5019e1f0c884824d0131187e093901888f301cc1fd8094847701b430f81a30476469c823423b80da203c80c91f304763e7c40983c50c3e00b40238f6f0a4a06a46e490948477203c80c8813078a187c0d1806d1c3a08ec12890950a7a15940cc872120c60b6c7038eeb00d20ec43df90ef04ea462423c907a901f187c4078f6f00da187c0d18815808e0242409d24d0c3d203e0d981a5212a38747cf461f902a078c84a8dc7208e187c1ee83cb1b79187e6e39047102a07547b781e3212a204c0ef901903923e7c407861f008a41ec74a8f090eca39846d84dc7902a078c84a881303923e7c8da83c507ea418c75588069b7b36c483d481580da205474a8dbd212a38747cf8dc5208e00fc6e380471ede149404c83c51b930fec90a920320c5371e0368095078a203a6e2c049080202526e0c04923e536f64099087102a3a547a890471b6f01b48d3481580da48ea409c53d0a8a08ec7cf480f80da024404981e3039242547cf87210a8a381c40387ff0ffa43bc730918920c60fe483d47218086203c83d88131b6e1c840e481d51f3e3dbc2a28dbd208e0f7440a4dbd80da494428c854500da15c43fe8e6120c60fd404947219b6e203c83d88130142010c0368095078a36f47b785190e42411c1c383f5210e418c2a185710ffa44fc73080cf1f3e3bac0aa8251014a0662390cdbd1ede01b40218095078a36dc407907b10261c8440a8f9f0a7a08ea6dec06d008602541e28db7101e41ec0508221018205e427b839d0476411c3908f9e9b6f02840218db71ede088405e480f8142010c036880f034602546db8f6f044211c40604db780da010c0d991f32031203e0368043101e024a6d8c44b20c5205602085190ae21ffc8778767072a44ec20f82092341203e226909b0a7e010c1e283f920c6421c407913f1cc2033c7cf8eeb03923d4a407c06d0ffa203a409c60f2136427c7f382571026068c3bd48139fce01b4307909b25463e7c229906307a23c743e288050a8a010c407c091100f07543edcf6f0a3215ca390c5450122187e023804500863dbc74a8e07231202343dd860f0e52426c84f8fe71e12095c80c81df0ef5139e83d904709ce3f9c28b85450ae61ffc87791891c0e48c40ea8f6f0a9b010490a44e7835206b47f38f6f2032011c8f944958a8a) (q (ReplayFast.packedGroup 6 0x390c01b8da901c641ec270909e89f313e40cfce1f00a610dc0cf9086886f387c0658f9f006e36a40d381ab035e3dbc80c8f192129067e3a18e071c8600dc6d48437212a3c8c83d80e31e3e067a21bc7431c0e032c7cf80371b52390c1f68cfb033e038c7f3907b0876030c10482211ede00cc40987f0833f10dc70f8053006e36a472180590116049409780331dd640640cf8f6e99f7371470f4437806e36a439b8805086e42541f68e96886f1ccc89f87431c0e387c02980cb1f3e33ec2958f2320f63c7c78e90631c3610dc8bf47439c3e032c7cf8e43006e36a47229095035e151424b909d0a2a421c1f687429d2f032c7cf8545006e36a40d78e1f1b8a15ca722ce43006e36a406f802f1c3e014c0658f9f210e3a5c831855107ae45340d38e451edd3a5e2958e1f00a6386c2098e1f0a56014c70d80a3015211242214e698c4641ea708c0511e3136f6292854c8ca31944145423b8a72015411d43af80f60b6c902439780a214dc158817a8197032c7f342e18e6e20142bb41778f4a0dda065c0cb0146094c2af81a3033a01ec70840cb8146157c72180cb212a47840e5862500fe01ec8318eeb040e05dc399913f20c600dc6d48e4300b20ebc2529086840f00dc6d483c5079a39a42c740cb8146390c01b8da9019605dc1f583d920f6112483141778146094c2af80371b52016467d85751c0e05dc7b780330116038c83d86291b7a3bac03d90ff05ce0b848eb827282ef028c129855f006e36a467d81bf009a0674103807b2032048c77540cb806e36a472180591cb200dc6d48733227e028c129855f038e067403f906307b249c2051c0cb0146390a065cdbd1d39028e7549095072e3dbc28c80cb0146381c84d853f02ee00dc6d487439d2e15d2138c25104e115d6017805924e90e5e3a18733227e032c754909521363ccc2ba860f20f63cb41cb8e432176418a2bac7430e6e2014065909b1d52425429f81770ae93cb63a18733227e3aa484a909b0c1e3cb483d4f338e861cdc40280cb1d5242540bb909b006e36a402f90630aee183c1cb907a8e8736f477580371b523ccc02c87429e6736f477580cb006e36a40518e07005e05dc04580df0e850e5e1cb904707e23cca1cbc73521de032c01b8da90146381c0178ea9072e4252799cea9212a426c39b8805019614fc0bb87b908663ccc2b94f3583a60aac0bd4f339d52425467d8515224a4272796c0cb21363aa484a853f08960ec48314f29805e14fc072860f1eaa022a712d0e70729032e7549095006e032c6d440a39d52425401b8da90146032e1f6908681473aa484a80a31ede146484d853f02ee38940658e978e6e20142b94e25806e36a402d80591dd61d0e0a18e428197032c0bb80371b52022c754909501463dbc28c80cb213614fc0bb80371b521d0c83d860f01c615c472187ff0ece1f6e3f8816904120a344188f268e873aa484a80a31ede1464065874320c605dc01b8da91b7a3bac74b87db208e389402585d7051a372490a4e9789fe0e2401b8da919f601f4843812b025e3a5480c804b01e6042c01582a7854e05148d240a3806e36a40518e249b8b14546e240a39fce33ec11080a310620ab415082d9067605147754e6384821252065c74320c63aa484a909b006e36a467d8001005a000c019803500623dbc8238e950a721f6c83d8e6308a2390c7f382211d2e06fc7cf82410196466424a445188a245fa731c0371b52038c7968e428fb70fc414f419f81e6067a3a1c0371b52017c84d8ea9212a14fc0bb87db005a013c026804b208e3dbc74a85170e86426c7549095006e36a402f853f1cc63aa484a8fe70c12145c0bb80371b521ddc3b5803f0fe24064104827704e6071c11e84951f3d1f6e01b8da900be426c75490950a7e05dc7948e43105a42ec7cf87c5100a3f9c3ed909b1d52425429f8177044206fc0bc85110ae53ca601b8da91e5200cc7b78f2da2fa08847f34f2981423ca48238f2d20f610ec05f4f2d806e36a402f909b1d5242540bb824f0a2214647b78fe7044205e40e98e9f2031093e29f824e9e5300dc6d4805f21363aa484a853f239a028475490950a2e0e5420f80be9e4f3a5401b8da9023a3a72792cf6f0a4a4852791c52b07fa0a7e027829e8f3f1f543cf4f1f806e36a41f4908689cf07142734f1b88a2135a78cc1db0a5a3bfe154817a9deb0a4c77a4ef98a4a0e5277ac52302d13bce1488a7e9d53421c01b8da9025e386480c4ea58a923a92753c63b07fa163a752c02f01ca4532751c4150b39398673087329d3f00dc6d481231d3b050c7754e97806e36a4016803302f23dba734c52b208d399e2a5805d01c6090404582d7a2a206220bbd09b05ae05da732c63b04ed13e682380371b520f8c84342d785ae425401b8da909f23e7c0d38f6f00a2387e74a80371c3e36a2731c7c50761397604f8241019513e601b8da909f200dc6d48e5f1cb34064097908685af00440d180371b5206bc0db81b51f3e40647f38f6f00aa014402690471d2a381c1f28e5920c6017c16b8eeb05b6066411e82511c86027c06f92349cb300dc6d481b7203206bc7cf81a324be04747754177806e36a40bb90951c8a3dbc0d381b11f3e406472f84f989f23baa722c1a3006e36a467d852d02f60b647758e591f3e06ac72290189cb301ec2734e45806e36a41548e259d2a) (ReplayFast.packedGroup 6 0x486e2f980c48fb70d4c3ed82b4a42713740a0520f8bfe1a5c380520d882611cc221520b8282481e3b188430dc1480e23d84e2a4031c4434c8700a3fb11cc8fdc71109c547de2e590f0a3db17e428751e188ea479a8edc0af0281475e34b920c8bdb0dc406287050bda48328eac371029142f603881c90129194621a84d6863f14bc85e42d38a2e44ac8c242d185a60c7c16840f581ea194224ac05d092944c61fc9130a39f43bc6de51cd8a264a1a8e4c20707f64af48e3c413222d47160d691f8a38701bc88c51bf852e05a28dec39b081d46d6020920aa35f46bc0c44d399a7206228d3c4712319469621c85cc872b14941ca51918a4a01048c851a180da115a1cac041072920b6035882ca32346dc14b8dc8a2b30104292913aa1d700848ac4395872a43ac89d518f8b9a02ec2e7403f8a4a00fa8c1c517072942e61f890b8a2ef0fc48b8c4390f71451602691449dd70144775516380aa3baa8afc8270cc5455e35382f6a2a318bc2ac910ea28b14cc11781789dd7088c7754f358a6e3cd289bc52d0c76075c2c7513180860252897c1a70115066603d82db033144a679a817b05521272891c513035e15c2888c4dd06a21b8270bc07f1c2d3ca61f58519036a3ca2752c3d31d49443e293858ea13b14c402483ff213943fe1c48454a1eb27444b480b3131d43b611885d2842b014410a50e98ece1ffc2b750e18166261a7a1c5311e85435e02985d69e8710e47a150c980be0eca85ec59322a542e6298909ca13f15042b9509d88720e9a2eac5010ba9426e3bb87c5076942561618a7ca10f182c2b7501982d61dae80c876aa0f745141ca5063931e282c0578ad8a08f0124022849aa03342e41cc4817902e06227f3c3c522e13e7e1fa83f303d53dbe90787348fdf0d543f7423b8aca01fc11d4f6d816605027b4c38d071212d27b3c5310a5e12627b2c6a1023212da7afc35b05963d761bb8f5b8f2e1e9a7acc6d70b32135a7abc15702aa096a799c1090cf6127a158c113022e00aa10ac2b11e65084610a831d04213d5623a92249e8f0d3405681409e8b40b46c883cd20a13d0e30e91fc9e773e947d583e31aa13ce61a08e969dfb34f47b181af1df93cce29b817c84c71a64382425f84c60cc412f45f58e2617d47994f378e223cce1b787069e5b0dd4793d0a70ded066e2b1819a9e4b07d44154f1f8b5a2e8278cc41b014d3bae29981789a4b040469245038a064712759c4d90dc13aa603d81989d3f1b3c3668bae9d3b3a8422d4e9783ea084a371c5af09b21b8a218c4d908613a5638b87ee9cd3176437c474386be1bda255c743095520ce2f088329cb30c1c1ba4e4582da0aca721c5e10df1387e13f82b69c3719cc6e24e198e9a1b7a0c8c19105d9381e3f086e09bab13442214dc586ae1c5c37646238c4610aa3f1c34b0fc61b7a40dc1a71ef51b6e40d86da9b530d4426e859f0dc1351624284b49a4b196415b4d1f82020ae267dc4651065211642286f8907b041409f47e3907a0a6a3edc33504651ef624284988f4316bc53447898d1a1bda3a9c753085913e627c81308ea71f543af47438fc6213a311c7a1108113e63ad875289db127424c843780a644d2192c18f04b5016e02d832500d601a468f432580b635140338d2480b7016c02e805f1d65081e1fd9292833f14ac90340cb80823bd487591b6806f00dc7f340a38aa2062201bc037040e078480c8e9f019500de05180371edd033603b80cc806f3f9c10380371b52074c72c40a3806e36a484a832520c60f642a1805f0a3200cc0cf80cb014611348a683b120f61efc07287670fb6381a192c0cb08a6028a16cc54500ba125416c9278840f032c0518453040d0b6613d8361048e1e241924207806e36a416c8f6f0066028c065819f086e081c3b2913b04123f9c12b826e840f081c83144378146032c16c8f6f0a3242547f382570c4a09d2103c4370196028c01b8da908a6418c1ec90950146154c01b8da907a639a410342d98196028c01b8da905b20f14229906307b20f4c84a907b0aa614b4272c6230b1d0b6605180cb05b2114c83142d99c3e0b6484a80511e3213940a180ca886f028c06580b51ba90b66065843705b23a7221bc0cb09da3bac7938437006e36a405180cb016a3e7c02e819f00a203cc0bd8511223513b601b8da90146032c05a8f9f00ba067c08e8e9500a213b221bc0371b52028c06580b51f3e01740cf801100f201d48318eeb086e42541ec82d909db05ec28887bc89cb028c06580b51f3e3bac0cf92b3203110de06580751dd6004429682d902f5067e06580a3034602d40cf8f9e816b01dc05a419f806e36a40d581af2032386484a40cb806e36a40658f9f1c3e067c0d3843700a23dba0cfc4f9006e36a47218059033e411c01a874301161cdc40284e509da1ecc84a44ed806e36a4721805909f2067c82380350e86022c276873521de33ea272c4f9006e36a47218059033e411c01a874301161cd487784e5242933ee01b8da9006a1aec8db909c8e67151489944eda03213e401b8da91c8601640cf9047006a1d0c045873521de387c27680511e4913b627c80371b52390c02c819f208e00d43a1808b0e6a43bc70f84ed1b7a3dbc90a82b10a424272276c4f9006e36a47218059033e411c01a874301161ccc3f9873521de387c0658f9f0bae3bac27692148e87))))) (q (q (q (ReplayFast.packedGroup 6 0x14415a539d808a079a9cdc04321794e668699238a6bf4d7c132539781ba48dc20986051e9a4d1e22c934708e23a8268fc6591a3d4c3e1db930ea72b0e6c24d53938a5e173a9c8c7ad0df14e3e1008f1884bb055c0aa825ca71b106488b538b8a66173a9c4c68d0df54e1e2fe86030a1d029608a80a4a70b037491b938500f6096a958c6d525614e16130825b2707157c902534ba39e1ffa686d34b1a1a037c0718de2a70315a430b52358e121b4c91a537fa14e4df61a08378a6f71d54099531586d24c529bcc2b30a6e0ada3a7c74f01d94dde1b482eea6eb01f408d419186d20642944c27f25114dce96e8212a6e302a488e536f86be0de2166c361215e1e4c166879aa6db041c15b536b80da02428c3c04f22f93dee04181308c871f8477b426f8c8609bc31f45ef88ce03b2151c34f0546461c2f7484f86fa213a6a5c5890c8d350e0d98f7a9a67350c69981b31a954da6269849aa6cf3c747ff536586f603b29afd24b08b9206e9af8f0d1036356a9afd35f035e06d47775363901620020cbcf190c0600ac0cb8264a5af1b4490e80c50ab64b5a0dcc08303714d866b08f7f034e3c5a9afcd35035235029aec55f0c0d04f6057813ca6b70d448ed535986a2430222dc3b908b54d5e0418d2ea5a3122c349866b25a134be346810f1a5d4d5606e8264903b167c40e53538796360a9a8c45309714d3e13f82eca66b02a499a520b86a213749054e31824234726d9d2d9029134366868db301ca38c231bc6370c42116a9a6cbd9190a06dc648534b9a1a342c0708d56a69319ec15a5347882611729a2c58d01254d0e6428c6d03562f62988c06f2621372e6e58d4ea61742bc37a5167a2ce4c2a9a0ccaf19ea06cc635520f8ac601dc0ce45ed8bda37da073d1f106f6039a8f6d20f23da1c1a27cc35109f2430299fc2a106754cf63c98758a67735cc767812520254ce60ff92caa66f3e1c6a781b11e014cd61be91f0a667404c77381231b3d4c862b49320a66301bc08d47978f2e0b42997c1750fb544060379100a65b01c4902532b878a15ca994c67b0d91064608a8190a64f1a0c2ec86f4a64b1a6c90e528da51a210a991c0831ae54c862cf8616a63f020c6b0531d89be390a98dc59f08854c6673c812b20254c5e13481fb21f5498e1b690c28b7f16fc93150fb86da43ea98ac6a102320bc2989c15b03714c460368148a61f449c25a46259a9e18946e5cd3f035236920cac27f25de372c36a8194a61b0c0c1bb52bf82024afa985c10f0d1a0b42984c7690cc5207e1b8881ea60f1e943365305868a1b7a265c4cb0ded43ee2fb90faa6074a0409d42cd859a1bd20cac27f1b960d9c36b81948bdb037c6b945e7818a179c2f64f399e720d043c092f68407080c9655301883217e42ce52dba5b6476a96bd0cd0015207e40f92d70e114bfe1988238a5fb17cc38352fb8686476a97cc3b708b54bd62fb92f4a5ef1e941bc52f581ba3d52964c15925914bce2148feea59b181496652f18dae07fc19d52ef86a605d4976c679056902560368094a5d705d433c82b884df162413752d981b64b6291acf550826036c91a52e989ba1b82166c323047e0b32973c28121854b8e26e835125c604fa933c0d924cd4b960b681eca5c7437c77b52e1815a4a1496fcf3925bb1e0c3af52dba1a60de296cc0d50055207e8b5881f00ee475296bc0cd103e01ec0a452d58b1a1b1229dc5c90a754b4e19a832b05694b461418656a59f0d6c1bc47ab8eae1eaa966c36f0e1207ec06e923721fa317c13252cb88321672964c28100554b061a990c321b20a0c287528787364a1c24c5207869e13749039284a57f196415d472d8e5a1eaa95ec04f081d37360268dcca57701dc90252b7a1a60c6290dc70f24354ac6141833aa54b49ac15d50ff867643640ff850e9c270e2c87f429d86a60a7470946538ca6143a950c0e11bd94a7e1cd843ea53b0a7419d470986e21c22300c6010a1d4a6e080867b250517be2d785ee9d4707fc751529986b61d3294ad0b724f14a4e238911c90570d14218882b10860c84946c72f06f14a261b4833aa50f134421f4eb38b523aca942c4dd1e8d14ee1ce853aa5070e6c24f52758b1a1b22939c7d709ba437c7a3526f861a0c620cac50f0d3e0654177526b866a08e2932c235047207ec13a469f8d2a1a7c28745ef8162084a2f4c5e90bde143a003c27f000d07c60b681f0a4c70d4c134817503f608ca2f8c3b7097117ae2f585f10a1d466e031919a85a70f2c169526188064ab2891c5452245093e1e8824e811b0f7404651c587c2471272ac3cb1ca9390e1b28e42a39b14fc8e652538a2a427a8dfc523237d20f61a4883c8e6706b43994ea78a563a9a731c05d1cc51476020851c88230e0c2085213869a3db23c4c3630f1119d61aa8674a3e30d44909513180e644c277cc0411df145460e59150814701ac051419f8aae067a371c3e323e10a8e1a786e281eb0a8c07a44eb80aa13aa928c40125793d3e03f8f4e9e5f01547974f6d89b63db2926c4db06ee434c7b64d2586a213743ad8839027e349477b517b831e45ea3c4c4df0f11491e209847308b1491623f84e2a4730d041b951db89b6476a91bc36d01ba052291ac45509ae158425683c2a46719ec24e522d9802135a910c1192585487e23984e2864b0d9c192521d86e21c1233ac6750dd5) (ReplayFast.packedGroup 6 0x44c422254658d621ab435a85830a56161480b83072026127c7fc83c907c63ffc6b98073249d405e29586b10d6a160c29685810b0a2a5c80b946715220beca3254678b0a1ac435a85830a5a14ac3508f49052651968098ff9201f0f241f1900e9e9314ac2968f611e7a3d241f182071a7d405e2c28581152e0c2435886ad0d6a407a807cd731e563ffc14b8073249e39e2803c4291ae6402c7ff91311bed37d680b900f1fea0f6c1e483e30852401c7fd8d6f226237d2a31c32706523a847a782eca8c3161429585810b061ad43568b9717562abc044830d28c202646b45461897a1ef45de507da0fa3602a2fd45f1a7e06946b9545fa66e36047a783c91b1951762688498a8b71614a2cc58301313c3e0d88f0e9f4701043b5816b034a0a4c7d14f939e923e4c0d28ffea8af01041499018a0fb3cf40d88ff8a06b015c81a8fa1008240627d0c05720fa0a4c8054f71a0363dc40d28fa0a8ab3d3ca29c6a1249551468098f610362367aa26d44d289f04bc1f18ff8a89b36046b983c9024e36347508d30a8970f34091905d1d423b9aa24cf61211e404c020876b1de92aae25e8499090a2aaa53ac5ad14e9511e3b486609e933d241e48f3ca54b0d4c0b692a4a2e73d9c2e686d722e5511613d93c68b8f0d142d58e0726f9131620986d1098a031490e85c50b6e17fc2e35443831e4f92381c36f0e0517062e0941b8e2a4efa33ec5c50cfa1bc209ec4db02794f5e1a1941a85170d5c14551bf807a46fa06bc0d7271d0a2614493d6840717f410142d9835e0b6288dc06b223551061d080ff00552bfe1b18afea5030d0c940532f8a524cbaa1fc6a1096550f61af835d06b62c1aa1dcd7907ba3662a1cc497056550de1a68140a8370d34a0d5281a5020502a1ad0df086142b669291f1066a42b2a19c4d508b150c603e83c2a85f006c00880bca85b1594287542b836a069c7ca5429840a1672a13c4d10939509619783270569508e41a92211e9d508602e883aa83f206c1528c9117b206bc636541d89aa1152a0dc35115a903fe24480fea833021409a466f850619baa0bc3e5205550561a18140a827363c76d811d1d0150461a2936ea81f2f640928c3ca81b048c75e540b82463b6a9b6c17100a60ae2979c35f25194a7602a940aa49b0d3492641e782a6079a140c3a7002e143a07fc28101fd175627b85d48cdf19bc28f50ff8a5612627c2c66f26d93c861a990fe9df74bcc80241e782aa079a778d04f20d20f646c74d3b88522b6269bc34306820d1450942a5854a4a72699cd3b1de234dc0d481b51a653bc669d81b7035a34ca69bcd37035e3bc269dcd3b1df606940d88d329df73e140d38d6a9a773c8477d81ab1a75502e1a9804f00a64a92256c4ad1e3550260578a08a80f121488b844709694a361a2928d26095016268845ca80737446ac81291cdd4ef675e8d59023a39ba6e8cfab1aa204ac73546698cd23742974c45909ae121c9c3477fa426434c9be46ef8efe3a5a262c6ef0dd243c426283270bfe1c1a7b6c0b30b5a3db207cc0f902911dfe9de877e8f230d443ad883923e24ba40548790a803136c41e50e58a4e4392375c313031e062c19240f981f20cea32acec11ce604847ee42e586e24c94131811a81f30b9407c45ed8bda38da329c35b2761171e866865309ad0a2e2e386710dd503e607c865505151eb63d687889eff06bc7bf53ff815e4d948ed53fd86ae4eea9fdc1a91b214e261b19388a7f309047bf53f7867e0a6a0f9c36d03e51dce3b9919701a145ee2608e68850b0a148bd53f5823248da265c34519f50b3685786cf09960b329f9c33f06f14fc61a286e089171a4c24584b2a29315848a453ef88c603b2121c6fb0d06090a9f6c1f5068e1c728bdc31322f54fae17f829a841f1e0438e828f041d132626486e0a3ef0d5c8fb53e986124adc41e4f5ba7523d6c16853e786ae199c37653e586260bba9d8c2fb27614b5e1b886d321b24b5c87853e38d3246c29f0c2ff059d4b5e2dc92d68f23167c11a478b869204e43c587910f360df4263883ca74f0d449d353df8096042a9eec2fb27514f6e14382eea1c7099c0c7836721c54e461af9390a7b30fe404953d7891e195a7afc27b1ebd3d5e1b680dd1ead4d169a281e69ebf0bec7af51bd8b1a46f29c4c4df27114b6e1a192daa183430477b93b982024ee29eac34b1d654f4e1849281107911b623a846ca7a3196c3fa5363a6c616c29e7c15302aa07a29e6c44d0291090e191827904854f2e0b780bb04694f260528db2a78f043c8b453c58e1643da9e1c5c50ce21ba29e0c5570a1d4efe33986e8a77b42bc7214f6d9d2e4b747b653bb8ce61bb29dbd3b706494ee632c90b2a76f0cd48bd537ba6f61d729dac25704e5090e177817f048507ce3c9879b03e648dc06e810d04b605fc165516986c61a348b487888d831964360417b8a5a05ea9d9c2870cd2147a125c24b031509260da8fac848b09241908244a7633d743f653af89ba20f29d6c6770d914eae3d293a986b60dda86ec35109ba1d6c41c90dca74f4d6c86f8eb2a1bb47c486e86e0a70b0db49c2422980aa08a29d2c3450c87190c1b9478f84f61374082883d0f1e0a6a6e8c6770a1d20ce2328832809b01346e84665804a005c05f46618cca13a433046018682083a2fdc5fb0c014e8e1a08212a743165422e539f856e)) (q (ReplayFast.packedGroup 6 0x16a42d590188073057c04384bf0b0a14ac29685830a221ad435685550d6205842d5819b209a3cf46fa81a51f7a3e3c70e939b2546317c9968e3b1bf6412c76a86a100c200e4103816b20521d942528549227e0ed20cdc087097e05842d585a902be03e42c2852b0a5a160c28886b50d5a155435883db079240d40cd86a1265a3e4c7d18f011d4244c422584491bae38ac75780671ee600ec16082410a960e6486a818c83370f2428882071e92515c833416181f2161429585270a5a1ad42aa86b120923dc41e48071240a4194350820682bf021c07c852b0d6a1ac48098ff907c635cc07c86b10d6a149c809852b1ff20f241ed84bf0b0a14b42c1851120163ffc795901b08963a841039131008216a471b8ecf08921a846fb839900c2027c80e924b0f623e1c92a824101a1021e0b080f90d6a1ac40af945b033635cc04389cc8337516c0af816101f214b435a86b128a20c1425e8b930d422d7a0afc15f01f214ac29685110d6a1ab4358945b20fa51441f18d3f1ae636b402083070cc21da40b5415f8b0a160429686b10412066c13b80f9097e161429585270a5a160c28886b50d5a1ac40af8fd71f763ebc78783c9034a35747e08f7d28a6081a0afc15f02ba16b4106839504320bf47de83db1fb90bf67e882fd1f6d0e5679d81b11aa6357c17ec3990e4a198210cc2fd073208643db8fd9104e198217ecfa51bbe069402192ad1eed08661e483990f6e209c3308fc3226237aa0cdc2771e2d058629386b1277d03e629385830d6203e40b093bf1709058607c85850a4e160c3588161277e2a820b0c6b10d5a1ad42c1852d0a4e14ac07c858503360c1c79586b10d5a1ad42c1852d0a4e14ac07c858503360c1c0b0815d01f2161429585270a5a160c28886b50d5a1ac480f8ff920363ecc90a87b50f6e202c413865f09e216cc2108fa11cca0a2c4eb80992645066e28882190cea0e54550830105fa066a1cad01f1ff23cac02086610e4a485217ec6750d061a8434d827f174e2ebc97784df061a0d7c8688f2c84334efc5a1419b96d219d459540f9897e161429585270a5a160c28886b50d5a1ac45d482fd01f2066c53f8ba506022caa0cdc0f90d621ab435a85830a5a149c2958585097e2ea417e83450a221a0c10c830703363fe480f901b1e560d7c1bf865b0b5216840a58e591df21e8c3d890af0e3e177c37a421995160bec7fc901b1e5616a42d58394833703e425f86b10aaa1ab435a85830a5a149c295858517520bf428883071f663fe480f901b1e560dfc32d85a90b42052c77c87b1227e1c7c0cd8f87030608642508aaa83374aec925819b1c6e3ffc12990bb203908660d385511ae6081c7ff40f9897e1ac435686b50b0614b42c085270a5616145d482fd09fe13f434186a10d360da4776892915460c1c7d9901f203632bc79585a90b560a5c5d18adf1cf25174222849900960864112827501ee499c07c49298d061ac435686b50a22160c29685270a56161425f8ba905fa1a8434d8eed068a0d7c7938a9d125224ac1838e591ff2407c80d8f2b0f46196c2d485a1215e3be437a87b10bbe1c7a793c6b10d5a1ad42c1852d0a4e14ac2c284bf17520bf434187ec9ddb2d143f68b3e85fb2ccc17e8a9309fe13f41858369203e406c79585a90b560a5c5bf8acd1cf2517424c844501ee02e402593c885fb2a4c5998b5905fa407c80d8f2b0b520a5c5bf8e7928ba126422280f727bd2ea62888ba91dda2d64549828d060a2e92776ca930d4209fc5c092ef056a2b34a3185ab211241947b884a518be3bb25d4c28d0a222e94181830d0d062a2c350869b153a1fb45514ba59ff2406c79585a90b56010483d4aab95561a8434d8ba895572d9434c8b6a8fdb0d7c26f8f27282112fe2c285810b061fb425f8a9f061a2e0a25fc7ed097e1ac435686b50b0614b42c0852b0b0a3ccc81f8aab061a2e92799c5850a5616043568ff507920f8c55586b10d5a1ad42c1852d0b0214ac2c284bf0fda2e941808f330d621ab435a85830a5a161425f82b90d4209fc15a94630a5614b47c98d8d1ff701c49274ff58d621ab435a85830a5a1604293852b0b0a4efca3084bf0fda2e9428883031e6609fc977830d14e642242d794489e670c345484ba5a84a2a5c7998089060a2d743508b91097a367c04b806f00e24d3a3f6cba50b0616043f68b82974b12fc35686b50a5a0ae435885830a5616148098ff9289a01147fa47ed8a5612fc79986ad0d6a14b435885270b0616042c293bf28c2404c7fc8345057204047fa8a550fda4ea486993588fdb1fb45b386a117493fd61e483e31ffe46746b947ed8fda3fd434d84bd16cd3fd625e8bac8fdb1a0c7fa44bf8b02161425f8b39150a0c343f64d6f8eb64d623f6c6ad0a5651742c08583097e2d0435886b50a4e16148098ff907b60f241f1901b20163ffc8038d73226211145a444bf8d621ab435a85830a5a1604293852b0b0a4efca308d6f153e2e0c183901f060e404c1a586831bea3cac0b091b70f6e442425f87ed16ce1a6c5d68ff586be137c79647ed86b60c1c1a583750f461e4c08787ec9adf1ac435686b50b02149c2958585202e51946b786b10d6a14b429585830b0a37d47fa900f20253fd6358858105fa0a4c5ae86a11e9137d67fc82931e7935be185945d202637d47fa8b8b07920f8c21f8ffb1ade) (ReplayFast.packedGroup 6 0x61c0d189290cea1cf402d8c1318a22f945eb8bdd058247e2628c12318271b543698c4918a2310c620865b0d5212841d991b9097d24a60c3892917ae2ea60918c3a9253061c494855b17da2aae0918c50925314f40c3805b0386075c19b833305da068c2b3892905822f4c6248c4307b2495c5554b03825e311a494c4d3096a068c29e92790fe61ff427b81d7030e1b5c3688b03155624a4133826b0b9e048c5f28be917ce2e962899086960714f40c381a3198e2c0c9628cd10d563332581cbdf16030fb46624929834614f493c87f30ffa075c0c38aab12521824580812317ca0f543d84b01830e068c2bb812317c92aae5e98c4907b24b1462986ab189d24a649483c5256524a6555892902462fa2494c6d316022ddc4948b6a960317845b3892916e52aae5808b03125312943d8cce107b22f8a0e1c18703de15fc0a9833706660bb40c381ef0a5a070c36b86d50cea1ec428747b798de30fc64f87f719591ec61c4873d0b1a134c1c484bb066e0ccc17686d311fa24b449e868d195a32041608c508e7b1cf45f18cc5079a32d239ec73d17ba0f5c658473d87920f8c5ef41c38dae1b5436985550d523da4287418783aa061c39e81c30f62158433a87b6900f201c65a83dd19a51ede64683e1190d1ec63db8c8883bb328c1ea8c9e83871ec439e818703b207540ee81c30f6a1edc64f8c43023e30a424b86c4900f0f841f38cb28f63011c3d881868f771eec1e883dd19611eee66183cb19651ede1ea8c8c8f6b1ed41e583d519691ed666283e119611ec61e291388ed7427467c473d83ba075464841c380e6061c1e28db0830f07540ee8c910e7a07640ea81c303ba068c0c347698ac212c435447258286304a330cc9f00d631ba236cc7500d6330a0c3c7f306660cdc6368c850a8a19841778c990586456c7a5818700c6322460880470da64434643853907ea114c1d38b6b192a17848908b6708da05f2330c7f3190a1c943ff90ef001e30f489f86d709aa054c78e8c890712158475091490cea0fe42998537190e322c6498661192d1c960a987248e7b07640ea81c303ba068c0a987fd192231b464287258e4a32646468545258a325c36b8733190e15dc8e0864d1926156c84e8729992a183c64547258a8a15dc2b991c10a2e324c6438675213a323464592270d37183c644855d192919d636b86d502a60e1c29c850e8cc3146c21083908cb7150c2a28c728c93332484e8cc28bdb338c84e8cd28b67145c28a8cbc8b0314d485944f189e227a42d789dc89e316b42d589de897f145c1e59184876b15142b943998a8a46ba1cacf4f060f111c88b40f981f215542c742fd86aa3a52026c2ab00990a86037924e8337011489c416b82d6367c0968d1c82d704bc0948e8e82c34cdc0d581a51a7d057e0938d3081df22dc45c82fb1169027e03086b50aaa1ac48098caf01de027c0af8d7323923ffc1e7900b010e3eca0afc3c507ae3ffc750816a813f1ac435a80ef013e35cc200809903c63eca04fc6b10d6a404c0b580ef0d6a1ac404f8fff07e63a8204fc6b10d6a057c04f8f8682bf1ad43588c5f03963eca04fc0ef0d6a1ac42aa8e61013e1f1c78e409f80be1cf40a18e371f66057c80580e3013e37dc0bd8f2b03ae05820bdc033225d05e611084ea813f038c0178575013e068c0d38f2b09d6458c104901b084e02da0afcf231d4e37dc0d1857481df1ad43588fb30d621ad480980ef1ae6057c0b5c1251d9d05861108dcc82bf1ac435a819b20163fe480986ad203e03bc6b986e30f761ce43d8913f006a057c030855502c2101c2c3858d071201f462f8f8700ba05ac80e84531c6e038c04581a702563cac73c815300a203cc0bc802b0442085c78c416b80ba3fe4809901f0dc61edc41387b10fe614842ec854b05fa3cac0a9816b051a198c324850f025639e47758051055a0a84965817906624bc20b5c17b00a2127a0b0cea11ffe05ac0e5816083371ac435a8ff920261ab480f80ef1ae61b8c3dd87290e7200d40af852100c2155431d819b0b1e44dc0d181cb1e5614748df81691f0e082473c828d00ba022c0928ecf1062050c2f6419b8d621ad47fc90130d5a407c0778d730dc61ec489f815f07ee16347ff819b04323e1c0928c5f1d9d066e6b986e30f6244fc0cd42fd834e14740c482091c4503be0af86b10d5a1ad48098ff9203e01842aa8fb301de402c043c403010d03be0f1852105fa12841038fff094a3b3c62f8f87060e1efc8778391236e03bc21080411cf2406c7758f2a860f081c9b342fd83c6148417e8fff060e0e443d8913f04323e1c62f80711d9e48ec0908e78860f107c2108423203638a46fb42fd87f64ae210cc55122a9066e2528ecf02d7317c0b0cf1d1f0d057e35a86b11ff2404c0308555078a0f8c1ed8d7320163ecc043c1e3100d01862c29459007314ac3588039207e1ac401c8d9f0d621ad42c180f90072512c8094039807203e425f852b0a4e14b428886b50d5a1ac4030944f010e36b469f8d7300820a4ca238ef4810f1ac435a852b01f2513c6c0406180c236ac1f1904880c3513c2d585a91a7e36048ac80410ed500e607c85850a5614b42c186b50aaa1ac40af803920fa51441f183c928be34fc35081a5266e363403f920480731ac435685270a56021c01c903f02be12fc29685111ec2423c84480410526))) (q (q (ReplayFast.packedGroup 6 0x24b46438c8d0dc6325a496c6b90baa3302154c45f055212fc35642a9897e151449682a907e23222496d32b22e10aa629c8339065a134c14f849d046e0aa247ec515192d1a6e64583eb0d3615c2417c82f07d60f94659482f990e15142b8805d006a460c045846519150abe0eb81c303a60abc1f68c8c8f8b112465d46ad8a26145467c8cdb22ee3332157c1a30386074c0eb82af0a8a321c28b85730a2e44aa157c1d70386074c0d186d709aa054c1c38539055e1ab48a48c9924a6325c35c8c9a8d5b0abc644925d192e12fe24b8c2302563232157c67500ba1ff489f82af192a15749388c88855f398c60887fd227e14e41c3854500ba49e436b84d502a6050c61e91ad021e3264864914919110aa61548f2e83af070c0ed81d31921070e0eb81c3055e1ab425f4769825630ba06fc05d01be3972356c12f19c1075e2bf81d689d3138466941d782a614b410a81d7055e12fc36b86d50cea143c64483330da60cdc26984e9079a1ab41778c990b1a24f447e868d096624b2356c4d30d5a1262274c4e9197e1ac466044e998e2068c8ff87770f8a3cfc65a42af838612fc0c3815317ca14b42bf867517ba08541578bed0d622fba157cbdf17ae068c16191cb071e1cf210ac6d70daa0e249e041c3897e070c0c381a30ad207bc10a82af17ae2f742a2851709d22f7c3b4800100c62f3c417856f1252114c5f4482f830e145c3ff90ef17c60f8490a4769830e13a45ef854503461b54369882f0ffa1fcc8ad927917da0afc3b4482f830e1ccc5f144e98a2e15140c381a300d60f2c4178bed09d24b145f586ab17dd13a61e5806b24ad0abe10a81870ad207bc0d182af00be39541ec85430c6a13a42bb463587b2017c92b42af842a061c2b481ef097e070c0d1815316e631c4658805d0a8a0abc8ff87f30ffa301c1f58cb3089232ec5d28cb9044718d41114c078a8a20ec274d1c10c12088c65c42af99621b543698cbf09d212c42b08ea10a221aa41e282ae96e7061c2b481ef0346145c1f285d521de1ffc2bb8573076a182429f865b044631f463d84490c2231d22eac51707ca47d2274c6d709aa32fc65882218712452210ac4bf042a13a42ea81c316e603cc0d18d5d044201d428a8575825e339a03ac3d9076a20140978737223615d403a8c148bab125c5b94221830e15a40f78c130cea1b442898515180e33e4110843d0ba9304e0d184bf042a13a46ae83d91d560ed25f8cc77025630825b9c12f025230b2555c02f00622fc2393c075223513a610a81870ad207bc25f8bd7030e19d40d18be307aa489c5f6855b17d224a439342158cea14f429c8387030e15a40f784bf03461b5c26a83330da60cdc0a984e917ae2f7c0a691490aba0bbc5f68be9058624a45f18aab042a088c5bd890517ce144c2c88ba50ffe1fd434283bd16e508560c3826d042a04b45e84aab8ad21b12274c1870ad207bc55584e91992088c3198cd089d32aac25f81870ad207bc2748539070e1b5c26a815322922c0c11186330d8d2c0e63d803719c601741f6883a9557068c25f81870ad207bc2748b030cea14e40a983870dae13548a485130a7a304c5558d5d825e31da609c12f19d12c0e25f812f19892aae8d591fe89d319d41c786090446187c6398cc900ba144c3058ccb0ab613a4667461f8cea14e41c386d709aa054c8a4855d0c3e340430580368c3f19d42ae838f0c3e33dc63e851300ba13a641783ed09d1187e305812f19c512fe0e1818703462f6c63784bf193a19d430f8c9f0aae15740f78ca519522c0c33a855d1952155c6528aab0cea15746548557194a14f460983eb194245dc5d28ca68c3f12fc64e86750c3e15fc652461f897e327433a818717b631bc02e81a30ad20f640f7861f24ae304a60cc02f01ca022a609d123194e088c3198cae97530f6402e92568c3f14f43048223194e495c8e044bf98de12fc64f861f194a061c5ed805d0346395230fc1d7190912fe36b86d502a60e2425f8ca50a5a4f0225fcc6f02a6070c0c38bdb00ba187c656854f0712068c2b483e503de12fc2ae8ca9155647a4581c6090c16088c6534aab8ffa1fcc7318724897f145c2a7818717b600d41bf805d029a068c36b86d50da6054c28785330a6e329c65584bf0c961ffc3fe87f521de1fcc2c88723031232a4650823d0c52181a30fc38903461b5c26a86d50da63a84258856122920f1435485110b0a0afc9218ca48387061c0e18bdb0c3e30fa3fdc7fb1945187e0928ca2897f145c1f285728387070c25f861e8fd7112c60c44bf897e048c581477598ea31c4639917718f5088e36b86d1044513a66628cb519ca157433a44bf83ae061c0d18be517ae2f4c25f84e912522fa42ae8bdf0fee1a3e1ea8be289d3068c8d687f30ffa1dd43f582c30a8a061c2b784e90d1e129c5f149298dae1b44304860b17ce088e111938a897f068c8d687f30ffa15140c386d70daa054c33a8bdd0a2e396c25f856f07ba2f7c5f083890a1e14cc5f3860b08922fa230fc1c303ae061c0d189290c3e2f945eb8bd317da151400785610fe619d43fe8bdd22662f8a30fcba90c3e1584555461f87121b5c36a81530cea143c28885371826357c2a2805d0c3e15cc6208c4f188e35743ff4d5f824631226aed0ef0dc5304e6098cb718a30f8c6704c1387da0f9465a49298386075c19b833305da) (ReplayFast.packedGroup 6 0x15ec2b28c888af70ea4017857b0b6232222bdc3a9005e322429b86750a720e1c00686d709aa054c8a4855d0baa3214636805d107632621d4c02f009a14dc29c8387030e1b5c26a815322c633245f38ca703ae07148a48ced0c3e2c0a017c04d08be14dc33a8187075200bc2b5817922c62f9c6028c51194e15ec67b8ea50ed206ac676855918f515ee2a9840c805f0ea422f86d70a6e0e1c36a853910422f642b3804d0a6e19d429e818704520034649914517f200bc2bd8c15229915ee2a98c950e763a922b3c04d030e0394649914517f100c62b485370a7200340c380310ace451401b8c311076014465345678a6e14e40068187005e2aac02889d2809b01342b38bd908be1dbc29b818700aa13549b584568acf117c29b86750ace075c41245678ace15ec29b845f0ad619d40c3822900aa0ce41998c51081a09d4890881523a6156c03682648acf14dc2bd845f0ad6015420691d308be14dc2cf86750ace156c38d863e8acf14dc2bd86750a720e1c36a81530bd2159a2bdc537030e08a429c83870dae13540a9914918a24482026c59f08be14dc33a8081009a1ecc2b5857b1abd274e6018bf7181250845fd47b388be14dc33a87b303ae157432047b38a6e117c33a88250a6e117c29c83870daa054c2f48640809b02042cf845f0a6e19d46d887b30b62274c603840d0099274e3068c910aa632523d9c08108be14dc33a856b18a21ecc30689d3081a157460949d38aa6274a3d9c53708be31440c3856b1b6219d429c838702a61ecc0eb8c078aa6301a3d9c0810dae135420681c522921ecc6794db18102167c22f85370cea15a4308804d1abf0ee4206404d8a6e14e4006818709aa134c3dc856b153e110c9a6804d1841314629b853900aa061c26991289843014424e4c1581020ce4199941f2699304e308860d19dd301e22f941c96e747346654b0189aa4682548c25128651dbe0c380470edd274e672812f195124f68db90e7226524a60388090904b154ca0e4821a2a65072406c1b715422a8c54e87ed1525202631482528fd7017c0db8e548f6731e43418333066e329417781ab05862a42129c6d70da6094c9ae422397ce088c5ec405180a23bfa3bace250f651da665381b717cd1cf60978cac8e774d0c35e8c9a8d5b2a8c54f85e114ed1a3e2518a9d0106274a29bc8fd030e0e5c9b444e58aa61392006c537001a1cf4356868f030e38441cb8537001a19d42aa86e309c21b0a371c6e317be330c1f48cc48dc71b8c5f083cf17c51b8e1e983d719a51ab629b800d030e1ab4114873c8d5b134c919468f8d1e14dc0068be5198e0f5c3d8468f801a14dc356868f17bd1ab61ec8b008bdb452c5f083d9198515ae2b587b88a6f0f140c380988a5b331c65b83c719a913ce1f383cf198d0aa66628ce107a217b205bc0b7055233141e38cd285530f6c1e48cc2816f32c465983cf196900361e2800d0a6e0aa2006c52d03ae0f140c384f3196e1ee42d891630ad633b4006851b19e202dc67045b183ae32422b5c18709aa458c0bc8442801b13cc0eb852d196e19d42ae8cef0712054c36b84d50a72452467981c518f214f40c384eb04120f143dc822922ee0a7c6768c030b22338405b800d19e102de0c383970ed10036017814d083e0a343258663010a2084412871f0e76003405b44f38a5a0f141f583ed09e616c42b581b7035e32d41c483a9030e1b5c26a815300aa13ac29c82290cea1ee410481c522920a342ae841f18da1dd46378c8118fa3cd49118c7f101a192c8af45b18752061c0a98cb509d614e433a87b90412071429e855d083e1ab467286750a7a14e40c385b10ade2e9430486e322c6338a2d8c7b9083e061c27582090ffe1ff440487f31cc61fac2c8860b0b611fae0c387eb105f335c8b18c8a8fd745dc3f546ad8eea31f42c8860b26c62e92279c52d075232d40c382290cf61ab2154c52d03ae061c5f28bdd04520aa428a867b17d50aa60eb8be5055e0aa4279852d17ba19d42ae8be902a614e40e28bd7078a14f40c38229051a13ac0eb8be506720cb48bb829f105e08dc40688091252209c3ff856f035a198c5ed82ab17d50aa60a9852d17ba14e40e28bd7029a19d42ae8be907121b5c26a914917da14f40c383c509d601540eb8be506720cb41548be122ee0a7c417823717ce202c2c887cd0c962fac1cb8f3517b62f440968be2925b2f9c8b18bd8905f19d42ae8be90f72107c0c384eb041214e40eb8be506720cb48bb829f046e2f9c49492228a5b14b41f083e5078a2f8c29bc187233d14b60c381d718a22f941e2919e83af054c29682148387112467f418782a6070c4178537038a061c0eb482f838620bc2b2867511fb134c24c482f830e070c0ebc1bf1911071636b86d5071250b20c3c1c3037e061c5ec81d7038606fc0e28c9083af070c0df81a30dae1b542a183d903ae0e1c29c91530c6a1dde8e085770c121754371c6d70da2324c8d28c8a8bab183c64a45b380be46ea0ebc1c30382068c0eb82d31939075e02f81a31caa04bc65a41d38daa1b4c2b182eb0d51070e0e181d303ae31b225fc7ff21de1752157cbe105530f9c5f141d7830e070c0e98bd903ae0abc15483d900ba46a2154c2af0fe61ff43bb87370ee243bc0eb85450386074c0d182a90b6612fc34dc67511fa1a6a2d9c2a9125a16cc41742a98552)) (q (ReplayFast.packedGroup 6 0x1bc750911b19a1205600c8479195e003463586d70daa134c0f188151906069445d88211a121554287852921fd208619983370d060bbc89e4815a73645443fd447999be11e466083db19d511e666f881503c6012467583cf08f2334240accf507ce33aa406c1a3001a31ac40a8caf0362069440648158032068c0068c6b0dae1b54269809917de06d40d38cf5190605542ac850f0d7643fa406cbef1ff6320a222ccc119fa0034635833909aa0cb46058239088a083469d47fb99fa337c0068c6b067213541968443181608e4213820d15b117ce2f992348f6745fc9534335866a0cac15947778aaa00e42c7476f8ba614c4220476982ba08423a9c7530ed237f42108df88ed3109c214902a8ea741ac700842320711d361af937c8e77145c011451d86861472393ce3527f23faa38ec101027d19d66e581a7036a3e722b3d10b0ace06946a14233867208ca316c3d107d635d22b3cf7503523eb2284c35d06f108ce006823289fb16a430944eb869a3db21cbc1291c990e361a28eb287170f646bb438986e2098a1c3ceb30b5220fc3ea842e848b0d1470c40b7a1a604fa013c345259d008618a816d05710066010801909020e1a00cc021048a02dc00c838b071a009c1c3863b0c5a11fc436892709ae1b441968339001a24e411988cd018216bc0588c04870f00841228e130c42138a010c39708ee0e241c38407048a008400c8566872f02dc1cb871709d50e5e05b921f0cea249c499850909fa0e2c1c689390b9a16a467e84d685571c34271424587120e1c12284770809091605b890f016e0e240108019048a117c27090cd0556334467a809310da2fbc04182d2848b02dc1c4838b08ae226c4368343018e384c2ec802100320e1c0498143246e236c12291db0e3a249c26e843f072e487c3728938848b0d743ac875b0f0e1e94123824506e607d40bf82f9061a0c2446688bd25ca23aa38ec13f02021c72275c93909d6226a111c2231f7d1c761c3838d09351a6e85b8f088ceb19cc1cb40b7a19a19d41c48387016e117c27085b10792334233ac38907160e1c1c682ab08be02dc26b463f87ca4d4a280c50126b118c613f83531c89188ea1a921282a3157c9ad414f829e054438e461f84d2373a2d9c4dd0c4644422d8c4e919d515c632c92e28ad709ec9f045678b1a02422afc0af0ea50aae2af84e10555157e1c38cb3219914de08093588a3b0d7c1bb4501a1be4442275c387071a0e5c24d846d8cb204049714397870e0e3424c42b78152482a155c38719824332114c0432579088e7ed84a91d79008e8c483dd0045075e2c9859704c106ae27b85010ba1061e06182090a39016602c80e307d6022a0bcc5190ae1026e94b849a806310e424886310dca45ca017c23b001b00c401781791942334c29b867506660cdc269800d19aa075c2aa855909660bbc093812d188a04bc61591c317c10036018802f02f232846698187001a0e5c0968c2a801b00c40178cd30a6e19d40c38229051a003466d8515013633640d591cd105d06ae0178031001a14dc33a818704520a346698cdb0a2a0cb40bc8337056e15a465087ff0ffa208c89f86630c9633742b08563198631d42368127035a490c10c8c45057e322c25091c3081a15aa0bcc1870a6e08a429c84d30556308204dc55d0abe156c661846d01363372028c69d096500c601881870a6e19ec1144031830e14dc018853900a201d6269849c806314dc33a818704520a3400681ab07fe0ff41f8803117b632946518cab193e145402f809b195a158c63781af17521fea018c53703560fc41fe83ff065a061c1148337056e041c33a800d0446156c2b184eb02f200c403a8beb17c62f7c5f48bd70a2a049c0d6882d17a61c9c5e74075836e158c097812319ce331463b8c01188e145403a44eb8a6e06ac1fe8c910a6e06ac1ff83fd269a19d4111855b07e214f429c800d17b21ddc64485370cea14f400685b2844714dc0d583fd0acd06ae0c3853704520cb433a853909d6003419c9171053e08dc04c81ab0af616c489081870a6e13ac8b88339065a14e414f8237013219d4006861f17de18f4111461f8da21b4c341869d1019088e29b86750ac6156c0c3800d17ae088c5f481ad0c162a7a2d8c0990af62f6c65391210d92156c2b1863d195231bc30581af153d06ae0c3853722e2026433a853d001a075c2a985550ab206ac5ed8c9f194e328c6548cad18de0e042c88f3f029a1efc655851b0c961fd20d5c337066615542ac82ef0b6206ac5458303152516c626984b317ae2fb45ef8be30586128c5b241ab8ab206ac6ae457b994a00c6670812f17c900be29b8675005e158422f855b283900be01780310ad214dc2b3c187224208a2026c3510e9a4442017c02f0a6e14e40c384d300990ea66448c990946323204dc64b23ca4584331404d81363082018c02f0a6e00c42008187009a33b48b18c908063117c29b802f0ede061c02a84d52342025a017c04d0a6e061c01780310752075c2d8916319d90ea629b8187075100c60c38537005e013401883a99992458c6444031875231440a985370a72071463685370cea15742ea8187045215ec0a98539038a15a460a8567070e1b5c26a914907520aac017804d08be14f4006805d0062022c39b88050d3515ee0c38537009a24b21d4c3a917b20ea401785370cea) (q (ReplayFast.packedGroup 6 0x14640d481c78482018c1cc4189a3ba01b40068c6d1916315c2a285d5035205e404987ff0092010c8778c8723122fe207cc075192203e48ee8be481f301d466a8039019a016c677800d18c631e40d380690066399c60b86d301f21acc0e38cf3062606241578b6a831301d4369806919aa00e4066805b19de0034631814b18f2152c0d3805d0066399c60b86b919e2148c3598cf30c96096460181c7062606245b382af8592050c624418980ba003463181a719de152c0a58c130bb617846768189218e1dc465b837f0fe909660728c1913aa276443587350bb61fd20e3c6d10da62a4c5508aa312fa504407287a50eb647c44fb40f98e3600e2034c07500d2324466a8ce101f213ca034c44123ba05ea02dc05b1922322c16b805b191632440068c570a3231b40d485450bb21ae43598573192e32643ff87fd0ece1fcc8df91ad184630f40cd88050e6e1ff43f987ff0ece32440068c570a3231b40d48bc50d961b445ec81eb0066125455080590fe205a40fa834f05b1016e31386b90d664774034825708a609d42f682730346050c104805b038e096467081251891096600684d509a6086412c87ff0ffa1d9c89f9271251e00cc89d4219801a146428a8c66838f2f7c5f68bd70fee2f4a034c4d508ae003436b86d30aba181c11e80f900d2071c5f68bd5179e2f5c2a0851900c606a469c41c7838e146401981b504b21ff410c87f3092a31d212cc3b50ae6150464042198ffa20143f98737092a016460741c7801a31546338c69035e12548a7925280d300346318cd518f233cc60b854f00c62f940d380e300d103e60e38cd519c20f6c1f48cb701f22f920e3c80701f205ee15783eb07da334a07cc0731b81033603a8039038e03343138252819b324407c8c8d02f602d406681cd05b6503a0bdcc8b191a1354608817b05ba115a0bdc3e7001a315c0d181cd17b200cc170805881f300640068c5719161b5436b915309aa1b4c304861126ba324c12c831f0a62115c6088c97190e05ec1ee804101f20b745ec81a31ede01620e3c0750432071c3948c90843301d410c81c7838e507210cd41d001a315c0a58c95192214fc28c821902aa1b440e282dd034607340bc8bd90ffe1d9c222803302d2321c29a8531192e324c3208591175624c49e84445801a315c25f817885bb01fc7a784d324be0b7425b4219843211140e38c9119160f7464341c7838e18d2222c7bb0a59086622281c70c6a08642f6c5ed19aa2f941e98cc68c6b2a4470b44459922110664582d787ce323210cc04900e247ca0bdc00d0672135419686d1088243b207cd22f00e62c02046d1b50ffd01d635e803880d30b5c0bd40398c6a33d403a863519ea1114668808d09a600e435a8069096633ac07c83d707922fbc66081e50092468a07ccc531a120ccc19b83d701f22fbc64182f703ca0b2454740398c6a33d42228cd1011a00e4034c6b51a12128c67540398c6a33d42228cd1011a203401c8d030a9201a43e387790432320c03581891936078411e84d50da61ab431d84548433134c72f84b480d308641d98c8300d2397c62940398032203431a8cf5088a3344046800d18d61b5c36a84d30aa6204c45d86bb0a1e341c288852b1982464461b91b50f7e08646418e5f1ff600e425d480d8c6a33d40468813153918d62228cd1102e2fbc1ec800d18d6203428c863523092036046800d18d606d44124445811a003463584d3088a20544068cf5035206d46418bef1e9e4a2c25b480d902a01d6406808d0d7601d240ac81519d520be039922e905b14d40e24817902e0232412cbef102f477464d4815902e33042228d09011a209467a881507c649045f74815803211146848817104a33d42ab86d70daa20b440a850e905b134c2948498904b00346358cc10a820f849a591329043012489c4817888a205c2ab882518a604844164817888a34240068c6b09a6205c67a85191042427c3fe87f3105e314c25b91ad1e9e320a417c445102e20964128bef025620b661b84970d7d209603e923e90431114684881719ea150404684d307da0f9c5f78cdf00e6112484e844b0786340c67e8c1b096e2e9494587fd19061fcc12080630311205e00c86d70daa14ac90f8280902b023445d881383c2326a222c08d05f2111404f8cf4888b3a84629808d19d60034635881317de49b464181a90a8a019c22283e707c2337c6608449213a112c6818cfd183616443058241102d1116046881317de49b4641800d18d606a40398519076a1ffc3b386af1a0e46fc22248139d42314c0928cea88f30a4c53f408d995e02345f7812f19d502360468c9a888b492461b40f98032055436b86d507aa0f2467a8cc10ab214ac287408d811a02640f18cf501f233ac1f0923f198103e604c81e319ea02340398cd107aa33aa046c08d195e003463580f903464d040d28c83273601c48a887c3088903e6657800d18d60cb419b80f91906072485e8045186e0acc77940f9811a32bc0bf847919ea078c31d882101f2342223cc00d18d614646578479186e204c78447fb8ffe0ed223cccaf008a492489c807318a64acc668408d995e003423c8815268233d4363801919be1b5c36a8825190605549cd92a30ac6143c60587fb1a0614c429f860f011a3302412c00d18d614642a285730ffe1ff43b387f31e12003c61b8c5301e6) (ReplayFast.packedGroup 6 0x125c620873307c201043ff90ef2306138420f8187188a46245f941f9801a31542a28c59035a31840fc8c390336307c7a8882118b507e600682c100ce471462d8497023e307a0f5c00903d6003462c8c6103f208660938c3883d707ac0fcc4d3033612720f5c00900d200e40f581f900e607dc10c824f195631bc1da87ff0ece46fc9248c24849f006427081f900e607dc10c800d066e0cb415a85690dae1354362824f18fe31d414980cb11d22d0463891490c2214c463d424f876a1ffc3fe87670fe63c240079249183907e627092b5100d07ae0048333066e0bb403481f70432003419682b50ad21b5436984d3096a1b14354855b03d61ed4024849d0126007408541eb8cb615cc3fe87f3227e07e412c81eb00d616c41278ce484b3327c0078c4283f331dc0f58c7283ef06cc0d48c6e83d7033c78e8c3a81df328c1498ce6819b33341498c9e80d301a406692b901dd052e19b833305de328c63b814b19d103e607c81eb157e16a456041eb8b5e16ac5a440f996962b0c2d68b5281df01a401c80cd0c720024006832d066e134c0778bdb17aa03e43bb86b7056a2fac14981e70ab243fc2c741e797da00345ea8bdb06660cdc5eb82ef0297069484a40f9839603e435b8bea81f32f5c0068bd517b61b5c36a832d06660cdc32c8293056a03e43588bec81f3006434182c305de238c07c40ef801200340f58069019a00e400480ef0396068c0fb81f90d62079c12c86b1052a0cdc19982ef001a0cb415a814b194631dc14982c31655052e2ab812f02950a562ba8caa829700cc31c8cab18de01740a58735024a30fc27082951941052e00c85230dae1b5436890ef0ece46dc89d8c9d041214ac0a5850f194e24bc2d5893484b300cc2708259025e328464f8c6f0cc2049461f8e61052b022c071872484b300cc6518ce7198a31dc6e38ef483f301a435b803883ef00e40fb8069019a00e400485570d6e03bc0e586d70daa1ac42c290eb108e128412c81f9194509661f4812f02f107e66738ce90ff231da077c6390eee1adc077845f03f2096437183e907be067c65a425989a60a5412c819f09310a560068337065a0ad46518ce7036211e212cc4d30966003419b832d056a09640d88a7f153a0a4c68284a31999096626984b3195a1a3c64f41f9801a07ae62c812f18c103be00680ef09c2015a077c6390eee03bc295819f0b1e15640fb81eb0362069c63741f789c21b8a0f5c3370666156417784d309661b4c5518a9d15161a340f3c73d19d105e62708ca081df1adc47e40cd80d205e401c80090d6e134c87f86d50dae079c35880cd06660cdc0f5815505de0554642934301dd07ae00c86d50dae079c35880cd0d6e134c10a850f096615640f583a926862a0a0f3c01903ce03e20f5c00d190a315c1498c96838f00340e38c5918ce0a5460f41c798660a4c14b8c248297149c0a54179803201a436b86d509a605e40e381550ab2074428782a10a56126a0e3c039001205e41998337038e1ac417741c78d6201bc2699139002a005c08d84b3042a161404c418980e649220bcc17900da024c022804926d105e61998148829718ac2e740f98afe478a066c00d065a0cdc35b82b480eb00346348291186901a6004857b001201a46529139008a30bc0968ce080d300246248ca5024e338202dc1c9254618d202cc4d509a648b41f08bfc801300e4270803901f2002435c82188013071c01c80cd00ea016c03480f9055e096400482f9001a1b2c02c83b50ffe1ff43b387f3092a0d843598c69179600cc0b487f104f64fb43ca82cf024a33a202cc0f90072033403a805b00d2071c15780090ff605e40a580f90072033403a805b00d2071c0048545029a1d9c02c87f482f300e4066807500b601a407c81c7055e096400482c705f21b44369893b126e1a34495890d068a0dd43d2875b1072430444c414b8072033403a805b00d203e40e382af04b2002416282c70a8a0be436586d10da6192c3438573175e1ff435c87f3179233fc5c38495047e0d148a3837480b300e4066807500b601a407c81c7055e096400482c5058e062417c800d0d961b443698059175e2a8c0f58b87068a0dd43d187a51072052c56f826704da2c645d681f90bba2f1c3cd414b83ee1694264879a80b3151400686cb0ae61ff440287f30e6e12542f181f919b231945e3803302d21fc402c834705b10026157800d0da2315463a8c7d18da052c28c80330c1e0b7429f817900121ffc40087670fbe1acc3f88c8104120b243fa859118f618cc2e9841f08d10b2632586b918fd0abe00681af036a315212cc1c701f201a401c8075019a016c006825918ca31f428c805d248509660e380f900d200e4006825900ba0b2415786b318d1096607c853f038e01a40668039001a1b5c26a86d118aa31d463685190066183c0bc87ff0ece05a43f8828d04120b5c5fb816704b231ea16bc0cd05ae071a16ec00d18aa00cc29f860f02f21ffc3b387f1041214640b4828d1e522fdc16bc83117e10b2629f800d00ba49e43f987fd24a60abc35c8c66855f146492141c7831203e4034803900ea033402d800d17c22f5c5f48bd50c1e14640d481c7179e00345ea81a90a8a05e43fe87f30d662fb48d6814317a50966319876f0b9d062607c8069007201d4066805b031247740068c6d1916315c64a8c110baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc1968009056a01a428c800f00b229fc0658165157a1d9c119826d0ffe094c8c28b72819701643688b43007216ac38d8b40811b0d7c9bf87428067008c02c800f00d20024006832d066e318465185190366023466291850ffe1d9c7848c2d092e0ad467380ef1dea29fc0198be303923232046c0690012008c00781550ad207147a785350d8a016e3508ea1246e20d2011c059001e055403480090072008c6518cb5011a071406587ff01f23a84623812300b503e60068c61194606cc28c909f19d1032e0068c610082328c0d985190da243bc3b38ef922b205a406580ee811b00346308ca3036614640468cc4819714bc67187230b5a16bc646817b19a5008e02c800f00d2002401c80f9004614640658c9d196206cc2a191850ffe1ff43b3913f1e12033c0978c2718822f74022814b80f6024a065c5190196327c2a1814b034606d46428bdb254632a40c3856d0c1e05e20c3c5430ffe1ff4877913f0f5e033c61282a1187d05ee31e8baa819706cc065851902f633348e787ff213e1aac667417b8366052e28c808d811a4612011c00d09aa134c62c8c5b251e150c27080570fd62f5462b8517001a4e6c9518bf518ca183c01140f9801e002401c800d01f2315c0068c59033a04bc5ea40f9801e05540e2805900d2002401c80f9033a052c0bd860904a6061c65d860f09c232ca0c3c1b30a220104065818722b21d9c3ff9133213e14fc5f48d0102463a8462641878c1214443688209030e14bc2e98cff083e14fc3ba418789aa1b440c3844b087e06b467b860f19ad06b62d58f1e830f1354270845882f705540e2819d029606cc2bb87ff21de06740aa81c50a2215340978bdc8297144464e8bdb008206d40a5817b0c6618f43138ca7194232a4210853f1c1905ee020814b0a221b445d58253195214fc49e91e91c1a32ac3ff852f0ece329c2d79158829718241298ca90a7e182c49e8ca70a5e32aa07cc009190a01a40d980590012003c0aa856901f215940a586c51d42049c627414b80321b5c33440f98cb2032c3628ea1024e310202cc00f00d200e402c87b501f20fb41f08bdd033a321a07cc7b5196a0f9402dc18717c5016601c800900d2003c0a58059001a055402d8c61036603e40e2853119c605ec0c3c19d191905ee0068c61036605ec5f184490066339477a853f22262e9207cc569198a150c3d883d10552334c07c87670ffe2e946728809191903e666285690f62003463084d509a6059c0f5922c80b7052c00683ed07aa0f9c02d8c5d17be330c0d9909d199203e4665853f174a1ffc3b3816717fe4e6c64440f99012322202dc3e707da03e40c3817b00b6322a0c3c07f089248fc5f440f982aa0714298807f07da03e491f8be681f314fc1f383ed0296016432c800d066e0cb415a85150da2061c0bd8bd503660a4c5d287ff0ece059c0b28bcd04122f6421d863d01f1061e0ce81ad1915052e65181dd03ce0f84039923f193901660aa80591946077465583e1038a14d464e4059830e052c0aa805907aa0f9c1f081c303ee07e412281c50c921ed2122c5350a5e32e20fcccdb0ed632f20e1c3e107ce0f540aa81f9038a091429a81c319b509163e2880683f3006436b86d50f6a3334665853522a507de02c83d5001a14fc0fb87b5199a317424b81b318522e948898f0883ef01641f38187029605540e281ad19b614d440341ad86720674199844b220a508a0cec4e100b501660c3814b02aa00346308ce7036606b440387b50aca0714224852f19ca338c29f860b0b220674408876702ce01640f5d39b1919067603885e5047a32340e4819c835b00640068c61036614640aa85690dae1b5429a8497038a454c2878c2d0552339429e8f090c1643a20c3c15507da0f641f28ce7198a20b465a414b82aa2f8c5f583d507c22f7c4168bdc801f01a42b480090072003419c832d066e06b40c381ed03d605ec0a581e7001e07e45ea8be317d60f845ee8535092e00c414f82b317a22f9c5e6823903ed07e6006833909aa0cb419b84d307da0f946308ce7196a14d424b8031053e0acc6168ce3047248b40fbc291041a29ba0f3cca307da2f6a0a5cbd707da31da007c00d066e0cb432c82b50ad207b40d68333001e2f545f1829307aa079c5ef8ea105da2f4c1608a7c801f003419b832d0cb20ad40d683ed07b23184662803301de3bd40a587651d421fcc0078c4683d701a42b48009001a061c0f681ad065a0cdc54981eb269229fa0f5c0690ad20024006818703da1b4c0d68aa306be1b44550834503ee04040f581f9151609ec17d87e3194631bc1ba85150a8a1e8c2b990af10061e243f341f980d215a4004800d030e07b436981ad15461b445508333066e0bbc35086830fda2a720f5c6d1001201a40d68569001a061c0f681eb154107de0348569001200340c381ed0da606b455186d1154200e41968333066e0acc53f81c70cb21aac1778a8b06c62a4c17d824503d713744fb418780721c6c0c341ad801a06b40fb8c58835b00340d981ad18a9061e0348009007207ac0c3819b10424da20c3c1f903ee1b5c3688187194631dc623800f0ee243bc3b38f09185a125c65a804122b208249c98ce30e4613a20c3c18718de049c61d418783f207dc0c38c3f049e09660908c24849f011424b8c9d07c2024c35580730f6d061e093812d183a) (ReplayFast.packedGroup 6 0xb72112c155002e007c0a99345279d05de112843b11ca131447a834509e22234471845506b60ac40bb443b844a131400b802908760cfc18484f102160e248598659089a22bc4ac878f12111136859865906120cfc22688ab120e041413d829b0f1a1e9428e444d86be1214184833f053e0ddc3d28839260a136444e93950887002492d43898e220e2221dc225090a131448e80170052042c449849d020a15c217bc68d0ad5089626280170052042c11288f5087622ac48e887b129a0d0c17b84e3089a256412c921d0886241a226c87b0a3a1e943ad92fb08e6250a17bc343129a141400f871109c225641af84df0a3a0ccc3d18245128642bc05486f9067217641e182d4844b05540ab815909e6089444988a106121134388871b115e229c1af84df288a4fcc44887ed0f460da434190af05ee1be498e81430bb20994444444d91260c24429834b02aa005c0ab801f02b2054c271844d115e0d7c26f93f3288a1e8c44890af06d21bdc37c86830bb20bdc9f282ef02860244441826501064d843b68dca889b096490e889108871a0c1ad810f276108962798029002e042c00f810509ba20f43ac8763215e210c28782250e220b942264225922a219449085190e3613843c492e32222246447d86590b3e4c749d3927306d21274a1388d71222232c26984431eae089486c4519922a2194271847b12324e9c7478911097a11f448545118e36480a287c4dd27d113ce01480170216007c42e888d11ca23c4279811b11c6143c47c8711089b4754062844d09c5143e34687ec89e713740aa815906d2096447c835f0fda1a0c17b93e505de043445a82f901060c6419992810f4e23bc0548755067204d425e88e889e305540ac836902321a8417b44e986264b52262c029002e042c264871709fe005c33984c5093e0e9c26ac48109c5132638b921e898b142c27f93bb277e0d5c2e844b38ce642ca24ac34927a511e60aa81531a6607b4441446990861cbc9f9445585fe0c0c472444582b2054c9a443b58a320ed492187ff00021c82220c26b0b164f3a21dc8f5061224721d6c18f223d0ea605880af14290e662788991132a16a44cb40338e821d14411880500650976130825d01f102fe00d8011017d0d3e1db91a686774dec9ac4339873643cc268849a8667136c0579280863f1a94351805a85c34cc400a913885bb0d14703837885b319f4368925b090e104c22c918d05b2086424886f085b3104c22c918d043210fa16bc3b709690b262099346858f0d0c05b851c85831ae418a82a885631d6c41c90c0855f04046b742a9893a435c24c42a18e5a03b214fc35f052b0cfc26e93d2852711dc271429189c64efc33990b30f7a351402990b885171d6c41c935921961b7a140c3550dd9002e382800b0e0d08b62ff85f900b5087610e822d067509c6893919284b31c449924253a56e3d1a127c35727ce0a2c87885b900b5002e2ad90f10b26002a122c10506124adc09d423b8aa648f210cc5930aba016a0fcc71b0b1219120fbc759106e07aa0f3c4dd2502079c02641eba3e244440f3c0a90b3e48320eec5d9248d074e3f080268033006426241c780320a020e2c0192881070e00c8f20837f006496441ad80324ba20cec0190cd1029600c80a4832f00649c34195803217ea0c3c019032d05ee00c85e882f300648f64165803236ca0a5c01925b103e600c926681df006496040cf8032179a066c0190329032e00c91d680ef00642f5407580321a7a034c0190561019600c915c80170064005405b8032143a015c01900550166317927e8073012403983f50786471c1d340338a2a374c96240318622447a011c1bf0475003e025917c801301640d180330046003c0348569001200e401886c528aa068c26a805b016a115c404934d00e2496202dc1a309aa117422a8077241e09443e1934c806300640d181550ad2003436b833909aa1b541968535092e07148a9805b00f6117422a8031053e08e403292592699019631e827080b7003402d81b30431016e12c8c3e80b3008c004800f02aa01640e2853500d215a4362800f00b2016c7a74059803200cc0118059001e055403485690012003436b84d50daa134c03a928f0a86032c06680ef0ac6143c3268511038e461402987fd227e033c1d98c3900ca45ac0799267181903be0068c590d8a125c0968c1e819b003c019807509a61354006928f01960024034802300b215a41968337019a1a0c2598b3f28721b12066c019001e00cc03a84d309aa003494780cb00d201640aa86d70daa31a42b1850f0a220eb2065c00d0942128c2528c6903a630e203ac019001201a4007802300b2055400686d70daa0cb4369833709a614640658535092e143c159853d0ac615cc25987ff0ece01d453f8b45167e05a40c9803d16561a3461a4075803201a428c8009001e016436a86d702aa008c06585350a1e125c2b1803300ea033425183ac819b327c1488c2880eb01d465640cb803201a4004800f004605542b486d70daa032c298850f0ac61b12065c00900d21464007803300b215a40658ca7199233e42a1918505261ffc3fe8767227e1b140b480cf0002312c1d984a103a5032e0068337065a002415a80690a32003c019802300b2032c06681c70a86461402987fd227e033c07785d7187d03be149812f189e052c5f540cb801a)) (q (ReplayFast.packedGroup 6 0x9615180bd04ea009410480290c7a224c0bb831504c502f601286390546247405e889310ca055c0a989110cca02bc905859f04720d4c0bb40bd84da170c44988b9054624744328155002e007c0a9920d012202a404180e7018e491c3138624804b005c01286390c7a09cc43288cb11ae3c944888893017a11fc903859f23cd18f6151891c8c772fbc8f98cae8c730a8c01446358b5213641af82dc850b05540a9851880a312141de805081b31c5c37440d381b2034c01580a5050907be2c4826b03d307bc02381e88c5f4b148898ef489cf01fc2734579a38e3d3a28fc6730e2a506c2de85b50dda1afc19485790a3e016a2fdc48724b517e603093ac845714a429386e8843708ac10d920881bf0054008811a8147090406f9199014517ce05292368bdb39d408e8d68843b003410e4023801a008a2f5c3dd0c7d17a617f944489cf003427345e78c3243922f2c0450dfd177602585d684670cb411945d58b763a8a2e7c00d18ad0d1e0068c6a841f0d1c10745b986a24302166c3610599061e282818688eb11d42f945b186ba3ce22c5c33f0ca5161e19f8f5e853b003414e40cd86220332141c2831f0915ce293932e854b0034152454d86ae4b5a067c70f019d14be14386568a5b121416b450d8e164eea005c70d001513ce26c93f089e3136c94044b78bb20b8a17dc2fb04f64fda222c2fb24990eb61a491da84e30edc13842e581224d82157c34304890a8e17e817684c702344654257820a0c2c27c41c7a6a21c22014c1c700520a8c0bb8445065a0d4c12b88d3075a1dfc8e3894284af0a8c0bb81c7088a0d4c193802902a6095c13182e5055e2352172c2a30052071c0bb8445064e0d4c172825782ee054c38d8711055e095c1ad84f112110b960bb815304c60abc172857b12aa49cc43f42ed823246c20e3c0290546071c0bb831105f205dc26e83430cf642cc15881010f4a0b1c1c493a91211071e0e382ec875b0d7c1ad89590ae6241a176c2f905460d0c0bb8311062a241c460835b06ee05dc01487a70eaa121433d90b3096e04040868131010621ea0e3c0290a16141427f850d0d661abc90f87bd0526071a172c9470c46235212bc153055e0bb2046c3530a5d00a6046921b011a0dc428681770da613fc282815903861c4406293250546095c26e8017003e00a401280bd075a0b948ea93b5044a1534048835b09e622dc056852c8a9b005c26e801f044a02443b084f382aa054c9b088b2875b21dc43088570b560d6c16e425782ee023412b83530a990b1618783ac84af0234388808d129a007c01493250236241c12b810f11a60a8c00b802510f602f40568dbe84af03148ea8257243609ca046c177058a0be422283530b0e162c4a688d309be0c0c48384f30d0602322c5c58702ee0b1417c82a302a60abe26e92f3282219643d282af0571161e0bb82c505f211141a982a312b2235418688c30b0e47c43b188430b161f5c4aa458b8e3616249e7826b11c221fc97085af248a251a176c4dd12aa171c176852f82b2054c23cc2b508da0aca176c35311a90b160bb82a30a0a05542868159058a1a0c3548311088a0c9c1a982ed0a5e256423c88d48b0f02b443f452f82ee11141a982a302a614bc4a684df11a6054c15181770a5e0d7c2228353064e055400b8157004a161c05e8ddb2472050c3d18db5215e1bec2ec824104ca237a2c3c0ad10f514be1af834309ba14ba162c177058a0c54014801f09e6046c1518155002e054c2c383530b16241c4a6895911821a340878ead1d6a069c75f91f31a5d162e0bb858b0b6225422c5c35f0b1516c648488c3021e16c427c808310fd16c60ac8153020219ec15d458782ee0b1418a8029003e13cc08d82a30b0e005c00f80910b6216e448388c126ae21ea2dcc35f068613741bb87a3215e1e24463876110c116c64ac890911aa21fc2d2c35b27324a122c5c34302b2054c26e8643257e0b1a2c3c17709e60a8c4a68901119e13741ad876110e50b16014801f02ee13cc08d82a30686054c2228353058a2534480895109ba0d6c297c6431a3e0b1a162c34302aa054c29789591212235436684dd06b6043c7668e9b1d620b141b981390f461e943cd875b041650da297c35f0686054c1bb87a30f4a42bc3ad8789120e231c02691f1041a14bc38d8f2a89e7055418884f305e511e626e825310fd0a8e45582a308f2214c28584ff002e00940bb844506a622142e780bd1056483444e447990a6141427f8177062a220c04184410b1e1af41494441802e007c048815502b2054c40d827704ea498c5f28bd503522f5a151c8ab08820a8c38d84d485470a8c4298155002e007c0a98897012602140bb871b062a372c441444191560a8c00b801f0d7a161c2c488970126220c0448853248a22742318d610c76365a151c017003e0a8c2c38589112e024c4418089061a354431c8d728547005c00f84790122024c2208889279e09b444281f510a61c6c36486590546491444e457b8e3649122bbc34525321b7a2bacd9f1dce0474747457386d205540ac811922ad15c61208f10844b089418a81768ac702b409d454d8da60dc486c453d868202b4122452f920e16ac481452d82aa054c6ec8d0b034e370a28ccf031aa2069c7ba44f382aa007c014815926ee046a262c791275511563d2844d8eb620e40f5443b8b3e) (ReplayFast.packedGroup 6 0x4dd22fbc34306be0de43d190af263a471c43a45cba46e03749fa8115248e16ce8ef82d48ae70cbc8fe88708acf1c5c8fb44d5865e25041c283830ace255c367921f0e2e254c454813909ba07dc26a879d09be252a26ac4dd090a13547b283031209159e19791fd1281157e6c7904f256a40aa292c3a70f79141626d84948967367c81f92b520b90cbe28881c5065e24c4454887908c6157a1f7c37f070202141f7442b8f921f4a197c1c506fe0cbc282889910aa1494042842b11621c342a688870b5a02c43a7442b865e21540e28899010a1494282837f07020d7c21585e1111648dc08682fd111e0c249f987a90f4e1f2c3aa83ef026212f408084b3114510ae19781c50a4a14141af837f07061c5c17e888f067e0c249f993910f4a13043e8842b0b3e4efa292c46108ca21aa282c505065e22b2282c32f038a0dfc1c185a909b20d14759883f0faa10ac230889886d71c5c9dd432f865e0714292836b0a0a159c19784db05fa220442f835f09290dae197836b038a1496230886a86d70dc4282832f09b60dfc1c1856700160dac1ab83550a4a1f6421680b310b114961a1872f0ec6484c46493dd118914161bf83830a090dae19784db06d6002c1aa85248acf0cbc43e4525a7d2217a267c6830563043c2c541c588ee0ac40e285b31159071615881c5070e21f20e2c38709c6071415884cf128a07141a1841323f6256c1af83790f4a1d6c88e80a9048a04ec94d88f6899f157c232871b12a50e1e38b84e2865f11942af430b84fe4c52158c4cf065e138c38d82b10e220adc1c342b189c61c6c0e2835f056e0ac496d89408563137409c83450b960c2ca0884df0f4a0ac449f432fa3f607141a288b106be138c38d88a928221e8c3d290af10723acc44f839b082610fc2cf93f10dba130432c8e430df2126444585d901ba0b8a15bc39b065e1964943945d0b3e0adc88e44d586be0d1416393b90c85133e271885509ba04e40e291fb11020d7c38d830b09be21d4292848506063d9443141c590ce11dc0e288950556247c26e835109c61c4c48d85cb1226133c1cd8763065e210c32c86e10b3e4a1a267c35109ba47c409f80a90202159a0e2c923038a247c267891b112a13542e584df122615cc48b45cb86fe0e0c23285048ae70edc1a7822d028603742ec84b911b207dc34183652615135644a84dd02721b341c283830ae61e740fb8912899f135448b84df112a1b341c283830272133a26ac477076e138c6a2814308ae18dc20d8405081a012403341c592461354149889512361b4423b85cb0eb21d7c85787d50bee130426d8e431226236420980dd253e1b9c0e245f782721b3c1bf838507061e7426f8917238e244c23280af0859172e23b85f31226104c1cd929f223a1b9437385cb093e003c0e245f382721b3c2b9813d075a137c08088e7122e19fc85944d58e3213522afc37f07064bec26d855e8b671c5c149457386fe0e141c184db015e1e743ac87cf25f610b4232891a8ad71e7c21645678672244a292c3510c860ddc02686590f4a167c3ad928726b20404859894b0b5224fa28fc59f253d0e1e4a4835106fe255c4408465015e0e1a267c4dd099e1e743b181f726b6244a285c5a9222114162d485b286171b341c28383099e1cbca08413781060c2c09b424b831e0c4c1b386eb0496099227fc0c72585110641e933d0ad50d1e0658459224e47542ff9430865f4b8c77b810110824cd4954431f8b6e016a172c079108d0b661338324808315fc0b690ab0ae61f6c0ff866b00b50096020802485ab11cc8c6429781be468a142c12d1a21093e19790da817b16a405e422d88e60b52112c593274108862aa8061010d05a614b80d3a61205a200bc01701a5086600b851e842b005c2f941c5802e0b620d6c0170431067600b822c832f005c18f4195802e093a005c0170015006600b801882f7005c10a4179802e07120bbc0170359059600b819c82b3005c11040a5802e02920aac017032d054e00b81948297005c0bd40f9802e05e2067c01702c9033600b80f88197005c0a54097802e033a048c017019901de00b80ca80eb005c03b4069802e01d2033c01700d1016e00b805a8057005c01540259b7a14946e4401f80ce47ba00bc097044a068c172815302aa009400b801f01221af440d409789fe05540ac817705de110404b4177804a055411281530ace0b9435b942502ed025e0128155044a054c2b384ff0346005c00f82851f563c0c7ba8fb1012e10041fd83c51f4a0d1c6de806b23a2479227fc02502aa08940a985670d620b92220c225061a0c1447d42e5844a068c0128155002e007c0a982e4868f0894012815502a63c1c7bc81a51f4d0a8e090812d1d6d098e090812b1a410896012822504c509b61b290b4834f3bf41368f9b034e3682136c1b5035235320d7c30106e9058605992df2425055e26e82dc81cf05847c38f2b034e35ca05ec4d905b900a633a8dcb1e0206bc7b54025804a00a42fb815502ae0db49aa408d82021272014c0e705460234014891c811b0a8c01482a3017a05dc012826704da2194449808d0d7a020c220426d804a099c131c2a304c5039e012836d004a039c133826d0a16141427f80ef02ed09b61518155002e007c1a38c8304c606940d3863a84c700a445c40e7854602f601488931196246443292731239))) (q (q (ReplayFast.packedGroup 6 0x147c16e46578cae052c0c38473082617dc06e9237234e4dd407d84d70daa05542e4839d04a9195e0a58269030d19363c887a48c6b0d7c1ad8b768c4f146c1a3c663104e187a134c0dd248d080e36a85fa830f052c0fd818704d243ea0c3c14b0b7e006491b92cd01ba0db40fd834709ba4fa431f92f306be504432c92db05ba1e945d88b470b3e1d6c1a9809126b24ac486e80df0202061c1339427093e4d7c1cf8154830f080c1a981fb0012193497380a90472061c0ba805a868f296c531863514cd052e288814b00320d1c5908ab724e6288211bc4c1065d052e11b814b0c4d054640581508c4f08dc2df8347144211343d282290c4d0d1e2df8237068e194e22a866c868f08dc32985be8453104c23986d30c7a135c05d80b9091207dc1a382290055194e00c847323f6104c1a2866d14c6299c3d287a9065e20e43a584c127e2167c90680a90bde4a7c529415182a21f3227ac15109e9187e0a887e88997054438f42378a2208da198ca5b1056283a0fec1fd014908de2df8019046e0cc42658ae124e6296c265c4d90b5220ac16e835d156d0cc65d8882b15d108de2658019046e2ec42168b20846f137400c861f274e4fa41ae866d168e4a3416e87a506a619642cf875b282a4d640548101254a127c24e827524ca4a7424482370f72032c198806508ee05240378d0c86b313642d48cfb05ba17641ac8706899700641a284cb14c6288452d883314cd19361a283790f4a1ea441c874b1d6617bc5ce44cb8e2203142ec8a630996296a324c293173918fe5df93a71769187e59093a7163516fe288863e84670db40a4407586da170c1a981fb04d216fc30f92b1046602ec03a92e704b9052e209847f0b86478412a929f01760e8c00481f70bf6052c9234643810a4fba31fcb9100322924321863e8c8b11f48fd4643a74e2e2423985f701ba48dc92382d5077649cc5688643015202ec05c920b0056167c07d825524320e7436a81548c874e9c5c492470bb2190a31fc01914922e4431f8b95161a17849d38b8908e6104c22687490c8602a4905859f0bde4a7c5c045ef810a17ba321d3a71712104c239835109ba48342cf90b108ce44745c0463f972200649d38b8924e62b4436984730826496c244863d01760adc1a3463d8da6496c244841308e6441c88e83a5068d18ee38992fc84530eec16a40cd85c6122406640c1845203048b791ea8c6f138481f462985262e02313c66d28222c922ffc30916a117061868aac898b0d745924479a50a4d6c57041b9830206e20f3c27f1a49025e1ab800a8033006426089c903ce0dc404b800b0b8225b2236c32125ba4e8a07cc7050d2203e20f3c1e713ca1c5c00c89e703ce27944b689c906be130424a87ef1365079e4f3896d03ce276c4e4835f08da01342d4851113c5079e4e4835f03ce11b617c89c90c4e264c14f830d060626cc4c089bf048b0d4c0b6827f08f107ae23682b48033025c4e481eb13ce0dc4386800b0a9a0cf41aa896d132626cc12280b30032276a0f5c96d13920d7c1a181eb13c60cbc4d184c513264df43bf87a313b603742b5d0af1cd2491a262ce1b012d0cbe1af90a91c8507ae04b89c906be0bf44d9849509b60cba04bc96d13ca272431b89930bfe279c04b89e3259a07ac2b5409789ba17d44d1835d092a26cc1b887130e0e0d4412c8097137e05d418184c50c52138a2ffc51113c607ac2ff463986da43e231bc4dd0c4e279c90d89e30b8e0d6c12c89be8c4f188c4ed8625889a17fe3d294108be74dc4a0a45c186aa4fa44d941eb86a21d6c41c8eb303d6276a2b9c71121ed15ae98389a2865f17044ed4197832e0cba2afc48926e913561a192ce897711c415b44758d3a1a4c02d446984020292164c4132525033e1d183a5033a07dc06782c90e1110b61ae92da8857137c9c843ef80ce05221c2c46927e10e0e238929e86ff19cc9df93210d7d0bee86782fa838f071c8ea434f82860d3a197c48506e2019c384814908a612ea0fbd25b0912032a0e2c18105a10546197886703ee248c0e2890d02a2118c233891308ea246a0a8c32f038a24340a88917097a219c0fb892307de47f448941f783ee0cbc44a41f78d9e054419781c5121a245c26f81f712260dfc43341f7865e07dc264891e83ef0544197891709be04e43678385070607da1bfc46309a9054619781510712248a0a8c32f038a24342ff891308560cbc433832f0bfe244c44a832f06fe0e0c26d8151015e247c21687d90ec614442f9442b88c6219a1f7c32f038a24341bf8383112a136c05783ef085610b226ac4db06fe0e141c18139015e15aa0a8c37f07060542259c8390eb616e2197c511065d0e0633982a8865f13542b98625065e07144928381097a24fc02884851eca23fc00490a3222e1e9420c875b107205943de849d086e03644a285b9113d0e0619781c5124a0214233855f09c20dfc1c084b28c4b13542b981c50bee17fc31384670c49189e90f8473038a0e141c18899125647ec38b8139127624dc74f84df03ef07dc26e879c8c4b487c23981c5010a157c25e88a311ba1c5c1a1835d129e0de40f387a5025a35ba2afc37f0702157a2ffc1c50012471a2fbc413246e037492382d50c0650c425785cb8012135a2b9c4d5065e071443884130ae6220400484d710aa17dc42d923701ba172c07d82d5095e) (ReplayFast.packedGroup 6 0xa6415a429ba64e09c214cc4c30ea1083e2bf805a84170d6c1a083730f4a04e4082827b041508362af912684171e343ad813f02760a6414d84c7041a082c10743ef88360fba396c3030e530d7c3d641ff83fe4c020f5c17503d64de2005c35500150b9617284588e4b0d9c0c7831300d24f6a145c351051507ce0f987588e4706aca1894048e43111c90b4715889e05da385d02d20d20f8c6c8425f8896097a118c353046107161818f5d03890ad615a883c8987130c39841698a4605a2255c789021e12aa300c3b9080911a64de80ad158d079e18881e6856b04149bd400786a60da4188827f1c3e4e7c15a92f125de0ab403480068883043c22043258e164ff2191c7150fdd08c60b6823083fb0b8c24e400783fa001a135c33f02ba1804191829883df0c4c135818f03de005c1928469276d1c4e087871289571a3425545bda15e1e245af45b58d120d1a10cd41b043216f42da80688e3f1e8c9be471986be0d6c5b8471381060c1409a44b189621afa387c5ad0df51c262d68b968e0f0c0c7ad46ff89061e7237dc3410efe0c8436546eb80a205920f6c18f03d91b9e4b280b1140d1b8e1cf849e8dbf16b43d046dd8b5e2f0a365d21301664dca0e2c30503891abe4f4843113290d2e1a8834a8d1f25bc90989948c6b18d405780b1140518d6870896087530ea44b980b3133111c6209847080830c54020462f836618ba10dc00d0435140e281868e8b630d2431a42ad855a16c217bc36305ed0a4638b82908c7b0cfc31e46ad87ea4ad21dac06d24610b660fd82d8858b0d9c16242f7821e0bda0d4c1a9076909761b6825c8c7f0f8449e455ba5f218fc2ad82708d570d141a18a5e8d530d741af8b1e85770aec2cf926a8d4f0c0c28e46a581662632114c35304511a8e1ae937c8d43192c1a3469f95e216a45794693883a50a2347d17903591a1e9eb8140838f1acc25c41198232071a114c839045119fe10b817522d908a66d482288cfb1b5c9c6463f876e4be4893863e8ceb38cc0718d588c0f164c2a986190c0d17062e08e348cd304b468a46658da6135a331c485208e024c03780731a8911c623885bb253d198602b8661036606947ca4661a00606a47c1416b82d64c646b9434b869628ca142d4031ba204bc142465b89ee389a32bcd59024e3482324c59508b102fe05f922e8c8f39bc7d5811f1d7918fe7ac86068c7b0d2c1a48a4c8c6b09ec08293ea8c530fb41f08d768b072e649d38b9a8aab15842aa840c8a7705d433c85830a7518962428f6488eb46c434e8474838f1a9c0e345ff820a2cd22fdc3a1080917ce02491348bdf0d141a189708173032c032c065017200aa2e4c11f2025148683c90771d0640b4290864b02d10c2e188830a8b3b167402d45bb8b9216ec02d406580ca00aa118c1fb04ce08c22e0d2a11fa516fe7448ee1023e402a2d8c00d267d0e2e7a285eb071640822bec35f06ca2bfa299c125200112662be858300b511d6242816508ea0e8c24c406580ca4a4228fd405096911e603993d88823461c12a41878a22061a1d6c309020a4c0a169c47d0736101a0c3c187099202920c3c3ad014a0b4c0c38bb1278a2efc1af82fd169e14145314187803202941d682d30ae61c5c1498187176a0d7c23c418788ca0bf428f841106be4b6c1bc8a530f5202143a580ed0ce637140c3441194ce2d4426d93e885a70eb400c82d317622c841ae92db14c50b4e00c83ad014a0b4c58d8a5b0e2e10441ab90f10b3e0d741a183790f521cac2a68bb50bc2184c233864888f30bf45a38a5b0686041418483730f4a19cc3ad8dc5030e04ea169c019014a0eb438b846505fa147c169835f08224b6c1bc835714421ea487885e110390b4e00c80a50e2e119405282fd075a0b4c23c8a670a0a2d42169c0a50032487406283710a9a096407c82730186061c40f867100c2378c06c8de708ee4f342248f430a66037c89c8de11bbe206c1698d0a882309cc20843ad9712029400c8a49015e2e4417e8b37075a1d7c3a587170bde18a228fc343067e28c227ac37101f1054e3488152898b02c42d6821282a3146c0a8447f8f2e212a110c6c30d9208843bb447986be13120a8c1512445033e369925b091217ec1b880ce8823006406181871bd90cc620884f484531d6c8564187830e02c40578a0e830f2b840568a5a82971c6c6a540a5814a2e4c0c3814b08e6104c2fb939704d22f042ec8a6506be0d0c1bc87a30f4a42bc3ad86f9098217ca0c3c187243e052a0c3c187014a2c8c0a580190e36104c239835d177a29941a183790f4a1ea43ad874b0e5608a45e085e1065e1304a0a80a9241a44742cf8ba708ce184a114c41308e608a431e8aeb015216c42f7859f253e2e9a0c3c0a51725052e052801917262ecc53292db06be0d6c5e0825916e902960528187029616fc00c9397066211e43d187a5215e1d6c94292f514ce0d7c53185c722f609a223cd4110b82299c90392730b3e2efc38d858908fe09ac323433195da189450740a58b7e061c0a580190ae6147c0618331246e035c05284790eb61e942ff85c12822063c18781ef0c7d17fe18c94110bfd147e2b980190c6a0cc426e876115c22b241818332830f16fc0a58187272e195c13485d903f611cc20985f701ba0b6428f844d0f4a170618c94110b81147e1a28a6713f60d7c18693910982)) (q (ReplayFast.packedGroup 6 0xc40e142058e2203120c8c47d070d04de088813705fa2bac26f81dd1a6e265c1978ab906be4b6c1bc8ae501ba15ac3d1413783ba044409b818709ba0d7ca0887ed05ba1e9434685a9089a2b1a09bc11106be0ae40c3931d09be1d0c37c86830bb204dc4c392db2822115455a413786220da413f82f1058a09dca0887a503ce0cac0a1826082232ba41c08ad3026e077412c8af105fa2bbc14684df11a20b34539831104fe064417e8aef03ba1374569825915e20d7c33d8111057a00ac10284750df2176421d869288eb2b4c12c8af105730d141af90a8840b19ec18882050d0601a43a1884f05710b361a2835f09be0c340269391274a16d43f6413795a60ce4184825915e20d7c0ee829f020a2bbc4ca8717070e4eec3398329026e29cc189819124ea2b6c25e80851cea49246b44137820a4fcc24a87a709b61d54571813708fa0b321c0c1dd15a60e043ad87a509aa2b2a1c0cacb15d20e0457782fd0e2e0ce423a82b087034d641c0810506710e069ac810115962ba41c08ae30cf64a0c56d8995021e0c0c25e94190eaa1e9c26a44758d061a3490e8af087034d6c347429187020a421a5c4850d3248049f1873f0aba0aa47ac8164859b12f456d4219820a19fc9ac41dd843228243d0834b142a0b34507835f0e2e1c6c9f98a1314221e8c05e90af03ba283210cc7a114120d2c50a835f0432284c9f987a51072480c508838d0f3d086627187a1069628541668a0f12be13b410c8481140e282c25e847489db28243d0834b142a0b3450793bf0b3e19cc271845f09be0cfc1af8a11065e211450185d9243e0a4c3ce80dd0e4613b2166c7a114120c2419f834b142a0d7c9f987a3090a3d94503827b0f5a46c434182cd246e280a3d6c7a1090a0a3435182a88f431444504834b142a281417e8a1306be284405e8a0d28221e8c85787a103bb0d2c50a84df0f3a1be40a181dc8f430d3c507434ba4362844504895f07121c4412c8a0f018a487450385d90d06043c18190a30b161e9c502875505fa284c69b8cfb141a19141a58a0a8f3f487c506479d9422137c91b8a0914060cbc69b833f05fa28121bdc0ed06f604ea3bbc46527fd140e209847305aa140c22c441188e6104490646358c6a02b450f45b3a85e16ca36fcedd2006047c74146dd8dba394476581291a591b7636e8e77023a35b236ec123023e346a362ce931dd2047c80a43978d8a0e5c097812d1a1d1b166918ec70256392234fc3a9015a2982237c69f08de16b43bb446f8dba2ee219bca0d0b56297a159ca110dbe2972107c337001a0aca102c6c508de1614107417182e2081401547958b5214023bcc65b221d190e0e6892886732ce40a8c9b514660ce45a492fb0ebe1d2c05781510c860a4c5a04339a43e05460a8871716a5054659c89b502a22cbc1ad830314660ce41998b48867305445978a3309ba0c0c1ad83450f3a2d3c08783730f4a1e9c3ad8755027e050408080a906722d041a5c4bd2831054659c8a3306961e540a88af90a1210b43bc479594662ce4424875b0f3e4bec270879482a309645aa8b3906be28cc26e876115821e745a784df11e61d0c37c86890d0a17648718a85061a01349d283330b2205423cfc4dd0eb620e4145941525f6444426880a926362d223ceca33167212147b28b2f0f3313543cbc4b30f4916d62c8864b0a3616d23cad21f1691158e1a685628f1f1a8c85947798f4a11345a4471d949a02bc5c6468194a22e8c5bf8b3d053e2e82296c0dd05b10ae6340827f061e05cc29682b9067a1c723abc41b22fd1c2e29391d88daf1b5436b805a89eb1c4427a41538e22054c1b7870482a7054c79b40f1864e03c2375c073078515e62bc87b88d4719f437546298d4618a43ab870b07be40da3abc3eb282d0bee19f82fa866302c42d68210832b1c5c0ca414f8b5616a456740ab90721d6c1a891f11dee44440a780ab0a360cc2392d409159d11d617f82f7021e1e643ab941880a319f4028848508ea1b9e0b282a88cff1d743aa813688d311a4373464fa0d2015c0da8d8e82bb2824515815d13e915f641c93d48a4715f4589836116c10a26327828888ff1a3423f44ab89be12aa27dc4fb0e4905a6006867e81a7148c069403d807a05a23b4c5ad01621da2373c6e714791c262d7870885f70bec9ee47778b562eea37fc6ff05151dd61718503224d1dbe56785a915a91db61d489e08ed73b7c83884a520a909b62f0826c8ecb0d741af8a268ea32904532878914d91d3e92f8e5f081511fe23f87888d3f1a7c57346759d823f742538fec88d302bc2344665869e061a286c34d26e650da1aac3550a1912a61e99056882b19d47e443359db612a4827417182e24e7419a4107890a199420a81068e8b08049484397872e34a20c9c6d324b500c60c980308707104c1c1452d82e64bb224ec0cb1ea90d3e8e38009032f0d3c2964107874a0e8c0cb40ff81fe041c07d849c8223044407f4741808645f239ec69527651cde8e381868e6b3f8c7bf8d608e631d6c9d745c789ba171a351c6290d4508e60b284e88317062c1778329047118a639886290e151cc61ed83e707d235ea365cd911de20f546c146a3a876363a32fc053074d098e9de82631c8e0494688461f81be175a2afc0110215131e30f88270cbd130e3d286a288830d3436542998d061102099c1050266) (q (ReplayFast.packedGroup 6 0x4641928473028e0964160836105fa0c0c0a9820b092a136c56c4153957a493459e4147828e0c94566414784b20b0417e8b3304f60d840fa878b0b62196406c86ed064e462c89687050c3a1a5c5c182ff09d62dfa08cc11921ee2c2208cc2fd04b203d487b854d15ea26840a98ab281eb03d452b82fd145a1c5c5228969023229540a38a5906be4fcc3d287a90ce6386c9df84e30f021f44395921f03ba167c22f8a51018612a410886130c2e10bc3b48e051c16058c2ef863e828f03d452b8a4505fa28b438b838904b2487452984cf0581046607a8a57020f11ec1c340f5948a0d640a38a5901ea0d6c08c82c081eb03d40c98a1c81eb051c52c86d9218a17d452a80bd06f229443d2883906b2046416084850bea29541b786d309ae105c08387bd0936196408080f522860bec2d58a2d2186282a0c9c35906ba12140a38a592436064c52a80bd14a1051e0a382c103a60d6400482ed238e2942176c14712d20bb437986d90a221202176c9690bee2944415838d14164c5c52a414786b2051c9fa8a1c828f0d64910800906be19b43d190af05da1a0c37a85d9095a051a176c2ed06b30d642888a5486b3294c1ac8a5909be0d7c36c90c5065e02f450e85f714a10d6690d89690db2431452a8711040a176467d921f14a10b2e22a8ad885832d641608b69068a26ec165871106e62d8c288835916cd0dce1608b6923fa0b2e165851116cd0b2e5b5811b017a50445b187a5089a28ea0a9c105067e02b409d81af0ebe0c8485f811b0f06084c0a9859f0ce20362160c9bb05822b1417e8b2b0a7a28ea160c3251376159c5b1811b25b628ea14bc581074d03fe14b80ff022612d214bc0ff24561acc271411b86b60d7c5b540ff81fe3d3c14982db01fe01ec92f811b01f60b0207fc525052e397c1ba840d0a960b6c03d817f021a0be42b5847f14b22e1c1ad834306e61e8c3c982cb04f62d14271811b0d7203fa23fc47f030d15ae2b5838716d115ae4dd8a3b274e2d8c0a1918c8a970b6c2b9881e8a4b47ec292453780f64e0c62f87031d51149672f8375081a0a5c16d817f021a0be4292838701491496271871b16ce11fc5d6437585b6073488042979cbe0b6c1e280e7039a0a5a1a5c4dd06860de494687a50cb21d6c29b80208653192c2c8868b0c4d0c061a8864d06e90bce71781431d6d0bbe34693c706360642127c36905e60bbc0a1824e81cf039c194830106963612113c2271e19147e7ef860d1fc113f627e851f14ea2a9a28fc5ab0b5229c227ec17514e616bc557420984121a7c3b644a9841212a487a80ad14a112d61df83b70d461e3c27687bd005600243ab448d89da14921f7c54b24f9019e0338147028a147a0a3c14700cf13f41f780d50196019c22ec48d09690fbe27e83ef08b90a8e32382a31c8e049c735453381621c940568a4689fb1a8c276c7bd00a642ca254c0b121e9120624084a9170a4e9c52244a9a87a4b6c05e8a56890329545c1842d162911d669581211a311116917880e88773b9c2e48e8e875b39ec08f8ed0871739e40908ece863f11942f084fc816302bc05881dc85ff171418f40b7868602dc28442dd861e18c20f9c13905fe09ec0f9883c85770d4c94682dd0cb20aea1c0cec50a66359a1a5c32907a2366219dc05728564fec6a3432981ce0c041f383cf1b0d0c061f583e9095103e638880f881cf1b2c77883ed07ae4142014d21d01ce1ad401442c5864e4bfa13fc27f071617ac31642bd9fe640142118df285730ae4186830516b50ae654a830315190ad629a86f084ff0e2c13f83df078e361a13fcd7b07a640920bacb8b14ba05d413f8bb705230bf4242829084ff05d413f8339053e0d2c5dc427f84fe1d6c3d28175061613545b6427f82ea09fc9ac417582ea1c4438b82b9177105d60ba8bb906be0ad415ccbb7053e0ce4099835f09ba1d84571835317620d0c1bc87ed0f4a1a340f38b6c856b04cc17e833927fa2b8c135c0ad035d05d65d88259243a2db4341810f02ea162c19c417584b22db45d88355176e05d425e8293173d05d609983030b4a2b8c1a18bb1021e19ec19d810100422a9438987ab02e906be1a183ac82eb0d6c0d7416189ba1b3409c87a30dfe1e92099c17513d2386c0ba89e9139625bc38b93bf0b3e265409989a502c20ae2099c17513d204cc1b4896f13960ad44f582fd06720414184871727760ca49df859f132a0d041af8373249a1e944ee87810f1a4f0c2db826b00d2510c4c1419186be3cb2099c17513d21b4415e8133238e0062099c9c102ea27a44e58303057a0ad44f5810f0d1a0bf40c8833912de275425e8132857b27044ca89cb13ba25bc0ba89e90e2e0ad44f5836302ea27a43f7844506710ad60ba89e90e1a0dc42a6800b1396265419c896f0612096410589c0826704cc26082b482eb25bc15e87a502ea1cc419c4175857a1e9441c86d902ea1abc4ee844d12dd05d615e87a506a605d44e081e712dd05d64b789cb06b60b141a982bd0f4a20e43ad87a3215e01349d291f126b2167c32c80a90202008493281750b7200643c484f513d50b161a982bd0f4a20e43ad89cb12de4d6477b81e7020219644e080210602260a15ec9cb057a27ac12c802713810af6a0889ca8573487c4ee427f820209de33d90b283871c5c5cb4031861e09fc1b48353000e4bc4977866b00d2) (ReplayFast.packedGroup 6 0xcac14141ad80fe10f43a2802b0ca2123c0d69246854b003429c805509ce008c2bc81f100720a941f88714854b0fc413fc64104d604ca137cec9201a04946b5426b9f9e09ac28f4039801a1144006802f038214e42b280390286048e091826e84d73f3c30786111fc907c600680550af200bc0e085390aca00e401184e7054a09ac0f8828484d709ac006802f038214e42b28039004635447d581251d6d09ae152800d00aa15e41f8802f038214e42b280390046139c13f8415025a04bc688826b03e317741cd81f1018509fe13f82a5801a15e41f8802f038214e42b280390046343422882848247048c1cb427f80fe0154050802b001a15e401781c10a72159401c827f02460e5c07d8f1a84ff02841cd921084130824573427b80d6426a0a8c04902a109be1cb85ed02420494689426b8cae04bca06415382a604bca054229a82608a4090812b1a4d090e8359005025a3a12114ce811c96049468a42218c52103c03a421188c201d20f7c77502aa0b8a091c11f024e048c68b41d3884e3bea0a9cd8f024e349a0a8d135056a0e9a0a3c073088e445c1e141419f52377407082f28113022403a40e7881a039c03a411b8c9600f207ac2bd1bde10846f840e9881209fc03a40cf83a60e3203ac0cf01ea01d40748b8506a2051c5c3811b23b61d8c421850b24362e0a067c07516fe01d423980e9170a051c5c380f502821d8c42191110b3e033c12a414180ea03d40748b85028e2e1c26e8351028202a40679106828f01d40a8807501ea14445c18147069e11345c0884909be17dc7218b0882a303a45c2414780ea27145bf93a701e9046e03a89c4823312148b9407580ea046c08c81530c12051a08cc0f502a226840a981ef162e0d1408c87a510721d6c30487d723e24d649d78ef722222acc054810115ea19642cf92a504ea29dc04c8711263d07be1b881510e1a153400580f5156614f457a415382a6486c0f780f5068605440a98259217e0b044ea817525f61d6c3d2930c83df47f40a941c58e36138a0add24d064211020a8c15102a701d408d4151a1ee48dc06e86051e9a138474e4119a59e0964160407581ea054408c807506be13743b08153156619b421682ca82a701d408c815106be13743b0815b15b64bd496d8ad882a301d44c7811901ea188c4e885f7089a130c4d0411981d201d456e835f02a248e410880e913ae056c5d5807515ba054407a81190ebe1e0c3ac8787215e02b409c835f24720be40a98aa10e364344367836903de2c5c9f98e9703ea2d0c2cf879b0616061c23d84df04de1764121415181d2056c5d5807515ba1e943ad815082a703a403a8add06be0c3491c87a50eb6056c5d5815181ea0466909857b174101d607a80e902a201d45d081c5044101d608c80e902a22d0c0ad8bab00120d7c2e1807501ea431458b85090f461e94857875b23c2496c05480bb282a130437c85d9091212720a8c0f502a20b0435384dd04421e943ad845502a505461148151023208841af92db0af62cf2122c30f0489054608c815b02a208a61a9834506be079c97b4119845203d41af80e902b62eac24a85050af60462110c0e913ae0884114c29f01e908864d78221061603d407489d70f320b02110c9af030e137c07a835301d2275c004886903da0b040f380310f4a49bc4be420588e610448f385b3248d056e0ad84c902b60d7c2fb80f5218a0de43d187a5215e113458b931d0cc9056e1af815b13a202f407489d682b70d7c07a92db02b6081210bd117030d084618182c0840b0d7c96d811902a507b6181835f068a0a5402693a503220ca49c841c58686476c3ad819d8f4a4dba0adc75b0f4a03a40ce4153a82a054c07492fb174206743d2872f037221440ad41b989be12cc0c3415b82b61d0a0ced4111741056e5d086f3107212cc77b81870cb21a3416080070d01046607a84dd174203a617e8717020e386c07a80e906722af4599870f243e2cf2074ce1b020e1c5c17e93bf0ce603d408c8291023606740dc8acd17024eec195833d064e167c4e28387015a117c09d837b0eb21d7c04080830f261d2c3c18a9305ee03a41088e970582031c0ad8b09062607b40c782650d8601842c9806883731c5c08c8291023603d470d810706be0c240dc811104d604ca0dcc7170232046c9dd833d01ea0b1c26081910d060d7c1bb87a90e560dfc0d7c45f09c506760808105093e0ce455e8b3309c610e43878b3c823703d408d8baf05fa2d141a481050e2e386c9df8b8715be167c4ec80ad027611b40d7411b970e276426e850f168a071408d876115be06740dc41c593b2143c5a284dd062207145518099061a020c1298d51033a2b7a0e2c00909ba00c456f9273214a2eb40f78b18837327641a981c50f4a1ea40f382290f2243743be82c105f20c540ad8b1903722a8a0e2c0090389067600484dd27d22d140ce87a5038b135493782c100622a8a0cec4dd27d22d141a989d906a21d6c41c81e725f647c49ac8ef70dc2046c5d180a9020219642cf834b246615ec15d8dd504ea085c1b682a509c2088206cc0d921e2199c195859c8327049472741638852109c73d41538952418a0a3c25905821c441ae8389040a4874341869101ea0464862921f014a0de4158810f033a1e940e2875b0bf2051c59e83151535051e8ed89d7017a04ca08cc0f50556))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c0018f0500ea017478683f700ae00d415a82ff0fb9000e02e8f0d000a34d4785852b000603bc03540038006001469a805d1e1a0ff402b80e302863852001c05d1e1a0fcc78383fd00da001469a8f0b025e3c0c07f8eef0aa2000c0028d3500be0a92001c0051a6a017c3e087c7232e1ce404580030286032470a406d80ba3c340028d351e1601b41f98f07025e3c0c35a8f151e7e128c37e406d8346001469a8f0b045e087402b8f0708f6067a02ec0051a6a3c2c02e8f0500da01ec25f913280f7001469a8f0b030a15a40d1881b036e1d3c781406d8ad200141108d351e160614205853f05ed01760028d351e16017424b806b8256395a02ec0051a6a3c2c789851500ba04bc781405d80d63c1c03e80051a6a3c2c0c283f10ad203fc777881b00ba151499587fd10061fcc884927902560afc72b911909420932035c0051a6a3c2c0c2856900be150c095812f1cae3c0c029806b06524caa035c0f30346206c03d82db03324e0c015820104b900ee37e82aa800b025400283f51e0e1004786854300da01ac78540059e0a01b404a8f0b0076370c0c68f07000a01ae37e806d051a0252002c09500d63c1401d8dc3031a101478385511dde07447a982fb261e00120c6c06b012a06341db8004831b073404a83fb1e1a0c940c641cd80e648c20c6c517012a3c2c0d18f512266395c3ff916521de107c158403b9e0a01b40358057012a3c2c01d8423049a1f94156406d831a025478584a51e0e0fec78683f51e0a145c0e68f03258e49b4777854500d6128402b800508a6089c036873b0576370c3fe92310fe6068c0879194839b01ac250800500da015c04a8f0b0b9e073478383fb07ea114c7868f051e22089c096853f0e76395c6e18045014200ac07b8f1a839b3c2c252818d9d3201ac2508143000901ae04a8f0b08060fe4783806b1e0604b472b81cd094612940c68f151d3246042f241cd9e1602542018f0d00d63c0c1ff8f0507f23c1c2a181cd2266068c3998eef025a395c0228928839b02542018f0d07f23c1c2a1830f0ff9063678584a1094a081a035c09508063c341ff8f0507f23c1c0c681a3039a3bbc0358e54840f470c74c418d812a0fe4783818d08063c342a183ff1e0a3c2c0c3828d0f7e43bc3d78e570bca35120c6cf0b094212940c68f0b0946129416f8f14831b440474c40959e16081c783821b1e1a3c5c04a86bd1e05025678582071e0e086c78681ad1e0a14ac78b86b11e2a082402b804924c23bbc2a8806b058609ec7a5818d0346025427285711c2909ee78582071e0e086c78681ad1e0a3c5c3588f150946082402b804924c23bbc2a8827a840f0cac02b84470b9e3c2c23981471e0a0a1c7869117040d051e02483a709ee051a195cf0b0b9e00e40bc8f0523923c3216fc2df1d310ca67f387fc864b14fc2298f10861f44fc14642ffa1de0ab217dc5490aa23c4405a8eee85ef112478842f39ad6359c0bc8d6885db00e46b442eb8aba50c2174c3430eed0a861508318852f012414b42e7817a27fa165d04100724202160c5d308de05cc6f4408b878a022a15dc3c50ad90ad61e2846a85630f141c842ad878a0e4a155c3c507650a961e283b0851b0f148a0407587c601d2145c3e500e90a1e1f080748507118c03a427f88ce01d2130c3df00e908f61ee8074845f0fa403a4223897a01d210fc3d900e908761eb807484370f5403a420f87a601d2105c3d100e908261e7807483e30f3403a41c1879601d20d6c3c900e906a61e3807483430eac03a418587da01d20bec3eb00e905e61f3807482e70ea41044171861a3dea0b4c71d1399058e03183ee82a71864385414ba87a148a085c50709f50426196820e81df014c1d384930885034e268817681a3137414540c1843e05a2053c3030415027636b80ee810b3a140b18dba80d314ac32f401d803a157a02ac12d0ea500e61ed80748067054c1c04025844612942518ebe80273ae411184a71f890006000803300fa03cc23b840f00a600ac01280128067039c01c84e10d91004e00985d6804b0004079810922424ca427080e7081e155403e839f0056106c36b917e800303cc02285e500de00ac02a871b02160c5433d9121028a13840a1800123861ef4968869d073e1b5c02d841d22fd000603785e5062a448433d828d01e60114015809d03460f1415f830b000e0bac03481d504e64b4c002823d04ca0094042839f000238e47c580630ee60612000c025035238b47c68f8100660344000862f09de034a042c69502a901a6175831501e646040b982ad02e201a202ac0f3008a042c18a93288073125c205402f810a01d2011c63501622ad2006c0c1106a00e40f8800d00aa15e41f880230aca01fc2738539005e09fc22c84d10b2a016c143841b0056029c8b582e902f208740be40a7850e14e402a852f0cde125c0be92ab05ce0872017c00d0af2030405381a1005e19149ae402f801a15e41f884e3005e008c30d814a8343029c00685790b260e0a053c53900aa00342bc80c1106a00e4017856500fe06842cd85991eb24494244802b014e13a410d80c28343016c243927a818300e4006857907e214e438a800d0a7201542bc83f100720a940d684e7034208bc06041a180724e3c29c8055001a008c01c82a5005e07042b2807f0056122426b859500b6068487e82611e5e) (ReplayFast.packedGroup 6 0x3b948458e3f0482043c8cd428b9b3a35fc01c8d9509c236ba0f8c223005e08bc03a8125003240cc65f91151da5047604392af002301a4008878f108d021e04382230e7e061a051cff7024e04b4769819b1cf9021e0438d9d0132078c7ed4087a0b602240f8828b041e40f480890710a563c8c03480871c063a34845811d1dca397c0a18f97014638fa043c4e50aa6112439f81870446416c7ed808703c23674808828b83e204a481e80691d1905460f59390814f05e41178474812b40e4155906a80ef01dc3804085812a029c842828b207d011e161903f057a367a016c02d09c20214293862b0e2e42842e6402d805a1b94023815100e60f0c38d865a82a300b437282e509c20884248871b22e5011e351802d85ca138401684f70a62088403987bd078500b638d82e509c200b41108437226a1234a13801123be11641088143045100b610884e1001200b417a8717095a17348ec8648805b0b94270807306ea17342e8835702a2026404981a3058e00b4023804505d90dd603985950b2611648d9809924921ab4016804703460b1c176c05705da41c408d8e8085db14841439033023639ea172c4e10a4e18ac35b87170b9a054c2ca82ed0f7a0b92176c527226a12340088846810b138410585f30215015602a808484170bb410542b3a3660b5204bc2b3012e0acc1ba8d79035236121bac2b3041e09848114373842245d40ba434789c211ec1a0858e85db0d1c0bc82ec868f0d1c104803920490d1e1a3902c86df0a1c8304369838206b48424359843641121a5cfef20060a1c8004347835a4142176c20b04360a1c81042cb83d64dba163c2c7059605e411e903a85bf0b7c1a3826105d90d1e6b1822f1fe10d0629480610d85082e1a0902b2046082c81b43418682413c0e09068868306a411e9056866f08bc83f428988260e8c0bb415982aa05641444335888e48a20afd333267604bc0af42838aea0a0c7188d30850704ac0928e5284bf112412f418389c2060a108c2830422002a196c52702f506de039806f038d06660db832d03323ed20d2c003034a1462196c1b7033201d46aa41a5834a06c46a0432b8302459c9c443298d2a4f6a185c84700224aba158c02f04fe03b2071c12b1c1e038c736421184220ac2168c18502f2355a167cd5b1f9608bc7ea42c7a0ee40c4143906e84fb423c833821b212d060e04a80a70c6e0a2c84240a7830a01d48224095812a367a04bc22f041200e46ba404d86c61bd2005c00b137a013412c89e0809b013404b89c706be25ac1a1851d0f521cac05389b1092a13040c88683020e1c5c12686730266138c2cf86bf08be4e02053c2fd0099025e4e38309014d01364e3835f001626f44b589df053e13744d8804d05f20c34185897f014a091426f89910b8e1c7c09990af0e3616243a186830d824a32026c9df09ba0a7c1af834310de013416393a50a36040432c90b3014a137c21581910b22151c350400b92d6271c437800b13c2025c4ef802703da1e9426f84b30031025e04b80a785fa26c204bc9c70016278404b89df0bd20a4400c40978016278414f896a80170dc41ad896b0016264404b89df09aa1e9425987110306061a005d21b02660dc405389b100160ca20c1c259137a0d6c181810f09ba1b64437829509aa15dc026928113621e8c3d286590b3e146c0548371243a1e4c3ad8683059e0b449ac827d020218ec09983990b424a941a3818312fd0ca62e389de814f25ac0538259137902ce4ef89710166265a17fc06f05fd0c9680a8ff903823ffa012c4df06be42a43a140138d660094009430f886645fa17fc0930cc6037a141c27f050605d217dd11528610bde0cd8d9285bf3fbc80080751acd0b6e7de8fc7035a3f72161c2c3043a01d481442c39b1a06b46c042bd83e2417215ac44921190ace159902b1aee087481042b3856601d40f8904e8567360c0d68d8e836f06dc7df42b182ea0a0c09942ad821e04d2155c03904c2366a153c47304a90a960be828d9d160474771427b856e2e3a12ecd9b041e4162126c717277d089e130822f2071081e10389f5060a28e2103c30d060627ca0e9d0091ae2083c7fe40f5857a074c07a4201856607742d6833683d70d0c1a081dc807700ec7dc8fc904c235620f4c35303d504d6111802f0269042e07384e100da042c10e821f2109042e6c69061030a417200bc26706260b64085818f002e4f2c0f4857f0b7506de6ac81f11f71066610e81ad1aa506363b58335094e128c76b40e5830e088c0178d9e8193061c1118d9e811710f404540959b4a0a1c6c0408b8c56088203dcd950412362a036cd9f1b4a086c6c6405f80be086c0d6904280bf420c0e0903c806b362c6ce81ad1afd001601a800500bd01ae111818680bf1af42ab94310d6a19d40c34005806a001422584490d761ef492384ed255d017635e921e807700ec11780391aa500ee6ab80751f6d001635e8004806b00d410e86bd1ac100d635e8fc6800b35841178fd28007001469a80031d3204947854003800a34d4785812f1e06000c01a8f0700ba3c3478584a30d6a3c52001c0351e0e01747868e5f1dde15440028d3500be3c2c0018f05007601d201acf0b000a34d40018f0500ea017478685cf00fa0fdc02b812b025e395c781804b1b86108c0728034809703cc02585dd054e00aa01ac0051a6a)) (q (ReplayFast.packedGroup 6 0xc0068511033d00360d18003016a11cc15392a7065a496c293800d033a02d49258e1706ce01fc23984e301161ac41c380fb01ba491c0eb85e7231e02e207dc0fb01fa0bc2006c8290169000e0d1800d033a02d403f8473000649a491892a6801b02d400680c48007065400181b10366356a0cec0b51c2e01fc239910304a248920cac195000502d616a80b5045906561248d5081d703ac2888339031e06540c3419982021e3a0cac35f068a02f4517879726dd03ae2bd819508e61bcc1a28339031e061c9b781970f5209fc01785f700121d2c07580ed24b6031c05487751ba906561a28963089a06720c7c34509be0d7c19780bd0e5a4dbc3f687a30f4a1a0c85786f90bb2063c06e9247145e23b4596824b059a2a020c7caf7089a285a028ca35167601440c7834316620d6c271871106662d5c5a587290cc901462888b3b04b22d5c19c8195146a0d0c9b7818f0f4642bc0288187263a10ac57d85d904d1065612c8b5716760d7c5a592db1469063e0e28b3b146a0d0c17c833923f62d5c1af936f0f4642bc1868303150e2cc4312818709be009498e86f90d062bec2ec818f049d025e203809682fb1134424414b971a09645b7800b14be0d0c1c4818706064b3c3d3875508ee0ab2071c0e3082904be1688d5902fa3f2208ccfc909c23f7206ccfa909c23eca062c2a7228a441a03dc465015e4d9409e4077a5b60b9a020c04103a6048c03b803305be08bc03482f280ef01040e98123044601dc137806900f6049403a8ec280f72f6ca03818680ef086c0c282871aca2f6c03d8d628083074c239812300660b7c117849317b6496a002c47b0102010438b822b000a163c2ab807702f21ba203bc71704561aec02340058afe065438b822b010211ec002827303c2072c03b844b0892111c06c85d10b2e0994193836a80ef1c5c115804782d603bc02340058afe1c5c11586d1010200140b5815f01de0bec02340058e2e00147ee4041810211ec00581ab0b0a010401691d9023203144e689ed00ee0d7c18a8255136d01de23d8081008200b408c858523b204bc2e9863900ed046600584d908f60204020812f0b0a4764016859f0afe1b5c06281ff039e0c541898119050603bc0cc844b04be1c9c0a5899f070a266a08cc47b05f60664957811901bd07fe23d85cd083200b436b816b02be03bc0239117286104be23d80810082174c2c291d9005a167c00585690266117c0f0826700ee136436d816b02be196407786c31d42011a03bc47b0266269c06289ed0bc24234097901c8083090423d8011044e0e642c2804104ba1c440ff80770892066212ec47b0266002c00885a913da26dc00589cd06be09562828970848311ec00883990266002c2d485850afe1b5c13389a709ea27341ae847b0ad204cc22f89ed0bc2185440c90af263a1bd400c8683066a445a113c47b00220e643dc8f2300d208d427081e102d506ae005847b026626143bc85a9002102ce05981ab016202b452f41ab816602c457241938356417201ac0351b3904ae146812b0325085e26e84d914c1083e3528966841314cc181846883e339b40708e0e836b06ac82e836f205106ae1b48359207d007e2a0856f229e007a0d3cd57036a3f2a0bdd22f220d05e629387790b1e37140d5416380920aca04acd670cd2363a008c01100be0254107821d20d50046008805f012a414c117825c812b004402f8d891b26082412e405f8022017c2709065043a422201bc30f00d1004601b801100bf13846d540118022138401b4011802201d4844403780220e3c155809500ea364a008c0370022058c02f8473082609540bc852b0aae03bc88b943100ba1b7202fc03700be058e6768cb90a5605ea02fc03700be07c418380870f72112c2248f4f0616069c03d816283e3017c270904881b308ac06c405f8022017c113902e80bf004401b805f061605e20b1cf631c8242447cd90931d22058c85b91be80bf004401b805f02f30cdc83a405f80d21e3a008c0371afa3684295805f00220e9a02fcbe70826445c0358d9a806f017c6be8be71b3605e46c980371b4e021e2239124806f366c0bc8d9317ce021c01b872100d5021e6cd81791b26192c2398d9b02f2364c5f385690f7234f41ca81a7007a346c03dc44722fd017e0be818520d613848444035844600d403d8087042e417c0f8805e842f086c143902703e30124049806f0145021e0438d8b0436368a043c21d030a417a03dc035010e02040c2807b09c24262043c06b010e074e331806a810f00d403d8bed222a46c203dc07b20f206146ca407b82f208bc6d140358446021c01a8473082601740c383bf00f6149c295843e806b07c40438223042e2fb46c580350412074c6ca4217844600bc39f801880f7090403d821d025e3ff203dc1f100f6021c1118bed006a074e219821680f7074c097807a8483211c043847302f607c492d84af0066048c01c822f01de35fa0f8c08703e248bc0498049220d07c6111806f00e6028e25c8186810f021c08e85570132078c92881e500e61614051924902f600e40f88e71024204b417d8ecc83e340240968e86823b07c408e828a83e300bc00581f1048241c41088261207a4abc02792031c0600b4213803683e3021c08e81f08483021c223824119d2445a120c44b011200bc2ab80191e9e50c422482231f2e) (ReplayFast.packedGroup 6 0x363c016830d2492026404981e3039207548ba8e81009241a4175803e814f037405c84dd01424a3404486590f4a1d6c068935909a6029c06940b9a46e043406e873d070e1aac005857317760d7c26f802526de1a0c3d187a7215e1d5437c85d90496116c22c8aa7083205c402d8165014f040437140a5870e1aac2b984a10e3202243d280a5041a03445b7872d17750296530872d147902861af800b0ae614441c3871914c205d45dd927315ce4fa40488b4c81130de49f990a3068607ac51780911479021604290af148e1aac2b98a6106be4fd406e8a3d06f20c0c3d38755002a021e005802f033204c2042c10d246d01fe98e805d8a2205d202bc10d0d06129c8d88186809719cc38b804a802b11dc00a404b820e002c5238281166a04143768357159e158c3af874b0a6605d414982b0807b291c5858acf001607d4299834d04261e141be850d23e2158c2608b8d007a05d40828b3506aa1bbc5c7403d864617fa01cc0050d9100de15b8a94803f09ec5cd401585364be2009c005076e071c2714005800a005400f80e704160124049806f0072001400a801f01ce026401b818704160124049806f03be004a01bc005002a007c073820b0092024c0db84e2803f001400a801f006b13840da88210035007e002810b002b00dc01a8005003e00f4189818308f2005402593310035012e270801e807b007c00284e10012006c75080870d7d00d601e8099006a007a01ec005003e02642238009010e45fc27086bf1d420a0a01ac0050305007e02b91fb000a012c110801f0a6210d428885cb074a080c24480cb03dd007e01b80570096001427186b304420e8c0c3822300223d3c00180ef003e0bac0a19224803f08a401e82a50c22144c01a8d49003e34a202bc0050096088401b87b909c61444004818704461acc35c802d0422193c838906f00ae363c08d802f1d0204cc8bf844f22e9012e01b80050d5a01cc375922f0132477c0ef910703f2061c1c3865b04461d4c1b9403d814e04ac6cc40378096138c35c86b3006e0c5401e404f888a024a025c4e100963a8400d404b800a138435f83bd0cfa059201ec485055246c201bc03709c20d3c04c80370e3600b40088005077e08843dc821100121acc38b803d0622492c19d84fd06a609dc8d8804b24c900f60028317007a4fd413a403d802208843dc8211014213f411a804f2362175c3c7403789c6001404c80850012006c04384b0800b388401e8005006e490435e86bb0d6a487c0bc802f0dd2002400d8d9f0446029488a873e807b1af49014005806e490435e86bb0d6a006c2718e5f08f604cc02e811d001605e400280111a9e36b42d385a90b4605342a7864b098d00de03f92410d7a039435e84e30b0a15fc36b81db0346490435e86bb0d6a00bc01a8dad1a7e192c01e8d1d006e1ef203fc6bd00fe487c00284e280ff490435e80c90b0a15fc36b86bd0d761ef4271803721650016044800480e3383c0968e3280d71b54247925a80bf3ea475d81271f9101161a1807e80830a4c00dc0410072006c02f806b23ba19540228479036901ae02080390036017c03a806b008a11e41928127032501ae03a843b024e0e2a020c05f013207940358075008210ea036c1d10ab20d1a035c05f2572011401c847900360b6a020c127008100e600d805f00d64ae401c924900e63f4c7de81a91f8d00e602f809900d6079400d8075007210ea035c05f0132006c1058073249201ac2df81df1fa501ae00d807500be082c0399249013201ac08f806d047a3fe40ef8fbc80db006c02f820b00e6492404c86c503be3f8a035c06b1cfd00e60908e7f00723a22035c23d1d25006e271805f213a012403a80990d5a024c0d1801b00e211cc33192af0f720e9c0c38223021e14d4844905d1f323d847a5827d0ee21d9c0b391bf1c0a4844747405f89c601ac042800900ea0a0c029805f044604940c3806d0e4246c202fc08508f6367c842821f005e417409990b900be182c15a406b80d6367c044802f08e60012035c06b02be1ad48d84075835e3b8423981af1dc211dc77380751dd206bc7708c53050e086c0c28ed51db2051c6984075835e3b8403a840324a23b5477381ad01723b6203ac1af1dc211dc6988c531dce01d410e8ed51db2501c18540b99dce02e404c84790d5a011476a8e53050e3ba40f2812d1d9d02e66298ee71a6201d40c28ed51dd200dc14140638aae0bea01fc0b920463d047c8803f0a8a018c94a40b98382150c0d08f311f121a6c93c40b5a36601240bd40a1834e015a03fc351172d01e6186830516b901665cd93c716bd00361a283431481000e0d1847300fe000c02c80b501420eec0458003243e01fc05083c1001a01e492381a308e60a243bd40a1834601fc00180b50736028205ac57b033d028690f8009034601fc0018473016a496c1a783a50912477c0159247019a028413a863323cd02d623981a300fe000c02c808b825e0b3a02cc07324d1000e03f847303464a9c0e6800308e60882001c1a3018a11cc95382a700fe487c00185570c56017488783fb00b2069203fc47303460b54116808b054e4a9c03f823b076a101a045c2d5034636dc239822d243e068c07386210a56154c169858e80ff0b5423992a7076a03a2006c6d7073a0022001c1a3016a385c2b28003075e48da001c1a3016a))) (q (q (ReplayFast.packedGroup 6 0x487c25d819e814f029c704414b82962eea07cc05d01f201ac37d877f06be0d6c0c982590249052e388814b09c506e61a28170836f02445ab416386060bba0a3c05502c6051a0c6c35b214602f43d284b314c105de5dd8b7d06b6004a0b1c35b060605da063c1f50bc242bc3c3931d0dea091c0c38683018e041a029c05300920252051c163021501ee0c680a2806b001427080351d421b1a005c07b00150116288804480a30144005407780ee002a03cc51100f1038e071800a83670ba400541b183e2002a0d7c209001506b6158800a835714441084135826a002a0d4c2a1001505060a0800a834f1444160402f805e002a058c0b10015069618f800a8047008c00541a38a2208020d0c2190015067e28881c2833b144428141378a2204da0cac331001502ae055800a8327144423741918a221c2208ac5110229063e2e0800a830b14448bc4183898a002a0bec42d001505ee96d800a82f3094c00541778666002a0bad2fb001505c667d800a82db4e9c0054167a6b6002a09ec13d0015057e903800a82b720ac0054159a3b6002a0abd273001502b6056800a815f02bc00540e181c2002a0a6c4650015051e2888b7a827f14445cc41398a222f0a099c511164d04be28888a481db03b4005412b8a22174a041c0830015049e2888a3e824b14445bc41218a222d7208fc511161d04762888338821f144456940fd8a222b2a07cc51115dd03162888af0813f144452540758a22288a035c51114d101562888a6a809b144413940418a222e5a01cc5ad0edd00c60168005048500a6002913902d5004e288800b25b6004a00cc5110b06002a009ca6b017a29b2008c343046e02da005c511002200640188039005201ac005813312ce004c424931d0f12267c4dc8717139a16a43ca920b020a02e404889ac802714440204011890a01d401c802900220edc8c9943f00ce1a0c4dc85d900990046288806b001604cc01480310e2e27342d4801309c208440168005002240140cd806f052e48bc02a40138a2201ac01884e105ae08440098663006501d62888849008320e4018802900d6002c09989670a161c5c4e640318052259c2888293000a0024020806b001604cc0148075139a16a43ca920b0202041405c816b135a0bfc018809880eb00a403582911c36006405c80c31c0a0a4c1114039805200e44e740618e221c1407c80610cf21b2201cc0290ae6267c4b3838900321c4412c84e300ea26b433d8371243a1c4423b80f900c200e203ac02913720d84035800b09b60a6490e402980d6031401480750016136c41e875b0f4a027c184836b067a09342cf8e1b259e056c4cc82591315031604f80290522006438b807512e6096490e84cf12c9027e288802900ea0c24148801906d60cf41c3845f02660d7c26f93f303221ea4341872b018901d628880291c360bf4035800b0266258c387898880531444099806b001600a41c688430e5e16a403a811d0e1e1354905850124de19b405481010cf6127c04f898b12ea261c189936d01ae085204fc00701f901d603a89630a2204cc035800b00520e34421872f0e1e1354937866d131226ac4bc852d133501d6288813300d6002c014838d10820df49d7811c805325c42888029138609644f6835f00d6002c09985050e1e26dc4cb867b000d00a6035800b057e0d6c18185ef12e2136c278850509aa02cc4db87a30f4a19ec857875b027e04048598021003226143c4810f13da1c4490e837100ea027c29b9101265200a414e8734823b1444099806b001625c41c688430e5e17bc967926f0cda25944ae896104b214b44b9874d03b903f64bd8231133900d601a810a81e303c4162816d019901ae8fe80fd001201ac209911704460062035c06b01fb0e6c1c1921f0e2e11cc08e858d080a0ee404784d31ece1b5a047c51101fa023c2c68197070611cc20984d703ee140c0bb82330cee0834941831300010476001895d09762612035c009238e144400c921f0e2e104c001811d0266172c241806b06be12ac26f85f7023e17bc1978961134e25dc4ce8295048a063a08fc5110032137c08e835f026607ac102832f0b3e25840ab89a680d727b408e85f712e6194c4d4406589aa07b40dc87a4802f17dc06e9237002e037c23992250c0617f420984570776019403581590b760e74153411da43e1c5c4e6811f0bee259c288834f003204744e78133133e05f498e411f8e2e273425d8966823b096408e91fd139d047608e80090e6e047400489b924b6120c11184aa823b26e4239819712ce00643c48849089a0e1c4e6411b905e441a055c1390155038e04080e2822b11dc2ad4111860a0caa083c47704e103f623e91bc81f7101410540f58a220442074c47725f1039e23b845a81cb144455740d38a2227f2068c511152d033628882748157133405540c9869207ca062c71706fd00a63888028817314cc107800a814f13846ff407b810601ea052c05501e90236744812d201500fe91b80dd007e0294046800a807f48dc005803f011b11dc111802f08ee001427080091fba367c04c81e3006a1b1c2b082fa807f48dc08a82bf021a0374005851102ea15cc1c386ab007e029c530835f09be00949b786830f461e9c85787550df21764125845b05c611644fc841902e20594046403f894208440028223005e41cc7e48e3d2002) (ReplayFast.packedGroup 6 0x9e4931401d88ee00340419237021a037412b801d02da059c08e875d01221d5403c80210261007626e9237021a11dc006808304ae037400e8b3501220ae427c802182021e3c1069232803b11dc06e926f007e028400bc7a3030e00468578014801b0e1c00b801d002200340488021152a22fc0328a8c804305b400d80d0803b2a64553801b86be05ea00bc9f501a627e41af80768023041414f8501152a16a4068400d870e0474540805102da27c2001c0070ae60db406e8473000617dc16a9247070e065c1dc85d90bfa061c00680170022006c00e8103067e0d14028401d956228042878a88803714ec04e4011800611cc20f89f5006e2a62006c0070bee037492385fd05aa0ee423983870ae6003400d8011033d006e56a84bb03b90046001801b002227d200dc473070e000c0ab80111531003e09f8a4f1736055c56b400d88e60e1c06e92470bb217dc0cb81870ae607ac081800d001e077425d8af2801f037492385fd0bee0b541dc80030ae648dc0078a0100230e6c047816511f9003e2398387000602b40ab82af16ae2ac418a858d00020424047400d80aa12ec09c4007800e013400680110c8a0b24010801b001e0072010c143003b06741c1401ba85e098c15187412462010c32182d5033a07647cf82a68023003423b8387000e0134061812b0022006c080801d1bda37a438881a303264f5c09d875b0f4a4dbc010814f029a2e32010c05d0322043a00ec477070e04ac02680b9016202cc01186ab00ba0d7428487a30f4a1d6c9ac81dd0346031c7f4871114c1006e23b801101860134010801b054600740a181b11b7100860c781430ca9006e17c847700220e1c09580c3009a1c440d3801b030e137c35e802100ba03d40588de9034606442128178804304ac026814d04d617640a88b8d029e00f200ec2a3021a050c0a08071025a03846f2401b8e22070408a86b302860a8a008c3870256030c0268fd31bc63f3438880b9016202cc011817303461aa414a805d02ae03ac0088199026d0036003804d000a00340d5802f02320364096801d09c2006c6b0819b1ce50076017805f1cda066c6ab400d800a001c0268473008e00ec045852b01de0a12003c0070042138400680090062014c016802b003a042c0348096803b492405f931101e20072015c189035600bc00280090066363c079807d0446061c25784d708361a8c276802a80a7104c92d87b301ee124c05d80cb033a10fa018c005001200c40d5925b008e048c0a182d5248e12bc1754047808e1ab408d404785aa036c05a4031805e0084270800d000a0254014803100f61ac407d805301460e9c04d91b3030a0b8a018c005012a0264356882f00e6441c049802d006205bc0528235058a01740f1814906961b7c22983ad0c160a1c8364029800a138404a8099005e05140379139245e05bc0299107005a08d40f181c901f63a840c582fe80430014004921f003606ac0a18145004a02640cd93110026008401a834100c601b495c857f0652013c112805a804b00bc90f81ab003600140048d97006a0d0403180468043006c0a2921f03560034002800902d64c441708013222a00d403392b90c0e013a009c08d20e50036002871107120dc412c80610036187c06f8028800f11dc8fd8477000e0edc0e081150286036c06a84e308ba00ac35885fa800f11dc1c38187001a001c04f8a1b149a293c98e884d0e560694523800300ea27d2003c18708ee0e1c00f84df0026011408f804106ca008402e81590eb21d8c85788430f121bdc77b81210d061964274800701a20474041825700ae0682010c4bb0081007e23b83870032007a009c477070e004c588931d109221343ad874b0042000c03a8a9880430e1c5c68169029a056409e940101da0c6c02881290cf6001c02c401382da12ec58585e1263a21243ad883926b247c49d791111dee04040548b350b3e19649528007152a04445ad400d830e00341a1801300420d7c26f936f065e040c012817b0bb2176c2ef86830d1a1a143d2807f0156058203fc477070e2c745828003045a17540e18a78804311dc1c38021165205f45dd800300ea2ac2010c34309ba05b49f4807f169a1aa458f835306f24a3405b87a50f52196408081e70efa00845b882b9019a2aa4180808303024c4a03fc003089a1e9426a866d160e2bf41228a7a802711dc1c38013027204cc336817d0f4a113402e4013868611dc1c3835f26de040c396802502f61e942ec868300ba08b42ea8003089a0ee40728239024900363b28477070e00340098a610006280403ac58d08ee080c1cd860108e100360c384df0d9e1d9423b838702c600343d187a50f5242bc41c877d0df21bdc2ec86830d121a140e2806b025e01d409383450bc6071c32c84e9000e034c066811d0006020c186865d00fe1cf426584f30ffa167c15d9339037606f424c823f051e323c3cd41c7a5e6450c26c859f070601720e2c18709be058c00687a3215e1bdc34186f90bb211dc1c38e431432289405e8a1f000608b42ea89ef03870ee411c400d88ee0e1c937936f27e6504418c89ff063a003451a806b144a0be42c6826d05ba000427f41c18be2050c08a4081829a077405882cb0b5a1e943d487d10e961cac21781ad01da185c1c78477010215a4110410386be4dbc26f8102812b00bc04a419f813e)) (q (ReplayFast.packedGroup 5 0x5e04882d913e1005652082fd1451004693793f301a6047416c82fd024e009c035400f815e05d4006c75f0e9603b2005c003000e000401781ab0ae6002c058800d03d6003c0ee817503661d6c07a87a527ea135407e400f81da1d243a5875b0f021ea40ba936f06f201541908182801b001c0018001001648dc05880c3005e06ac07687490eb61e0441c800d03ba043ca00801105fa2aea006c0b10862484c526809f05fa1c5c1c381951bda009401a81e302b9002e005804b001d002e02e9237021a15cc01f818727ea1c6404487a90f4e1d2c3aa81ad035e021a000c57301ba11dc1c380010016003c01f818727ea0054006814a802b0d7c04490a70029003e02e8b8d159e291c0a7815e801711dc1c3812b018602c4005800f002e00440878623013d004609580390021005e56a80410b5a00460a680a6801f11dc1c3835f001e03e40bd8080801f0d7c0588477070e056c26c80bd03ba1a1c07a80110eb1002e058812b0186064c00780a7029a03140ad80f8800311dc1c385730002002c5cd8a6d1776136c0bb93e9036d002e23b83870ae6085c006809127ea002c0c380170032007c527401986124fa418c80550afa1e9200bc573007e2e3a006c573001a01745c78b71007e06340c3400d801a293c02a80cf1485003600c816d028d002e5a68a3702da0472000c1fb08ee0db491b80dd00161634296826721fa096c2ec85fd0c0605fc07f800101c6006c006801701d6047459a816d1455005e91b810d002e007414f8587147900763678a4716b6137400e4017a46e043400b80210bd21e3c0c34021824205b451c4017853e161c0dc8126801b11dc1c39237021a00340288021002e161c52040218d9e29345af84db003b0d8c064401ba5d6027200bc0af09b606cc1af928106060492006c477070e48dc08680dd171a2dbc355803f0e0e061c3418106801711dc1c3857301ba003400e802100162e34937803f06be005a005c083070e02bc00d804100160534080810501da1e3c0288747030e02442de4021810611dc91b810d01ba297c0358a4d029a49bc1af830d03521e8c3d380a9215e1d5406b80150262061c3a8810109be085437c83a1096e126a00ec477001a0e1c00e8021148e49bc01f87a3010a061a010c08308ee48dc08680dd09b20084937835f068a4bcc18687a30f4e19648578755002a04c40c38101020617640fe4021810607ec23b836d246e037404f814d00424fd41db8107052603a4089938509161ac493b86b302aa03043304021813e053423b8387246e03740108a2b0c7a05c42ec845901ce0b8c20c86e68043061c0868091040e28e4880916917c2) (q (ReplayFast.packedGroup 3 0x48dc06e800f001a386c0088a4d0b52004c270802d05ee00a2009c1fb03560014012809900de44e40cd826721fa013c0248013220a054c0da4011800206ac007800d02da07ec00492370022056409e9401067a040459d928900520bfc012401183560034057875f0e9606b2006c02f013e02bc0068159067a0dac022400f805e48dc086857301ba003c00a805506be00443d38755002e04d40988199030d005e18683030612005c0934015805e003c2b980dd00321e943d388390eaa0e3400d830d06060c2400b8014803700bc0029237021a03640988267020202640148d72803349bc18c90a30612005c52194110029) (ReplayFast.packedGroup 2 0x1c2b98003000206ac017800b001a001401f818727ea1c6404487a90f4e1d2c3aa80ed003602a41818309057208c45964005801a012c0068a47000200bc0d5800500120db491b80dd171a004c27080290202066c9718d8f0cb2088c0c38117222e121424684ed08360aa40df81e8801b000401781ab06da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32629 : (runProg 6 (evenMask 217) (s32629,get4 s32629 0) p32629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h72 h76 h78 h80 h96 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R (R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80) u96 96)
  have u112 := (R (R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80) u96 96)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s32629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R Z7705 u108 108),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z5087 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z6076 u108 108),Z1860,Z1860⟩,⟨Z2831,(R Z7017 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z141,(R Z4047 u72 72),(R Z7820 u108 108),Z141⟩,⟨(R u93 Z1286 93),Z5343,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u112 Z2073 112),Z6444,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u106 Z2992 106),(R Z7265 u108 108),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨Z1418,Z5522,Z1418,Z1418⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u111 111),(R Z7500 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z941,(R Z4793 u72 72),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5711 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2665 124),(R Z6847 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3528,Z7578,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3842,Z7733,(R u65 Z27 65)⟩,⟨Z1133,(R Z5109 u78 78),Z1133,Z1133⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨Z2871,Z7089,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z221 65),(R Z4166 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5380,Z1341,Z1341⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨(R u124 Z3035 124),Z7312,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4550 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1474 29),Z5573,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2530 49),(R Z6767 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨Z988,(R Z4816 u72 72),Z988,Z988⟩,⟨(R u106 Z1753 106),Z5759,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2736,Z6869,Z2736,Z2736⟩,⟨Z3613,(R Z7626 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z7756,(R u1 Z45 1)⟩,⟨Z1167,(R Z5136 u78 78),Z1167,Z1167⟩,⟨(R Z1972 u110 110),Z6256,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2889,Z7158,Z2889,Z2889⟩⟩,⟨⟨(R Z296 u72 72),Z4306,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1368,Z5439,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R Z6568 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3100 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4607,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z5613,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2577 49),(R Z6806 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,(R Z7532 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z1017,(R Z4845 u72 72),Z1017,Z1017⟩,⟨(R u103 Z1810 103),Z5862,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2774,Z6946,Z2774,Z2774⟩,⟨Z3645,(R Z7655 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4002 u72 72),(R Z7786 u64 64),(R u1 Z99 1)⟩,⟨Z1198,(R Z5164 u78 78),Z1198,Z1198⟩,⟨Z2042,(R Z6376 u108 108),Z2042,Z2042⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z7208 u108 108),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z357,Z4418,Z357,Z357⟩,⟨Z1400,Z5475,Z1400,Z1400⟩,⟨(R u112 (R u80 Z2481 80) 112),(R Z6632 u108 108),(R u112 (R u80 Z2481 80) 112),(R u112 (R u80 Z2481 80) 112)⟩,⟨(R Z3182 u64 64),(R Z7376 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z897,(R (R Z4754 u72 72) u78 78),Z897,Z897⟩,⟨(R u29 Z1564 29),(R Z5662 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3456,(R (R Z7551 u64 64) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z1033,(R Z4875 u72 72),Z1033,Z1033⟩,⟨Z1832,Z6000,Z1832,Z1832⟩,⟨Z2796,(R Z6973 u24 24),Z2796,Z2796⟩,⟨Z3716,(R Z7674 u24 24),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3811,Z7710,(R u1 Z11 1)⟩,⟨Z1095,(R (R Z5091 u78 78) u96 96),Z1095,Z1095⟩,⟨Z1867,Z6096,Z1867,Z1867⟩,⟨Z2840,(R Z7030 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z161 12),(R Z4134 u78 78),(R (R Z7826 u64 64) u108 108),(R u12 Z161 12)⟩,⟨(R u93 Z1299 93),Z5351,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6460 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3016,(R Z7271 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u106 Z505 106),Z4510,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u12 Z1425 12),(R Z5532 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2516 113),(R Z6712 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3263 u111 111),(R Z7504 u24 24),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z959,(R Z4800 u72 72),Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5719 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2672 124),Z6851,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3540,(R Z7590 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R Z7740 u64 64),(R u65 Z31 65)⟩,⟨Z1137,(R Z5115 u78 78),Z1137,Z1137⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2876,Z7093,Z2876,Z2876⟩⟩,⟨⟨Z247,(R Z4175 u78 78),Z247,Z247⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨Z3051,Z7316,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z579 12),Z4565,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),Z5586,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2550 113),(R Z6772 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,Z7520,Z3328,Z3328⟩⟩,⟨⟨Z993,(R Z4825 u72 72),Z993,Z993⟩,⟨Z1765,Z5778,Z1765,Z1765⟩,⟨Z2748,Z6876,Z2748,Z2748⟩,⟨Z3617,(R Z7635 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7762 u64 64),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R (R Z5142 u78 78) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2009 103),Z6272,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2893,Z7177,Z2893,Z2893⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4323,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1380,Z5448,Z1380,Z1380⟩,⟨(R u45 Z2301 45),Z6584,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7347,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4619,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1506 29),Z5621,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2587 49),(R Z6811 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3393,(R Z7538 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z1021,(R (R Z4853 u72 72) u96 96),Z1021,Z1021⟩,⟨Z1820,Z5942,Z1820,Z1820⟩,⟨Z2779,Z6950,Z2779,Z2779⟩,⟨Z3654,(R (R Z7660 u24 24) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4009 u72 72),(R Z7797 u108 108),(R u1 Z103 1)⟩,⟨Z1231,(R Z5188 u78 78),Z1231,Z1231⟩,⟨(R (R Z2051 u39 39) u48 48),Z6396,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7214 u64 64),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4430,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1404,Z5495,Z1404,Z1404⟩,⟨(R u49 Z2492 49),(R Z6648 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3205 u110 110),(R Z7387 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z907,(R (R Z4758 u72 72) u78 78),Z907,Z907⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5670,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2628,(R Z6832 u108 108),Z2628,Z2628⟩,⟨Z3493,Z7555,Z3493,Z3493⟩⟩,⟨⟨Z1037,(R Z4899 u72 72),Z1037,Z1037⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,⟨(R u103 Z2816 103),(R Z6977 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3733,(R (R Z7681 u24 24) u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7716 u108 108),(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),(R Z5098 u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1894 u39 39),(R Z6124 u24 24),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2852,Z7054,Z2852,Z2852⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4142 u78 78),Z7833,(R (R Z188 u72 72) u76 76)⟩,⟨Z1321,Z5359,Z1321,Z1321⟩,⟨(R u106 Z2170 106),(R Z6472 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3026 124),Z7278,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4518 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1443 124),(R Z5540 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2522,(R Z6752 u24 24),Z2522,Z2522⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7508 u24 24),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩,⟨⟨Z970,(R Z4804 u72 72),Z970,Z970⟩,⟨(R Z1733 u42 42),(R Z5739 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2682 49),Z6857,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3569,(R Z7598 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7745,(R u1 Z37 1)⟩,⟨Z1142,(R Z5121 u78 78),Z1142,Z1142⟩,⟨Z1950,Z6216,Z1950,Z1950⟩,⟨Z2880,(R Z7110 u24 24),Z2880,Z2880⟩⟩,⟨⟨Z263,(R Z4187 u78 78),Z263,Z263⟩,⟨Z1353,Z5417,Z1353,Z1353⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,⟨(R u124 Z3083 124),Z7321,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4575,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5596,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),(R Z6778 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3341,(R Z7524 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z1003,(R Z4829 u72 72),Z1003,Z1003⟩,⟨(R Z1788 u39 39),Z5803,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2757,Z6887,Z2757,Z2757⟩,⟨Z3632,(R Z7641 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7770,(R u65 Z69 65)⟩,⟨Z1180,(R Z5148 u78 78),Z1180,Z1180⟩,⟨(R u103 Z2016 103),Z6288,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2928 113),Z7183,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4353,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1384,(R Z5458 u96 96),Z1384,Z1384⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7354,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4690,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),Z5642,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2591 49),(R Z6818 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3432,Z7543,Z3432,Z3432⟩⟩,⟨⟨Z1025,(R Z4859 u72 72),Z1025,Z1025⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨Z2783,Z6955,Z2783,Z2783⟩,⟨Z3672,(R Z7664 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4015 u72 72),(R Z7801 u108 108),(R u65 Z117 65)⟩,⟨(R Z1250 u72 72),Z5318,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u103 Z2057 103),Z6412,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z2983 124),(R Z7236 u24 24),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4446,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5505,Z1409,Z1409⟩,⟨(R u49 Z2499 49),Z6664,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3209 u110 110),Z7490,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z923,(R (R Z4766 u72 72) u78 78),Z923,Z923⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5679,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2651,Z6837,Z2651,Z2651⟩,⟨Z3500,(R Z7560 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1041,(R Z5075 u78 78),Z1041,Z1041⟩,⟨Z1845,Z6036,Z1845,Z1845⟩,⟨Z2820,Z6984,Z2820,Z2820⟩,⟨Z3763,(R Z7690 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z7725,(R u65 Z23 65)⟩,⟨Z1124,(R Z5103 u78 78),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6152,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2867,Z7085,Z2867,Z2867⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4151 u78 78),(R Z7842 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1328,(R Z5371 u96 96),Z1328,Z1328⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6488 u24 24),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u124 Z3031 124),(R Z7308 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4538 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1468 29),Z5550,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2526 49),Z6758,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u112 Z3304 112),Z7512,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z983,(R Z4812 u72 72),Z983,Z983⟩,⟨(R Z1737 u42 42),(R Z5749 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2719 113),(R Z6863 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3578,(R (R Z7617 u64 64) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7749 u108 108),(R u1 Z41 1)⟩,⟨Z1146,(R (R Z5127 u78 78) u96 96),Z1146,Z1146⟩,⟨Z1962,Z6240,Z1962,Z1962⟩,⟨Z2884,Z7131,Z2884,Z2884⟩⟩,⟨⟨Z283,(R Z4270 u96 96),Z283,Z283⟩,⟨Z1357,Z5429,Z1357,Z1357⟩,⟨(R (R Z2240 u108 108) u111 111),Z6552,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u124 Z3091 124),(R Z7334 u24 24),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4584,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5604 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2558 113),Z6798,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,Z7528,Z3359,Z3359⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4838 u72 72) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1797 103),Z5813,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2769,(R Z6905 u24 24),Z2769,Z2769⟩,⟨Z3639,(R (R Z7645 u24 24) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3991 u72 72),(R Z7777 u108 108),(R u1 Z89 1)⟩,⟨Z1193,(R Z5156 u78 78),Z1193,Z1193⟩,⟨(R (R u103 Z2027 103) u111 111),Z6360,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z343 79),(R Z4379 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1391,Z5464,Z1391,Z1391⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z7369 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5653 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R (R Z6822 u24 24) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3451,(R Z7547 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z1029,(R Z4867 u72 72),Z1029,Z1029⟩,⟨Z1828,(R Z5984 u24 24),Z1828,Z1828⟩,⟨Z2787,(R Z6959 u24 24),Z2787,Z2787⟩,⟨Z3679,(R (R Z7670 u24 24) u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4035 u72 72),Z7806,(R u65 Z127 65)⟩,⟨Z1254,Z5338,Z1254,Z1254⟩,⟨(R u103 Z2062 103),Z6428,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u124 Z2987 124),(R Z7247 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5517,Z1413,Z1413⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3235 u64 64),(R Z7494 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z932,(R Z4786 u72 72),Z932,Z932⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5703,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2659 124),(R Z6841 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3506,(R Z7569 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5079 u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,(R Z6056 u24 24),Z1851,Z1851⟩,⟨(R u103 Z2827 103),(R Z6994 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3771,(R Z7696 u64 64),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,Z7706,(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R Z5088 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R u103 Z2832 103),(R Z7020 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z158 12),(R Z4126 u78 78),(R Z7821 u108 108),(R u12 Z158 12)⟩,⟨(R u93 Z1287 93),Z5346,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z6448 u64 64),Z2083,Z2083⟩,⟨Z2999,Z7266,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z460 12),Z4498,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1419 12),Z5526,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3259,(R Z7501 u24 24),Z3259,Z3259⟩⟩,⟨⟨Z945,(R Z4795 u72 72),Z945,Z945⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5713 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2668 124),Z6848,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3531,Z7580,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3843,(R Z7734 u108 108),(R u65 Z28 65)⟩,⟨Z1134,(R Z5111 u78 78),Z1134,Z1134⟩,⟨Z1937,(R Z6188 u24 24),Z1937,Z1937⟩,⟨Z2872,Z7090,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z226 65),(R Z4167 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,Z5381,Z1343,Z1343⟩,⟨Z2197,(R Z6508 u108 108),Z2197,Z2197⟩,⟨Z3037,(R Z7313 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z573 12),(R Z4551 u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),Z5575,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2531 49),Z6768,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3320,Z7517,Z3320,Z3320⟩⟩,⟨⟨Z989,(R Z4820 u72 72),Z989,Z989⟩,⟨(R u106 Z1755 106),Z5760,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2737,Z6872,Z2737,Z2737⟩,⟨Z3614,(R Z7631 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7757,(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),(R Z5137 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1974 u110 110),Z6260,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2890,Z7165,Z2890,Z2890⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4310,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z6572,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7343,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4614,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1503 29),Z5615,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2578 49),Z6807,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩,⟨⟨Z1018,(R Z4847 u72 72),Z1018,Z1018⟩,⟨Z1815,Z5871,Z1815,Z1815⟩,⟨Z2776,(R Z6947 u24 24),Z2776,Z2776⟩,⟨Z3647,(R Z7657 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4003 u72 72),Z7789,(R u1 Z100 1)⟩,⟨Z1199,(R Z5179 u78 78),Z1199,Z1199⟩,⟨Z2043,Z6380,Z2043,Z2043⟩,⟨(R (R Z2970 u42 42) u60 60),Z7209,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z360,Z4422,Z360,Z360⟩,⟨Z1401,Z5477,Z1401,Z1401⟩,⟨(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R Z6636 u108 108),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112)⟩,⟨Z3183,(R Z7377 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z900,(R (R Z4755 u72 72) u78 78),Z900,Z900⟩,⟨(R u29 Z1566 29),Z5663,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2616 113),Z6829,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3458,Z7552,Z3458,Z3458⟩⟩,⟨⟨Z1034,(R Z4890 u72 72),Z1034,Z1034⟩,⟨Z1833,(R Z6004 u108 108),Z1833,Z1833⟩,⟨Z2802,(R Z6974 u24 24),Z2802,Z2802⟩,⟨Z3722,(R (R Z7677 u24 24) u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R Z7711 u64 64),(R u1 Z12 1)⟩,⟨Z1101,(R Z5092 u78 78),Z1101,Z1101⟩,⟨(R Z1868 u108 108),(R Z6100 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2841,(R Z7035 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z164,(R Z4135 u78 78),(R Z7828 u108 108),Z164⟩,⟨Z1304,Z5353,Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z6464 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3017,(R Z7272 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4514 u96 96),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1427 12),(R Z5533 u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2517 113),(R Z6719 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3291 124),(R (R Z7505 u24 24) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z960,(R Z4801 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5721 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2673,Z6854,Z2673,Z2673⟩,⟨Z3563,Z7591,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7741 u108 108),(R u65 Z34 65)⟩,⟨Z1138,(R (R Z5116 u78 78) u96 96),Z1138,Z1138⟩,⟨Z1945,Z6204,Z1945,Z1945⟩,⟨Z2877,(R Z7094 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z249,(R Z4182 u78 78),Z249,Z249⟩,⟨Z1348,Z5404,Z1348,Z1348⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨(R u124 Z3079 124),Z7317,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4567,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),Z5588,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2551 113),Z6773,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3335,(R Z7521 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z997,(R Z4826 u72 72),Z997,Z997⟩,⟨Z1774,Z5784,Z1774,Z1774⟩,⟨Z2749,(R Z6877 u64 64),Z2749,Z2749⟩,⟨Z3618,(R (R Z7636 u24 24) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7765 u64 64),(R u65 Z66 65)⟩,⟨Z1175,(R (R Z5144 u78 78) u96 96),Z1175,Z1175⟩,⟨(R u103 Z2010 103),Z6276,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2895 49),Z7180,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4326 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨(R u45 Z2305 45),Z6588,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3105,Z7348,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5623,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3395,(R Z7539 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z1022,(R (R Z4855 u72 72) u96 96),Z1022,Z1022⟩,⟨Z1821,Z5946,Z1821,Z1821⟩,⟨Z2780,Z6951,Z2780,Z2780⟩,⟨Z3656,(R Z7661 u24 24),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4011 u72 72),(R Z7798 u108 108),(R u1 Z104 1)⟩,⟨Z1234,(R Z5189 u78 78),Z1234,Z1234⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z6400 u64 64),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u124 Z2976 124),(R Z7227 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4432,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1406,Z5497,Z1406,Z1406⟩,⟨(R u49 Z2493 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3206,Z7390,Z3206,Z3206⟩⟩,⟨⟨Z908,(R (R Z4759 u72 72) u78 78),Z908,Z908⟩,⟨(R u93 Z1592 93),Z5671,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2647,Z6833,Z2647,Z2647⟩,⟨Z3495,(R Z7556 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1038,(R Z4900 u72 72),Z1038,Z1038⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,⟨Z2817,(R Z6979 u24 24),Z2817,Z2817⟩,⟨Z3738,(R (R Z7684 u24 24) u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R (R Z7717 u64 64) u108 108),(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R Z5100 u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6128,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7082,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4146 u78 78) u96 96),Z7834,(R (R Z189 u72 72) u76 76)⟩,⟨Z1322,(R Z5363 u96 96),Z1322,Z1322⟩,⟨(R u106 Z2171 106),(R Z6476 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3028 124),(R Z7282 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4519 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1448 124),(R Z5541 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2523 49),Z6753,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u112 Z3298 112),(R Z7509 u24 24),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z971,(R Z4807 u72 72),Z971,Z971⟩,⟨(R Z1734 u42 42),(R Z5741 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2708 113),Z6858,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3572,(R Z7604 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7746,(R u1 Z38 1)⟩,⟨Z1143,(R Z5123 u78 78),Z1143,Z1143⟩,⟨Z1951,Z6224,Z1951,Z1951⟩,⟨Z2881,(R (R Z7111 u24 24) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z267,Z4254,Z267,Z267⟩,⟨Z1354,Z5421,Z1354,Z1354⟩,⟨(R (R Z2236 u108 108) u111 111),Z6540,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u124 Z3085 124),Z7323,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4576,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5598 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,Z7525,Z3351,Z3351⟩⟩,⟨⟨Z1004,(R Z4832 u72 72),Z1004,Z1004⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨Z2759,(R Z6889 u24 24),Z2759,Z2759⟩,⟨Z3633,(R (R Z7642 u24 24) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u72 72) u78 78),Z7771,(R u65 Z70 65)⟩,⟨Z1181,(R Z5151 u78 78),Z1181,Z1181⟩,⟨(R u103 Z2022 103),(R Z6292 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R Z7187 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4362,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1385,(R Z5460 u96 96),Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z6604 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7360,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4715,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5648,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),(R Z6819 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,Z7544,Z3433,Z3433⟩⟩,⟨⟨Z1026,(R Z4862 u72 72),Z1026,Z1026⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨Z2784,Z6956,Z2784,Z2784⟩,⟨Z3674,(R (R Z7666 u24 24) u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u72 72),(R (R Z7802 u64 64) u108 108),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5323,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6416,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R (R Z7237 u24 24) u64 64),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4453,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5508,Z1410,Z1410⟩,⟨(R u49 Z2502 49),Z6668,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3211,Z7491,Z3211,Z3211⟩⟩,⟨⟨Z924,(R (R Z4767 u72 72) u78 78),Z924,Z924⟩,⟨(R (R Z1627 u16 16) u24 24),Z5694,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2652 u60 60),(R Z6838 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3501,(R Z7563 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1042,(R Z5076 u78 78),Z1042,Z1042⟩,⟨Z1847,Z6040,Z1847,Z1847⟩,⟨(R u103 Z2821 103),Z6987,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3765,Z7692,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R Z7726 u64 64),(R u65 Z24 65)⟩,⟨Z1127,(R (R Z5104 u78 78) u96 96),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2868,Z7086,Z2868,Z2868⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4152 u78 78),Z7844,(R (R Z193 u72 72) u76 76)⟩,⟨Z1330,Z5373,Z1330,Z1330⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R Z6492 u24 24) u64 64),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u124 Z3032 124),Z7309,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4539 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),Z5553,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2527 49),Z6759,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 (R u112 Z3307 112) 124),Z7513,(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩,⟨⟨Z984,(R Z4813 u72 72),Z984,Z984⟩,⟨(R u106 Z1749 106),(R Z5752 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2720 113),(R Z6864 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3589,Z7618,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7751 u108 108),(R u1 Z42 1)⟩,⟨Z1147,(R Z5128 u78 78),Z1147,Z1147⟩,⟨Z1963,Z6244,Z1963,Z1963⟩,⟨Z2885,(R Z7136 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z292,Z4274,Z292,Z292⟩,⟨Z1358,(R Z5432 u96 96),Z1358,Z1358⟩,⟨(R Z2241 u111 111),Z6556,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3093 124),(R Z7335 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4587,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5606 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2574,Z6800,Z2574,Z2574⟩,⟨Z3375,Z7529,Z3375,Z3375⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4839 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1798 103),Z5816,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2770,Z6909,Z2770,Z2770⟩,⟨Z3641,(R Z7647 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3995 u72 72),(R Z7780 u108 108),(R u1 Z90 1)⟩,⟨Z1195,(R Z5159 u78 78),Z1195,Z1195⟩,⟨(R (R u103 Z2028 103) u111 111),Z6364,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2953,Z7205,Z2953,Z2953⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4384,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨(R u45 Z2338 45),Z6620,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3179 u64 64),(R Z7370 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨(R u29 Z1554 29),(R Z5654 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),(R Z6823 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3452,(R Z7548 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1030,(R Z4870 u72 72),Z1030,Z1030⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨Z2789,Z6960,Z2789,Z2789⟩,⟨Z3689,(R (R Z7671 u24 24) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u72 72),Z7810,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z5339,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6432,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7249,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4470 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z5519,Z1414,Z1414⟩,⟨(R u113 Z2508 113),Z6684,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,Z7495,Z3237,Z3237⟩⟩,⟨⟨Z933,(R Z4787 u72 72),Z933,Z933⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5704,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2660,Z6842,Z2660,Z2660⟩,⟨Z3510,(R Z7572 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5082 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6060,Z1854,Z1854⟩,⟨Z2828,(R Z7000 u64 64),Z2828,Z2828⟩,⟨Z3773,Z7702,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,Z7707,(R u1 Z5 1)⟩,⟨(R u93 Z1088 93),(R Z5089 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u108 108),Z6084,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2833 103),(R (R Z7021 u64 64) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4130 u78 78),(R (R Z7822 u64 64) u108 108),(R u12 Z159 12)⟩,⟨(R u93 Z1292 93),Z5348,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6452 u24 24),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3011,Z7267,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z471 12),Z4499,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1421 12),Z5530,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3260 u111 111),(R Z7502 u24 24),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z957,(R Z4797 u72 72),Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5715 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2669 124),(R Z6849 u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3533,Z7582,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3845,Z7735,(R u65 Z29 65)⟩,⟨Z1135,(R Z5113 u78 78),Z1135,Z1135⟩,⟨Z1938,Z6192,Z1938,Z1938⟩,⟨Z2873,Z7091,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z227 65),(R Z4173 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,Z5386,Z1344,Z1344⟩,⟨Z2198,Z6512,Z2198,Z2198⟩,⟨Z3042,Z7314,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z574 12),Z4555,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1483 29),Z5576,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2532 49),Z6770,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨Z991,(R Z4822 u72 72),Z991,Z991⟩,⟨(R u106 Z1756 106),Z5775,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2743,(R Z6873 u64 64),Z2743,Z2743⟩,⟨Z3615,(R Z7633 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7758 u64 64),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),(R (R Z5138 u78 78) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1975 u110 110),Z6264,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2891,Z7174,Z2891,Z2891⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4319,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1375,Z5444,Z1375,Z1375⟩,⟨(R u45 Z2299 45),(R Z6576 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7345,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4615,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1504 29),Z5616,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3388,Z7534,Z3388,Z3388⟩⟩,⟨⟨Z1019,(R (R Z4849 u72 72) u96 96),Z1019,Z1019⟩,⟨Z1818,(R Z5906 u24 24),Z1818,Z1818⟩,⟨Z2777,Z6948,Z2777,Z2777⟩,⟨Z3649,(R Z7658 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4006 u72 72) u96 96),(R Z7790 u64 64),(R u1 Z101 1)⟩,⟨Z1200,(R Z5181 u78 78),Z1200,Z1200⟩,⟨Z2046,Z6388,Z2046,Z2046⟩,⟨(R (R Z2972 u42 42) u60 60),Z7210,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z366,(R Z4426 u96 96),Z366,Z366⟩,⟨Z1402,Z5479,Z1402,Z1402⟩,⟨(R u49 Z2490 49),(R Z6640 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3195,(R Z7381 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z905,(R (R Z4756 u72 72) u78 78),Z905,Z905⟩,⟨(R u29 Z1568 29),Z5666,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2617 113),Z6830,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,Z7553,Z3488,Z3488⟩⟩,⟨⟨Z1035,(R Z4892 u72 72),Z1035,Z1035⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R Z2810 u39 39),(R (R Z6975 u24 24) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3726,(R Z7678 u24 24),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3814,(R Z7712 u108 108),(R u1 Z14 1)⟩,⟨Z1114,(R Z5093 u78 78),Z1114,Z1114⟩,⟨(R Z1869 u108 108),Z6116,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2843,Z7039,Z2843,Z2843⟩⟩,⟨⟨Z177,(R Z4138 u78 78),(R (R Z7829 u64 64) u108 108),Z177⟩,⟨Z1307,Z5354,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z6468 u24 24) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,(R Z7276 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4515 u96 96),Z512,Z512⟩,⟨(R u12 Z1430 12),(R Z5536 u96 96),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u113 Z2519 113),(R Z6736 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u112 Z3293 112),(R Z7506 u24 24),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z962,(R (R Z4802 u72 72) u96 96),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5723 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2674 124),(R Z6855 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3564,Z7594,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3855,Z7742,Z35⟩,⟨Z1139,(R Z5117 u78 78),Z1139,Z1139⟩,⟨Z1946,(R Z6208 u108 108),Z1946,Z1946⟩,⟨Z2878,Z7097,Z2878,Z2878⟩⟩,⟨⟨Z261,(R Z4183 u78 78),Z261,Z261⟩,⟨Z1350,Z5407,Z1350,Z1350⟩,⟨Z2229,Z6528,Z2229,Z2229⟩,⟨(R u124 Z3080 124),Z7318,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4568,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1488 93),Z5589,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),Z6774,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,Z7522,Z3337,Z3337⟩⟩,⟨⟨Z998,(R (R Z4827 u72 72) u96 96),Z998,Z998⟩,⟨(R Z1786 u39 39),Z5785,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2750,(R Z6882 u64 64),Z2750,Z2750⟩,⟨Z3619,(R Z7637 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7767 u64 64),(R u65 Z67 65)⟩,⟨Z1178,(R (R Z5146 u78 78) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2013 103),Z6280,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R Z7181 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4332,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1382,(R Z5454 u96 96),Z1382,Z1382⟩,⟨(R u45 Z2309 45),Z6592,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7351,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5624,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2589 49),Z6813,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3397,Z7540,Z3397,Z3397⟩⟩,⟨⟨Z1023,(R (R Z4857 u72 72) u96 96),Z1023,Z1023⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨Z2781,(R Z6952 u108 108),Z2781,Z2781⟩,⟨Z3668,(R Z7662 u24 24),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u72 72),(R Z7799 u108 108),(R u65 Z115 65)⟩,⟨Z1240,(R Z5192 u78 78),Z1240,Z1240⟩,⟨(R Z2053 u39 39),(R Z6404 u24 24),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u106 Z2978 106),(R Z7230 u24 24),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4433,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1407,Z5498,Z1407,Z1407⟩,⟨(R u49 Z2494 49),Z6656,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3207 u110 110),(R Z7391 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z920,(R (R Z4762 u72 72) u78 78),Z920,Z920⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5676,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R Z2649 u60 60),Z6834,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3496,Z7558,Z3496,Z3496⟩⟩,⟨⟨Z1039,(R Z4903 u72 72),Z1039,Z1039⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,⟨Z2818,(R (R Z6981 u24 24) u64 64),Z2818,Z2818⟩,⟨Z3741,(R (R Z7687 u24 24) u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7722 u64 64),(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R Z5101 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),(R Z6144 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7083 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4147 u78 78) u96 96),Z7835,(R Z190 u72 72)⟩,⟨Z1323,(R Z5364 u96 96),Z1323,Z1323⟩,⟨(R u106 Z2172 106),(R Z6480 u24 24),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 Z3029 124),Z7285,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4530 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1454 124),Z5547,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2524 49),Z6756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3301 124),(R Z7510 u24 24),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z980,(R Z4809 u72 72),Z980,Z980⟩,⟨Z1735,(R Z5742 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2713 113),Z6861,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3574,Z7606,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7747 u64 64),(R u1 Z39 1)⟩,⟨Z1144,(R Z5125 u78 78),Z1144,Z1144⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨Z2882,(R (R Z7117 u24 24) u64 64),Z2882,Z2882⟩⟩,⟨⟨Z269,Z4262,Z269,Z269⟩,⟨Z1355,Z5422,Z1355,Z1355⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6544 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u124 Z3087 124),Z7330,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4582,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5599 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2556 113),(R Z6794 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z7526,Z3352,Z3352⟩⟩,⟨⟨Z1005,(R Z4834 u72 72),Z1005,Z1005⟩,⟨(R Z1791 u39 39),Z5806,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2762,Z6890,Z2762,Z2762⟩,⟨Z3635,(R Z7643 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3979 u72 72) u78 78),Z7774,(R u65 Z71 65)⟩,⟨Z1183,(R Z5153 u78 78),Z1183,Z1183⟩,⟨(R (R u103 Z2024 103) u111 111),Z6352,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u113 Z2934 113),Z7202,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4366,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1388,(R Z5462 u96 96),Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7361 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5649,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2603 113),(R Z6820 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R Z7545 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z1027,(R Z4864 u72 72),Z1027,Z1027⟩,⟨Z1826,Z5976,Z1826,Z1826⟩,⟨Z2785,Z6957,Z2785,Z2785⟩,⟨Z3675,(R (R Z7667 u24 24) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u72 72),Z7803,(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z5325,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u103 Z2059 103),Z6420,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u124 Z2985 124),(R Z7241 u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4462,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z5511,Z1411,Z1411⟩,⟨(R u49 Z2505 49),(R Z6672 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3233 u64 64),Z7492,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z927,(R Z4784 u72 72),Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z5696,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2653 u60 60),Z6839,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3503,(R Z7567 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5077 u78 78) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨Z2822,Z6989,Z2822,Z2822⟩,⟨Z3767,Z7694,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7729 u64 64),(R u65 Z25 65)⟩,⟨Z1128,(R Z5105 u78 78),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z6172,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2869,Z7087,Z2869,Z2869⟩⟩,⟨⟨Z194,(R Z4154 u78 78),Z7846,Z194⟩,⟨Z1335,Z5376,Z1335,Z1335⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6496,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u124 Z3033 124),Z7310,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4546 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1470 29),Z5557,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2528 49),(R Z6763 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,Z7514,Z3317,Z3317⟩⟩,⟨⟨Z985,(R Z4814 u72 72),Z985,Z985⟩,⟨Z1750,Z5755,Z1750,Z1750⟩,⟨Z2731,(R Z6867 u108 108),Z2731,Z2731⟩,⟨Z3591,(R Z7622 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7752 u108 108),(R u1 Z43 1)⟩,⟨Z1148,(R Z5129 u78 78),Z1148,Z1148⟩,⟨Z1969,(R Z6248 u24 24),Z1969,Z1969⟩,⟨Z2886,(R Z7145 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4276,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨(R u12 Z2251 12),Z6560,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3096 124),(R (R Z7336 u24 24) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4588,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5608,Z1500,Z1500⟩,⟨Z2575,Z6801,Z2575,Z2575⟩,⟨Z3380,(R Z7530 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4840 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1808 103),Z5858,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2771,Z6918,Z2771,Z2771⟩,⟨Z3642,(R (R Z7651 u24 24) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3998 u72 72),(R (R Z7781 u64 64) u108 108),(R u1 Z91 1)⟩,⟨Z1196,(R Z5161 u78 78),Z1196,Z1196⟩,⟨(R (R u103 Z2029 103) u111 111),Z6368,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2964,Z7206,Z2964,Z2964⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4399,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1395,Z5471,Z1395,Z1395⟩,⟨(R u45 Z2339 45),Z6624,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),Z7371,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,(R (R Z4752 u72 72) u78 78),Z894,Z894⟩,⟨(R u29 Z1555 29),(R Z5659 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),(R Z6824 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3454,(R Z7549 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z1031,(R Z4872 u72 72),Z1031,Z1031⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨Z2791,(R Z6971 u24 24),Z2791,Z2791⟩,⟨Z3690,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4043 u72 72),(R Z7816 u64 64),(R u65 Z129 65)⟩,⟨(R u29 Z1267 29),Z5340,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u112 Z2067 112),Z6436,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u106 Z2989 106),Z7255,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4476,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1415,Z5520,Z1415,Z1415⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3242,Z7496,Z3242,Z3242⟩⟩,⟨⟨Z934,(R Z4789 u72 72),Z934,Z934⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5707,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2662 124),Z6843,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3512,(R Z7573 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5084 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z6064,Z1856,Z1856⟩,⟨(R u103 Z2829 103),(R Z7009 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3793,Z7703,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,Z7709,(R u1 Z8 1)⟩,⟨Z1091,(R Z5090 u78 78),Z1091,Z1091⟩,⟨(R Z1866 u108 108),Z6092,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2835,Z7029,Z2835,Z2835⟩⟩,⟨⟨Z160,(R Z4131 u78 78),(R Z7825 u108 108),Z160⟩,⟨(R u93 Z1293 93),Z5350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6456 u24 24),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3012,Z7270,Z3012,Z3012⟩⟩,⟨⟨(R u106 Z495 106),Z4506,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1424,Z5531,Z1424,Z1424⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3261 u111 111),(R Z7503 u24 24),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z958,(R Z4799 u72 72),Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2671 124),Z6850,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3536,(R Z7587 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,Z7739,(R u65 Z30 65)⟩,⟨Z1136,(R Z5114 u78 78),Z1136,Z1136⟩,⟨Z1940,Z6196,Z1940,Z1940⟩,⟨Z2875,Z7092,Z2875,Z2875⟩⟩,⟨⟨(R Z244 u77 77),(R Z4174 u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1345,Z5388,Z1345,Z1345⟩,⟨Z2199,Z6516,Z2199,Z2199⟩,⟨Z3044,Z7315,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z575 12),Z4556,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1484 93),Z5583,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2549 113),Z6771,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,Z7519,Z3327,Z3327⟩⟩,⟨⟨Z992,(R Z4824 u72 72),Z992,Z992⟩,⟨Z1761,Z5777,Z1761,Z1761⟩,⟨Z2746,Z6875,Z2746,Z2746⟩,⟨Z3616,(R Z7634 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7761,(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),(R (R Z5139 u78 78) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2004 103),(R Z6268 u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2892,(R Z7176 u24 24),Z2892,Z2892⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨Z1378,Z5445,Z1378,Z1378⟩,⟨(R u45 Z2300 45),Z6580,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7346 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4618,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1505 29),Z5619,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2586 49),Z6810,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3392,Z7536,Z3392,Z3392⟩⟩,⟨⟨Z1020,(R (R Z4850 u72 72) u96 96),Z1020,Z1020⟩,⟨Z1819,Z5938,Z1819,Z1819⟩,⟨Z2778,Z6949,Z2778,Z2778⟩,⟨Z3651,(R (R Z7659 u24 24) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4007 u72 72) u96 96),(R Z7795 u64 64),(R u1 Z102 1)⟩,⟨Z1228,(R Z5182 u78 78),Z1228,Z1228⟩,⟨Z2049,Z6392,Z2049,Z2049⟩,⟨(R u124 Z2973 124),Z7211,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4427 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1403,Z5480,Z1403,Z1403⟩,⟨(R u49 Z2491 49),(R Z6644 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3199,(R (R Z7382 u64 64) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z906,(R (R (R Z4757 u72 72) u78 78) u96 96),Z906,Z906⟩,⟨(R u93 Z1590 93),Z5668,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2626,Z6831,Z2626,Z2626⟩,⟨Z3489,Z7554,Z3489,Z3489⟩⟩,⟨⟨Z1036,(R Z4893 u72 72),Z1036,Z1036⟩,⟨Z1835,Z6012,Z1835,Z1835⟩,⟨Z2815,(R Z6976 u24 24),Z2815,Z2815⟩,⟨Z3729,(R Z7680 u24 24),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R Z7715 u108 108),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),(R Z5096 u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u108 108),Z6120,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2846,(R Z7041 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z183,(R Z4139 u78 78),(R (R Z7831 u64 64) u108 108),Z183⟩,⟨Z1316,Z5357,Z1316,Z1316⟩,⟨(R u109 Z2128 109),(R Z6469 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),(R (R Z7277 u64 64) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4516 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1441,(R Z5538 u96 96),Z1441,Z1441⟩,⟨(R u113 Z2521 113),Z6748,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3295 124),(R Z7507 u24 24),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z967,(R Z4803 u72 72),Z967,Z967⟩,⟨Z1712,(R Z5724 u96 96),Z1712,Z1712⟩,⟨Z2677,(R Z6856 u108 108),Z2677,Z2677⟩,⟨Z3566,(R Z7596 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3857,Z7743,(R u1 Z36 1)⟩,⟨Z1140,(R Z5118 u78 78),Z1140,Z1140⟩,⟨Z1947,Z6212,Z1947,Z1947⟩,⟨Z2879,(R Z7107 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z262,(R Z4186 u78 78),Z262,Z262⟩,⟨Z1352,Z5413,Z1352,Z1352⟩,⟨Z2230,(R Z6532 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3082 124),(R Z7319 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4574,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1489 93),Z5594,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),Z6777,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,Z7523,Z3339,Z3339⟩⟩,⟨⟨Z999,(R Z4828 u72 72),Z999,Z999⟩,⟨(R Z1787 u39 39),Z5788,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2754,(R Z6883 u64 64),Z2754,Z2754⟩,⟨Z3620,(R Z7638 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7769 u108 108),(R u65 Z68 65)⟩,⟨Z1179,(R (R Z5147 u78 78) u96 96),Z1179,Z1179⟩,⟨(R u103 Z2015 103),Z6284,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),Z7182,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4346,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1383,(R Z5455 u96 96),Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6596,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7352 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4687,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z5639,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2590 49),(R Z6817 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3399,Z7542,Z3399,Z3399⟩⟩,⟨⟨Z1024,(R (R Z4858 u72 72) u96 96),Z1024,Z1024⟩,⟨Z1823,Z5960,Z1823,Z1823⟩,⟨Z2782,Z6953,Z2782,Z2782⟩,⟨Z3671,(R Z7663 u24 24),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4013 u72 72),(R Z7800 u108 108),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5314,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6408,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u106 Z2982 106),(R (R Z7231 u24 24) u108 108),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z406,Z4434,Z406,Z406⟩,⟨Z1408,Z5504,Z1408,Z1408⟩,⟨(R u49 Z2496 49),Z6660,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3208 u110 110),(R Z7489 u24 24),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z921,(R (R Z4764 u72 72) u78 78),Z921,Z921⟩,⟨(R u93 Z1594 93),Z5678,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2650 u60 60),Z6836,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3498,Z7559,Z3498,Z3498⟩⟩,⟨⟨Z1040,(R Z5074 u78 78),Z1040,Z1040⟩,⟨Z1840,(R Z6028 u64 64),Z1840,Z1840⟩,⟨(R u103 Z2819 103),Z6982,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3756,Z7689,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7724,(R u65 Z22 65)⟩,⟨Z1122,(R Z5102 u78 78),Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z6148,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7084,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4150 u78 78),(R Z7841 u64 64),(R Z191 u76 76)⟩,⟨Z1327,(R Z5369 u96 96),Z1327,Z1327⟩,⟨(R u106 Z2182 106),(R Z6484 u24 24),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3030 124),Z7307,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4531 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5549,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2525 49),(R Z6757 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 (R u112 Z3302 112) 124),(R (R Z7511 u24 24) u64 64),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩,⟨⟨Z981,(R Z4811 u72 72),Z981,Z981⟩,⟨(R Z1736 u42 42),(R Z5748 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2714 113),(R Z6862 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,(R Z7616 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R Z7748 u108 108),(R u1 Z40 1)⟩,⟨Z1145,(R Z5126 u78 78),Z1145,Z1145⟩,⟨Z1957,(R Z6232 u64 64),Z1957,Z1957⟩,⟨Z2883,(R Z7127 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z270,Z4266,Z270,Z270⟩,⟨Z1356,Z5425,Z1356,Z1356⟩,⟨(R (R Z2238 u108 108) u111 111),Z6548,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u124 Z3089 124),(R Z7332 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4583,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5602 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),Z6795,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,Z7527,Z3357,Z3357⟩⟩,⟨⟨Z1009,(R Z4836 u72 72),Z1009,Z1009⟩,⟨(R u103 Z1796 103),Z5812,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2768,Z6903,Z2768,Z2768⟩,⟨Z3637,(R Z7644 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(R Z3990 u72 72),(R Z7776 u108 108),Z88⟩,⟨Z1184,(R Z5155 u78 78),Z1184,Z1184⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6356 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2942,(R Z7203 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z342 103),(R Z4378 u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1389,(R Z5463 u96 96),Z1389,Z1389⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z6612,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7362,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4719,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5652,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2604 113),(R Z6821 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,(R Z7546 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z1028,(R Z4866 u72 72),Z1028,Z1028⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨Z2786,(R Z6958 u64 64),Z2786,Z2786⟩,⟨Z3677,(R (R Z7668 u24 24) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u72 72),Z7805,(R u65 Z126 65)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5330,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6424 u108 108),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7243,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4463,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5512,Z1412,Z1412⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3234 u64 64),Z7493,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z930,(R Z4785 u72 72),Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),Z5697,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2654 u60 60),Z6840,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3505,(R Z7568 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R u29 Z1051 29),(R Z5078 u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨(R u103 Z2823 103),(R Z6991 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3769,Z7695,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7731 u64 64),(R u65 Z26 65)⟩,⟨Z1132,(R Z5106 u78 78),Z1132,Z1132⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨Z2870,(R Z7088 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z195 1),(R Z4155 u78 78),(R Z7848 u64 64),(R u1 Z195 1)⟩,⟨Z1336,Z5378,Z1336,Z1336⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6500,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u124 Z3034 124),Z7311,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4547 u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),Z5558,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2529 49),Z6766,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,(R Z7515 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z986,(R (R Z4815 u72 72) u96 96),Z986,Z986⟩,⟨(R u106 Z1752 106),Z5757,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2734,(R (R Z6868 u64 64) u108 108),Z2734,Z2734⟩,⟨Z3594,Z7625,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R (R Z7753 u64 64) u108 108),(R u1 Z44 1)⟩,⟨Z1161,(R Z5134 u78 78),Z1161,Z1161⟩,⟨(R Z1971 u110 110),Z6252,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2887,(R Z7156 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4277,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z6564,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7341 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4599,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5611,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,Z7531,Z3382,Z3382⟩⟩,⟨⟨Z1016,(R Z4843 u72 72),Z1016,Z1016⟩,⟨(R u103 Z1809 103),Z5859,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2773,(R Z6920 u24 24),Z2773,Z2773⟩,⟨Z3644,(R (R Z7653 u24 24) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3999 u72 72),Z7785,(R u1 Z92 1)⟩,⟨Z1197,(R Z5163 u78 78),Z1197,Z1197⟩,⟨Z2030,Z6372,Z2030,Z2030⟩,⟨(R (R Z2967 u42 42) u60 60),Z7207,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z354,Z4414,Z354,Z354⟩,⟨Z1396,Z5472,Z1396,Z1396⟩,⟨(R u45 Z2394 45),(R Z6628 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),Z7375,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4753 u72 72) u78 78),Z895,Z895⟩,⟨(R u29 Z1557 29),(R Z5661 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),(R Z6826 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3455,(R Z7550 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z1032,(R Z4874 u72 72),Z1032,Z1032⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨Z2792,(R Z6972 u24 24),Z2792,Z2792⟩,⟨Z3691,(R Z7673 u24 24),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u72 72),(R Z7818 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z5342,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u112 Z2070 112),Z6440,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u106 Z2991 106),(R Z7256 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z455 u77 77),Z4479,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1416 12),(R Z5521 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,Z7498,Z3246,Z3246⟩⟩,⟨⟨Z936,(R Z4790 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5708 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2663 124),Z6846,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3527,(R (R Z7577 u24 24) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5086 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z6068,Z1857,Z1857⟩,⟨(R u103 Z2830 103),Z7011,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3794,(R Z7704 u64 64),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32629 ok32629)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 972891874627551264) (lf 57349)) (node (lf 10551816850933027127310) (lf 117653516058659) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13758963909) (lf 1135017065582231592) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 972885282054144068) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 3539325) (lf 9003056033251550101540) (lf 1122313)) (node (lf 10920940896786378440740) (lf 918817891967893528) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13758980235) (lf 1008918473160097838) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 738665108095631368) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 918841536836894748) (lf 1153049061109858372) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 85766202261532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 1130493675550572552) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986913337) (lf 936825693675978764) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900678) (lf 112163272884268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417819) (lf 1134993975837818910) (lf 417819) (lf 417819)) (node (lf 2056415) (lf 140754333909014) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 9076861011850404134926) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3342675) (lf 140753461166112) (lf 1335435)) (node (lf 53330676293661) (lf 1008916274136809507) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466154191170060422) (lf 900818886352863276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 89620398538776) (lf 1153035864956862502) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 900803493190025240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 8265042163909842763828) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105583) (lf 8781388844198808289288) (lf 2105583) (lf 2105583))) (node (node (lf 10182836931263069331460) (lf 878300893987373086) (lf 9076861042636729712710) (lf 10182836931263069331460)) (node (lf 93696104730989123407757334) (lf 819740897712652316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 1130538755527983112) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072701) (lf 8560226075896518934540) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 109964249595950) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 819741997895434270) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 135247849324571) (lf 16980386013) (lf 16980386013)) (node (lf 3277089) (lf 828744798566613014) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 8707691955289546227748) (lf 9463472261)) (node (lf 55528357437477) (lf 1135024762163740739) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745221) (lf 963880277192015916) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 140754334449752) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121271134789636) (lf 918841536568459288) (lf 9002893914660080746552) (lf 9887797121271134789636)) (node (lf 12282388627) (lf 8264961083723387158552) (lf 12282388627) (lf 12282388627)) (node (lf 1504262754050588686) (lf 7896125297933001785398) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9224480056519836713138) (lf 1153022668803866632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641530511650192507012) (lf 1134993975838007326) (lf 8781695132953935151192) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 7527091322972686172188) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 140754333827084) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652350) (lf 1107963581577822222) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119307280490633) (lf 107214463828020) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 9298167906335885885470) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098144) (lf 1130533259848810532) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457325) (lf 1071946878649925664) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 100066766635142) (lf 9297861658262689251352) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595147913) (lf 100059853537326) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 140754334679156) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480967) (lf 89620667023388) (lf 1153051259327840312) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 9298167903037351002136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712329) (lf 8265060189303468556360) (lf 1712329) (lf 1712329)) (node (lf 974951) (lf 1153040260990173192) (lf 974951) (lf 974951))) (node (node (lf 100615985504407) (lf 123151745310760) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 1130511268542185492) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 8707610878401625505806) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477261) (lf 900827140072210486) (lf 33537319477261) (lf 33537319477261)) (node (lf 1597507) (lf 963869282075574312) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 140754334040102) (lf 827427) (lf 827427)) (node (lf 3375425) (lf 1062950674377408544) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 140751447654432) (lf 286739)) (node (lf 999886538786652302) (lf 123156241842240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758931077) (lf 1008923970718318632) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152082650513412) (lf 3441023) (lf 1153051257985663012) (lf 9740205152082650513412)) (node (lf 3154485291) (lf 83565971079192) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1135030259721961518) (lf 44535388872717) (lf 44535388872717)) (node (lf 909419) (lf 891787497707929608) (lf 909419) (lf 909419))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 7969930297422576746566) (lf 12013707411)) (node (lf 1499191) (lf 1008892084880736284) (lf 1499191) (lf 1499191)) (node (lf 1098999269854576788) (lf 882790748243132424) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852597337) (lf 6789140486433576091660) (lf 7852597337) (lf 7852597337))) (node (node (lf 13745439023113) (lf 123156241842220) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 900806791724908574) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 107762541953056) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 972858889278324756) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 10625756967207516209176) (lf 1135017070347386952) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 48933166964805) (lf 1135006070465789996) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1130533262801600592) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 83565971005464) (lf 1153040263003439142) (lf 13624254603)) (node (lf 61026049777679) (lf 1134990677302951960) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 9298077846437966217268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919761) (lf 7674593206973476683784) (lf 17248919761) (lf 17248919761))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 8781623070961850581072) (lf 99516339626131)) (node (lf 135802102669479) (lf 963856087935991836) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 137998104789004) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585126035516) (lf 9076861010750892507148) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48932092911641) (lf 117653516083246) (lf 48932092911641) (lf 48932092911641)) (node (lf 4094074925) (lf 918821190502973470) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 17181925408) (lf 1810589) (lf 1810589)) (node (lf 3260709) (lf 7231862349700968775702) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852041) (lf 1008918473160097836) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 1130537662458789992) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 9076689898154307928120) (lf 10537246853)) (node (lf 31339638579237) (lf 963853888912883736) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 9298122883533751631926) (lf 6510223437) (lf 6510223437)) (node (lf 8389566517) (lf 8560172030501967134728) (lf 8389566517) (lf 8389566517))) (node (node (lf 30238650343447) (lf 98966985670696) (lf 9076870059731589120088) (lf 30238650343447)) (node (lf 4362543159) (lf 900805692213428252) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 1130511268139532302) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 7231862345302922264590) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 963869282075697204) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516151) (lf 109955994976296) (lf 516151) (lf 516151)) (node (lf 141302345490649) (lf 140754334023716) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375413) (lf 936839987327189024) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 8707800041680603316260) (lf 4764917767)) (node (lf 1035927981061849222) (lf 6641539518842936737816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1008906378532012078) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 9076428662987640897544) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026924173) (lf 878300893853155356) (lf 7674737355146901635140) (lf 14026924173)) (node (lf 134702322573477) (lf 6641539521041959993372) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761491) (lf 9298167929425630068808) (lf 1761491) (lf 1761491)) (node (lf 7986667575) (lf 9076842994153359736840) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 10939121708) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416630964) (lf 900806791724859422) (lf 12416630964) (lf 12416630964)) (node (lf 761939) (lf 1130531059751780372) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 7674737325460087685134) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 1008906383028650038) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 900819985864507432) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1130522266074546232) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 936856480001851424) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 140751984590880) (lf 1204357)) (node (lf 18144022470681) (lf 138546787147840) (lf 18144022470681) (lf 18144022470681)) (node (lf 5839052807) (lf 100059182383148) (lf 5839052807) (lf 5839052807)) (node (lf 7315693637) (lf 936857584546742342) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778631) (lf 10939293740) (lf 8707691956389057855526) (lf 10268778631)) (node (lf 128654337392778) (lf 900803493190008856) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344237589254090412032012) (lf 7896026217641687826484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 1107960283042938888) (lf 909359) (lf 909359))) (node (node (lf 1220629) (lf 1134992876326379548) (lf 1153035867104346182) (lf 1220629)) (node (lf 65424767508503) (lf 819740897712635932) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 936833943771676680) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825560) (lf 9076536751577721241612) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48930482233367) (lf 138546787147820) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564843) (lf 1134993975837835294) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 114359611818016) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 7674584206371291693076) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 8707610890496253411364) (lf 2483101701)) (node (lf 352291) (lf 1008918477656555596) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 1008906378532012076) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130538760359821392) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 83567178965016) (lf 1153049059096592422) (lf 24740957888523)) (node (lf 11142328850567594852366) (lf 7527082313574408159256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 900819985864589366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105577) (lf 8781397851398063046664) (lf 2105577) (lf 2105577))) (node (node (lf 99516339658901) (lf 918841536971112478) (lf 9076843033735778336848) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 810733699129049116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1130512367516958732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345131196) (lf 6051207674188580175886) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107194376) (lf 123151745310766) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 7527172388865490616350) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 891802890870751259) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 1153011674626949142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 9076680879959936892964) (lf 13221666949)) (node (lf 1026919682161262724) (lf 702645107840745496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125765) (lf 1135030259721961516) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 1134990677303123992) (lf 9076734934150581715000) (lf 918820095354028164)) (node (lf 64324987412517) (lf 7896107267041817853976) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 1008916274136809536) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549861) (lf 8560181037701221892104) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 109962102112296) (lf 9076861061328427384936) (lf 47832447049751)) (node (lf 35737953542185) (lf 1134992876326354972) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438467608) (lf 1130533258372415502) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293443) (lf 8560027918612425900046) (lf 3293443) (lf 3293443))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 4295344168) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 1130517866820010022) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408183) (lf 1071947978161569824) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 1153035864822644772) (lf 11208302727)) (node (lf 31338833174537) (lf 7895918115857467949080) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906121) (lf 117653516058670) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 6124958618387998687240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155209) (lf 89620667170844) (lf 1153030369411907652) (lf 1155209)) (node (lf 134702859493557) (lf 7526983236581629083676) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 9298167937122211463254) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259798) (lf 1153051256106614792) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 10939269164) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 86864505962526) (lf 516157) (lf 516157)) (node (lf 1558296054108602394) (lf 140754333892628) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3326221) (lf 7969930266636251168782) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 1135014320695902262) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 109955995140136) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 140750642249760) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 140753058463776) (lf 1204359)) (node (lf 53328528793625) (lf 918844288233209928) (lf 53328528793625) (lf 53328528793625)) (node (lf 127008023044231) (lf 123151745138732) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 1130531063107223622) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004101) (lf 878287699444989976) (lf 1153030367398641702) (lf 13490004101)) (node (lf 59927477723149) (lf 1134990677302935576) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114897932) (lf 963869282075672628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936169) (lf 7674584199774221926408) (lf 17248936169) (lf 17248936169))) (node (node (lf 29139004465157) (lf 86865915248670) (lf 1153040265150922822) (lf 29139004465157)) (node (lf 65424633159703) (lf 963856087935975452) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693417238545760312) (lf 1153012773467504652) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 18143619751945) (lf 4295344163) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056363) (lf 7527082316872943042590) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 138004279394336) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 7969876226739257507860) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 7305739405685070168100) (lf 4630618117)) (node (lf 1400995) (lf 1008923975214694486) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 117653516058668) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130534362850115672) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217674757) (lf 900803493190197272) (lf 9076870032243798425638) (lf 42334217674757)) (node (lf 7717953587) (lf 819738699360550936) (lf 7717953587) (lf 7717953587)) (node (lf 5436399631) (lf 1135007169977516086) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 8560117987306438590472) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147957909) (lf 1008895937332641822) (lf 1153051260938453072) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 8264952078723155656732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1130531059214909452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25636552814) (lf 936826793187606542) (lf 25636552814) (lf 25636552814))) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 7896125284738862252062) (lf 16980091037) (lf 16980091037)) (node (lf 53332555800657) (lf 936838892849070116) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457321) (lf 891802890870751264) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 8560181053094384680996) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 7379400274593406222360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 918833285130780718) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1130537662861443182) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 89620666974236) (lf 9002983986652628320312) (lf 25840603750407)) (node (lf 64325255864341) (lf 8265060162915189489688) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 1135019264605519936) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 8707800026287440527368) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 112163272884264) (lf 1153052362329145452) (lf 87421443301523)) (node (lf 3825639465) (lf 9298059818845317169180) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 137998641659924) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 9076536752677232869390) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 100066497396790) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568160) (lf 138546786975784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942032) (lf 1130533259983028262) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473723) (lf 891813885987192864) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 9076770951952484466724) (lf 13355835527)) (node (lf 57728185999397) (lf 810731499300388888) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769480) (lf 963880277192015918) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944442740780) (lf 1152999579059339272) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 114358739894408) (lf 900805692213452828) (lf 8560262135479863541828) (lf 114358739894408)) (node (lf 134702859460773) (lf 85764860084252) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564237461) (lf 1130485978969063432) (lf 14564237461) (lf 14564237461)) (node (lf 135805122822326) (lf 6051171644292049518604) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6715326495144419672198) (lf 109955995164716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 900806791724892190) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 1130517865746268182) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 8560262105793049591822) (lf 3277077) (lf 3277077))) (node (node (lf 8117414155484147122316) (lf 109964249595968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953832472922519257092) (lf 138546787123240) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 1062958370958917664) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 1044949469739221024) (lf 155653)) (node (lf 10551816850382935736334) (lf 117658683621440) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 112713432342661) (lf 963882476215304232) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1130522266879852612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40134926082057) (lf 3359103) (lf 1153049058962374692) (lf 40134926082057)) (node (lf 10920940896786378440712) (lf 963853888912687128) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053954476615417994) (lf 1135019264605519918) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484301) (lf 747672307484590088) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422740499) (lf 963859940924637212) (lf 9076861041537218084932) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 900805692213231644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 747682759421771784) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986815065) (lf 1071933684510359564) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026205551422750854) (lf 117658683621420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 810734797835321374) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 137999715434528) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 1153051256509267982) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1108019656671526944) (lf 1597579)) (node (lf 53330676293657) (lf 1008916274136809539) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575395639430) (lf 918833285130780716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 140754334302278) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 107212584583192) (lf 8560262118987189125158) (lf 2885804043)) (node (lf 11068532865973856010252) (lf 918817891967942680) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 9298059832039456702516) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958097) (lf 9002749773083725561864) (lf 1958097) (lf 1958097))) (node (node (lf 86321931657363) (lf 89620801388574) (lf 1153052359779008582) (lf 86321931657363)) (node (lf 101717107957927) (lf 85766202310684) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 140754333794312) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329366109) (lf 8781587004781436207116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846101) (lf 112161125400622) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 7527091324072197799966) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 135250333057056) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 891795194289324054) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 8781478931584518651940) (lf 10000343173)) (node (lf 29140078338053) (lf 1135024766928781398) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 1008916274136809516) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1062977062656868379) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 963859940656201752) (lf 9076680890955053170744) (lf 10537246859)) (node (lf 16308953267) (lf 9297978751853001097240) (lf 16308953267) (lf 16308953267)) (node (lf 1504262753647902734) (lf 8265060179407863906358) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 8781713147352444665944) (lf 1237015)) (node (lf 3825655861) (lf 7896026204447548293148) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 137998239006734) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050849) (lf 140747018076174) (lf 17249050849) (lf 17249050849))) (node (node (lf 119309428007061) (lf 900818886352986164) (lf 119309428007061) (lf 119309428007061)) (node (lf 532543) (lf 3087368232) (lf 532543) (lf 532543)) (node (lf 1585320401323032608) (lf 1130534359360454692) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359023) (lf 1098968476816801824) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 1153030367264423972) (lf 2617368583)) (node (lf 126456052375714) (lf 711652306692849688) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107132035269) (lf 900819985864507438) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 140754334695542) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871016292486) (lf 85766403637276) (lf 9076897063737167347768) (lf 86871016292486)) (node (lf 93091568025198314593222676) (lf 711654505716105244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843409) (lf 9298077857433082495048) (lf 1843409) (lf 1843409)) (node (lf 974935) (lf 8707908112678497615880) (lf 974935) (lf 974935))) (node (node (lf 118208171548823) (lf 123158389325864) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 9298122869240100470812) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 1130512368053829652) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 8781397854696597929998) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521677) (lf 918834384642531382) (lf 51129505521677) (lf 51129505521677)) (node (lf 565315) (lf 1008905279020367912) (lf 565315) (lf 565315)) (node (lf 843811) (lf 1130511270958104632) (lf 843811) (lf 843811)) (node (lf 3408193) (lf 1107986671322202144) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 1044953867785797664) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 123151745310784) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 1135024762163740712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 9076870031144286797860) (lf 79791760605869319544422404)) (node (lf 3020251147) (lf 810731499300421656) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162573) (lf 819754092523339828) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960495) (lf 936823494652723208) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 1008892084880957468) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 31339772796967) (lf 1134992876326158364) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 7305649320498383061004) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301653) (lf 123151745310764) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 918821190502826014) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 138001863180320) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1107966880112705556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3539287) (lf 7674593222366639472676) (lf 1089541)) (node (lf 1335331) (lf 963882481382768716) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 100059853537324) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130534362313244752) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 83567380381720) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 6715425574329711493144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707800064226900869260) (lf 8265105214304626065460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105581) (lf 7969741112153366380552) (lf 2105581) (lf 2105581))) (node (node (lf 10537312403) (lf 900827138461597726) (lf 9076770976141740277840) (lf 10537312403)) (node (lf 135802102669463) (lf 1008892084880785436) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1130494775330652172) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088509751603462204) (lf 1153052355886694412) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 48932092846089) (lf 117660831105070) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 963857187447767070) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 747687708499165220) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 7305649325995941199894) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 98967120789636) (lf 5829873772398985314328) (lf 98967120789636) (lf 98967120789636)) (node (lf 57729796874249) (lf 1135019264605519916) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 1008889885857701912) (lf 1153030368606601272) (lf 13758472325)) (node (lf 31339638579221) (lf 1008889885857677336) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 9298167919530025418806) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300533) (lf 1153029265873731592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47830836387863) (lf 100066497314856) (lf 1153052360986968152) (lf 47830836387863)) (node (lf 31339772715033) (lf 918820090991345692) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287234073) (lf 1130512367651176462) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 7305649321597894688782) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667668) (lf 963877534721294388) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228243487) (lf 112155286667304) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 1130504672680280102) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 972868784883023904) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 8781587017975575740452) (lf 4765048839)) (node (lf 31338833174565) (lf 711652308303462424) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 1135007169977434158) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1152998479547695112) (lf 1941613) (lf 1941613))) (node (node (lf 1171593) (lf 819744752848519196) (lf 7969885260326791331908) (lf 1171593)) (node (lf 134702322573461) (lf 6715326497336932417564) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 8265105227498765598796) (lf 1990867) (lf 1990867)) (node (lf 7986667575) (lf 1153049057083326472) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 4496670764) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717040857240) (lf 963857187447570462) (lf 101717040857240) (lf 101717040857240)) (node (lf 761931) (lf 1130533258775068692) (lf 761931) (lf 761931)) (node (lf 3178765) (lf 7969885230639977381902) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 1008906378532118582) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 918834384642424872) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1130531062167699512) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 972885277557686304) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1062977062656868384) (lf 1335429)) (node (lf 35736342749213) (lf 138551552344128) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821732469624815622) (lf 4295344172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130517868967493702) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004103) (lf 112163272884259) (lf 1153022670817132582) (lf 13490004103)) (node (lf 24741897609229) (lf 918817891967926296) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 8264961099116549947444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040935654) (lf 140746615422984) (lf 16040935654) (lf 16040935654))) (node (node (lf 15944596496403) (lf 1135014318951071772) (lf 8560262136579375169606) (lf 15944596496403)) (node (lf 30239992635415) (lf 85766202294300) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1130517864806744072) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862825528) (lf 1153011673955860492) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759301641) (lf 98959536537635) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 6715425577628246376478) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 138002668584992) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 8560027921910960783380) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8781397866791225835556) (lf 4630585349)) (node (lf 417827) (lf 1008918473160097859) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 1135007169977434156) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 140754334384208) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 89620398735384) (lf 8781713119864653971494) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 7896017195049270280216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436432455) (lf 918834384642506806) (lf 5436432455) (lf 5436432455)) (node (lf 1908945) (lf 9002758780282980319240) (lf 1908945) (lf 1908945))) (node (node (lf 10537345173) (lf 963859941058854942) (lf 1153049061915164752) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1130517865075179532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345000124) (lf 738668406630514702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84122774184073) (lf 123158389325870) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 7896107270340352737310) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 891802896575283236) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 9076861016248450646038) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 1153029267752779812) (lf 13221798021)) (node (lf 1026919682161262724) (lf 6641530511643681980440) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 819754091852234798) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1108015261108060268) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1153035866164822072) (lf 1171471)) (node (lf 64324987412501) (lf 8265042148516679974936) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 1135017065582231616) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 1153030365385375752) (lf 16980549813) (lf 16980549813))) (node (node (lf 84022336846697872777953286) (lf 109955995164712) (lf 9076870068527682142312) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 7527172387765978988572) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272279) (lf 1130534357884059662) (lf 15101272279) (lf 15101272279)) (node (lf 3326211) (lf 8707601871202370748430) (lf 3326211) (lf 3326211))) (node (node (lf 253979) (lf 1135006070465912884) (lf 253979) (lf 253979)) (node (lf 12819284126) (lf 109955994992680) (lf 12819284126) (lf 12819284126)) (node (lf 141302345441489) (lf 1130522264866586662) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 1107976775717404704) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 8560262117887677497380) (lf 13355786375)) (node (lf 57728185999399) (lf 8264852997332330070040) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 123151745286190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845590604) (lf 8559928836122088685576) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14026907785) (lf 85766403784732) (lf 7969930296323065118788) (lf 14026907785)) (node (lf 101716973625493) (lf 7895918118056491204636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1130480481410842632) (lf 14564352149) (lf 14564352149)) (node (lf 135805928259766) (lf 1153052355618258952) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532423) (lf 4496818220) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 810734797835304990) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 82465519788054) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 8560226076996030562318) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 109955995140131) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 112155286831144) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1130538758749208632) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 936857579513495584) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1071986461069115424) (lf 1335431)) (node (lf 53330676293663) (lf 963880282359513160) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035945575462789314) (lf 138546786975788) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 1130533262130511942) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 734173610880778264) (lf 8560226090190170095654) (lf 110511187370117)) (node (lf 11068316684945203691532) (lf 810731499300438040) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 1008905279020466228) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927441) (lf 7969732104954111623176) (lf 16040927441) (lf 16040927441))) (node (node (lf 10182728842672787832836) (lf 107212987269150) (lf 8781695123058330501190) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 1008892084880769052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788998) (lf 1130533257969762312) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072827) (lf 8560117989505461846028) (lf 2072827) (lf 2072827))) (node (node (lf 31338296188949) (lf 10939269166) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056347) (lf 7896017198347805163550) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 138004547862560) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 8781623037976501747732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7674674287159932289060) (lf 2483200005)) (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 123151745286188) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1130537661385048152) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 900827138058944536) (lf 1153052357631524902) (lf 42334217805837)) (node (lf 7717969971) (lf 7379517368183718068248) (lf 7717969971) (lf 7717969971)) (node (lf 7449747471) (lf 7527172402059630149686) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 1008893184392585246) (lf 9076870055333542608976) (lf 99516339626117)) (node (lf 1515577) (lf 9297969746852769595420) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130533258238197772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652350) (lf 1044913185855111182) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119307280507017) (lf 878301994975412276) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 8265060166213724373022) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1130522264732368932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 936838887815544864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7526974227183351070744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 963869282075574318) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 1130538762373087342) (lf 7047028777) (lf 7047028777))) (node (node (lf 3154370575) (lf 107212853018652) (lf 9076770962947600744504) (lf 3154370575)) (node (lf 64324987297813) (lf 9298077831044803428376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712333) (lf 1008923970718318656) (lf 1712333) (lf 1712333)) (node (lf 974963) (lf 1153035862943596552) (lf 974963) (lf 974963))) (node (node (lf 100615582834835) (lf 117658683621416) (lf 9076897092324469669996) (lf 100615582834835)) (node (lf 3825639449) (lf 7896125283639350624284) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 1130493676355878932) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 1153011674090078222) (lf 3482023) (lf 3482023))) (node (node (lf 1269899) (lf 100060054945846) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702560) (lf 819754091852234792) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1153045214564909264) (lf 1130534359494672422) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506491) (lf 936849882931986464) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 1153040262869221412) (lf 11208417415)) (node (lf 57727112224777) (lf 819738698689347608) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1008916274136809518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484331) (lf 666607513789169672) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 900827138327379996) (lf 8781623064364780814404) (lf 1204243)) (node (lf 134702322458773) (lf 85764994301980) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449493) (lf 85221278220296) (lf 16443449493) (lf 16443449493)) (node (lf 1112522164304265398) (lf 7674485122781442850828) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 109964249595948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 918821190502809630) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1130522263792844822) (lf 1810587) (lf 1810587)) (node (lf 3326229) (lf 8781623034677966864398) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 112161125400640) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 918844280247222312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 936856485035114564) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 1071965570347876384) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 1062963868517138464) (lf 548871)) (node (lf 105014031999119) (lf 117653516083264) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490495621) (lf 1008918473160097832) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098481635332) (lf 3383707) (lf 8781713118765142343716) (lf 9740061028098481635332)) (node (lf 10920940896786378424328) (lf 1008889885857480728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679437) (lf 1008923970718318638) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 828737101985218568) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570224147) (lf 963856087936163868) (lf 1153055658179723332) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 918820090991149084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 1130494775062216712) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986815033) (lf 1107962482066194444) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 117653516083244) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 819741997224280094) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 137999849668640) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 1153052356020912142) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3408215) (lf 140753998102560) (lf 1335443)) (node (lf 10625756950164884652056) (lf 1008916280780783688) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1646665) (lf 963869282075574316) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1130522267685158992) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 89620398571544) (lf 8781623047872106397734) (lf 9597722763)) (node (lf 25841409253391) (lf 963853888912736280) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 7896125296833490157620) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 1153011673687425032) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190675) (lf 86865915412510) (lf 1153056757825585222) (lf 99516071190675)) (node (lf 105015777091751) (lf 900805692213280796) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1130481581190922252) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585663037500) (lf 1153035863212032012) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 31338296188937) (lf 112155286855726) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362575901) (lf 8264961087021922041886) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 138005219033120) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 1107967979624333334) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 9076626836764408348708) (lf 11074084997)) (node (lf 55528894341157) (lf 1135030262339436640) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1135017065582231596) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 963853888912908312) (lf 8560181064089500958776) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 900803493190172696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 9298077847537477845046) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 7674728314962298044424) (lf 8389566579) (lf 8389566579))) (node (node (lf 17044108140563) (lf 10939105320) (lf 9076861052532334362712) (lf 17044108140563)) (node (lf 35737953558569) (lf 8264961085922410414108) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 1130494775464869902) (lf 5973401673) (lf 5973401673)) (node (lf 17249042656) (lf 6125057700878335901710) (lf 17249042656) (lf 17249042656))) (node (node (lf 119309428007049) (lf 918833285130903604) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 98959536521256) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401054597152) (lf 1130537657895387172) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457327) (lf 1107975676205760544) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 7969930278730879074340) (lf 4764852231)) (node (lf 126455045701766) (lf 711652306961285144) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 918834384642424878) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 630578716770140168) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722761) (lf 810737553593761820) (lf 1153055657374416952) (lf 9597722761)) (node (lf 101716973740197) (lf 711654505984540700) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 8781695088973470040072) (lf 974903) (lf 974903))) (node (node (lf 100615582834823) (lf 138549404860456) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 9298167905236374257692) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622395033) (lf 1130517865612050452) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260681) (lf 1153012773601722382) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 963870386754863158) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1135006070465789992) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130512370469748792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 140749836845088) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1071975465952673824) (lf 1106053)) (node (lf 999903581552459918) (lf 123158389325888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 1135030259721961512) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152083657170950) (lf 3506559) (lf 1153052357497307172) (lf 9740205152083657170950)) (node (lf 7181017131) (lf 819738698689380376) (lf 7181017131) (lf 7181017131)) (node (lf 59928551661581) (lf 7379517383576880857140) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 972852292208558088) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 8707800060372300988486) (lf 14161207443)) (node (lf 31339772698647) (lf 85764994334748) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 891797947497889800) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852466233) (lf 7674584201973245181964) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346069) (lf 123158389325868) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 963857187447619614) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 108862053597216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 6789140490831622602772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3211609) (lf 7969741127546529169444) (lf 872488965)) (node (lf 303139) (lf 963882476215304259) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 900819985864507436) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 810731500307120152) (lf 8781695105466144456742) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 810731500105793560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132620) (lf 9298122882434240004148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941713) (lf 8560036922513145774088) (lf 1941713) (lf 1941713))) (node (node (lf 12147925139) (lf 918823944785068062) (lf 1153040265822011472) (lf 12147925139)) (node (lf 135801968320663) (lf 1134992876326207516) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1130504670935449612) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 1153056753933271052) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84626873552489231146975240) (lf 123151745138723) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107765) (lf 1008893184392560670) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130494776941264932) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 7674584207470803320854) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 125356406513826) (lf 702645107438092312) (lf 125356406513826) (lf 125356406513826)) (node (lf 57730333745161) (lf 1008923970718318636) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 140754334580840) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758603405) (lf 1008913529116033048) (lf 7969930289725995352120) (lf 13758603405)) (node (lf 64325255864371) (lf 1134990677303099416) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 918844280247222336) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 7674737322161552801800) (lf 16980549875) (lf 16980549875))) (node (node (lf 47830433718279) (lf 10939269160) (lf 1153056759033544792) (lf 47830433718279)) (node (lf 3825655849) (lf 963856087936139292) (lf 3825655849) (lf 3825655849)) (node (lf 6510288921) (lf 1130517865209397262) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 7674584203072756809742) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850667656) (lf 1008905283517022260) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516143) (lf 123151745122344) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 1130511269750145062) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 1044926379994693664) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9002947946860493013028) (lf 9597689991)) (node (lf 22542605918217) (lf 7379409281792660979736) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 109955995140142) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478765) (lf 639585916024897544) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14026924169) (lf 819740898585133084) (lf 8560181070686570725444) (lf 14026924169)) (node (lf 103916265447589) (lf 711654507326717980) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 9298122895628379537484) (lf 1728659) (lf 1728659)) (node (lf 135805995245751) (lf 8781713103371979554824) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 98966985670700) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416630936) (lf 1008893184392364062) (lf 12416630936) (lf 12416630936)) (node (lf 761883) (lf 1130537656821645332) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 8560181040999756775438) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 1008913531129298998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 963870381587218472) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1044942872669356064) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1071984262045827104) (lf 1597573)) (node (lf 53328528793629) (lf 918844280247222307) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023060679) (lf 112155286683692) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 972886381565771846) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 734172511369134104) (lf 1153029267886997542) (lf 110511187370119)) (node (lf 59926403964965) (lf 963853888912719896) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 900818886352961588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 6125057697579801018376) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004497941) (lf 89620801191966) (lf 8781623065464292442182) (lf 29139004497941)) (node (lf 65424633258007) (lf 900805692213264412) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 1130522262853320712) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862694456) (lf 7674593209172499939340) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346057) (lf 98966985670702) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 810734798640676894) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 118757658394656) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 7969822183543728963604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 9002758795676143108132) (lf 1409392645)) (node (lf 1351843) (lf 1008918479804039244) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 109955995140140) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888517) (lf 83567380529176) (lf 9076861025044543668262) (lf 24740957888517)) (node (lf 1466419) (lf 8264952076524132401176) (lf 1466419) (lf 1466419)) (node (lf 5436432399) (lf 963870381587300406) (lf 5436432399) (lf 5436432399)) (node (lf 2105553) (lf 1153012773199069192) (lf 2105553) (lf 2105553))) (node (node (lf 99516071190661) (lf 963857187447791646) (lf 8781713142954398154832) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 7527082315773431414812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 972862741059141644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513899808129212) (lf 747675606019473422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462613) (lf 138549404860462) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 8265042151815214858270) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1130512369127571492) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 747687700647411744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7674737337554715590692) (lf 7231862348606289805445)) (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 98960341893166) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130538762238869612) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 8560262128882793775160) (lf 25840603750411)) (node (lf 31339638464533) (lf 9298059816646293913624) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 963882476215304256) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 7969930263337716285448) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517438318590189256710) (lf 109964249595944) (lf 9076897090125446414440) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 7896107269240841109532) (lf 4362543157) (lf 4362543157)) (node (lf 14564384969) (lf 1130537656418992142) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 8781388847497343172622) (lf 3350935) (lf 3350935))) (node (node (lf 1286299) (lf 1135014320561684532) (lf 1286299) (lf 1286299)) (node (lf 11806208975238779568160) (lf 112155286683688) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1013431976714764496) (lf 1044926383417786406) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 140748628738080) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 8781623046772594769956) (lf 10134610055)) (node (lf 57727112241161) (lf 9297870665461944008728) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 138546787123246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429720636300764741676) (lf 8707502788712033533960) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1712269) (lf 107212853215260) (lf 8560226106682844512324) (lf 1712269)) (node (lf 134702591025317) (lf 8264852999531353325596) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832836805) (lf 1130481580922486792) (lf 14832836805) (lf 14832836805)) (node (lf 135805928128694) (lf 1153056753664835592) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782210711) (lf 13086752812) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 819741997224263710) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 137998775877654) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 8707800029585975410702) (lf 3178773) (lf 3178773))) (node (node (lf 990895282651873428) (lf 109962102112320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55530505150469) (lf 117653516058664) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892547) (lf 140754334187576) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 972886377069330464) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1108015258624950304) (lf 1597575)) (node (lf 35736342732825) (lf 963880277192015939) (lf 35736342732825) (lf 35736342732825)) (node (lf 963880284776317062) (lf 819754091852234796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490135177) (lf 711652308504789016) (lf 8707800042780114944038) (lf 13490135177)) (node (lf 11068532865973856059428) (lf 819738698689396760) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713566560397) (lf 1135006070465888308) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958121) (lf 8560027915313891016712) (lf 1958121) (lf 1958121))) (node (node (lf 10182836931263069331474) (lf 89620801241118) (lf 9076843028238220197958) (lf 10182836931263069331474)) (node (lf 93696104730989123407855638) (lf 1134992876326191132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617969311018801217558) (lf 1130534357481406472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056435) (lf 7674737324360576057356) (lf 2056435) (lf 2056435))) (node (node (lf 48930482233365) (lf 4496818222) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150015983770) (lf 8264952079822667284510) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843421) (lf 138004682096672) (lf 1843421) (lf 1843421)) (node (lf 3522847) (lf 9076861015148939018260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 7969822192339821985828) (lf 4630683653)) (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 138546787123244) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1108004263508508699) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797112474035109892) (lf 918823944382414872) (lf 7969876246530466807864) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 7527091320773662916632) (lf 12282405043) (lf 12282405043)) (node (lf 7449665551) (lf 7896107283534492270646) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 8781478916191355863048) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 1008913529518686238) (lf 1153052360450097232) (lf 10537312389)) (node (lf 35737953558581) (lf 819740898383806492) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 25636552766) (lf 1062927584633028622) (lf 25636552766) (lf 25636552766))) (node (node (lf 119309428007063) (lf 98966985769012) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592311) (lf 9298077834343338311710) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 1044925283906158628) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391789) (lf 1044925280483049504) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 7895909108658213191704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 1008905279020367918) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282128667113555558440) (lf 140754334629998) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961448981879698046982) (lf 89620667007004) (lf 1153049060304551992) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 8265105198911463276568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 1135024762163740736) (lf 15101206729) (lf 15101206729)) (node (lf 7986896983) (lf 8560262102494514708488) (lf 7986896983) (lf 7986896983))) (node (node (lf 118207768879251) (lf 117653516083240) (lf 1153056760375722092) (lf 118207768879251)) (node (lf 35737953443865) (lf 8265060165114212745244) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 1130494775867523092) (lf 119311441666201) (lf 119311441666201)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 900819991971561526) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669792) (lf 98960341893160) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1153045214430691536) (lf 1130537658029604902) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522875) (lf 972878680487821344) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 8707908128071660404772) (lf 13355901063)) (node (lf 57728185999369) (lf 83567179005976) (lf 57728185999369) (lf 57728185999369)) (node (lf 630859) (lf 1135017065582231598) (lf 630859) (lf 630859)) (node (lf 15906726093) (lf 6789068426640514777096) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 918823944650850332) (lf 1153040265016705092) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 810733698323644444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 137997836353544) (lf 16443285653) (lf 16443285653)) (node (lf 7986913385) (lf 1152999579327774732) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551489900690) (lf 112161125400620) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 963857187447603230) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 8707908115977032499214) (lf 3162391) (lf 3162391))) (node (node (lf 18144022421519) (lf 112155286855744) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953940559313576148996) (lf 963880277192015912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 1130517868833275972) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 1107994367903711264) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 1107999865461932064) (lf 155659)) (node (lf 855771350710796430) (lf 117660831105088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369609413) (lf 1135019264605519912) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143286557491204) (lf 3408255) (lf 9076861023945032040484) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1134990677302902808) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1135024762163740718) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 882780298318970888) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 1153056757691367492) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 963856087935942684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 1130504670667014152) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986683961) (lf 140746883858444) (lf 7986683961) (lf 7986683961))) (node (node (lf 18143619768341) (lf 123151745122339) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548467) (lf 86865713938462) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 138001057775648) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 828743699054985236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3424599) (lf 6789149506826970382372) (lf 1597587)) (node (lf 10625756967207516225564) (lf 1135017065582231619) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 44535120453701) (lf 1008905279020367916) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 83567380365336) (lf 9076770953051996094502) (lf 11476770955)) (node (lf 34637770711055) (lf 1008889885857529880) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941737) (lf 6789149491433807593480) (lf 1941737) (lf 1941737))) (node (node (lf 10268876947) (lf 107212987432990) (lf 8560262142076933308496) (lf 10268876947)) (node (lf 101717107859607) (lf 918820090991198236) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1130484879725854732) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585662906428) (lf 8781623033578455236620) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48930482233353) (lf 112163272884270) (lf 48930482233353) (lf 48930482233353)) (node (lf 8389140541) (lf 900806791725056030) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 17181138976) (lf 2072797) (lf 2072797)) (node (lf 3227941) (lf 6789140491931134230550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 1153022670682914852) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 1135030259721961539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 963882476215304236) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 963877532842246168) (lf 9002902921859335503928) (lf 112710479093899)) (node (lf 1482805) (lf 918817891968090136) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 8265105215404137693238) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 7969876220142187741192) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 17044108140551) (lf 10939121704) (lf 9003083083436616695896) (lf 17044108140551)) (node (lf 35737953558553) (lf 9297978754052024352796) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 1130504671069667342) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 6789140487533087719438) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 963869287243235380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 4295327784) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 1130538757407031332) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506479) (lf 140748494503968) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 8560226089090658467876) (lf 2617434119)) (node (lf 1035927981061849222) (lf 711652307095502872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 963870381587218478) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 7674476113383164837896) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171597) (lf 810733699330375708) (lf 1153056756886061112) (lf 1171597)) (node (lf 134702591025331) (lf 711654506118758428) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512451469747699730) (lf 9298122893429356281928) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798679) (lf 9003056017858387312648) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879239) (lf 138546787147816) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717040857240) (lf 86865713889310) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 1130522263658627092) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293449) (lf 9002839848374808018958) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 963870381587324982) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 100059853537320) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130517868027969592) (lf 1892581) (lf 1892581)) (node (lf 3473729) (lf 891820483057057824) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1108004263508508704) (lf 1138821)) (node (lf 8191210140077751713934) (lf 138549404860480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5839069255) (lf 98959536537644) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 140754334285892) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205152083657170948) (lf 3539327) (lf 8560118003799113007142) (lf 9740205152083657170948)) (node (lf 7181033515) (lf 83567179038744) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 7527091336166825705524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 1044909887320227848) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 9076734941847163109446) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 810733698323677212) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1130512367248523272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7047159865) (lf 8560027917512914272268) (lf 7047159865) (lf 7047159865))) (node (node (lf 18143619768329) (lf 138549404860460) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 1008893184392413214) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 138001997414432) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 7305649324896429572116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 8560036937906308562980) (lf 1409359877)) (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 963870381587218476) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1107999865461932059) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 878300893584719896) (lf 9003056034351061729318) (lf 1155085)) (node (lf 11142328842320922066958) (lf 7379508360984463310872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854107422429315212) (lf 9298167918430513791028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886993) (lf 8707610875103090622472) (lf 17248886993) (lf 17248886993))) (node (node (lf 86321931657349) (lf 918821190502998046) (lf 8707908152260916215888) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 6715425576528734748700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1130511268005314572) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131228) (lf 6051198666989325418510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252200188107210772) (lf 123156241842222) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 1134993975837982750) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130504672546062372) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 8560027923010472411158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 8560172045895129923620) (lf 11074183301)) (node (lf 125355399856260) (lf 702645107706527768) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 1135024762163740716) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 1134996726496591896) (lf 8560226100085774745656) (lf 112710479093893)) (node (lf 29140480991253) (lf 7527172385566955733016) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791060552) (lf 963880277192015936) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662517) (lf 7969885227341442498568) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447000599) (lf 13086752808) (lf 8781713156148537688168) (lf 47832447000599)) (node (lf 3825655833) (lf 1008892084880932892) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 1130531059349127182) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 7969732108252646506510) (lf 3260675) (lf 3260675))) (node (node (lf 972878684850651272) (lf 1008905279020490804) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516127) (lf 100059182383144) (lf 516127) (lf 516127)) (node (lf 141302345474265) (lf 1130512369261789222) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 1062940778772611104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 9076734923155465437220) (lf 10134560903)) (node (lf 57727112241189) (lf 7526983234382605828120) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 112155286831150) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429613) (lf 6051171642093026263048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1712271) (lf 85766202220572) (lf 9076689904751377694788) (lf 1712271)) (node (lf 103916265447573) (lf 7379409283991684235292) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 9076861008551869251592) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 100066497314860) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416614552) (lf 1134993975837786142) (lf 12416614552) (lf 12416614552)) (node (lf 680011) (lf 1130538756333289492) (lf 680011) (lf 680011)) (node (lf 3260685) (lf 1153030365788028942) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663780156267462668) (lf 1135007169977540662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1008906378532012072) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 1107993268392067104) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1108013059601661984) (lf 1138823)) (node (lf 35736342749209) (lf 918844280247222339) (lf 35736342749209) (lf 35736342749209)) (node (lf 118210990497927) (lf 117653515911212) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 1130522267014070342) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778629) (lf 702645109250031640) (lf 8781541983078813581350) (lf 10268778629)) (node (lf 59926403915789) (lf 1008889885857513496) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 918833285130879028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 6789140484234552836104) (lf 1958125) (lf 1958125))) (node (node (lf 29138736029701) (lf 89620801224734) (lf 9076770970644182138950) (lf 29138736029701)) (node (lf 34638307581975) (lf 918820090991181852) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 1044920334828765192) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338057388088) (lf 9076545758776975998988) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846103) (lf 100060054863918) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 7379508364282998194206) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 138003205521440) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 9076626827968315326484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1153012775078117412) (lf 2483134469)) (node (lf 1368227) (lf 1135019264605519939) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 112155286831148) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1130533263338471512) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 107212584779800) (lf 1153051258119880742) (lf 42333143932933)) (node (lf 3691421747) (lf 9297969744653746339864) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 1008906378532094006) (lf 7449747527) (lf 7449747527)) (node (lf 1153052362330144976) (lf 7969822176946659196936) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10268876933) (lf 963877533244899358) (lf 9076861048134287851600) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 7896017197248293535772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1130522263121756172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9335178535360133824700) (lf 891790796242812942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119307280507029) (lf 138546787147822) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091061) (lf 9298059819944828796958) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 936838887815544859) (lf 1843297) (lf 1843297)) (node (lf 3375401) (lf 828752495148040224) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3309929) (lf 7969885242734605287460) (lf 1105927)) (node (lf 30239724216359) (lf 702645109048705048) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013063) (lf 900818886352863278) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 140754334613612) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 878288799225069596) (lf 8781623057767711047736) (lf 2080497675)) (node (lf 64325255864357) (lf 7896125281440327368728) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 1008918473160097856) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980596) (lf 8560226073697495678984) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517546404981246148614) (lf 112161125400616) (lf 9076870070726705397868) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 8265042150715703230492) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564384921) (lf 140754333843470) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 9002749776382260445198) (lf 3416479) (lf 3416479))) (node (node (lf 1302683) (lf 100059853537315) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 123151745138728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 1130531060959739942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 882806686598234144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 9002983975657512042532) (lf 11208351879)) (node (lf 31338833158153) (lf 83565971046424) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 918844280247222318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845393964) (lf 8781289765007005958152) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1712265) (lf 900809546141335580) (lf 1153035866970128452) (lf 1712265)) (node (lf 134702591025301) (lf 9297870667660967264284) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449541) (lf 1130484879457419272) (lf 16443449541) (lf 16443449541)) (node (lf 1112522164304265398) (lf 639588115048153100) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 109962102112300) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 86865713922078) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1130504671606538262) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 1153035863346249742) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873420) (lf 109955995164736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512800755778) (lf 123151745286184) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892515) (lf 891820488761327684) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 1044943972181000224) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1108016358136594464) (lf 1204363)) (node (lf 53328528777241) (lf 963880284506996808) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035937878814244998) (lf 98960341893164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 878288798956634136) (lf 8781587019075087368230) (lf 900803497552822404)) (node (lf 11068532857727317475340) (lf 83567179055128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 7527172400960118521908) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248936145) (lf 8707601867903835865096) (lf 17248936145) (lf 17248936145))) (node (node (lf 10182836929063844724740) (lf 810737553727979550) (lf 1153049061244076102) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 810733698323693596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788950) (lf 1130537656016338952) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056427) (lf 1153030365653811212) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 109962102112302) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 9297969747952281223198) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 138005084799008) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 1153056754470141972) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 29140078370853) (lf 1135024764781297750) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 918844280247222316) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797121270128132100) (lf 918817891968114712) (lf 8560172056890246201400) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 7896026202248525037592) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050588742) (lf 8265042165009354391606) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 1134996726899245086) (lf 1153056758496673872) (lf 12147990677)) (node (lf 31339772813353) (lf 7379517370382741323804) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 1130537656284774412) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636487230) (lf 1071934784021987342) (lf 25636487230) (lf 25636487230))) (node (node (lf 101715094446217) (lf 98960543318068) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 9298122870339612098590) (lf 4362592303) (lf 4362592303)) (node (lf 12986944727638820388896) (lf 1130531060825522212) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 1062939679260966944) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 127005875298439) (lf 8264843990133075312664) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502125705) (lf 1135006070465789998) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257865) (lf 1130538762775740532) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480971) (lf 85766403620892) (lf 9076861034940148318264) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 9298122867041077215256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 1135030259721961536) (lf 15101206729) (lf 15101206729)) (node (lf 7986896951) (lf 8781623031379431981064) (lf 7986896951) (lf 7986896951))) (node (node (lf 87421443301511) (lf 123156241842216) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543145) (lf 9298077833243826683932) (lf 4362543145) (lf 4362543145)) (node (lf 15101272265) (lf 1130504671472320532) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 7674593210272011567118) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 900819985864613942) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187618913452064) (lf 900818886352863272) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 876645) (lf 1130538757541249062) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1044936275599491104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 900803493189976088) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15772262603) (lf 963882476215304238) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 7969660047360073564168) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422724115) (lf 918820090991370268) (lf 9076843027138708570180) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 819740897712603164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 738675560167014408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986913369) (lf 891789696731185164) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026202252887867526) (lf 112155286855724) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 1008893184392396830) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130534358420930582) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 1153049057485979662) (lf 3211543) (lf 3211543))) (node (node (lf 10551816850933027127318) (lf 112163272884288) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 11953940561512599404548) (lf 1008916274136809512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 972885277557686299) (lf 1990851) (lf 1990851)) (node (lf 3260743) (lf 140750776483872) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p35363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc02e808d8c82499a000c08d0002023a133c32904cd482e0da920aa0cf4b6483352df87c64b7601983fca4b349643f852db806614e296cc6b120e14b5e11b8264a5ab12f47a652d3a0da4b4635d86f0a59f08bc321825aa437192c90d52cd834a3eea934d26908254b2e1f2863f0a1e104a964c2750c6e065404592c78ed21f7c42c865ca58b47343fe52c390761eca960c57f094d17e62fc86928a730f8c30a83fc8a6f14dc2be8538a57f01fc8f452bd8aae4aee2748534a573016c0ab800301154ade0c78fbaa56b0c6494d52b38c16412a958c70f0e1240ec17b906ca55f0f94209815525321ffa956c63f0a32104a955c08b255320ec3b352a783764a96037809e866f194c0398420866b0cd41c78336a54701840fe8154a5431874330529f80c20284005529b845e4a6a94ec52b084105e6008800d02f14a6e31b806704b5106e1f6841aa53321843c0430780f2107a181c307070e0c0a94bc59d252b16c42ea51cb80fe472a949c1630b6a14d2948c1330b52140a947c52908354a36268927ea5173f7464e83b1183d3f761d383a1074630a27c4c1811f0e06847ee4181833e06ac7c4417d830200640be528986a24a02943d28725123ef413b8fdea51309ec13e8fb6a50f3a3c74282791d014a1611a804b04954a0e1e0856aa5030d8c1af8aac8283041c0a0527f8b3a157c2ea527d8e86176293dc2a124f321f43e0c8630f81094e3168252a4ef1aec36b438b8d7618a436b420d87160e142d9820c84d30f44134526f820e05ea123c22d006e0a5c12346f98e361d1237ac6f50be61be2086c1d7021a16322eec12b24dd176e2ee85730bb51f7644783830fda1f7293ac31d24e722243e9c86d0fa513c627885a90256140a938c5a909fa0f72937c5a907b949b637986f1065a14ca0fbc1d503ed49ae2d985d48d8313ac3605269a4aa0232933c30f04b5499600d8602a4c70fac205800f090549861f2806b0825497e117818f0632021412d925da2fa1d8292dc0890f4b1e9492cc8730ec5495e8be8852903720ec40d52558ff621c43b05253889610c46874d6d9be20b546b646bf8c061c7435f858ca4a30f9411787ad0ff6096c3748412a49f0d3c1b08cb0a49b002c3d188710e8d21de1df83d68eaf21dc3ab924b907e1702924c3a507b121ae43d87150eb31d644355247874e1c921fdc3e307f5491643887faa4870c3c5f45241845a091a91fcb4915de085c52c523d87c6182c21e83faa4771db43d352398da61cca91bc47d0b2212428bfc3d122fd15ae2b585c0a46b169420084a8a467074c1e3814903fd48c60e983cb01b60802906c3bf24191b4636886cd0c0548be3718738a45b0ec43388728a457170c2b5c3db0933210c42287e88417075c1054493892615ac24c52298a3e489e41387968e6b16ac39a4007800e000c24480bca44b08d4022862b05ea0942911c00b0e9b1d343a552218b86487e39f921d910620f23c2c86d0f09486e11b832704cd48663068246a3e70fb48f952178a52108290ac2370c960992909c32d23f9484632986bb06561bda907c5a5095948361d383daa25744ac86690cf0e064342895d12b224e1c1c898512b8e1e1c14895520b820e05fa8fbc3ed23ed482622791eca40f114c8fa520590e61dda901c62d00a6102a900c83b0fed47fe43987a4a3fb1aec37b51fb858e0daa8fcc33d14f147de29584570839116622c91f58c9247b28f9c52b08ae10823bdc5290ded1d563aa877a83b700a4056c1db015947c62468bfa905f218441751ef87da10728f6c3ed083d47a61f691e8a3c7007c0c14793a3c61e4a8f5c75b0f3145ee41e85c2901f45ec40751e98cae107a8f3c65504cd479626885d4a3c7221441e51e1827a04ac01451df824e04dc01441f58b5207d28eec5a50a01476e329842387da108a8ecc3ed0cae108a8ebc59f09a212a23b6c8650ed947563fa91d390c21de242ec86510b947462cf84a8a39f1c6c39a51cd90e61fc28e5c65704cd208e4428822a3931e2c41f475b8eb6203a3dec8790f79471e8b7883e9053211441448278eb2209a8e0c1d50b5e47028e2c7f110e621528e1c719061e1c428e0c3b903ed46fe1e183cd18d946f636483ad0e4d46ee441873ca37308fc7db51b78eba21fa8dac64d0de546ce39e91b1910621d28d7c887235b45bc8d1c3ab23450dce1eb8373063946ae1aa83d6a35308e411d839ca34b46941ec51a782d207228d2d1650e7d468e2cd86c90e4d46868c583d8a33f1f8c3c5c8790f1546768c583d6a3370e9c1d18c44821b043410551998fc61f2e43c87caa32f0fbc1f8858ca32b0adc17051938e4e04443618502a3230e9c1d28b58a31f07442cd81eaa31b0d5436483d70e4a462e8b787e2a3130d841aa8aaea30f2bbc5368b97230b0ed409883dca307166c39351818272073a8bfc1d702c2082a8bec8710f5921263f083d68fd7223c1eb875f8ebe1faa3a4c749109217928bdc863111545e639f91778562222c3e2c8630f891f0e44287c2a2eb041c014517383ae08328b8c4e90a0545be43c8876a2db1f848b5c8850f2545a6446879b908a1e6a441c8851105459e2b584c0a2cb220c44287e08f1f0dec150475d8eba1e3a1efc3b90b5e07d60ea813303e90f760ea81f486e30f7c1b883dca2c707442ca83a5044207aa8b0c1d3078207fa8afc47f094d) (ReplayFast.packedGroup 6 0x554396c32700f609820aad0671d32415421c863507ca096c13a902b1f5a1cb403b8f4d02aa41940ca851108261fec7dd887103fa1d849578003010d055674c8fad256e3eb40aa8f9109f21d923b3c23715051d9674c906704b609f481d8fad02aa3e440e190550872196423b8ad10eca1464837472d9f5a419c74c825b04ea40ac13e903b04ce41bc396870320c91cb674c92b71d32419c12d827d207605547c881c320aa10e413a902b04ce41bc28c865915a213e423b4155a0aa1cb40aa876520dd05568338e9904b609d481580771e9a062421c851902a91d968338e9904b609d4815823704fa2a0c81d472d9d32062407e906720aa10e41f2825b04ea40ac11b827d2076099c83792ad0a321ffc43087810bc7055c184826084cf08dc133425b9d32419c12d8425088a10e4226904b20aa41941f585e300ae017402d902b1f5a195c94e45e39d32419c12d84452096113483284f91d32419c12d844520961134832843920aa10942f1852b07d64cba2f1ce991f2200bc833825b089a419421c9055084a3eb407e81890e5a142c294906f0bc6055c3c088610f624a6c95f902a8e5b419c74c825b089a419421c9055088a412c212872d20de1d9403f902b261a4ad23b2d0671d32096c21c9055084a111482583eb08391cb61f58653251d096e74c8765205601743b2902b24161d9c12d90651d32142c83387030e1241bc83690710a5e3eb43968f9109fa412c305803325911d9690592b904b6472c832472d832a1aec833802f266a1d9407e87630ed20c2443987df236a1fc43bb885920d618c41fe904b0e5a41a4303865c8e5b1cb41c582c7023d0ff61f1860b07f9482e3b3850b04b6419474c906720aa0f9431a805f08261ff43fd887310e21fc43b0870920da4cd47c8906709fa4b4c82551fda33e0f523b3d2b904b6419474c90670e061c24837906d20e21aec966902b0c6e01743b38fad065647f48da865320d6415425e8f4d00ea482c7c893350ed21f7c42c865d0c0e1aac8344767a0ce1c0c837870920da4b34815805d032a1d9c99a808b1f2200cc27e904a8ecf419c966902b0c6e1da43b387df1076200c3d9929b061247f4329905525b30f9499952cd8caa0ca48fe52b984b6494699890648f5b01fc8ec45e386120c64284902a84b7419c74c825b0a16178c294906f0a563eb4132902b256a0c643d687b110e221843b08781256e4ae2132c23700fe195c132425b8bc63a64928932d04b63a6483392cd20de1bf483684fb25b14b3612d85e325c63eb403e92511d320cac966933a84b7178c9718fad00fa494474c90670ec61da43b392dd10e61f7c41d902b0fe221643d9822f0c6e096c184920b1f2200bc975906f20ce1bf4836932309ee412a991d06725e7182c32e52eba0ce194c98d91fd08a241b4825860925d30f8c1fe52e39d324b8c95b933aa5c7419c3b3883b0f664b7481592b5264a4a6a96ec76310e61fc42f183ed1d32419c03f86570842114482583e325a7182c96e5251a4a240ea959c22f04b5494692885e2a4d308bc31b92f2a4a3419c382906f0ca64b4a2f1ce9920aa017c95990670c6a0f942f1850b08261fec438876124a2200441d87b324d214b499d906f0dfa41b4970902b045e096c18492e306d549a67d68e9920aa178c28592b720ce18d41f28e9900be49a2928c18503864baa541c3290caa098a2f1d05525662a0c7d681bd0bc641bc74c805f20ce18d437e906d25c240ac92888710ec24cec7dd819925d14b86193836c9507178c837905525663a6402f83e5255a14643fd88710ec24adc0458a83005e070c7c845e3a0aa4acc2f1832b0de94b3690592e08bc7415495985e320563eb474c92b71f5a4cec833876710761ecc991929aa56740ec959903b1d324b3499dc0011d314ace83386350ed21f7c42c90670e1641b432e84f72565479e03d8237065a479a969d0670e164b4a99cd33720cd4cc699890668ecb016c99a8765263d4cae11b932aa397419c11b91cb06524cde381906ea66b00bc0d0808aa667144420953318e1e40ea997c07d08394cb602e932d046e40aa996c05d00b640ac7d6932b864e472a994c0a90b194c9e03c8422a64b41bc991c3090de9099e32a8266a643195437852d99f2200bc96c808aa63f03f40c68156a61f06fc987531d884a47b2976c07d25d94c6e1f6807d0a5e108298cc5a50a054c5e324841f87da01cc20f531581d63d323b9c8710ee54c4e00f80e2a6230704987c043013d4c363d688710ec20212985c8850faa0e0a3b2c78110c21d923a5c0fd031a00f408f4155805e03f40aa80868bc70ca437a41558ec221c43be87690fbe200c3b188730e960f9420981550bc6035c0055309876e0bf2981c3ed26054c1e35d86f2a60b0fb4324930388c2107a284c2372395141628285750a114c060c88fbaa5ff3e440c38fbaa5fb00e407e81df023536e67c88f0d1b723eec0ef92fb14b14b5607592d4a5f716a40f952f983fa2da297bc64b25cb11ac97252f590e21df2979c30d04b512961f5804d09490236117808ca5e3198c33a52ef81fa055a976c64907da117494e52c3a5862002252c4a508154bae045802f1f21485e1f6864708ba485a965c05f25954ba627d8f90909721cc42585e4a5cf192422992e58c3e1982971c2f725c33e4496cc1991f75499e0de836c811f)) (q (ReplayFast.packedGroup 6 0x15cc2bf81df03e612a45a940ff897212d482c8db11e1641247c7902901420f8c928822f00c61fbc3f987470ee61db408080ff000e03740f381e5054a0a9c42c52af8e8e1fba956c09720d948de0379236a54701bc8f7529fa38a4bca91bd1ef246e416421e9048a52f111c21d904ea0db01bc8f7906d0146027c0dc9296a53b4bcc305803d10aa4a6e8e692e8a52f3d1c25c9038a51f15042a68ad0a50740fc2189038a4db3d442188f4aa4d3417c37e9060a4bf3d4421e8f48a4af3d3c2238f50a4734b0c786506d814641b403791ef24714946244923ca4733ccc25c8fb8a46f10c4213904ea0b71214244848b2092416c90dc625081548667de84311f7141b603791ef254e027c0d9905d014603c4836906f24231ac42ed502b86760c0c7c78f0b2056417a837d06f24071a74832506fa0ae3e3c78585bb03be3eb45ab506da3de028c837903b20ca41b2837c0a320de40a482c90571f1e3c2c13985bb03be47de5ff90671605417605188650d3a41728f9c0c30051472e1e891838b6645ca8b0c5a3076a07da837c4b91e9e1c3c7a8506da0ae1c3c82c50678b4607ca82ed05d20cb12e425b8f54a0bb3d2c825c4bb20b921964329057086241ca81dc65125ad40ae0ef82d9166522164429057084e4132442c43b085e412243cc5b70acd21c68e9800a90db2b2c539821314bd2196223842f20b1218e32b842090c3192421048518caa49b2427c05b24bd213610d9282908b067497e474b87d61d2a421c3e5255920ee1169218830306940c048398e3648e241bc4c9246d07ae0e881ea8403074c1004249845a09220f6c1d103d907be0e881ee83d307440f443f787c60fda1fcc3e307f10ffe1f183fe8407074c10141ff83a607fa12ec22f04b9104e1f2841284b308bc12c47ed8882472a3cec7ed0f391e463f68790903f211440f4811908a210a405c84510211f7e422880a8f0f21143c347538fbe1d4a3b8c7df0ee11da63ef87688ea320ec3a8480190762002404c86310111ee643187b88f9b21b43e647db90f21f6a3a7c8790e9d201e43c88069043221441047cf910a1f3a3ecc8610fb11e8643087a09033219440c474790e21d1a2f2c8510bc920d642785e4906721342f24571907215c2418c8350ae120864188570903f20dc2b847db906615c2273c82109cd1f6640f84e687071f6c1c147d78fb20e0a3a7c7d70705002e3a7800a8e8f1d1c00547518ea2002a3a9c75300153eb60ea92fa9f23168c9354f4d8aa64a5a786c06b259d0cde1f683369b7310dc965430787da0c1a134c23704d1094e11a82528d831c7436042478c26091a39ac71b0e6936de03e91f683b301f48f9410f83b2043a148c2390521098e11b826289070fbc2414a83843645820f8c1d503e107ce0ea81f283f307540fc4251846a0942126c2350499093e11a824e84c308dc13047338e361cca398c71b0e611cbe38d872e88430fb421042c584760b12125c235049508260eb8208841f075c107420783ae081a39bc71b0e6d1fee1d9918288170fac20547f78ca64c6a3eac07b24351df603b92148ef30fac901474d80ca01ac7a2474b8946102a20ec39507220cc2133c4e90a61028e05187fa82ab056401440a382aa028c03783ed04ce419422f852b0839099e05190670e1e1c0c384903b20de41b429792108147099c0aa80a300e21fec6dc86572639178e08881ca84cf05541339065014601c43fd8657062f117c8f6426782aa028c1339338862711548f640a39f5a40ac2f1874d20ca4c047d6902b0bc6028c7c892510e9a2a0c83240a380ce1fec0aa8f0d08aa412c1f184250e9a419419d90670c6e08bc6db80fd239600f43fb87ef0fea20ec43888610f661d1c3be877900161d2c08d92571e9a028c189825d01aa054a189c3ab06260c5c1c187d5110a1f2438482dea4af03ac0aa525182aa0274786520b80e6108a42cc5710706216441b506988820ff27ddc65323d93c363fd874d20ca055403991ed20ce194c99b474d82aa1fec039845f0e9a055498792fe8e9b055498a815500ce1fec82a906f063208bc0aa81c50ff6117c039930f013e03c47c8802b008e3eec78680fd209607f41f18153253e1d343bf45e3a0ce40ec83485e29b7336e492851cb807a0ff26dccfad02aa1fec039845f20d2071498880f11f223eec0c38db8a36b01cc838c64f23d941ae22f807323d141a683381550ff6415483787052075415622f83ed0a520cda74cc32b06d92a0e833870f25620dbc81d44a58c4a1292439c5b30acd216642287da84cf01c413347fba0aa41c40aa92d50d4241aa3dac7df0f691fc613992688f631204256432386460e723c0c1df017917e632685f923691dde32686f08ecb495c32e472d808e11a495345e38e1e419212dc65525ad05568338e9904b609f481d815500be4cb482a42ef8cae4b5a0e1c2ef03860dba0aace9920ce096c13a902b04ca419c74c825b04ea40ac11b827d207605543968fac82ab3a6495b906720aa18d41f28e990872055428584130ffe21843c087fb10e21d8412d82752056178c03b8f4d010e000c3b245e3a0ce415431a83e51d3210e40aa850b08261ffc430878104b609d481582370eee000c2f147779d32419c82a863507ca10e40aa850b08261fec4388761010d1d969518fba82ab419c74c825b04ea40ac11b827d2076) (q (ReplayFast.packedGroup 6 0x78403280a301e212e407d80ffa052117c81640fb83ce0f8c1f981e300de0a9c22f90591e164a0c050803903ca21e40be80fb04e603fc0bf9039065613ec93442a79eae415a0f3c1e708be3d220f3d05708aa41320f1c425037606e4839902d1f4e40f4385863700c61c1483b907903ce41d425e82a920ae096422a917d1e5e41320f0c065014614f490181e107e611cc03984bb110a108c38186530c9e422a0f0c53d00ca0784239904f00e61c0c8ed905083c30194051845520b21c0c384906120be079c5c94105807a0284244878081bb028419b81e50fde1fcc08281030ee61db406e8007054e0a940f081e310b107961f18063045e0792824c5a10e5d05f6031822f03f6036c0bd817d01f60c243a887b304b93ea63c591629f1f0e240fb47f180ce1fc27abc4bb0846193c83a4f4988d24122797c85325e53be62cf84a690f308bc25c887907c6412243cc0a100c64a0c25c9049007221e2442c4bb0846193c83f4879866e1fbc8be8747256603ec184817e83cb028401c888480cb019405181e500e2218c958406583ca01c490a81e500e2218c03280a3013e00ac0238041008612e482c90491e160cdc24480a10fe61db483680bc8eef04b40874337807249420f3c6bb0eed07960f3923703c9079e95a81e590f23d440f28f3103ce019405183370ed73d2c83286a11eb50cde03983371eb21c147a380f1261e027c77c8f2f008e3ccc7a4818703be122452c876b159d21e6032815303ce079405180f109723eac82c90291f723c2c0fe8f571f52061c0c88f8f20ae010c27d905b20be182443c84cf102e473427c83f720913ea65368aa1040e095c1e88aba9eaf3d5c7d48a7f17fa052c5b44f5794fe2ff40a78be883cf4abc82e80a31eae3c3c7a581e725ca19148324f57a4da3d4492f833709ee3d6437e8f56a56f011c30f840aa56b054c94bd29701454abe0a980a309722e4c3509062a50718dc3219058a4af191c330505d82a64172032c0f100c9480e25c80a29f530f441034845857e043a2f0c64725a1046e160810e80cb06140f280a300ca21140e081530bc23be47a48f311e5e3ccc7a5811b10c3480c7a8476b8b5a07ca08dc1df01fa00e492887f523a6046a2f0c0a302a6178425c8f0a8bc3028c0f28065108a07040c2886102a63ea41f1928300c2028401c848909723e3c83680fd017a1dac3b687470fe617841fd4fa989724122442d2af24a12186430925f1e1e079a430c15310c212e48248f0b1f7241b401c8489014207f405e876f0f42132c11248619f56109c7d4484580ca07940518885108a3be47a48f311e9e21847a580690a22495c01c863524a23f0e962841290c301cc4308fc31ea14ab628092a38b0a12a2422c0a3108a3c3c94bc69d172547562bf85d49f5f01c481d484582a6028c0328885108a010c25c904920b23c2c7d7905b007249443f98819099d211605181e500ca054c94188450972415a422c4b9209241647858fb91f1e00e492891d510894a0e25c8faaa44720643f94fb1861a09cc5f44885910a01cc4309297209a10f4839406580ca3ec477c92230382071427b8f2f1e663d1c7ab830303be0b647d68b32a44707947d8806501463d3c91192579ea248de7878f4b2406028a911cf31030a3f0c7a580690a2218d420987ff105e15442dd8f32a0571e742b84fc3866e1c0c7ac4fb180ca011c0518fb11e1e40ac7d88f0f0146488c0df8fc30bb61a645c952239f62028c78781e5039613f425c905720721c3482f4fb180ca011c05181531f6240ae0e081c509ee12e481541db841215f40ed502b86063c2c7dc90391f1e417c82d902b05b207cc2d68c9ea433102c31485029f63054c03281e501463ec40df8fc320ce41bc25c8fab1f7241b40fe8aeea0df16cc104506d9e163ee40ef8f8e9f87028c032804709723c2c7d78fc320b607cc2d68ce0a09702849114fc39e163ee47d78f8f03be2d5a7d8c0a302a612e482c90570e1e40e27d7d0570b763ee27d3d03d20e609cc816415380e647ba032c06502a63e4e3588f5a9e1f01cc430415380ca028c0a9807325ca19145c9415380ca4bdc0a941db840e08241c783910afe043c0ed4b938972412a0a9c065008e187c20585a503ca028c78781c1038a13dc2b092e506061ac43538647095a0cd42bf82091f26054c5c990469f273e9c7d881fd1f8a1c047e14f0f80ca218482e406583ca028c787807300e249b403292189e1f028c7878f5124ae071427b8f470e163d5a787c1e5014647bc90c806520763c3c218904a9e1f12e482c4db3890202b2432cdb31b6a16320a9c4cb16d9019643281c5250607040c2906d07ca10c40328faf1e1e40bc7c9830d01fa07f40508035045e054c94c800a97270d341ac8b92a0db219482c928309ee1c2c82f4fa79f4e07f47db487389120fea0f2d2a3255a01bc836801102fe05ec1e8923703ca21840218041014645cc2d9887320de12e479952a3a55a41b4008923703ca010c02080a300de05fc0bd83d110c245cc7dc85b310e641ba91bc06f03ca218483680470022028c44281bb02f605fc1e8887322e5079e7a584271e9107968368047002201bc051923725464ab40bd817f07a207948f3832703ce4ac67a5903b20c9079e25c905920c21c1481c41e583f6010c02080470056028c07f8ef91e923cbc24491731e66) (ReplayFast.packedGroup 6 0x21648a8802b0c1a149a74cce990115395601688571ca74aa40444527805a18c427ad2c70111126e27a849b1f6513d642c9151000e3bbc2259137087244842268db72289126e1128f29000e3bbc016802b00b6126c74c80848937001c777885922a21114881844d228a10e4890844b226e109472a8e530ec245f47d38fab09ea149c24d91ed0bce17c49314fa790b245448ab80071dde01fc03c8fa69f57001c777885922a210e4890842523dd3e9e85a86671f01149e29385250b191cee39d82488ccf0aa43334f9d8c3e118c3a5c04d0e953e4e3108f5985e609427abc07f240d3c2e16b8f0a9e9301f48fa4f2f8d2209620c3c63d005a061a785c617049121ce30c88728ee70af4199473b8ee6047a112c0f50449119e8a281a7203911669548084844b089489b42ef8c3e119c3304225a2ae039c11242e5861a2fa2161c63d00ba061e154808924ba0962015d157000e3bbc0c3802b05de45447a482c31e5201340259103210e09b413b8619216a437c3be87d51f023ecc02c8f0b1e5d0b0e1779151005600340038eef0e7642d4136908700a6013c8818f9d0586448417284b7226d0b9639d90b505860b9489042c388b2001c777805d0586021a798c64908ba198222cc0071dde06240d08fb325da4512161c763239a116489b848905851cee3be8f81097a1cec89042ef8056001c777827b210e014c02791031f3a0bbc798912085df182c0038eef088a09f486f8275216a0bbc9958f811f6601640c48f2f810e4a6c3b14187a2ae001c77781871e523cbc7a4915104ea10e485a826522413d260038eef1e921acc8908433226d3d260038eef25ce1acc881843f226d3cbe0038eef1e923cbc8a8876f210e09b413b90b521be1f5474c8fb29e5f001c777827504f642d48438f4b00fe01dc7974f4ba5ae179c1274f49800e3bbc79891211e923e047a5915104ea099485a4f4b800e3bbc3b7908704da42d403f873b89761cea7a4c0071dde00b417791510efa42d4136805d04e2421c04390df0c421d8c12891cd05ea456c973853922050bbe03c80071dde09d417790b49e6312dc89b82e5897a03bc7c04187800e3bbc172908704da42d413d91510efa3e048ab80f5030d3cbe89084bd1f013c2e0038eef1d33063c80e42e5800e3bbc78590df05ca42d413a8e989e17001c777827d1d331dbc8a842e59caa394c6d8824f250a179c2f482e525ae005c1318291064a0e726d8c2ed04952e4e038809e95030fec8e2865c910b00f416a824880cf019c18692b290f318ac128482f8bce47b23d4c13922e11e860ae810e8f0301bc0dc809e8edf1884127474d8afa175239dc459226d08a63ee873a844b12ec7c041fd8c5a093a0c3c4bb226d001e07b80eb1f0244dc3c0874d1f3a03ac7c08187228a03dc0789137203a3ca40ce81df0b7612e48908229000e3ecc41781fd0ede1e84112422981d63e043d480f7226e40740788f29030e45143a68f9d033a077c2dd84b92242001c417876f0f4208a48fb887903720d7c86f487994b2419c569482f8e9a3e740788f29006a03ac7c080a1203a077c07b91370f52041405e9103090a1de495b908722a23eb41378b028faf1a848ae418781d63e040c3845f08de20bc89041878f521d347ce80f701e244dc80e8f290fae437c0e2885922a221e40c38fb3254e1cb402291030956421c244826f17f521e67ce901d1e52077c53f8a5904de07c484383b510c3011412547d7a03a1d347ce819b01e21ea40758f8110b24544139895514fe254404880970376076c97c8fb28f531ea421287d7228a111c2179151262e44823ebc7d722a22166358915c8faf1094218843d2242440c039804709ee027c8ad81c50e16437a3a6c0430e9a45140e087d7224201cc22f809e8faf03ac42c8f808e9b03ac7c080430e9a3ecc0d987d72242216607b882f897244da3ebc06f0a7a03dc04f8007a26e03ac7c0845508c2454400387808e9b1d343d4c0f7226d1d363a6915101d63e0425c912100e64c123a6c0eb1f0214f4223874d097244823a6c4c501d63e043a68781a16a3ebc25d91568e9b01cc3a68455000d1d3612a8143261e1d3486f4773a3a61ea23b5c33b03951d3619a8fb08d8304c41da85ad07b9001e8a286c1000d079601f92e8800f3e0404e9103226e03c480e8f2909560794244833715021fcc3b68007043a2fca360c26f04e6421c86f92250e12456a333c63704ea096225ac7630ec247fc8be82492482096495983a9059e0a241e2874f0fa20c72258c05d04ea4cd2255c4ab0aee12c2161c03d07f10a9e94f833681ff01a496c40dd8caa484a032c0ff01ba3d2c03280a31f5e41920f3c667014d078e3e087d683c317043ed883e83230b0c36040a7814e0a420bec15b005103fe0328071014640ec5c980dd80ca01c48ec406581ba019405180ff1e9e117c3b540ff81ba3ccc7a28065014616ec07f8f4b0e9a05f47a381e103c63cc4288819115ba41bc5388ac906de084c52e80f122c1078e430817d1e8e1c0c74c8f5883c3190c212818503723cc428884130ffe20bc2a8417d8e1e3e4c7a840ff80ca11840398f510e06476c7ac40dd80ca0374230929681bb028c25c80dc81f7121c91e40dd81f6078403280a303ce03fc0be845f20b236c47dc8fab096a03740788f0a81bb07f403180dc82fb415c0398f5681f7)))) (q (q (ReplayFast.packedGroup 6 0x36c966c69105614b1e19d878f258e3254669934b1692138c2ce83cf0ac24b329a5cc35192a334c5f886c90762168c9b29337269633329b2c23f0d920ec443d887d0f9a1f049b382df02220dfc9b281f2a58f4e04963538587ae4e0e8b2873ca703168c27185610baa15f409985030a0207cc0268629019a102a963cfdd0f1e0f04109836906120cec9698b1516b2138c8c683d70ce21f845a988830b3e1584963537f819a07ca9bec59b20f149d686f86e524e94dee2d8855b0ba945de34891770e812e5e9b38b9705354de632a8262a6ef164c8de537589de043a9b9c5750a694dc62b09180a6df0a2412b82aca6274c4c599536d879e1cfa9b5c4d90bb54da6164930aa6cf0ea411f835905c54d96057829aa6c704c40f853618c4e093a3eec6e5056e1f7439e535fa6161eec14e5359a6b20ac29aec07b04c14d6e313824ca6b31e6c3e3535784ae0aaa3c7c78f174d4d562ce9086a6a70dfc16f53518c56189c39b534f85120a8299bc6710b2e1caa8c3c3b9239d2ec62cb922c972f1f343df478fa66e2ed41108aef172e06145bc85a9026607d48c381f3077202bc0668bb71762164c8de867110fa1f041d1878f23194cde2ce8b9716f2158499b51b38dc646cc393533787860e8c99b888f0ebe0f5c1af8b68a69b15842ed534b819a04cc8335349874619c48c64b97a47e29b41118bb5172e2edc9a2c5a3077247041ee8743268a1cca9a3c5b10bb14d1627d80f50bb54d0e27d85da972f48fc5368223176a2e5c5bc533ba42648b25cbc4e307860e8c99d859717623d340668bb320a20ed45cb835326830f5c99fc7e1267b220c962533b87860e8c99d83b5172e0d4c1eb92030fc54cee1e183a320a203345d8922d11021d7c1b083d6a6730f0c1eb533789c617542d883c30e7a1b8c5d953358d861fea999c6e326630f0c39e532f86a221da996c8290a3d4c9607580aca647220c98dc3cf2589178e0a185e2a62b13642cf85d4a627163c2cb8b53027213643a68502a61b15fc25653058f964c063f183d6a5ff1b640a18334a33b0e9c8ce8726a5fb0f5c97dd18b0e514be63f590dea5ef140c2c284aca5d7419424752738dd60c74939873ca5cb167436181390a0615f4971c4e30ba94b0e1d692c2a5bb18a420552d98ca2098a96ac88321694b4e91f8b3f06ca2cca967c4ed021d4b362ea85b12346484c667486f8ebe21ba965c7432593138c2ed52c78baa16c45aa92c58dc61cf2934d2691692086c5ab420381b6080a961c2e10f9a21ec39352b98cd61ca295ac13106014ac62748532a55f095c18d529f856e1b9412b831b0fa6222486f529b8dc61b9465e5297a3aa12b2941c139060149e643f926f902216f28f5c6e522ba437a260d1eb098148fe91f926f043a084c536526f958a08445d3526d8b6645fa934c21504263342931d2790539497e37582b7045149762a085c4a4ab0f3c39e8813a2d20802406c6530835145e06d869109822034409875b0fb61e7444582030a2e1d02928c47d23ed48de348873ea4271b8c8d95207822a07aa901d16f237947de39f880f098147a605781eea3b711f424a51d987e604442805175827e0f728b0d1b10e4d457638a915b8eb222223efc7df1119455e40f888ca2a31a443a051178a8a445a8a2c40f0a4144de375873ca2431b940a7831ca207220c86fc3c9216b1b9439e508b8afa13fa843c5b10aa6175a83cc3c90dca46cc8de50778eb221ea414c829111941b6329841ea0d31b6439e50658fbe21fa830c62b0499417e028921a9f333fac0ef8f98a0bb013c125505b8d22435a82cc6210499415e126824b0bce003496b50518b4607da827c07d23dd413602e84370c86022c92a8412a05306cc937501d8c423c3e022824e88c311847874fb3833e22143d280009f5701d48ba4fa78c8609627c9c0752626060a729ce530f653e0603c90709e5300bc99a925920d13bbe029824e9cab01dc81d485981b629da3ebc04b049d1af60278f928cd318640f242c58d7a0b1217dc04f0c560bec128449b904a146a228c7e307b10ff631a84390062089630684f4830f19a4148402b8066022a003c7d710b245448ab802b09360ff4843860d0c6219740c38fb309360894794915710b24544318802b000e3bbc42b92a90c123e0403a8451000e3bbc01582251e52126c72a4e99805a0222304c02d08cf016404443fd87fa451423392a910ae3e9a1fec3fd08cf061c7d9849b044a3ca48ab885922a218c401580071dde182402b845180ba017c85a800122423a6489b82a72206119c295845110c53a6632b80071dde076423346098936001c77782251e5200b40158088830f126c0038eef044a3ca4016802b00b63a640038eef00b6126c1128f2922ae21648a8802b0ec647340c391370a4e0cdc304910322b63eac86f870f09ee45127d5cfab210e21648a88763239a08947948187226e0cdc8818053000e3bbc8ab802b0936016c293860922b618147d841879f56421c0c3914507fb0ff480e910287fb1d8c8e6849b000e3bbc1128f29005a21641fe9150a03b21648a8862d00a61c3c38490df22b63ec617a82509f4f126c8ab885922a218c4015865d25e6182488184f722b5061e3b0917d000e3bbc02d849b044a3ca4015915701de3e0425e8187224242d47d3845723d13eae0038eef00b6126c1128f2922ae) (ReplayFast.packedGroup 6 0xf4419753eda2e601029f5c59b03d94fa62d681f69f871be47194383877a0a241ea838306160aaa190c04526c10c7e7e192e8858b0c841bc831e84d309a4105410982120b1298bc46b262d4f9e0378107036605fa9f2c2db04911d963b28258a77f084c66b4d959b1236542148d8ca55714ec2ec8566a4cb0074932446388c64efa442c885033e4aac3d54e118442086c5254dfb842a295a6fbcdf7085a10fc7084df79bee10cc6fd4fb38c323eca442c619110947ee0c291fa9bab182c1fd4dbd889e4efa68bc04b26c1340e027850499ff340c67f8d169b57196c0204d039a0637541368dbc9a0709d413d8daa99ff340c1378cfea7c705a40e553e1a7c2084c10d890ca7c323d410a8a0ca7bf086410b8a0ca7bb07540eb925b924e235c110893c9f6318ac7d8473b8c2e0b6c39d484f8c82213a920d25b24814f6e1368088a7b3488c1fd53d7842a2ea29eac60704ea19729e9cbf71612084c5b653d18b360ecc39453cfa4624f368b683d8a79722cc1088922a7931f043f35233a1be45a4919487190e2047a826c1950a224132250c625008e119425053c7833e0b5455753c598762c4c10a8b76a78736242168d8ca47748ec05f43fd80be0ff29e0c05f08254efe31284a0a77b0ca437944a18942102a9dcc05f04ee4ee29ddc271277306ac04553b79272084c50453b58be21a129d9c30f17b51e963d28084a0e3115c8384d0d884e34329d8c32702f14bbe285830900b6062497753af8a520cca9d6c3c107b120e62d383b710714eae17a824c8d0302ec0f6467d8cfa1a0430153a987e20fb429953a78fa61f929d2c5a9015602942c6838d03ed4e8e2ca9206a74347040249386a73f05b40b98028a73b134c34185ab09d21554200905b09fe457c368539b83a216543ed538f89d214ea9b2c4e90aaa14028edc3eb07de129a33fc59123b519ee33f867b0c054d8e86f921d0b814d261e885b502ea082a9a1c47b08ea1924211533b87a2058410353058b6a058c10452698b6a058c105523f879a48b63489178a10f0f440b88206a0b7197c20a847286eb0804151c7930b810a7e1518375053d40f62ab92d29f1b43d476b842d2215227e10d889e8f1f10fc21e8eea892b43dc765844b220101067c680410f1e085c54883a3078248fc9348495210e2b3c81e8ad50ce2416a81ec78f008248fc93484950b4640f49c3873309c64d0a81ec78f1f1a085c020923f24d212541e08a91210e40f456750878746168c26c80cd238241448338ad5076a2abc8c6866b095612b427c91d4a07b1e3c7c68041042e2a441d183c124d2125491f903d245a2b5482dd087027e416a916c0410f1e49a43a18494a10f0e8c1e085a3270e0f7456a83b520b74634557503d80821e3c7c68217152249a424a86710e862b527c6c041247e1e3c9348495186a3e3481e8ccd09b203345629051076a32541ad91c119a61b247a68ccf0a8e416c1b790d8a0b703348339051076a32548e08cd30d920e7c2d184f926c61c949b28bf0a07b3e343c78041186a48fc93484950b460f3c81e873319a6165c843933b199d40f63c78041186a49a424a874319a6165c916887511064db43488c6c8e670ee43994f8d8f1e010491f9269092a3e341da85a322e93e36020836f008248fc3c79269092a2b1481e8c35192a416c0788f8d17e1416e0208ac5192a0d6c3c7923f24d2125483384fb260a176c7a686a1199e151c82d8c6ca60b1e3c020926909c6125281ec8790192013c8334f8d847e0d5c74b8199034e3e3427d903ca4d3086410d8ac4892b334410b8ad280831e3c0209269092a086c982938ea30f16bc8c35305a6e2310c1e0939b19420d5436183a3019a33849a48ce9270e04445ff930526cd4e1e2d79386a7371b0c1d183b502624b941ee80af019a16bc9cd8ce0a71f1254934821b18860e8c9b880af019a33849c79397273733a4338933710fa1f0463d939987464d3a9cbc5af07721ccc9cac6ab0e6d4e3e10d938f07be33a29c7c21b03ea0ed43648ca0a0fb3a7c83e8275206112569348495199a4e2e0669370a6c719ac26d84aa892b49a461a84950ce24d8a9b9c5af27151256934849526c70f7c669449599a230d4934847d09924d8c2c8887d10121254057937182663eb29b1c59124594b961da936282fb164493c922c80831e3c020859d042630d42b0821309c64b2c9bd8cd302fa333a963c683094d05f60be932310e905f62cd83af04261c9c2b091bd25ca3252020c78f258e01040be5313805217f42414c8d86aa0d2464652d382661402020d2c70b4604cc2b081cf03e64b8c02080cd0afa4a4496e850082fb4e040be4b538ebe15c20becb4907824b4c0be887511061cf436c86e316aa16c42ad816926e64b8a0becb4916b22c541d188f711f615842ce92e30afe16c427193130cd619c45a984a7095a1024062938f26e204e4048817d03954e3e58a8b550dc61cf4447875f074646ac59953138ac21c9439486c30d924c4a969cb15167e437c5a48b3f06920e8c1e087eaa58f1e3c9639393271e0d9416392d30426334c65890df110e45bc3fd856125c94b4e3c783cf06762d2496990df23361faa9c9c5a323094e3e9c792c6a723222439e538f8b420edc3a18838a71b1d0c2ed538b82624e1a963d381258d4e2606691c0a70f0ee41ee53818e864d36271934ca697)) (q (ReplayFast.packedGroup 6 0x52fc9d3831aa35b0eac8d640558812015224ec5a50b1a12742834fa1a33e1e320a0cb4f1596535408a8fa102823e1a0bcc17929de326a0bcc355068632da0a0c1790281542615b82dea34b0f0c8d25507a4d21bd2a82c3a10f19540e1d283da8e5719ac361872aa37746ec3f054ed874a53b2a80c35323fa481a939c14f24e553fe31b92b2a9bb166ca6e54fd85661f823c6c3c30f1953ee341872ea9f316d495e54f78cd61b0c39b54f58a2207faa79c88727fd53c63248602a9df0d2464953e5a7ca0ac2a4ac3d12929078e16a82cb03c60a6a164c3a905910b3e167829aa8b70cf4a2d54ed878646b68d687e30f1b0d541ec42c98f121e3498587c106fe0b2414d5273879249ca753d33b02c23a9c9f742b3a2d65312157c2b306f60abaa75d213234553a633584aaa877134ca1d54e7a3ba161491a54dda9ba468aa72c2b7110e22243e587d30eb20b8418e818d0e2950361e3940ca9c7179c36b54e184f64372a6fc61d0dad537643f875d240d536e2cd92c29d5b166c1d98ead266d53660258878a9af0fc41f584fe998f1b9466354d5975a2b2c0a48cb6a947528c3f054d387460a72a68c60d0491533e1d182a0a99b1bd487354cb879e07faa64c3b70da6531e2d38736a98b0f3c10054c38b4a12bc2c28506a3770f0c8dd5445a88a530aa39d4ab008a0bf2a22d44528e5124e24990651761530ea228cb6a98309cc75a451f8ad2147aa5fc3bd07a952ee05794baa97b07f425554bb822207e2a5cc55509d2477620091dc90274db41e78812a9570bf4a55824ea96f13a42aa94b58b4a100427f4e8382e205ac014431587924ffc18a81fe9d033a3c741826f1d0152ce3628748905320a428d54b187460f6aa57ca31146a00a2a56d4ab0fae0bf2a55c2fd0c560c02a54c3d10661529e2d586830e6d5296446879b27ed528e44193fea9430f0c1ed549f8f1252764419237879a48daa4dc289053552668c587faa92f1694253547fa8fe0a6aa4ac5b502ea083aa44c6530de5520632a86f29d5b1e44a444ea7a9020cca74acea71d2a09e47565493a916096c19954918b0e15e4280548f8b5e4e1c17b8736a8ff08f4a3f5439a8722fdc1b18acaa31f0ecc8c74cc78dc6331aa46c42b1d99522e15e832ea61b0ecc2cd930ca8ef02bca3b548991021caaa43c20b00ea45ca114c30b045152163a29010a8cb519475a54839bea393413c8dc8a903195403b92d6a8ff044417e547d8c8e1bcaa29c3cf226e0544a2942a5879a4b12114c3c5061e0a94114547b8f3622348a85479a1263ad413b9036a8ef1d7499b547580de05faa39c34f159551c63e982c4a827504c440546f856a0c12a0ec5a9283951b61e1946b87b651a63f08883246d519e2cb848b0e514de69bc850904c201ec29b54659d4a09bc7755463877a0d1c1ec54619a6e2d82a2fd34915b905ce0b98208a5ef169497b4679874e1c9a33bc3a507462c6a2efc6790bbe19daa2ec34928b70dc485ac7e111060f0c85a53e386ca4f8aa2ac3c306925152a2cd38307b14f969f283da8557095406982aa8e6b1a0c39a5457878651561ec9103a2061f823e7c3c30dca1f3a090c06d00ea072208ec87d2319000e09080030239514e8b481fe93d30d144f452b9a2de4ae2986c729236e4cda957c573261905560af815482b3056496747cf8f9e1f0c12b8345255d51462ab84e92521513e057920ea89b166c1d981eb236e1fea957d2af06fe0aaaa25c349168951262009364a88f01ec96b544586c20d24560544386be0d245f75441a33e0f6aa1fc5a5284150f61e08361279a4fdaa1dc401095550e61af8361150950de0928028a86b26244c686028f0f1e1c3f454338b2e166c5ae5431857e00a2a17c5a50802502c27f5359a4620f2c9ac542d9a2e0c12a0fc139283d3f2680180a304de3f22a15cf351e6609bc79d542980961dbaa13c3bf077a31a2a12c3eb07da11ca00fc01f02fd482e23d920b08e5508e0388260a8431004253541f8802158c282541d827e07e2a01c5a92805506e1b08fe4a3430ef48d054198ebe0f62a0bc1110d861412969c56325a550561e08200a8271d7c1ed54118f824e62a07c36107b145d61da9174a81b05440ff540b8b0a129a9f5c35d06e14f963e187e0a7ab0ed41ee45278896149a9ddc63727a94e960ea93a4a6270fbc98953b980ba4eea9d5c43727713ca62208f28854f10f415346178c2e4f9281ec4e9207919fe264867ea747087c9d152b5876a4ad2903c3ab240d12c622684b087fb09ec1fe466780ba199a439c03710e54a3e2a4928e8fb30fa43ec44e787d2139a340c3af0d0144de1e49136a66f0ecc9f54fa780d63e9a96dc62b27554ade22192da8a7300f429c502980de40a28c6c3b1266d45d62d4917481bb14b406e484380d2210a175c3a723190426175810883fb014c0fe47338b5e1cca235c46b256d218e03f886284a7014c1295409879e45ac44193ff03fe1b640a18534a6a74d4c14d46818b321a02a03c59907b2467c34054058b2a0eac2a6821f0b8247249d1540387ba07dc05291e0a80322043af920ca7ff0f3c39e53fd876e04e436983009a6f0f0c37193831a6d4fee2ca85c09a6f0d841b84d359a6e34d42c65229a45207fa9fcc3b503e921c6050803510e14fde0a581fea7eb17049f9d21d0e794fc62b483c30dc64cb439e53ef82c2) (q (ReplayFast.packedGroup 6 0x1114706877b1c05581e21c84451bf158163718c66ac07383c2168d22a8fb1c74a3e55fdabfa380c21e8e24ac0337a421a8de4abaf575c6f995ff8e16397aaebc7052bad57f622084471bf9365e6cb84471b2557ee71895f98e0a379aafbc7051bc521b66fd886d2bee085c1088b4eabef2eb410e8af4abeb37d43828e62abb314ac82755d5abb25752af9d5f3086210f46fc55f39c2610ac6fe55d5abaa37a2af8c70f1c2d57be26c840aabdb572c6c255eb9bca01ac6e555e98baa1be2af3d3ed1b0957963278692abc71c143818de8abc3179c37855df8c9a1a4aaeec71f0e3a08d41f5862d0c05576e3828e5aabb31c3c3818df2abaf1bf46f855d58e0a38faae9ce191c0a10b468c53d9890e18449ec84cea54716949518506aba30bcc94247658c6e1d927dace8104f609d47da547b879a51ec91855cf878656be2c995aeab9b0f0491555cb84160102a5fc349297d5716019861125d1536617a94d8a1fb43f4ae28ed2ab930a5c1548968ab8f0c247865119ab8e572488c84332259572621b84492221571e7708edb085e3b4aa3cd47904e209ac75255bfab7e4444878843b223157168788443223143f6ae28ee1085a43f2ae2c429086e3b2aadfd5bf21fa109c89655bf881a10bcadf55c3819a12aa4f4c95f13d22822ae0c94b129a0cf44a453db80624f6a930c64324c156fe87b8429222151068b1822128814e0e1e19383294156f6039809eaaef55dc99855bba3624cc2848c59d09fd3aee2c2857709fd3a7e8488e9f1d7609ac7575091a12209dc1389030a12341041369090ab73169427f55b780e24b5a870d0e1211209ac85b55b58a9a17120a4c149078e0a8a8b8c59d0aa645c2ad9c59b0b7a471c3fd54e9907e1e2c8b7933727a202bca7455b1856e49caa7ed4fd06e156be1d385c127ea20fc423916f0ebe19e438083d8a5070af41b29282ab5b21ac33c55ab87b212642e255a9867a0f5aad3c23f01455696324841aab47171424c878ca3771b8c1d091bb0f1956861d0959f86aa4d02acec5410e2d566e2a085c0ab330eac0f555978dc61482abec3cd27e94b4e2d492d2a75700c49d55567874a559aa19c2172af905660938158a747164ca1946178076185a3e3c3ab274512d601d84b487071f1c1c1535387524d4a92fc3c924bd1f761e487dc8a2f0f3c28b5595879231828fec3a523f9564e1e183cd17a1487e90f85c0884314ac21049278432249aac8d55b205a563e763843d1db954be2a6952eab1b0ec4393558b8b26165448955898446226aa9bc21b2a6d561e1d781ecaaff16dcabf5567875e559aac2d13715d541ce89b8ba0a07f40fc8395583802e003406855818de20cd28fed1fd03d91e8609287a0aaff4f84493822111ad46de8db8bb0aafb0f049fb524987824922210c07d084155ee32b8602a13709ec136909aaabb3b1caae8edcaaf316142bb8502aaef54e444653f3a7e6170aabac3c3245555ce2e2849906e155c62468f00aadf16bc39b556d8ac611e2ab5c3c3244155a62c98591180d559e1d98c3ca83b0ed4a0e42bf89da0afaab2c44521e5558e1f885ff0bea1bcc298556187e217fc2fa86f30a75557e1d281ecaab7556c87c842d222555762158eceaab710e422290eaa9430e9ca5055598c4e1a123d0c4ef0f41555e2a488faaaab152459255538c3a188417f548f876e523aaa8d16d2961553e3728b42a80f0ebca03554d8b5a129aaa5c1d50e8a1be42d7858ca3cf479c29842698caa479c13455498816004c30155478a92333aaa2c54919cd54c65d48b770d022bb23bbc0cb00510afe15f8776a86f0f2c5e847a1857e1e829dac5e727694f5e9eb8215043615045a653d7aa6208842a08af2a1470f041ed508f8b2616542c88b5e9c233f3c809826f1f7d2b8e708821b04422b8a839c923042a23c281fc21b0442234a708ce1116cd40be0249436a05b442489384391da9409e81393d71695409e10d822115e1384610a8b009bf738446fd8e1114d6087c5764e11844638426fdc2191bf53a761d283a3074e2c72151c2a303fd3a5e53d834914f93a5674e8eab1d2e09bc13d8e949d573a7413e82731d293a5e74b8275204d3a7674e8eab04d609dc74a4eaba11e09b475c4e9da07e40bc1388e9c9d3741cc74d826f04f63aaa74dce9b04ea40b2839d0731dba09b48515543857e0494087554182c61574299553f8b2616445de553d87460e9c4c7553b8b26164466c5431a35250c41ce55399022170aa09c3a7282619e29f4c0cd27d154de10c88b2aa6b45bc5d8553387821e4e2e187930401246e498891b1762250aa98c541175554be2a08a94aa5b0f041ba401f802e007a8cfc681233e52c29a0c3c32681147e28f91bcaa5707f49ad9529a50a12aaa93c06501f1536e36494daaa4b13a4a0454a58d865292a91c2b729a9548631586d6a07b16a481e488580662212a8fc5a90a015476830935b0e5d546e3728beeaa3307440e98af4aa2f169c27f551587421faaa89c0d3267551a6a3483d6aa1716b4097950aaa231fac89b529fa31621da8add15b0e2d0b2619f83cd253d078e0e882c903c607baa87c26f1dad54362da92baaa17033c0f954ef87420f6a872c3a70e511aee87390e5260e1aeca7146bf8ca61afaa6ac28907521d3aa52c11105c14e9e1e794a525890b463de874f05a20a7218dc2b7077a) (ReplayFast.packedGroup 6 0x595c2368e4b1c6a381406e83010e3a16041c989550bce1bc4285852d1afa0c7c68c846f2c710c7e18f86a31c8d0c7e01980690c2a0c0431d831e92ab03744aa804f049d255636187118af2161c28340ddacbe595c236830107260e5c06e8e051c6a37ac7248e4b05f635a401e89551c8a184497487ef248a1c446038dd704e2498468c850b2cc9301e315871d06021c7c11a86552642598c30185570aaa067c45d471181ba11b4724871b0c56595c4aa8e4505f638142c4838d0af21f5c69c84af03f212346038b050e2241dc3fd49558d52393206ec0dd0c16181c70386a91c1d03761808581072637cc42a885310ae4734954965501ba382c96f8d1f08de596cae58d9e81bb597cb2b8301046a18ac17d80dd2bd638346f18d6112aa11bc685805f005e59860cf808a92ab45f438f871d12aa180c32a864d1b9a38243488fa6abd70bec18092e92c3e00f401c8cf701e6349a3bcc5890b0215e42c386ad0ef137ceb2a86352cbe0c04b3080dd0cb935deae58da881bb0bec31a965f2cae0c04af68df31bc6357c01e92e90fde4914af580dd264235dc2858069082557ae31a840d06020e4c1cb95eb1b96104c13a850b1a0e599637a965b065d57b61808581072609f413996631a0a11bcb2d95ecacc70bec31583010e3e1c7411a80f71a4233dc06e8655264233e430185550aae062c45d5661860237c432e827d01ee347a9dec71d0caa4ef2b2fd5210af2161c283965d85e64172b2cd6590cb91de671b87d70ef1595eb2b846d2bfd595e23686b52cad596e022846f254d596669182751bc1595e36c96532a4257d27acc04f1eb159566a18e3aaca73934316c6fd1cc111b6316846d2c0f15e42c38d4309fd023e138808e9a870beca484779891a34d2316c0ef0d360c042c0839327da0fce6ce84bd1a850c0621283010c5a581c3bc83f32ca21abcb015651aca210cc2168dfcaca3344c2138d0a87e70c0421296070ef20fcc3168d0f1bf210fc709964f8d5e388ab03c1fd2c0e18b2b20cd8f19fa10b46c55607a95a16242bc86ad285212baa56c5890af212a468b84a68c5b18b418083f303fa574a992d6071a1e10ac6855253a4a6344c21c8e128c5b0c04316843908565902316c3f30602343c22281fd1bf10c06180806d07e603dc31681fd264a1a74a5684272c8b353425e8e2aa95b352425e8e08a64b57cca56462d81ee0fcc78786210c5a57cc70c4301808a0fcc212809f264a0fac2f685f504a203dc212838d072e5914af983012542592e70c94ad9c0a109c7135325884a011404f83990b120e341cb964b2ca24c94b29964f04a54c962c48399084a0114b259651013e0fcc1c683972c8a4c440e29325295a092a992c58907324c94b25565181e603b4056564b808a10941cb8587046a00a4b28964aaca70fcc0fe9644ac9b111c2178e18ac970fcc21285890af20c8407b80f1095a1de4b22d6452c96385c2138e24ac9710ec2148e12ac8b37e46fe842f1c050fce21283990b1215e41cb8587046a0fb41f9964b2c8a0114039964d064203dc07880eb095a02b43bc80292bfa59469539311021d593e27b8300ac9b53c4b26564b87e653c4b25964d83fa3812b25c3f308961134af1d6232c961c1437e95e32a4238b435a8e60ac9716041f682350af21c7c2c4839b0c5a1afc71896498d6a398ab11c71d1c06591cb118e0cac8f1c1437e8de32a42382ab22c3f32c8307f468546418e0a341a1f9c641088a0fcc21e8f0f1a261ad46914301a622071418043f38c8210f4220844507e61094315882f1a2657f4716804500e6027c0e2963f8e16379a417c62b0c4e179c30583e3060e20bc02b807d00fe01cc67c8d051a2a346c68f8cf50c6e1a8c68e8663055258fcb168d20ac7f08bc35c83190bca1ed412e4641a9e210943208d1900e620bca7886411e1e3462a78c2350c4253c2320c443087e0f8c2128e271c6a58fca90962d1c92392c30a86b91b6e35f402d96410a12375c18c86410d4603bc6a78dd7045e391c154825d0f5e590e344884aac8358b41c98397257e0ce2b1fc4251b6e37ac2c08393072e35f40c993af1bae0cbc138830d14f61dec72586e3257a2fb23bdc71d0ca61dea9d7c509275e218ab1ec69f1c4558ee6cf870b1b0d58e6ae58d98ac6f11ec8f6563595aa2b3c3388a90ac6700cc07d557b8e3e1c741f6957aac631c1c71a562f8a5a4c8638e9320ac5758ac6e995211bba58b437e8ddeac5b1c74b11562b87da1c7c2c4839b0b0215e411a87031bbe1afc31587091bb958a629591eea9131c74a445627aa42347ab12cd13088e3452b11c6530a521bc2b10ce0b0e12380ab0fc60b088a4b7ab0ec7091c2d586e37e8006ac3311146fe56178dfa396aaf2c71f2bc9548638e871b2a41585638e871b1c421bf470f952185ea548291cc71d0de21bcc28583092471584e3718e62ac23493c55d8349158932366468cb106863252b07c6e3247348e493054f18e3e1c741f694f0ac1b1c7c2c4839b0b0215e47068df907da1afab05d3ed1b15578e37e95e309ee37c2b04c48d07f557fe35a8e4c8057111401555dd80ba0fb438f871d046a5774301862b2c1257fc37d85290e3a16042c386f30a695826b04871d1afa392c7028e4903261bec019808b0a521d8c71a91cd256d582638e96091c96381437d84430a5238d2b04c71d089a))))) (q (q (q (ReplayFast.packedGroup 6 0x34520ecc0ed0cc6076468c8d0b0c0e18c4243832919e60a9c19b87ef0fe62174339862f04ca3412317cd0b07c608bc13987491a0e1b14b13432981da039c25d8cf4862f117c27f41d9808a093c03985e70c560c5c60340ed81da1a6406e81d906523862236c62f0c8a191c3258e1d1c42373c33186b9045e1d22194c0dd2c9d076607694f12bfe1a62076c69908da03b4704869f1c1d03b6236869903b2037438880ed1a1e379419495f08e231c44076c0ed1a3a1a7c69140ed860216041c9845b236a03b49f68d9c8e23548406e8d0f1c3e5874194c3010b020e4cb2d846f2b96363a0ecc46d0d32076406e963d1c39076623686990e220c040ec95210d460ca472c47798e1238e2194c3291bb64eec42a91cd2b890ca628483292c2d076623686990fda1a8c22b865906020e4c1cb8def04fa1de40ec93af065e35fc6ed8be9062257723f6c46d0d321a8c71c870f1bdd1de632995da88db1a646998d6101ee18c438883010e3620bc6ae91cd08da1de429e84571ade09f460095e300662f246ea47798e22181c06e8301046a35e413e865d10a6215c8be92a90ef2382c315957b2c1a023c6e647798c0e0c040198f591baa1fb471d862b0ef11fb6180803304fa06ac3f693b9005601646928d3f01ce3552692c2350c560bec6924d799bc637a46f887ed05f6357a236c6991a6611b26b7c7110c0e0c042c083931bc63d6469680e727da361a6aec6310c0e0c0411a88550cba4eec13e8dcb2af618ac6f88709257e115c6f4482f8e22181c1808d07105e215432e870b0e0a1c3c68f95ed1a2920be68587110c0e0c048e68f5919e61f5c387882e9a67358407b87110c0e0c046bc885510a647348be95211a6635746858d1f1eb214e467995d119ed3576a9091cd0e22181c1808d6f0cce37346ee8f590a7234acae88d5c9adf1c448e686310c0e0c046f9827500ba4acc1848d6e9be737346a28f5901ce34aa6b7d1cd0e220c046b794892b8a38326bcd52107da1c44180871f0b120e6c2c08579046a35bc6bc87092c921afcb1693bd1ba64eec41796229af3347c72f93bb277a37726b7d5210cb21ad4b294d6181ee1c4430380dd060237e46878d611ade473442a93bb1b9e4ef4b0a4d6f86023d6469894d9250a387c17985391ac5358631886070602379413e92f310aa215c8e692a91eb234c40738d4b00b2363c0d2802a9a6716042c386570a1201fc995832923da108c22b8534905f345422b882e9a4b55ec6ae48439ca21bf4b1680068e231ab435a8e568dbb381c31396472c191a6606e8e1329e2389c1fb80dd1c2653c471383ed0e3e16241cd85810af208d431586bf2a4257ea1fbce2d0dfa1c24718962d1c49037606e83f71a4a1a6471386dd1c5a1c4482e82f32c7d1b76315824f25b601146f3827d1a251a6606e8d251ade1884692884301ba0c0438f871d046a38a434c8e2b0c76198c6b086030c8e192c7188dd10dba50a469946dd845e18441f28f590fde49143a486dd24c1358600a876e8d33349406e86991c6534966b0869d1ac21a846bc8d6107ee1c7c3288e4d097234940738d2b04ea03ac6794d259a8a349413a80f119e935e66b086a11c9a1c7c6b08651108612e419b91cd10aa35e2328c6510d2535e6421860b0c6a0c046ab80eb2cb13596a568d269ac30374a5684b71ac2349c7274d61896e210c1fb83010c22121c6b08d1d00660fec3f792451aca1ac472e4d659a3a391c31a827d04ea4f046f78ddb0dc64ef472d4d61896e12e40758d529a4f1c7c38d955892b31a4c70443f787ee210e06e8dfd1c1e1a8425b8e0887ef0374a5683010e3e1c7411a8d2712b2188483b89590c42349c30883f7007a044406e83011ac2524497495210fde1fe46f392450ed23594689804508e24a9c92b8d79108638c26b2c05f2cc13586088871092b30fdc08885790b0e2564315850681f703ec8e2960692b30fdc18089591a4e0374a56840d0602389c2438bfb1e1e11da693c3f701ba0c046938e291ade25647134d2787ee0444a4883f702220374a5683010af2161c28389591a4e15542a98bfb09922ffa693c3011a4e35843718bfd0abe13246044d618dc6300a693c62b0e3e1c6c3428e450bc2001a4acc63525390fde06e94ad060215e42c38d2705f613fc6f983f7007212245fd895907f215543f78c0322fa1b8c6b28d610c6a0a9a6b2c71f0e3a08d43108fc29ac3392c99086f52b8e375a1fbcdf31a4e0bec06e94ad081a0c046b295eb1ac2121c5fd83f708ee473442a960701e234e2b03c63525e53586b2e82fb2c0e3594b048d171ac158266f6870b1c89581e7288d171a7d57ae30586151c9135960278d650c420c0438f871d046a41de2438bfb12b23f0e32f86029be7349c17d80dd0b0e15e427f94ad060237cc7148fc31a6603c483b4fc3891a2fec2af8fc2a0ef0374a56840d06021c6c3eb862108ee30045fd8bc98ce22f227acc0392c1137ce17d8e2d0c4e3d646f38d6f0e16389a6b7c6a51c65359631087d726c234ea6b0cd2d1a7e1c2c69c4d2781ba359469394ad060215e42c38507292218ac6b78d611ad1349e24384891ad6345c6934d6f97f6155460185e10dc635ba6b0c6350fae0a9c6934c078b0e15e427f431f8e120c7a06ec0dd0a7a581a4aac0f303ed0c7e3878df081bb0c7c06e965f08db1ad43858df4863f) (ReplayFast.packedGroup 6 0x1d240a684110dce14825e4c4c507d61e2c99b80af22de4f4433584ab1301210e29e85c0905f157c0d64783946a16945e441ad934206b2389c3c307b106b626283eb07da11cc421882f10d21e0c32c84750102258c69783630e2604448c781ad03621e440a18547110228f43fd93a90d8615cca6b471387da0fac1f885050a021b0c2b987130e321b642a38531147934be04e88cc90870fac42187ed107d210e2cd88430b8134a61d9878b22de519c99b4843898a210c26283ed07d611d4264854d013a2302692c4c911811fb63c5916f0fd917366928a250b9a166c417883f0b86131442184c91431338e67184fe9a4f1224243930c9a4b17344d0c3eb07e216744d08ce38a0232ee3618111289926861f583f1212117362e68cbb0b3a174c44382a51341174e1f583f10f1645bc8c787fb02221b0c28345cd8a7a173450c859b0ba532ee29e85cd1432166c50f85530ba728942e0883f0f161a044bd45c78ba6369c2e345cd99c6131469285c7197628922e3c5d30b8e17346d491969a4b13142bd8d25144a174c6d34d258b360fac1f885c12b6620fc361878b231e04442834ce38b360fac5e4859f144a53a42e04cbb87d61714ad9883f0d861e2c8b7918f266e4f4408880af180f19aca614bc987de0fac8ed84a90cd62856057930c92b30fac7f8484387de0fac1f885a509fe525c25486c30cd602bc756482fa2de1e2c1f587ed8ff6505c8c743fb87da0fac224843721d10c96225860b00660fec92c87d686470c9419147d780b2112c04446dd80b61b723bcc05f00624902388c60d0cb91b76018819304ee022a35fc6d325051846936950687ff18447ac4105820a12243b687f307fd1946328900b200210c47fa46b98d723e8c2898ffc8d7314442878fa48d334864280466781fa4932328c651200610d47f94651888e10bc7fb462f8b3a1752315cae327a5188649c80db135d14e69f0925a88db37d43878e4c863f1c2c18f8e3a860338dc3878dec85eb12e425b8d5283b316042bc95e8811f07f404740dd9cba12dc711408f811e099406e40ed8976353a06ec0dd011e53c40ec808101da0c0417a8e051bae00cc3088487045e01741fd87ef0ff21da404482711bd6548472486211c8e14e431e846c8c431a8472645399a9e12ec723446d9c0a18441f184c500f2579472386630e921ae472586532c5a58da17ac0dd03b203b4180871f05ea373413a93bb10a645f4236848b1a5e1f5c07385e71a92199c4ac446d811e53c40ec808101da1314a56830117f611ec29e962285eb03b406e808f03b20c04b1991cd10aa4eec17a827d2c56372a17ac30103b203740769633239a21549dd92f30c6237843508dda81bb023ca7883ed03b203b4180871f0e3a08d406e86991c0e391401984891a76012c17a8e4f0c9e180c3158e5108da376413a805d049602243b191cd0a721c2c6b582f31bd911b634c808f05ea393c18bc07f20750bd634c808f29e2391411a82f51bb255ec3158e510e1238dc03f8657084614a4b0d42f58d3203b406e8e07091234ec04794f11c8a0764019830104ea0b0c0738d5081bb03b426294ad01ba349c70340dd811e53c407684c5295a0c5c0ec80330102023ca7880ed098a037423d923d0fde45f434c82f5011e07642368dd90c6e017495983090dca1dec003446d811e08d4abd862b10850bd604781d901da1314a56827d1a4e37b4a90884281bb023ca7881d901da1314a56830117f6349c7228275257e3762047c0ed098a52b406e808f1a4e386a047c0dd1bf2023c70c860b01da13140ec808108ee0f8ca5683010e3e1c6c243963319c628545fd87ef04fa09d46f28dcf2a42194470f8e1d0cc618c4a59408f81ba37e4076862f1c36121c0ec8033060218441fd87ef22fa18841f1871f0e3a08d482c876f002a180c323864b08da38846e78e1f011e0bd46f2462f81ba53c43528e2283b3076406e94f1203a343a0ecc0ed098a52b406e830103b237e468786991c3603c46988039090e0e342c083930af2363c0fb93d901d645cc813439b8976352a0ecc0ed098a52b40ec862f0736349c68d469981da13146b2439b81ba08d436e869901da1314a568d4307361c246938e5087370fb438f8589073616042bc82351c6e38ec31386fd0d7e38fa34cc04501da1314a5683010b020e4c1cb845f20aa1a6438892a72b9614242448d751976361418c8da48e23011418085810726117c95395cb1b36345c694462f83b203b426294ad062f349c72241d987da0c0438f871d0af2161c11a81d90c5e0c5c723864f0c0618ac27f85810726117c7c0869fa7da366218bc3010b020e4c18b8e090d3e117c7c0960a8d3f08d438e871f07da193c301862b2c410c5e039804507260e5c11a83170a1255ec315869920761de472c469980e6117c82a809f254e0714199431781da121c02284c5295a0c0418b8ddb0d3238e40788d3d1b3a00e42dd93d88d3301cc22f8bfb013e09cc0e28dee862f03b424383ed06021c7c38e8581072608d432786030c560c5c603845f1f02579a18bc2350e3a1c7c1f6864f0c0618ac07684c5295a0c042bc85870d3209cc18b8bfa8d3308d438e871f07da193c301862b00e6011418085810726301c22f8f81013e4fb40e28d868c5f07641f6871f0e3a08d468c8d1d0c9e180c31583299a3e1bf43848d212c5a)) (q (ReplayFast.packedGroup 6 0x7e2449c11513a2283437b88cd043a224a4b1c5a90a0d224e0888d5511251bde0888d4b1aa221ec29c8a3513a21bdc0e28365134e258c6b58d610bea17b41f683eb084a196c3308ee921fe10b488e4d6b8bea17fc37946f7941a1bdc6a9c35f12c51bde6a881111a9621ec48681df0bea17b41f683eb0dee071c04e8a2512c6198432d90c5217e3c6c21380f3219d1bde6a881111a9621ec29c85f507da17fc1f581bb02c2058c4f686f7147a1ba48648ebf218610b46b04a359aa204446a5887b0a72283429e835507d60fc46a989a70b4e141c361915d266121ee9c38a491aca28d42cb9175141a292429e85ed07da17fc1f589d10dae0d5436491bd10f61d6438c86591ad607144b1865b144a138423b4d6b8cb20fb41f590c7218210ac51284e1013a11da6b2c5ad26fd35561f583f10da6169c2834d51941a352c6aa8d511ac3158c5124d5d8dc648a26a8cd5d07da0fac6a88355069227444f682bd27f24ff4449890c9abb17d42f6809d144a258c330865b06be3f7a6aacd4b0ac607142fa85ed07da0fac51289630cc2196c7f68ff7085a3a3a6a9ca49058e17b42ff83eb07e21b5c36489a72b5a163c28349a79aa616d44d34d53a2fe1b944f64d519d0a3f5c2168fd89a9f1b8c8d793fe9a970fec0898a249a9316d4aa04d438a0a34f436b4d3f813a073a69ec3eb07e2169c2804d3b857a0d9495a890d07d60fc40a681390a0e14e42b9917e9a670e9ca3149f1a1be27c24c6ca490ce22632698c4c902f934be1f68fff105e10ac80c4d278de2584a4aac3ed1c460fac707838d084e580c4aa8e3299c705a42994c079d2609b47ea4bc9828626ae36c8536934f1b8c51e49a1a43a16f2089c3ed07d61384089495987de0fac96347eda58a1cfc34889aa88e71fb426e921108e523061af93408fdb0fec2ce84e30bb649ac3a187ec9027085c69b47ef8fde12f425b8f5e8fdf427c25c8f6288e70fec964874308e628a40d684e30fdd11ce1f683eb09ba11ca3f7c0410b3a49aa3f6ca29008206b22e4c5490a9e23321fdc7ed07f6204c2e486b10fdd0fee2e4843b088210a440983fb07da1ac407b910a90271fb44094893829a2922421c5b30b46175a409c3ed07d656fa3f7c3ed07d61fbc876844721d11fbe21a842f21e91fb607b83fa8b930fec1f683eb0b921fb4875911301ee10f488447ed81ee1fb4879842b224d1fb6218842721f1172621285f50bda19821fdc3eb07da17241fd85d10d5e43f22e8d55b086e113422190ec8b930fec2e486af0fda0fb41f585d10b0710a421a8ec887f70fec2c147ed87da0facaae465187d60fc4a8b45d19d86110476845c987da0fac87e458387da0fac2c18ec71d9e109c76a458387da0fac2c18433087e43aa2c1c3ed07d643cc2169108882312dc81041ad8b3a138c0d685db20120fb47ff85c9029a10442c183ef07e216342d9855f125612e425b88128b97401c25b8ffc835b0534208858309c6172429083ed07d617442e5852108220fb41f783f111f627e42d18f910786163449585b126da287c0d6888d0dc61e6c80794f51ff91746290841107da17447f984bb1fea1ac4a128ff711f61c0c7c892551255174620883ef07e212dc1f090010b9e23ec2d18f91097a163449585b124aa143c50f45cf87da0fac2e5c6b108e5172627183ed1b52363c6c986a1096e36722c1c1d511f6137c2c1927e88230fb41f584110b9617246ca8d8d084e0f822e5c3ed1b1e10ac213882f1b3117263f6841107de0fc42e585d10b92173c2c645d187da1fbc41786508b970fbc1f885cb0ba216323f6c41107da3ffc336842907c24042208c41107da0fac6c58ff11fce362421785211fd5053642183eb07da3f9c0a687ed105e3fb421c8e8701ee3fa2421c14d0fda20bc421842b085a3a3c07b9002908705343f6882f07da3fcc7fb844501ee3a22417c6b10d6640223f7c43b084e3fd23f6c14d0f061ac4336478387da0fac3c18fe708623fb23c1c427087a3fda336c3ed07d63fc42138ffe87f70fec1f683eb0cd91b9e222948c8cdb1854761842f1d89185621d84291d990fee22183fa8b9b46dc34045c7846208cc3a743e18b8e36446c98521201105362e6814d0abe26820a6c0b1004e007400a8023029a1694a57866d07c2221c05885d3a46e26ca0a6c0b10b9a174c0a688870aaa28f415289b2829b0fac1f88ce28227027423a40b1829a166c2e1811301620fac41f878b22de463c99b87fb27a2044405786c3180d044e3368113107e0f863c5916f266e12349e84113829a166c2e140b1829a166c2e188930cda17341f083eb107a20fc411878b22de463c99b87fb27a200f41ff86150fda1fbc29e85630aaa1b144608a2f022602c44c0466d829a0fac7f484e10b991046208895907d6172c2e88d8b1b12465a208c3eb1fd106b62fa85ff0de105362e6814d105e10440d684c50f0514862e785c9232d06b60d684110aaa157c6948887147a17d41f685ff07d61bc4371922f096e43ba208c4c9035a166c208883f108510460d6859b108620f444184c507d61e2c99b80af22de4f4433584ab035a155451782a5134d05362e681ad0a7a349c262882f0f06166c421883d107e45bc9e887fb0c2a0fac3c59337015e19ac25583ff0aaa28bc362918f0ac6230408988930fde00f441183e1179202c6058866d0e8e) (q (ReplayFast.packedGroup 6 0x17044ac85c48a4315341b084a98b2a170424c837888e33ea441f43ef87420fba208d16b11062a0c5e4933087df0d4c1ec43e1897a44f20d6c4bb243d06961e68691243d00761d3884c802b06940d68023002a27e445d82230a9a0d84ae783c31452367450c85910b82211c3af83d9074625ea00ac1ad004606941fd85c90ace005400e88990cda34ba00ec3fb03aa12a42d48dd512aa465c50985b5123634ba00ac1a5035a0fec2b3802307de0fc43a28d9d0b4e284c00a954b07724e1c2da84fb113e1cdc41786a90f05005600a81a5003a06b401185c907f6159c3a28d9d013e174c44c85a7134e16d450985c1147a211c354875f299222bc1f088f511ae23a41d093ac87c30de445b88c713810de61d28712835b069423984e306f21d0c23881ad07c210446848520835b27e451488bb11f608740d644718e8611cc6f684e303aa12a4290838d20a211c420880e51a1911c62fd85ed0d0a37b41f68e1b1c1510461f683eb1c110de627181a50bea17b420883790b4617642d98ec70082198451243798822138c0d285f50bda198451289f9117623ec10e8378882306941f0c01d002a027a1bcc47308220f820d2cf0306f2008c0d284e10e8a367443d84710b9e14f445185c5107e211c3c5875f07d61aac07889ff1b220f0ca5889809147069443d84e101d635322e7c4e10b9d11c6238874490f70de40118745034a2264238c0f123810de601181a507da1384451889f113212a443d8d2508e244b41bc9349146934962548ded0bf617b435b80f123821a12451c4e11d8d06967658f0300463ab478d889909c212a443d8edb21a60694451835f116d21ee692822310f5228e4a7836111453ab61f68f1b1ffe37b481084e11d5922be457836106b62702457c8b706aa22ba78dc3ed07d6138435884769e1f3ff480f84b7200d3c0e2af84729d970fb41f584e108ee1ac41b784e107d60fb423a8ec70abe008c8ba88989d8f37b41f690211ffe3ab625b90089d0f1d8c72fd1cd2c3d226644c88f5043e22da72cc5410b7939467e9901f05523d02727c9a121bd3916a32826d04f642c2603cc071f8d38e613e82791d49350e2f685ff07d6350a716cf031f820a5c80d4e299dfe3ee414b8ff89c4346f42a092789a9b37b46a684b709723cfa208cded07da10447ff47578b261d5c3944e1f9db609b485043f387e6363a70dca1912f619c45144e0b9c36393c25b8e289bef10c42258ec29a9b37b41f68ff31e6e12ec7fd4d0d9a1a0bd4b224d11897a3532686cded07da38741cd8e129a130fb41f58df71a2234346844e09aca2384c687843f1bf1269e1f683eb2c82269c8cb4e078ac211ca512c3eb144937f68d88bb09be70f441054df19e2a09bc7904ded8bf617d43494a138992132c50c49758a7a044c1bc496389f60bf2498c3eb07e204cc4b1442b9d9610ac769491b9426164c2de883f22de24c448d817d043625d26f1c3c12961377619d877293ff23d44ba868113fd10ae2158eea9bab1ccc27d9386816323ec0588a289b233fa4ab89004944b28943c7c78f0929269e1f683eb134d363699295d2918f16544634927a86645b49d647838f060fb41f58fe91fe610ac801489f924e227c45b49278446249a6a5c595074a573269dc3a72b9933ee67d8a069a5f0fac6978ff0926327fc10d89309427250c10d8a1299f7103c4fc4a2587da0fac5128f8d0856292621c8ec4947b0fb41f58ff31fd210b47454a2587da0fac87486e72215283620784be93db0d5436486d92b59274624c83d892b313142c789590ba526ce26485c29133088c1108898934f4f0c67d48c7843e231a486c5bd1203480c41f48cd8d06461a463c5bf23921f1a43dc4c913fd1bde05795868ba716542c8890086f315342a088c68047008c506402787a205843b9402386f227444d9802322ea14e2011c37913a2008c5248d4b0786009c4d9821d0ff6233443a893d11063642013c87b1492008e1bc89d1134e4dcc4868015004e008c00e8d9d295e16641d285d30dee17ec2fa85ed0bfe0f0c49e8a3d258a221c3c581ef017650d249ec3ed0b6a058c9a495608ba70de44e889b30a7224f49b985d2934f0de44e889ed136521ee4d3887a93db233410e8d4a934f1b0c1bc89d113660fac1f884a9121a0874466898d8b4a04e4283487b8e4200540138023003a52bc4c68015004e008c00e94af0b2e0e9c361837913a226cc39488810ebe21ec486821d119a34ec4f683bd06920f5a43dc3791b19174e9ef88cc86f3289452486c90ba624345128a490b361bdc1aa94db06f246722e9c5d3119a04cc43d89a68ba70d4c1e195150ba5354e07381f6944b37548e08ddd07f6289427080f11aa537769c383b90b5e13ec9ca87329bab26cc9f093dd0a720e841aa8dd50b6a4d0451e4dd58e36169c8cb4dcd83d61e2c3f187129b4f0efc1ea4d5387da0fac1fd8475144926ce4d98d53141926ce3f0949d1365367626d85ab12b1365609c8d549b234b1451e4d8da2ea27426c4c3550d920e9c8de92c311020de4a0c4d798512036c9ac44a987de0fac2d684db019a12a26b7c6d90ee535ae066941c9aa7354c1b84d61a93a21d251ac5b52ac5224e8c593ac8def1bdc4668a35112624326a8c3b90dad352e8ba890c946b04441f883eb0b52141c2f685ff22ea4e1c36b49a787d60fc4a8f41f98772) (ReplayFast.packedGroup 6 0x19e0338df5010a51f473187010e0e39843128e40810b37d4047871d071a1c6c1cb8e4d08da1c2cafa8e411cc21bcc2f385c880cf02141078e2310c6019c726846d2bea14a47204067810a08dc1078e232af6195c0338df5011e37240868d2304ee00c41c983970c3a187c7308e0f1e161eac90092b71c82485c2108332841f005404282370e3e1c741078e4d0c96190c301420f881a02146fa808f1b920434691827700621c742c08393072e161c21c860d041e360419986dd0ec647fc42885390491083e042832d2be902161848df5011e37240868d2304ee00c41c983971bc20cc419787f71c463c343d787b323fe4aa478593ab1cc2390429c852d049217843068e4c80cf37d40478dc9021a348c13b803107260e5c0338309010a083c6f0832f02ee01f47118f0d0f5e1ecc8ff92a91e164eac7308e410bc214e4a688e4c841f019c6fa808f1b92043469182770e3e1c742c0839300ee01fc03d825f041e388c93286431c9a10e49f6865597a61dac5b446439bea023c6e4810d1a4609dc1c683970c3a187caa98e612c060b5c5ef408587260e5c198807b0665019e6fa808f1b92043469182770b02161c033807f00f6388c6c080851cc614ec188851917d9021638e948080cf021473180672912388a033c0851cc637846fa808f1b92043469182770e3e190c32a87b31f4e019c6c080751aae0aa4aef8e5c8cab378432180851cc637d40478dc9021a348c13b80310e3a4aa490093ab1c8219547308f0b0f4645f47d380671b0201d42968d570df60aa43268e5c8cab13dca3e8e0f2c3e3932042cde100ae37d40478dc9021a348c13b8031011a1ebc3d991ff10023c2c730808500fa388c32a85ce810b37d40478dc9021a348c13b80311bc2015c04687b3255236040c980848cab348c6dc960309ee3902312c08f0e3a0e3438d839712c6537a2e4c96324ed14e60478dc905ae0b5473084fb1ae110a600a82370e3e1c7421a84291c9a383c325861f0c0512860478dc9085e10d42148e331c9a383c7ce84a11a82091c72b410d81ee37d404785390b92520c72695f5002a38cc38f871d0e26378411b80f11f5e19543018d41021a39743128631054e383a389c7130e1e3902389d0551c4612dc72e85ed8c9a48e22e4c5390b91173e1c983970db20cc492145c981e21a9c08645399c6637d40478dc90b120e4c2bc83970a72378413585c90b9e383c21d84271c82388c97690550d4e36041998e631cae129c188848717d5173e71985c90b1215e423586a701e212b22e4ce4d0862111c7118e4120aa57d229cce3307260e5c7d785391c9a10c4223843d1c463904707872d275d14e672e8e330efa12ec6ab4473811e37242398df5290609dc1358d231bc201c490a4473802a023c6e4871f0e3a11cc691827b04da39346f082370faa192c301861f09ff1acc7078581072638cc21f8d7688e74c3c03980f700da388c208ce330972355a086ce571c66023c6e485890af212b46a0848b052e30fa085c10b021a0e141ee43fb89d2154c27f4395872a0e2417e43ed80464f1458d821316fd0a7e11f829e87d700540628776829b005406491f28227044c53e835514f1044e1ad836117b902c68138bbb277e2d72011c023042a086c589402395ca08845bb401588e6008c0a685ed002a0fb41f581130b9e14e429e83fb125610443c4903d0162555c6a1811122c514e62e487130163173c0898473004614e400a83eb207a155c09c83fb1a7a02c22e4c5cf0bda0f0c23980230a7200541f5933127ea2234408903d0b92562a389c6d90e6e044c37289e10e2626ea3b5d23722d248c239bc5cf07da00540b485570a6d1c4e23980230bda14e4336c3a10ca117fe1d095a28b9f044c2398023029a14e42f680150b9e24ac49b85492376573c4908d951285173e2f683c308e6008c29c85ff26624954444888d104e20442e7866d27ea17142b484b90a3519b623985410045173e23980230bda044c1e18539143e15242e793f48bff1b8c23980230bda044c50f85490a720f0c2e785c1107a220c3f645cf88e6008c00a85950b22241c9c58a2e822700542b1811287e3458c1bc81110ed5053600a814d1c0e008a0a6c5ed0a72173c0a683a50b2a0fc400a85c1107a211c441875f0bfe27c425493310f1a0f440b0833b0db21dcc4ea45ff8bda173c1f885950a72170441f878b22c604441d280151a7a35542b185570bfe287c4e586518996568a2ffc5ed0b9e0fc42ca85390bf717042fac83d11064cca2e7c3f10b9e075c29c85ed002a573c489871b0b4e465c2da89072376365447443f18bea173c00a83ed07e21504aab8d49120d17d629e83fb03ae14e42f681dd074a05342a085f50e36169c3288d3d232e1b4c08885b513963e848b145f58a7200541f683f11486352405845d38b82211c3af95028a73173c29c802308e711cc2b080148a7314e42f680150bea0fb42ff82212afe23ecaab893d07861bc4483840f09961b8c962910f111a136c40885d30b7914e62f6801507da0fac1f8809d1e06008c29c82211a92241c1e184e112ea11dc46d86e3258a19641af915a8bdb00542f68113002a158c2f6c01513f20fec2f68561004517b64fc83fb002a17d41f685ff0aae281c37886e319f6132c892910f0d5e447432d894e8b9f45d400a85ed0bfe07d46a889308b93)))) (q (q (ReplayFast.packedGroup 6 0xca2002c3090656023c6d68ddb045a183419686310e22001402f88551b9e52246ef86df2c850cae047827504f636b2194c31903b20bbc01f80770d42023c1958dc31bb618dc02e832886570c640ec82ef007e023c318839b00ba4acc195917d10a64eec1fbc6ab1b810e6e0ec863106320bbc03b803f011e36b46e880310e22215442b91ff25521f5c1cd8d2b048e1aac6ec439b80ee039c6a2432d811e36b4018863104490cae3188329a56645f4429871086330c640ec82ef007e01dc350808f1a0a347468086370c1a09bc388885523fe0bd467a80e7011e340467982470d56346a18cc1d905de01dc0478581072603ac9f68d851b0645cc137865485eb0aa4031876483b3019c713803f0d42391c17781d90b020e4c6cc93ed2b9601d425b96291c310bbe01f806700ee023c1c68397063236fc7138dd705de0bd46cc80dd1a3258b421f826d0062392c702884f09ee35f40de84f9060a0dba177ce270b1215e471a843b089259347028d1900e6011c177431980ee019c01f81d905ea0c6427b8329089610f46854329ac32344a18cd2530652112c1fb42f5838a023c1c6839706de0db417a808509ee13e418242f587260e5cb1681530a560ce2177d30f0d5601ae078806a84bf53543f1420fac4a112c2268e2480ef00fc3508067257e01dc0f2ce271c8e12dc70c4077807e019c95f8077011e07940518e131c56083c13d8d1301d634420f2c03f00ce4afc03b81e504be023c25b8dc307fa347212fc08f0b1216042bc85871a1e219470e827b041f1a445e941e581d60bd41cd8e1c821b54d43f1407780ee4afc042d5f32c9501de35592bf00ee03740788047010903769298e271a3210cc70c40858b1215e425680f9081601c42f392d680ef16242c083930af2039c03b84ad25ae09842f383270816082c00780e280d712b42bc85872431019e358803f807e03740428e4d00ce023c6e4810d1a4609b46f087d509fd00fe06e80851c9a00fc033808f1b9216042bc85870c3e495c03582ef0c9637841368d230e5a071435992aa80d7005401f8e23010a393406e80670c3e495c731863f08e635c40478dc90e3e1c742c085871c8214c428781e504be286c3ff86032532192c6f0826d00d6348c02387811b020c6498f41e59c820214726803f1c4610bc20f40dd81ba0214726803f1c46019c0478dc90b02161c1078647277a51f40f28de106120cac78685330f5e47fc92b82ef0c36383cb018e57084e091c71980f31a81083e06e80851c9a00fc71185810b0e083c298853b065a383c213841e865b1cb46918433083d083e033803f1c46021472680dd065a398c10784111c820e4c1cb86e517da0ce432582ef1c1e580c21381c51c66138c2b344119b02398c1c983970852378419c831917d9083e06e80851c9a00fc71180670faa37843728f0d0f5e47fc1078e41086e1284691420f81ba00fc7118067037a159c1078e0f084e138c719420f811e083c6e4432d810a393428581e52c25083e27b84f91cc2185c6b841e58e3a191c37840dd810a39340f280dd1cba1914285871d1a4d03760428e4d007e1a1c06e841e83cb0214726803f1c46019c5fe81e51cba18ec12f88030f6a083c6f0806b1e5d083e2c08587041d097e93084131bc201a43ea8d8083cb00545fe80851c9a00fc7118067011e372438f871d0b02161c32289510c06181430f8e0f03ca1ff49308de1041f1f549de853a83cb47340f24085807e388c0428e5d097a355c25b80ef1c65021601f8e23010a390438e85810b0e083c6f08851010a0cb4720420f865a023c6e4826f086a17b2042c03f1c46097c691808508621082042c25f1a46019c10793bd1bc2021401f8e232472193472e84bd01d6355a12fc067041e021401f8e230c6a16041c9843904be4f0428586f5065635da12fc08f04be3722107c085007e388c2c085871cc604346918439041e360429d851917f9083e0868d231cc602141078de1007e388c21c960f0872023c6e486350dd24f0412fc80110ae1c42107c03f1c46019c19384390dca2fa2086c03f1c4603ac07b8410810b00fc7118067011e37242c0839304de09ec6f08d2301d601c40e280f7013e38cc6d49173276210c4ae5403f811e372401f810d1c9a09bc042410d807e11cc2bc85870c924a8428385790b0e0bbc281403f841e390401f810d1c9a1924177410d841e390401f810d1cc613dc316403f841e390412f803f08c236dc6c044618b020e4c0a18d76807f38cc12f8e0f021a398c38f871b007e2fec2438e570d0a1a9c230403f84be023c6e48e0f0c3200fc0868e630b1215e424284a70d4e39343198a8088c3188cb29425f9c1e097c7268445087a348c210c0f71c65097e707825f1a4610fc20fc6b31c65097e324820f1c8215e42c3807326224a84283420f821a398c2c08393072e161c29e820f1c1e097c6c085350a26218c6f08339063232f422084431c9a1184691425f821a398c3818f491c99083e086820f0c92097a196c7031cc5097e12f8e62841f0434731820f04bf1c0c726420f8e3e1c7430f926523d904362c083930fee35dc0868e4d2c5a39043298fbb0e3e1c7403992651a46187c2218e0e821b194c086841f1a4504363fb8d8100ce58b4720808f1b9200c413d805b032a1134045876122fa4ef4a448de1061253fa042d2bf1bc1) (q (ReplayFast.packedGroup 6 0x20643d340398072019e03d9140807344a4047860720ea07f487d80671dbe03c4022900d1e4e092c25c8039222a099408290a51f3609cc17990d680cf09d4852826500cd03b68a1912921f6121c8a0843d1ef603ac0738edf08f63c9c255827504fa30fc63b8ccd055e0a641df87c50fce0f5a060d143228244a4042907503fa43ec21e8487017e3dec07580e708f612ac5fd40bf864a3b7c0788f27054e12e431b911504ca4292047d12904de09ec8528edf04ca03ac03140858c1a021479380e701e23dec76f808d87fa112c01887d7222a4aa4132885727764292042c03709160a5c1238bc717861e9c1df885d0eda177c33a80c1017e0e9c147822101424f9203dc6b12295018e0318f7b00cf12e488a4063896e12ec7b5403f80e60c4a002c03f000a019c031807b011a1ad404295d9010a0e4c1cb832f0ef6023c27b80ed1c6210f470640ed81da10f4afc40ed89ee57da047c08507260e5c197877b2bad02161cb92530cb2021427b804707264a9c19795d70df23d3437a408d811e0234002806700f60b6c2c08393072e36146c3917301da2da444683cf0f3607fc0a181e481db0014033807b05b6023c0468581072636146c391730b9e4ffc5b4408f811a0014033807b05b6018c29e808f0e3603ac60080ed17fe164c6c28cfd1b06361c02e860d0b9e55f43b240ed800a019c03d82db01d6034c04680630726361467e8d870b9e49546d28b690c2229fc385819f1b3e13ec6ac408d800a019c03d82db00c603b42bc838d07261604ae58bff011a2fc2076c5610b020e4c9f6838d0af229fc5f8821d1aa62c0a046c223044229fc58181b707b901ee03d92bf011a3ebc07580ec811b00140ec807b007e019c03180fb011a083cb1795d6841f023c1cb838d05fa16041c981c72b9635d45578cfd0312356207dc08f072e0e3417e92bf0cb21c742c083930e361ad436b84f70bce188c07d9287288e572a07dc08f0b020e4c07d8041290e09a41078daf0e0a371a107c20f1bca37e46878fb31ac5083e1fe86411a4103ee0478d8f1b0633f46c58d931b3600c407d41d9800a019c031807b09f616041c9963b0082521c13495d680f700fc002806700c64afc32c807b0d6a494a03dc393072e01c403d872d01ee0212076c58107264fb41f9407b84b60ccc130406b8062016c045406380c6019c002806b0e3a16042c388512ba901ae95f806380ce001401f808f071a0e5c16d806b00c6083c07681d900f60b5c6808d151a3e1104685862909fa1aa43a582fd19ee346c16a8cf285af023c2c4838d0b0215e41cb8587089a11146dd8e3b1c0618a427e86a90e960bf46b38e371a6a0b5616a8297178907666f4844d1a0d03b6682844d1ba501ee0478397071a1b0c17f82db072601ec6808d1505ae10d40ec8d0f0fee0cbc67c830d17b501ee0478397071a1b0c17f82db089a10e46dd8e1700620b64785807b0f461fdc8be87f11af5018e0338005011e01ac16d803f05ca1aac35a86a10602181c0768daf1a0e372c6f38def00c601742938d4701ce34b2076c3010b1215e418f870f09fa389470184a701d90b960338005011e0b6c17740638c6e1c44429917d0c1a018c17a92b31bde38ac187830d0972396c6bf87f71c3901ae01f86b50d560014033806b1b2e00fc00280670d561ad403582db0b020e4c07591730ca901ae2c0839300d603ac9f642db811e0b6c1728dae85b7023c13c82731b5901ae00a83990b1215e4afe804700d613f416d809f01d603c405684ad081617bc8ef42db80e60b6a035c0470b1215e403542ef871a0e5c17e8bdf011a1c742bc871b0b0e1b5c314850085cb09e41378dca85b70c7cb0042d99bd20b5c71d407b872e0e4c1988de91ba601ec71f41d99a42023c6808d0707260e5c682833100f709ac9d9406780ce01ea076c48717f5037601993d8811b023c0468daf1b8a0b646ad408d9ada0b5c16d8d5e80f7023c6df80051bd600fc0768d1904ee00c403d8dd700ba076406e82e51c9602343d791ff1e1639241778449087e38d427b8e0485cb1c741c983970fee194c19786f283b300fc00280ed00f6375c0478deb1b7e346413b8393072e173c72581d90fee35f40f2c32f05c9076601f86b50d42079203dc581072601ecb1c8d1900f603740ec8e05087e0bbe35a8e2683b308dcabd8deb1afa064c02d808f1b7e00c413b86291c921e94785407b9bd601ec3fb88630a5658c4725407b80f608dc0478dbf1a3200c46f582771c32017c06e81d9030a022c3b191cd23fe3c2c72482ef1c0a186496f42ef811e1c741c6871b072e13f431482fd0dad07666f580dd1a320bbc0ec40dd8d6a0372177c08f1b7e37ac1c6839705de13f417f8e4905ae2abc0d584f91c690bbe0478dbf1bd60e341cb82fd278e35a20ecc0151a32386402f808f1b7e09dc2c083931c0a36344428d69020e076469c80490052366405293ec83b3023c6df827703b20bbc0778e2685df21cc92c8e9883b316041c9869e81db00fc07b86a101d6391c0768e26800b00fc35a800480ef01749ed4005807e023c0ec80050c1a181c1fb4005863200fc03b86a105de07641958329000a0174184808f065a0e6c42a885310ae47fc92292a9082610446e3441380ba023ca4486f50a1649846da8411806209248fd808a873718dc32e432d80ee076418c832b0dca) (ReplayFast.packedGroup 6 0x234c10b88948c5b4f2c478419b8c5a066c45946258c4a1f82324c3a52881191635386b1230d0cfe19f89bd068a26e231fc23b046a4c2230cc4bb0e7d180e11b82351cee3d8c1368f548bc33f24a1584bb046e08d47e88fc104de40522a8c3a50b3207aa29cc56124d5143e1d2833904264dec48a88c11265128636586c70bc910a63618602804b06d40124339843a084c44d43318d261ada17ec4d90b0106a62d9820a804b000c0d483c30c0217dc378823704760ce419d8355066a0cc40a18025070a0f4417e891f138e084c962916929950bf611d823505f90ce61e18339147e0c7c96288cf111e49b43af893f07f7084c1bc4339878618042fb86f1074a17bc11b8013047608d42cd83fb0a1e186c18791fd0d861b2408880af138e0c0c1828365070a256c19c8983280e128421487810cc214ea287c21d0426230c936893287f70e949a0420f8dc64e0a0d4c1a906920d7c4a541bd8b3a15840de41a9878606a496290df13c906a61e18003074a1faa001c90f074e000c44a836103524d0448141a9835206d62718f4c8353243c00188950c5a1784484400387f623ac0d486e5000506a61fd85f70c021bca001c539036a0fec4758349121e0ef40c2823503520b1c2ab813921b60c0c7cb86c300064814416820f0b264672107c50b0bee006c4848551263a083a0d4c5ef0c021b5c47281a921c506d648783fb11d60d240da850f120514e61fd88eb12060d24487850f874e4d020dec4e324d506d648783a707f623ac1de83490a1e050c0b188d30a7224240da81bd0bde004c2ce84e91e9a140426f95ee8a7340fc22c450f921e0fec29c89090b26143c475863f0d8604e42ab85f70c32141401f81c88c7f164c1a483bd233914e62d883fb0bee180437992bc8a1f0fec4758349121e0ef447281a923390fee48785ef0c02143c48181690c7e234c1e086450dae23941aa81a90c8624248ce855b0b62163c95883fb0a724dea322c237047608d41b2948b070a0bf609c82fc8c87164c10d8641874e0d5444991bc8c7f143c9a489028a1f243c11b823b0a1e234c9f7926d02c20f441b28909067223942c9854113d9143e48783a70bde18041e0850f06ca1b5c47281a90c7e24248d988d90a16243c2fb85ef0c02165c47e856109b218cc20086f10cc223dc371865b22a918fe10d85930c3e471cacd450f8782142c48785130286143c484821b0b261504151450f8a1617dc2f7801b0c0218fc36b88e506aa06a42b090d90846431c28786f121c518fe28585f7046e180411d823502720bf41c286f1066118ee452821d11b918ce317859d211518b60cd889504422322312d49d135d187e2c986788c3b54943f0461ba9320f6230cc5f70c021bcc29b4615a2de4dda308c54d0c0b164c2e04603822245c22f6c593282517862a695ce83f316bc0fc45df90de1c5a2e8c5932b19173e1d487dc8b93134ca10458789be49fa0d4c6c9121d069e81f93b71211067650182211205066e0cd8223043e23c20cdc909043a28220c0c181033a069c0d48e7c8303060475b819b1cfd06060c081991f29160e3f085b12a49009611b801b004a08ec0bd94a902fd0dee43e88810f821d7ca67837b07ad16062cf92968a773ed47408fcd04da3ef229cc5f700364822296d18b07dd0cfe19f835113b111463a784508a4f0eac10e95008a33075438d83b92351144e2fb82370c02560227fc96d0d92263a259c9490d922592250c8bd145634dc4fd44839e660a5c79e447382c21bc419c446d8da61ea2230c5d12b2218542c18ec288b34f340ff44298b3a10048eb855f0b0a14021c6c017001a0e32210c40f222d107e2d981e488270efc8cf44118296150c15143fd8b22086c1e083f78ce20c4a1f9c8470ebe52c21cdc2f510ed0e668b69230872f0d849d6438d8b6603ec0708208865f036c1ba432d8a861702195d49d10790ca626485bc864b150c9fd431f878608741b092c522ca0de218cc4b3096e1f6c443873886270e9c97d83da861f0e946e6430d83621e1c1ec430181a61a4492842ff8d22488217ad49d0fc10bbe8b58a8285cb0f0c10e83a10b36540200ac5b32306005410542db842e249a16cc78b22de464c8c742d787864fd216ac6c906aa56b204dc4df0bb5025604d809500510abe8b98299870a07da147c1fd064212aa134c5a10b660ee41ee90512742460c10580a5002901ae0c4806a84cf01e48f7425ba31e21c499b420f8b62099a0f2c59f09b217620edc15b02ca0faa0ecc6650152120a00ac0151f5506de00a9548833f0054a184155802a40ba082c0151d0503ee00a815481db0054a0140dd802a4e7a060c01523bd02fe00a867a811f00549ce408d802a19f2042c01523c101ee00a81da80cf00543684039802a180a014c015005100de01b80f70d66136c07784e30d5a03d42708edf22823dec8a1900d1e4e0164016803900ce43ec0fe9075052e091c5e38bcd0f56088c22c4067888a47c201cd14104f609d413e803920e900de01b91430d56452a01cd0a521ae1d9c96d91490dfa451a01bc06700f600e433591290cb2030401b8f2701e23b7c225808d20ea07f406e90fa806f122c05080bf21f607f483a8037052e48ec123407b8cd644a47bd80eb01ce3b7c793802d00f64504225808520ea07f487d80ed01824f62042d1290916023c0428247099e))) (q (ReplayFast.packedGroup 6 0x405c6d18da5002e00340388e9104fa3f8c6d8824f0bce17a413182910645003e3139361049a003c00682ed25ae17c4148832304c100ee34a901700023fbc01d8e911cbe00ec7488695202e368c6d2805304fa09d413d8fe31fa63f1495f8ffd00d2407c81d8017001a4b646d88187064501a625e84b705f63d02029c8550ec600047f78695202e182c32e86350c623ff480f80011fde00ec74880331f02119c7a0403b807601a47fe403b80761ea2022c2c126e900ee34a901700a63f1402280ff04e63f8c912902300d23ff4039809f038a00ea07fc0531f8a03fc190800681ff00047f78695202e18dc305865d10aa47341ff808a80a71a5480b863700023fbc137805310aa4bca029c00100a63fba045c0f11e0901a6034878c80d7401c7fe8069897203ac7a0405781de3d02029d1cd0cd100be7d7901e800300bc80b80011d2203ac3854001800200bc80b84f900a63f1435e900f1fc613f4386902280a700bc80b80531ffa114c7ab8fd300ae0be48fa40579e8200bc80b80570d66401a02bc001005e405c0298ffd1eae3f4c136803109f2403c22482c305e5014e017901700a609b402b4053805e405c02980579fa61df434d8f4080a70004017901709f2403c21b805100a6401c7ce84631e0a001c30982970ef1014e01790170972091c7a0402f800213f4811802f00771c24807402f89f2000601780011fc61a54174901680031a5480b80010c6a06847fe4001800207f47e2400180d23f4c017803b1d221a5480b827b000100ee0238469038a2e4a000c00100ae408a000c0691fa600bc34a90171f16185c3d192f50002014c21284391ffa4cac284886325de3e92000cf8b0c2e1eac954822d00d23f4c01d8e9100d600047d2818525c101a611781fd1f8a1a5480b826f00d200ec7488f8b00ae408c30b87ab255201da02bc4f7005d00ee7c5803b005e011c23484f701d60714396809f01e2254c8118f411f4a015c78286170142199a034c1fd1f8a00bc34a901700d2014e748804700a501a62128695202e09bc12a802f00ba10e42258ffd200e01a4006907101161e8c8be825901de3942045c02f1f16185c27b902280d336f40038069052e03d478240699b7a001c34a901704de3e2c01d825510761e8c3d3917d10ba0964351901f1ca2181c39d84850bce102a029c425038a027c07b8073200e10c47fe402f8d2a405c80780ff1fc6014c34a901701163ff407f8fe30342403c0348e911f1600bc6d0860d04f60c5c7e9805d096212d43b18761028647fc8be81c904924acc163830906d50c5e34a901700d23a4413d860d01163ff407f8fe303423e2c807844d005e4cac7d2805b09e9068631b86311fa60c5c80f40ff8d2a1ddc80b408ba01e1a5480b87730d2a405c7c5900f00d23a4404580539f8a014c7d8878281170cec02f8635081a0684226802f1b42183413d808b0ec61d848ff924504924f0407f82c70d7212d47e9832706d101a68078695202e3e2c3c38fc50f4a193c7fe870f1fc611943ff880325321ed418d80691f4a06e4970836d1fa60c241378f0c80d301a4288931f061202741b6431ba01e1e1c7e287a50c9e3ff434a90170e1e3f8c23287ff25321ff49028f8b0076011c3c08fa50d7214dc07e8069031a4c7c6678bfd023e09bc18d44658d2a405c31a804701fe3e943c0846501d6401c25c8f408f534afc7e9464f81ee401c01f80eb0c9e3d0425d901e8f4b1a5480b84470f1b03dc80347878d2a405c8078773244a1e0e38490228e77113c183470b9e824c5c39d469b8e161a6c25e901e8e771acc7fe870b8972401a34ac6b120490bee0779006848f03ac748826d0866039c03b84b71e0a1d8c80f91ff0d2a091c00342f981d63a44136803100ea01e47d28ffd209a403c27c84f71f16408c0c480fd0e750bce34e901e85d313dc385902280130bcc7c5800920464b6c83082f905d23f8ca39803d84fa3a42004c03d0c62182c1f186c50e121b243858835201e3f8c11780091fa6047c9958fa5031241ac74842f385f6417481182f30e163f8a3bdcfe304f23f14022870b20460bec43c82f905d251ca3bbc70f201d116e807870f0e123f8c81192251f8a09bc7e98faf203e03ac7a0877708b612ec803477781d63d047d7901f097a3ff23b9c70f1fc5124e33884928edb164c364886b23791d9e26894968ecb0ee4ab742998412081c2b9829882ff0044006817e8e6f03f4188818b02ad1c7e08881ee8e3b0e9410d87e10fc645ac3c58a83031a07aa1f9c3f30b891b9e34184db2b850c6e1d0831a8b9316942e44325843e0c92236c55708d9181e30392f08d7f10f4373433f867e570228cc3412b6109a628c8268893f0edc35f41d9893e0762168c3a905a1078e1d781e28e270d0ca724229855208a21c1c7e907050c6e19e831a8a2f074c28b4711843654ca382c21b2a591c0e1a791208df30f348bb46f186763aaa36fc54b0b891b762a485fe8da34974991883c8d97164c2ca8b0b2ad203349c5941d17f22a1c5f2822307860fbc3f08883246e2f62363c9d10b811aa61e094368d3f23844cd8221004a26ba343c02511e2283c33ecd61234519ee4a688d90442257a326c3a3074a23722b2c4df0aca49aa316c59923f90ce631683390c9919d64a688d9043a228232ac94d11b2084c48a4625874a088431283d68c9b) (q (ReplayFast.packedGroup 6 0x470407580f7046a1a8422d84cb0d2227d4716809d0335065633581950d421ad40d5899b12e2114c18280eb01e2116c2338a09099650ec4fa44678956004c00d858108d2158404f430592e2266c14486b5060a03e422fc0d3247d0c1600b899b0d6a1a842fb8237003602bc07380cd060a066c0d393052676108c4ec82570d221fbc84b4305941e000c2cd89710762266c350823b046a1a1c4de92370d22221c301878b22de036c0f787fb12460444361820d060906ae0ca86b10d6a08dc11a81ab08ce03c407386f11d2a005c22f8025019a168c03485d522e608241e8926688bf039ca9e8483019a12344b488770fc2220c22f448daa7a1234338839b13451236a9e839b13690c86190831b1271120e001819b0d3e069c110933b077e27a4312446f846e08d42f04467832a06ac0e1874488bf48dc4b441c38d621ad411b801b046a009482890670b46175493f931103863a520d5c1950d6a19ac00d80210ae6117c95781ab08ce00942d985b120a2419c0718069076a03e419d833f2052144a0d5c1950d621ad43508237046a06ac2f044678e8a065222fc573032a1ac411b823501e21bc474a801708be033408685b30e89117e00180250d3e0efc312445392e2283c33889fa86370c6ca9b821711910b0e2418ef684b3004c00d85db0ab6156404f41958bfa17dc0ca8693007d09267bf826f1ec908ae88f826f213100fe3358235211a096407b80eb01e244f47c28f2b052e122c4be84b9095600fc8914195846e065407b80eb01e208ac1248f771e4a5724850424981ee03ac078866b046a12ec77e845f091625f425b84ab007e3dba115c235014612ec7ad41958cd617dc2f78237003608d411786b308ca065425d8f5b01ce06ac12484b720c647b479884530586176c25585bb1461065611a8237045e1acc232822b032a12344be84bb0916119c073846e891b08d411b822f0d66119414b846f01ce12ec233ce7904da3d92115c5f70bde19820cac4850c2608d411b822f0d66119418b833b084a0654331822b12e2263c448896925e254f443b868f10b6217c3f18749103645bc362861f099d065611b8235180e08bc35984650cd60a5c25d84b708ce11bc0738f6504da065434f446f9cd609b478c4467819a570c2298f1e88cb08dc11a8e1f0145118e89c915909763e0a22fcf83052e3d6a22dc237046a028c22d82971df63c8c1548f1488b744d484e82a91ee9115e05794e687ff0e64906437b81b6266a193c4950f1e44cc2228eda8647253448a821b12bd000e00188f0864354dcac4431b924654dc504403f8bee00fa18bd4792126411c1368ec085f708dc11a8fc7203209bc7ea427384da09ca17cc237046a42dc844826d1de109ce11b827285e708dc11a90dd212609bc82342ed877e0f0448e42a792e223c405d89fa821b02bc009802101a204340d0d38702660a9a086c2ed2a7a01a4174810d127e24b40d0867106f504361e0821b07ae28c40868a4485d3245c10d898880d354f41e183d70fc21f8c441916f05e6068410b80690b2e2ec48ce88a5230a13fa034c2e900d222f2179d53d127e085c9a088cf00d228fa176c99b12e2283c4fd8289076219c493d8bb085d324b498d8a2a854f1aac15342c3846e08d4854907b04da3b82153d48f06dd09ce85b90a11e320a5c245897c84b308dc11a90bb211a09b4779424f87622ec433892628493028c789848b2111091e11b82350d561a9c117ce4528ca40dc13a9082835703ac00bc237046a005a0d0c92d1762245a0cac237046a519475a8e790d3a0aa477941878ce2255a07fc5790af646a2017c88322d600bc0ff408b8dca0002044c6e3000101de2d1926b0d6a210a038c4d70b021aac2ed40698b624dec2ad806880d7458498d40698d6a175a02fc34323d5016e175891e80b30d548ce4057846e08d47df8fcf1e7a09bc15490130d3a406a029c593062500f61d1803b86920e6a017d2ff27fd00ae27485530a69005e29d86b1180d003e0fe8d028013156494a40078dc64b142a3915a80031a5480b80011fde001c2228e91087a1e32003c0011fde1a5480b800f1d2200ac80380090ec64734b1980070d564092004c6950002003c01d802b08f611dc8038fef1d2200cc00490170fae3d0403c802f00ba3f4c32b8016805f00040078fef1d2200cc0048088805700047f7800f1d2200cc004802b1ffa017c0448695202e00040078fef1d0e3a42015c0570076115c8078695202e00047f7800f1d22587c0078e9100121a5480b80011fde01647948f8b0e12408c3fc87690c1200ac78281ab032a01247f18fa51f624cac7e280771fa5005e02d84230a563e92007c00900023fbc34a901701ee401c00782a70115003e34a90170c6e18c40178fd280130024003800f002e3a42007c03d1fa61a5480b8da31b4a09f413d8fe3001e3f1200bc009000e00ec00b901f0d2a405c22d845f08de172a01ec695007a405a00bc695202e005c7e9803d84ea09bc74883211f89005e34a90171b46369401e800f1f5e3f1413d8e90801300ec34a901700123f4c13a8e9108b6117c237806a801300ec34a901700123f1413d8e9108b63ebc22f846f1e1d00260008fef0d2a405c30580172076407c3318f4b00963c141ff848d0fe61fd4900885d23a619cc00480691ff900f634a90171fc61dec01e40178d2a) (ReplayFast.packedGroup 6 0xc07582468007000c4b48971002e00fc270805701e202740ca88a50c76088c10b8989122e08348284057807e138400b823700ae0bb40d5819d1ec21a7425d90b280af00fc270800312d208dc353869700ae01c43488eb104f642b2038c237046a028c7a284bb2065015e34b86a7007e13840018969046a01c407f82a9014608e483f403f800625dc00d85f723da25a44b88017046e00fc48b80db021a01c407b80f10336015c7ba82e9098e119c4be419b8036004c0018969007e245c06d8237002e17dc8f6810d00e2027c07b825712de25c435586a70d2e11bc17482590bb64a9c0e28512821b3d847ae86ad0d2e1fba038c071046a0bb413a826d0d4e3d42038c017046e08d473a8e6f1ce21ab4353869701fd00fe001897712d2005c2fe85f7046e004c00d82350d261a4401f809f114a020c7768eb11d421ab435380fe807f000c4b486910bfa17dc34982370c024cec982896f13061bec22940038bfa17dc2f782370026006c11a8003007e1aac35686a70d2e016c03880eb021a1a1417d819b23da027c9828065049208ac25c83e0833703c4075809d033616b491a857f055d043603880f101d6000c01f805b0d4e1ab435585fd0bee17bc00d860123821a0c17d819b26764c1404e8423036e0434adf81c1038a0bcc31f833e821b08dc01f86ad00e203ac11a800301e2470402d86a70d560bec0cd930500ca17dc00d84230456027499d8697133e277412b87ee80e3091c01f405b8d5a1aac2fe85ef083e16cc2ec85a10d0900fe038803f002e17f42fb82370d26016c8594071802e03dc35981aa80b700fc00b8237213a12ec7b080eb03561ac485b403f802e17f42fb801b046a016c06982ed01ee1a4c01f80a3226a09bc25e912f2606443201fc01700b6034c17680f70bfa17dc3498273097609bc01f914e80b7005c02d8069834e06aa02dc0170bfa17dc11a80f701d63d4c13786931efa00fe35884628007005c00d82350042038c038810d01ee0bdc0018f5304de3df4358869d08c5000e17b810d01e203dc038805b007e005c11a837b0006067c802869d097638b2001c0f101ee006c01080e3002e17f42fb82350436084c310800308ce168c3498463038601a42d8826b00c90bde08680f100e2016c01f801b0042038c00b8237046a40c47e78f61047e036c4cd869f03422652086c071003600840718017046e06ac359810d1f9e0bb600b81ab0d3a1acc0ce827304da39d425d8eec84e708d47a984bb210906ae11b823504090436038805b007e006c01080e3002e08d408681ab1ea6188406d821b133506ae00b8071046e06ac0d3c6b105f1067611b8235213a028c1368ed8821b006c01080e301f2067406685a3046a005c11b8e9f0676043417c419d802e004c01080d1004a0c1417c407180e2091a07fc26f04e501c635386ab05f603c42f785fd00b61a1400d80ff1aca4fa41da819d034e01c42af9310834f00fc10d801b0042038c11a831b0c4227340df8351047e3d1a0cec03f00b603fc2f785fd0d0a4fa41da86ab003600840718235133626f406d823f1eb503fe07885ef0bfa1a140d383390ac201c202dc05b01fe069c9c0833881ff006c01080e3033a067c35680fe84e709b47728ed7097639ca11cc23504ea39bc25d8ea0833f005c0cf4205a0fa06ae0d590ab04da3b8a0d5c27b04de3aba0cfc237046a38420cec01b0042038c00b86a70d661a7479e90050976406a02dc05b0c8a08dc11a819d2381016e1dc93970bee006c8e0938701e203d4322927109f611ec8f68461008100fe01f805b0c8a067a02dc03f22ea016a0d0d2e5076a4144190405b927e248c176801700b5067e01f89230746247400b8237046a4e5c8e093870d8602bc0788111269e1bc474a87bf05ee1f3448f823f05c50676078853a832b015c35380ff8d2e11ba01fc92301fe0d7c01f40ff91a6248c0d384e3004a1684287403f923a248c1d182ed05ea0f5200bc1ab032a08dc11a803f0d421ac43a1801719fe1bc474a81a10e36004c11c801b0042066c0d380ff06d20edc0cf83bb040a09cc0ce930501a6116c326862507ae23ac47087cf0fc1116e4cd897113b20a2437286f884e717dc30086f3046e09cc4cd89d90d22114e3718257217109ce3269340840b2824312890881ff17dc11b860104760f44229403f8bfa17dc34981ab046e08d4117866b032a0a9c3599187035617dc2f782370026006c11a80210cc2116c1db8735239e1cc406880ff01f2038c102803f002e119418b819b05ee072422e84b720c609cc769445b8cd6065415391870356169c8e783850bee08dc300823b046a005c18b819b034e0da4229d26908e50a9e2fb85ef2596157c33041ab832a19ac2fe85f701ee06ac3a192cb0b421cbc34986b70abe4a820d5c19501e2470433581ab08a60a9c35086b10c9a03c407580f708de066c0d3809d260a4cec22d8a3928864d0222dc22111ba23dc265845a88a706ac0ca80f1238203ac07b866b046a25a44d788e10442114c34e8e2d058612ec05182971e01114e11b82351f9250ac26484cb0972268c4cf8e2908aa12aa153c5fd0bee1a4c348803e8357065407891c101d603dc3358237046a266c4b88a090356114c4fd82a70992028c22d869d1be1114e8e085ab255e473c1c291731246069c06d8f42835728244b8899b01e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c394866b285d0e0e2d9927e86f716cc2d185d88137457c0334095812a1d0c04d433fa2be00e2190c8c501562412182c3cf03a60fa41f38599104202a43c4814b240e2722055c36106f102a60e983e907ce02aa04ac09501520c140c48a40860b02a45088095015216c42af836109ba0c1410b861d07f50c161f08910832750cc2a38797104e0ba20c4c3e50a8e0bcc19040a9812a062418280a9067e165c0c988fe867f085c0e983e907ce20843f0838283270e9c268859d042e0024a1e890481530c141d3855f03a6168c0c9823b0b2e0cfc0a580a9067228b2054c0a9080215fc06691d6867f0f0410b837a83270f0410b855f0f2a1f8c0ff818d032e064c1f183e5067d0c160c4855f11e6168c1e784df0baa00244b9857f140a0c1444392c4860b45bc5d8830513f90f862d1800887070d840c6437b86c2116219fcff5067e3faa0c6c3a7275906262af81d307d20f9c108859b10421f6c3c48795231e4cdc10894cb02220f8c1f2818d03123e647fa833f88aa3a32190c1d307d20f9c2a387db104a0ba217dd16b0f361f8444693ad0e0e4cc204ac2fb012a137445a855f067e074c31783210afa4c6c8ee888713fa165c11d433f83a60fa41f38133064223cc98d859b22ad02a62cf91e4812b0bec05484dd0abe0c8c2c7859b0b2e00242ea857d06f60cfc335924710ea220c98d809511890cfe2bf84dd067e0e0a04aca2d012a241219fc57f09ba0f042af83e907ca172419f88ff0dc64b140998889104e148c0a1838d813a07221c1c897117e1004aa6437b8d860dec94894b5117d0deea5a88fe8647074c1f483e710421f6c43a88870cf21bfc9ff4305819a48d217dc5870b62290417d80db136d0bee98d888b0eb60f941f384c30d2226da055d02b03fd02a62af83e305f60c141918a410b62167427480ab082e0dec7008e0326ca163405480c086f7113c93f40ab8abe16c42ce84e907c60f9470b92b11c2a43ac2c6816702ba10042029313015302ac054837a8137157c04d437b89be027407c433989be0022191c2fb060a1674191855f07c60f9426f83390b36165c19f8401012a380470190eb120a16c42749449082e163424080c0867f3d34516433989be157c0e983e907ce207c43f867921ca1b0c335942f1e9a28b45d889848647137c190cf4d14090c1617d88c50b620c142af83e307ca3fd47f5844f1e990c1645a855f04260c1444b431b82220722182c5a309be1752179c2f304710b0e1f483e507ce1f6c16142fb87d20f9417cc6e305e6146a17bc9fd271223ca179c82711124c6a176ca2d27122412174c3e907ca052c28e42c3904a08da158c5b525610a9e2a6957284e75324369942c84e30f0c14483a308a1096686e8eeb04e242c2124c249220210b488f4249888a10e48784247a512044a11dc3e707d21f6a11cc569046f1b8c28d40958802158c2d2813325a603fc95684ed09d602340638095046b197c23d422b8b4a51343fd811110fe51dc95642258d2247da0edc349069e0d0c55641c3874e468433c41b7829a3e3c05641ab8b66041410541a78b2641e20d0c3c3074e573c2c983d90e0e1c348b09330833f058499d81c701be0384060410b83aa042c2c6419d874655d20cdc6230cca00e2001c003071902560018094832b000c0ed4015800600520a6c0030299061e00183ea82ab000c0aa41058006041207dc00301f503b600180ec81bb000c06e40c18006030205fc003017d023e001808e811b000c04640858006021203dc00300f5019e00180668073000c01c4029800600a20a4c2190291043609c856301ff17242c291dc81c707c40f983850ae6082a038c6911af101a61ae940680b716aca7d403f874255d2018c5930a92132c4864025879a45e2010c6e90001006e2d980178b42138c93e401385120efc91640038006253400b80f10026006c4af867b04464dc4450401b8026005c07880eb0006253400d820d20de4144012867503764b2a00dc013002e03c40758003128e25342f78601122a19540d080db042e470483389490dae22840df84b306aa3d9a009c01701e203ac07b8003128e25142fb801b046a004c010891501b635e41618f390d5612dc12c84231e6d0086009801701e2000c4a389450bfa17dc11a805b0d261a4471640138026000c00b80f101d6251c4a28235122a036c16186ab1e85005e0018947046e006c11a8021002e1ab4353806912be01c40718915064600fc06d8f331cda3ce479d8f350d1e00c402e84cb044901c60098069802e1ab43358003129a251c1df89450512006c010805b01c6245407c80db015e4e643dd87c32599015e2a6856a802f17f42fb8693002d00fe0018947128a24541918d78802f000c4a68947077e25141d18237003608d4010803f01c624540e980db002e257c19182c31af23ccc79a8e6d040203d4347803100ba1e6c79c83830996394c95940178006251c01f891501b6006c01080e3128a2534271801701f21adc1538965004a03340c38f82807f000c4a6801309c616cc00b86b70bb20a9c2d18024802f138c001894d128e0efc4a282890e8625940128691246e221c445916f0f8a2ec4158895701a6033407c40138006251c17a800312be25344a383bf128a0e8c11b801304760f6c43b867b04460cec45093ef067e0ed409894aa8007005c00180eb00d2) (ReplayFast.packedGroup 6 0x25446582690b2623442c89389117d06de1be83d10b52081c8b9816b0afe05340db845c86fb038484342f787d20f9c0e9821b03c101b603682f711e502a61f483e50a3602a4413837d27210bde036850b09190b161d188de831f0fa41f385c1031e20f41bb8820846f0cec6b7406d85ee053c0a5823708c2050c49289db07a2081c0368a1101c2037c17c8973010a27f4162817c80db0ee49c3806d01d912ce1d08353031f0fa41f386c706fa0782036c07900da0f8c1f284d1031e12ca268c3e307ca3b0c27c8ece89673f9c27c8ff4892313f47f542f7846e126c24883e507d214744138841104a45bc259822309a20bdc2c8826889a3134449244d78ce2125a268ca1122ea164c4df85bd12e60eb42628bb10e5227f433593e9019a0be41c292af22e512ce11b849b07ca0fa428e8827108217042c984d114220ee41f283e90a3a209c42085c10b22208c43389fd22ea26fca5386c30dc612ca268c23707ca0fa428e882710824fc42e0449b8a161234479449187ca0fa428e882b0f3a0864a65445d810a3eb211bc3e907ca11744448827046d117637180950e7a0f0c50543bb8afe06da17cc0e108d10b162648d6513f90b0e12b82c484d30b0c1be845c84770bdc50840a987d20f9411d4095893606d4054809507d20f944fb8a0511e61514371851b1046219c17c892522ea26fc24883bb079209a44ed8a1124da1b2445a84b386b61c52248c0a9036a281404a849113ed0be60da80a9140a0fa41f2809513ee151417c449b83a202a4259849b0b362844268801b124913461f280a9012a27dc2a282f2896b136493544b3836a02a4502449b836a02a404a89f7140a15141614495a6da124e25d94c4864316c425e431b8ce225ca01cc47f00710c161f183e70b2e4bac5d84193863607ba054c0a90b3e064c2d892e30aa6064e19080a90b3e0c140c983c30922241426b8213043a24d429c88c4864302a42cf830503260fa41f381b50786124448284d703a2126c24981fb0b6612542ec83210e861f84520859b1041124e0da819307861244249449b836a064c1e184910152135c2cf926b092724d43b589a88153064c05483c3092206d4516448d88c22412182c48d060a0d841aa9175115912360c980a9012a0f0c248848d09ae28b4a28903d26e218a43a5448d8b4602a49bd8445a71628b2182c19301520c1445f84d707863d3424888c4860b12340da8445015228b418281111ac90c160548445145a0f0c0c9854f074e4fa41c28493061a085c18285b32306521c234449381062572246c48d09361d0c26b81930786124a24dc4d70b46064c2ec85b1119a126c520448d8b4607540c980a9012a0f8c1f28a37078612443a1871b23824e1c8c38a2d03b2417c2d8858d21e21494246446f89b23d32234c0df010a35920c9c0950152285c0c984b50081064e04a80a9142e11bc47c8469012a16cc2d88929143a064c8dd84b288df02540548a1708de221c26893150b6616c44948a1d07824b12268c53d08de1f8c04a8461015628742ad88b888df02540548a1708de24a425ac5b308d34c5429e846108d111be04a84b50a7a11bc45c855b08c2287225ac1d1012a02a450b83e907ce4c542d88a1d032646ec01087db1172270c4ef859b093e289a214d16f0f16463c21487fa89371514230402b8b6200aa232c151281a489c28e4455870a4142174c59b08a902a627180a905d24e32054c4d10152138c1748f4d0786025427a859708ca28744628935096a085c24d44658786111422e8323113902a626883c301524dc4057846509c613d604a8a2709273d3452084918a8a1172232c09507c611944948919098e124a232c597012a0f8c1f483e703a6207c418887f10122ec424884c712f102a627a859907ce0fa40e882e9103e22341e180a909c61192054c59907ce0fa40e885710f22207c3f483c304260fec05485510676178a27ac3c307d20f9c46a891103a6165c40f888d09c63d34962890489bb207c3f494a089a316cc17484bd89c618ba25ac5450a9e2312183c5330ca60c1a229c3e907ce114a246c5a1091912ce45c93931385126e2639000891b1d0c2eb423b8476126a241c6c906aa1232174c5530a7a118417483c30ac2120c10e8361120a45d49a289c914821b24246c59723390ba629e82e9092a154c182848309660f4424644b3888a0f0c259826922ea29044e485970a5a46f2259c3e907ce0c8448287e103a21664410402186120082258c6f50001125629e855b060a16cc8bf848d8dea000423086e513cd0c16230893485d314f42b0855309060ba41b0848d14821d0c41c8305268a2412246c1d307d20f9c2cb8b530319120e23088c488e719ac361876488df14f404a82e908d3154c50e42e985d2489ca19446787d20f9c8ab913688c7058c50e44458a8e118204ac3eb08c602544a084450786137c04a846711aa168c0048919126a4b1423088870a8e45bc44e8bb1271624ba233c4450786137c04a83e907ce07442cd87db110e11969628f4d1269118e00d84450786168426f809500124b2c49a853d08b911861e1845c80431bd4010445d87d20f943718829258908ae200822b0d8650bc75d866b142a48d222dc361267e0f6222ac3c3074e0c3c214861a88a7455c91b4451976219c4227c87d1012125a222c095124a0fae26f838287c3)) (q (ReplayFast.packedGroup 6 0x33c01440658b520194028853d035e08942a4854d144e23440999449146e16445089451207a13a41f483e722ea274c1c58fdd06aa4a4c4a081d304362d4c9d6422587be01442a6854900ca06bc29e88b9044a227411dc12f270d089602885490a9a22e40e9808f117e164422988aa835f06bc2a6854107be23120d7c541148101960288065035d07de0fa9371070e0e1406480c309ad06be2a081ae8387359406685ad2a16048c0fb41af8a9a231411d844480cb01942c983e907ce07d49b89451070a0e7c05786c324d21c9c43a882103a60334268418f867a070a098c1310f424b940a6816702fb02440e4406580a21534032412f8b6a13a4095813d01c64e9406e8029082e0ac2071c5b509d216a40ea820922e60abc06e8393265101b6144802480cb014403288bf00da229c338830480db019426488be80cb4fa41c288b500ca16ec036889d0b6a521c234917280db164c1f483e703a61372032c8b50b260fa41f38065113a074c10d882122f5019645a83c327d20e141f385b522e622ac069822480a30194162806d031e05f40d7805101c6229c0288d6501c634c445f40e39aca164c1f483e701c604bc0e98269104221d40fa839f0e5225cc33889fc825f359418840e382c649a498280e3071e0e140974051870201442d4812b02660dda1c0c5a9207a04ac09e8377916a09a444e831b8b6a1184104844f055d0b5e2d484e9091906be2c982d702fa06bc1119175124a26fc9a481a713b506be2d4859305ae05f41f483e703c20ddc3ab95cf124a16d418d89fd019a0be4157417d835e05f451642ed920217020bec4c902fa261211dc59326e202bc2288984835f164c9c588c527d228141da8223096627220c7c065058a01b40c78a410922231417684c9270e044409f83811391063e248806d058a08ec50888d1044606bc51b8591031d06be11183c307e6044409f812b027a274c1d083ef06a61f843f287e9234a45ac3c28811035e17140a18493128216d4230820887e716b411194491322289c26583f28477124403682c5094a08ec9c483c307c60fa41f3847309e216442de883d107e2084403848f0cd61d9427e84fb1bfd13c645f82230b8a211c24d875f07de2712239c3c30222132445f8223093627141a983a107de46943f087e522d6220c3c29331035e1b640a184bb0996531450b892f0aaa54320c7c361031d08ee24884a5022201b416288b5047627f4264849b137e0e061ad859107c60fa41f385bd107a20fc41087cb100e0ddc1c0848f08e60b8211dc485047512969c382c4892312441628133270e2842248c2c500ca12442528133270e02542ab9484892301b4162806504361244252c3df1481124607283df128103960b19269260a0e3c1c280e501c604be1ee80c90aea043c23040e5825e048c230406d858a019404a8a3b01ca12444658a0b012a0f7c523938b146602a49b88095015e13d40364491812a282c04a84a5148e12444d884ef874e0e6a252c09523824e8450582171276030c2da80dd01ce0822248c095068e085c4f593491275039604a8a3b094a124404a849b01ca282a252c095148e025451d84911416129449d85b509de45d44e744ef812a0d4c19e88cb22fe27aa252c4a50fc25282248c09509de24ec5058491148e06343f084a5a2d6025491889b089234e5c1f1938709f6124224dc4e90b52126c36994c9027e5074252850689df025450584f123820f0c27781110b6a025452383a707b21f843f288830f0a04fc09989cf119606bc0a184ff20d24aea27fc095148e0f8c27d84f90e8a1b2488244f1812a13bc9a489eb07c60f9427f8ff51fd602549a489eb009216d437280010ca613f429786f3041213c423044ff89f20f8c1f28fe70a52022a27ac671131513be04a8a0b012a4e1c3a284f509de232a27ac557202113be2d4818528364d249ea836a893716bc27486d3027e12362aa8502889f030c06e43118b52164c0f980af09a10bde0ba816911390b5e1f483e703a608640f0416da53e2ec2094c4ef02da04a442242c5812a242c16b85931222164447f8065120a0c4446a88f3058a0eec17b4311812a242c16b85931222164447f8065120a23cc162821b05ef1a0c04794c911f2194447342d791e6025448582f711aa019448283e907ce0eec16b81e1031e0c441b08896862316d40b1917f1ae60c4447643bb812a242c1f283e70446225c471930501a61a4491b880f098509a62c982f682cb0e9ca5f406580ca126a072c355139d01b61f183e7089e4392032c3bb00da025409993f907be07d49b88387070a032406184d700ca02a451b8591148d02a604a85930b2e28ca032c0af012a0f8c1f483e700ca291c519893b1316074c3388821100a125a032c0af07d20f9c05481d300ca0bdc4108805091901962858a11043609a44f784f501e6071c072806481e7056c0b2814c80cb26444e980f310c2019411f896689eb0cec0c740a98152250226bc15908c203ec103429988c20a62054c0af09a2135c4bf89a501520a2434886eb004a544c4f144d787c611444b588370fbe48da228c3e307ce1142268c3e307ce2464228892e891b0f8c1f3897309ae27f21ddd38b00d907de0fb838508c2081c157815f077603ea230c0e108c1119699d837d08c3037c014426987d20f9423241218242081a036c06d112e) (q (ReplayFast.packedGroup 6 0x3b0413a90928c033e2473d8e8503463a322fec5930b222b6a2fbc5930b22320a2f7c3ad07562d42220c44d08823b122f2c0db0f2511b62d3846c8bc715d4a0545e1827252e22ebc3a70d8d14d6329864708f101ce039938e86f31b5429a4237874a175c1bc933107a205d411b45d7a97e31922e5d4b7197652e22d6c5930b2a2d42183c1630b6a0c1c949458da6920dac0ed8fe48af345ac1d3831083b716340ed85788b5731841a18c548b1b076c1b0857b86aa2aaa2bccab906b6322a1a7c34f17cd0ace3f091a509760aca2b8d03d25ba51422b5c6ef0dda49922acc3c307dd154636c86f884fb09f412c453b8e7e1a4486f8c608a733e3435f8a4921d114de1e1842b879a5652124c249085514d620395b88a5f15dc056452d908e1d7ca77416782ce0574014452b8a9a268220bc41708e914a61e580db072514962a48523899616f2258d21d2b69129625284b089db0e84a3642cf8f7a0e841df8289059e5352122c3a507422cda121c243048a13720abc15700174a64005419d8b2a067211dc4ed047514762ca859116b5144e3728cb48a231b945f6450f8b2233b2280d471111113fe1d581ec89eb158431744f1815e4aba201c40309551376233848e89af164c2e191c7176113460d38c668457158c11544c18dca30ba13ec27d298112ce3729604894b1b9466044a1821e00a2028c0510941096e028825a80170144005449380a21d4a248c0510e8d123e0288834891b0144425447380a21792234c0511065119e028875088c70f041df8b8c88a748dc60b4451a46231c2024c3b50091113e8b790e5248e15b416844458802159cabc441586b61db20f0c1e119910f861f0872687e70f0c02b43f18ed62a921f4c54d0b260bb21f3c6e506924e1202cc6c900b10f9619e92f887c7036c036c69100d901262d1905107ba01240d5c3d1035602948c143bba0ca19fa1cfc45f26750e4e34884c924a10e2e264847d2462036c34884c0854f0d8415343818d2246921bbc3c3074651aa191c4c9062b1a44ab543118fc220f443a83d905ef1814386861e817f0f04aa880be85af0f3c0e9916b11060c54985400f8496418400742c5874e515208cd4cb02325312134c23f05021bf49b394bb26a508ee09591dc83c31bd4045419ba2d6220c30c94c482330144364806129ba468ca26887f01fa04643ae8157266e412c3bf41378b4a061c20492ac812b1e2441e8875266e519c2e14051812a01442ca823b07d20f9c0e881e1026e0b142a688b4826f04dc162809500a2165411d83e907ce4e6c41f85c30f2a221c24a8924826f014404a859507d20f9c11d81d103c214f409b879127361f8c134816107e2014404a859503a2066a162c09500a2165411d83e907ce4e6c0e881e10fc6221c1d283c326621c1c1ec4269812a01442ca81d108a6265c04a80510b2a08ec1f483e7273620fc2e184cb03a2114c4ce8051012a16540e8846707920fa41f3823b03c214f409b879127361f8c1d283d922c60cec0888d3f08c6072a11dc051012a16540e882210337114c4ce413780a202542ca81d107d20f9c2b84095812a282c02881371196087405580950fc2220c1344189843a02aa09bc0951416014409b833b03120fec3f0916b017e26c20c4c137067602545058051074a0f0c0c44137812a282c02883a5078625841af81370313212404a893b141606141e1888326624b1436c86e5147627ac17b94f8826f0254505896106be01441d283c3042611641fd81430fc2220c99892c50db21b9451d89eb0aae00bc1328536825f084c3b5412181a6130a067c563013a100426a847a818f136c95740bf842648c2054c6ff0e4d019608a835b23290146032809512160754028853d07ca033c054893b017e1c6c2d783b90e66461c41c81f50d9a273c465835b0a8e153c51d8a2309d216d42c6819b082a0ac4865817506d502fe0328095148e02a449d890b00a214f405f8a3b0dc6151c46581f502660e1c1c283b526e2282c0ac898b139e4cc406386c9110e28cc8b7918c817f019404a80a91276033c48580510a7a048450580e51196153c1b08a2301ca13a42d49175025e4d2416b850106d60e2c87340a980ca02544858051017e232c09b8a4714160c8c9c580a8826f019404a80bf026e232a05fc3cf019e019404a890b00a214f42a3854f1476288c505821706c206245238733230e20e436689cf07420c4422c87e10286220c9ff86d90a6e105405f418980ca0254505821700a2153c51180cf07c60c8c05484011fe1033e0328095019e0b1451d40cf812a019411d893b019e291c485818907be232a162c09500ca242c0678a470936273c11d893b077207d446582c5111e1d7c5058311842e5412162c065012a09a691b89b084770254032890b019e291c1dc80510a7a07d446585470a9e28ec11d8a228243019404a80510a7a1b64372950d02ea27aa067c0950e421d12063d50b018e033c07d8120835f1354a73413787be242a032c065026e01442a488f90b2624442c888ff0a82023c4824137835e0194028853d04d2131426484cb11fe23e404e82c5120a13a420091dd08ea04dc09384170052061c2409234860b07f474a42c58a820142134c2690b8620f44418065246e238a134c06500a223cc10d88d5077615044824225874252fa0d7c06500a2153444b40cf818e) (ReplayFast.packedGroup 6 0xf2c20840a9874e0f0cae781a106221f8c441916f01524cc2293c2230a4d065e9bb9175192d062e1d285950782065c2e086c703160a8a300c3a3074a2c5a08cd1a310ea45ac08c442b8c2a20fa0d6c3cf035a0dd20b2ca9902ca2a32177c3c30855068e1cb8b80832f0e940d18601275a1e240cb82ee8347458c1d2860103464eb2323cde3161d044e1b78fe502260d5c94040958766164404a463f878a4dba31dc0db004918de057867e8c6b35845d846298b22189e26483b48c4b268439c46238992393a1a5c34b058518861e695228c3b1a4426592208c37034c1c94619a39217ba30bca670a962e22308c5490a9a29b22d4c54d0a922a82238c3a30b51062e0c5847087270f341c9460b879249d205fc213017d09ce1db82728c03165438e45ef8b2226ca0c0c1810c0101961d580648043142c01045e588021d9a2ebc2190c2115e611185588a5f0e842f744a9878a4b5222cc3c108b1104610c84108937088425443f5842a352a085c0d30049013e1df83c11715002e1fa804f0216002c111821b14dd0e5e2c9852e8017002c085804f07ea126c1e08579072e17dc2978c82872f48c48b587e1062a0e5c2d4c3a7189515e61e08aa315b615e4918449b94de2e2ca9f8bbd077e14ba159c5930bad002e005810b07ea17941e0860b0b52126c3b58c1518b20d841d182b307dd182e08585f98ed62a8a2f2c10b009e0fd4298cb8b06ee2dea215c3a300ad013e1fa810b085614c411082232692296c55e804f1562069c56d45318856042c1fa85b70e8a14c42fc908f0786015c2f245f9874e0e945af45e587862a8c56d83a7293a0c42297c3a700ad10ae08583f50a5e0884111842b14b514be085842b07ea14bc2d4c521164e0ddc58b458d8b2a0e94363452f87ea139e55183771525135e3558fe0896313242658ccc87eb002c25884d709620fd4005934901d2087c2648cd9169632cc02781a7192d12c600580e907ea54ec2648c6f034b15340d243f580160fd425884d781d208642648ba889630fd40858ba90ed631ba1fac3f502162b1c10f842b169511a6562821f16910fd60858c6f079a2b1c21586911696165417fc54d243d042e264800a81d31324563400b81d20bfc1fa800b021617dc23484b10b86211c3af83c1034216a460d44b197162e4426b8b7088d32aa469d8a66807f0d4c1d091a48017002c25883f48017002c1fa82ff01d22a8c2c8803f09362a6a153c5950b222c9a005c50b01d20bfc1fa8469054e0f0455188a914a21644abb85c30e2220f441f884722d61e2c3af81ff22c6557c1fd80fd00c21cdc01a80b3001511a61fa82ff021603a41538a6687eb0bfc0748c6f07ea31d426b8c1287eb0bfc54f810b170e0f3c0748c6f0b22170c41e916b03fe05140a388410f0a20fc9f992210c721e4c4cc850b0a9a1b6c2978c5506b6201c0e9859108fa035c34487db09ce1f642498469022e0fd40d8802d106d14be17f80e918de14bc24d8b228a5f16442e1883f0f161a0460942ff8a5e03a4153810b01d20bfc2c8876b17510bfe07482fe8a5f14bc08580e90ed60c8c5374053877e014a29dc3cb0bc908de2c88b4a821708dc08580e90b1a17e46418aa3078614ea2fcc32b0b86164c1bb8c4a8b1b08dc08580e9064616342c889b3108e1d7c2fc83a709ae34cc60883c32aee0fbc1ec83d102ea1b646ee8c0e8bf3306c1e185a98746149a2c6ca8909ae2aa2029c67100a514ee1d385278a9a0d84ad54237885608da258c0e9054d0c561df94b0846f042c074853b062a2a8c59385950786170c293883d108e3164441875f046d0c5618a84b1246d0c5652d8595062914ee08580e90b220c8c4d9883f108e1e2c3af853b01562c341d183c3281d14ee544868114a10c8e2c883228217042ca9d853a8a63013c2c6410b8b6e042c29780e90b5231bc5a585950a6116fe9a48c608b53164429dc52f01d215342df883d11064d240ec45318a9a0cac2df452f953e2b1c074859105ff0f3417f41018ff602dc080811f0d8a1d54273452ba1be45940f84373867a0e841cd41f1874621da074c1f10436088c1b980e914de299c2958a7522ea2994534835502d914ae53383bf14ca0e8c91b888f09361d7c8d58a6881d30dcc2db93490856013c0ed836b0e8a434c2da84e902524e9407080e908b910ae2db810b8a62042a1b9c1f1044608842db886d14b629442da934906e629520b6c3a702d90dce1a483bf0dca0e4c91b80d31112223c10487d30ebe050c1b941298b5216d407180c9055d013e2da8129009e0324061846102770374104404f8b6a04a409d829901ba118402741f188564d240f88219170e2ea42a68591076b0f3434889a10e7d07c65638a9f0a5229aa09dc3b5027607c2215c5b70a5e087c10c842b169632cc5d4854d0a62393c085953a885714bc2c8852b03b310ac29d410b8b6a1c6c8c385af23824e840ec810b063514c63a285af07724e842ee831a8a5f10ac5638a9f1572164434890df1c9e11f48fb8529111614f42a480d314d61d6c56284e90b6a12fc104840d0c1614c42fc80d309c21fbc12b8a7c84a31b94abb404fa2e60e4429782ae80970944027804b03f1184e74e85ef25151836ab381ec8c1714248f346099c723baa303c573258118162a493628c07194c983427da57e41b419a404582de011212cc25904fa)))) (q (q (ReplayFast.packedGroup 6 0xb5c0da802105ae2b1c06c8a5702ca2b345648a9f158e0f3411442e99bfa4b12114d2c5110e45bc5d88a8e82cb005c96585b1159211f400d8a6b0b32157c56284c70a2e2a7a06cc4e3158e4d145668f4d15922a7c1e68a8f07624b14443916f0949008616b802101b2059455183bf0b66138c7a6927f0c5e2b5c567853d0dc64b14090c8891116209c3ad840f0d22565c28d81430ade0484837416589c629bc1098a5b152645d47a68ab115ae0e8cacf40d985ae0084174801b02ca08a45288a89155219c406c93d084530ba40b2801b0b66138c1148635149e1a4491b8887111645bc3ad93d11e9a49fc54a82d92c6908a61df8e9d14c22a64348923703a20a24012888b111e034c3e2875f23060ab40f883d104522b0a1fbc6710af62ec20b2c01b07ee2a245548bb101b321d4441933121be03640b243f7803645d40768fdd03b648dc443888f22de1d7c25281f115310ba631d82e907ee0f0c1d18289246e1a4444780250ebe036c33d8a6285d30ba4532463b89c618ec32083a7094a21d47a6888307864b14552467b86be0f5a320c63b268a2aa231dc63b074e3584252c59717621c9c36484a48c774d1454c83e314e915eea08887c89cf093c9b48874895312a43f043f794ce084c52843018d2218ea174c213149d0b6623e84c714190b5e16b8ae115b22a5c5658aa70ce2165c1d38d610e510b5e56c8a97154e2b2c14483a3246e1a44443888f004a1e2c3de875f01b621dc539833b06aa511432e8ab514be0edc15e859901760a86a3f81ee841f2a743758aa482cb1b8c55241578dc62b7a081c57b068a47e205cc59d0a0502de1d982d8804300842738ac6804302dc33d84e30172165c0108a9f15120e9c33883c30e5221d444088830ebe4b14a5f8aa501b34d2454e40218e4218d454780d900423d3454a4021949e0efc01092c5151a221c1e88d290602460a06cca8f01b22a549a4816522062a3206cd1bb00422a2c0248a8c8173165c05c8a9f15120f0c1fb40b98b2e02e45478a652802190433c8a8b22ea293c1078a9505d210a438094f281730ec4338828908b622c453581d307962ec443a887d22d6220c16b930b0f82532ca6292c50542040c06c80d50172055a33dc0b70cf6006c566868595320ddc554467b816e19ec5498aa300e229ba33dc685268a19ec3b58a9f151229441e0919e8d0b2a64554807114e919ee5358a651496104c533445b8b2e116a316c33d056e09c205bcad9016e2a5a187cacb2376517a05bcacb154e0efc3428aa7159602dc187945d15810c3e32e841314bd02de553876b14e502ce2cc83bf06aa46eca82862d061e1f8405b80b322d6220c33d42e3a3320b8a342cae10b2e0fda33fc3ab0fb919eea6594c527fe03f406c86e502ad19d687a912708863b5a2fdcabb0dd22b4229dc34914f512968ba8a8a84b703f412d445b877e0fda015c1430055114e374876c8823164c87243f381a6081a154c595082109a61e386e92451065e22d83f30a76116c13481d90016065c1548543094a114c8ba91bb27e2053c64744538ad2114c65944a588b603b413442a981da1292134c45b07e6065c00581d904d2150c15485fb027e4e9c9f8814f174517ee9d391bb17310aa69d38ba884d3163c5dc9233079e330409f8ca519aa15e41a983a10fc21f8c3f391a522d6220c3dc82010e7a31fc09f8c470f961ef465283b9055209a460143f3832e164c22d81d9001633b41f9821922ea2ef465480ed0a323312229d137029e114a1f9c1970b26076422d856907e62ef40058ced004203b466243f380160764676854302960f3c6ae4197832e116c1f9853ba2ea002c0ec822319aa14ec64b865d0a3232ca29dc219044607645d443f388b6065c29d85fb032e116c29d81d900160fcc1d18c468a770764005853b19aa0cb441e8883226e04fc659453b83b2002c66a832d10821d640ec800b19aa150c64b86e306b61c543619396832f065c0ec800b044617ec0548cec832f116c0ec8cd90a7646c40cb44158a86105229dd23718dd116e0ec800b0a76088c33a851d0786180422d46758a76088c0ec800b0cea17ec5ad46758a76199e11185208a77076429d8595169514ee0ec86670a7519ce41c86698d565322333c667065a20f444182a518dd199e10f8b4a8a77002c0ec8cd488bb45b41a5c3a31b4d06de1a58b0081db0df40db80df01da117404283870192053408292ce8933039c8e04273893217ba09fc2bd027e09cca0e42ef899214ea0ecc1d9044616442fd81d90016199c2c8822305de305a333c223064517ee2a185fa8ccb0e8411f94d306fe0b72229c6eb2659076600586650cce114c2a181d90cba19a20ecc5430b2219440ec46698c5231d46988c12882b1b8c20a44538016114c33382190a8618a45c346678a9a18a4638466588a6002c10f8b4d1646150c2c8865f8ca20a92327d1370c9d195e89b82a51641194644684c924dd114e2db800b08a6153432b85910ca219743a29175022519768e080c3270e0df404246578b22002c2a685c1107a220c32b8bab071631c232bc411054a2e1a328c6f50ca1195691b8c8681131bd40444411879e1042328d3630b8220f44418089246e319a327c2a51709114e2c8800b08a615345a6864d1645114e2a685910b8220f441f88830f161a0422982a518251936371957c8343) (ReplayFast.packedGroup 6 0x1a0c26d8369050e02cc37a8cc7208a08fc5f7852b17ad02ce2ab84e9011e0c1a055c185015614ac05940e3805e0f7c071804b175a54646398cb7078e1b9409dc621110e4542071c1e3005e0f7c02581e918d22e3c109945a809700bc0c2813b267605849a4837d01a6049c0ea80e30096336c149c2890dc61be20eac5a703a904ee149813b18e50a1e129952882770a4c14385a7005e0a6c3418b8f09b60d541d4821307f611648d287e1028645ac09394c50e1e0034125813b17ad0a6e149804b005d0a4e149835906aa2fda149c12305230f8c5d641278582049c9674287805e0f7c143933b03ce2caa143c02f07be2bd41f18b2a84c7528c1fd41e982f22d141508af483cf034c0364141825e317209dc4bb2b4d042607392ae81c700ecad08cea81670dcc63940ab996e00ec6614065973a0f8c62e404b98e602cc640402f805e012c0328c3b152e2c6c10e8c3128b6309a032c04b005e019464d8ab51672087464990b5015501960848acb009600bc65b80e318e61b941e48b4f022a074415b834107520a24310930b0fa21e243e48703063a1c340328cdb0286335c36185b504160e14a534109809600bc084813b288a1bc410e852b165504ee560821d16890426025802f0276050408441d58d06136c387414186a607a459584a9069504261a983a9021104ee52f81d10525038e025886d005e51141b58141005e012c4369519288a0dac14d869303d212bc5f7404b8096309c0178c31056e2a5ca2283b90b5e038c9d092730bba0c6c62640e39862309c54b8c3b16fe085ca2d404b805e038c0254109873631a2071d1c101864e84a22849901c6326c1d19341027632aa071d1c109320ee49f48021015e4e1c08893a1288a038c0848cb70a32336a084c3a9077216bca1383d70c761f8c5eb87bd0f961a7a025d1c101864e1c017836b00960ee40ea871b272e03c408483d3073a0a1c14881e70be2461c13186b11d2a173a09dc5b502750ad61cc84c28537516c56040c7842e0082017c02f1876326c5658c7317ee08fc15a8b4f022a0c3c436934919b60f4461d828907520f3434886e30df21d04069888722e61e2c3de870d05360a7466b80af0cd6031a187c02f056a2d3c61d8c9b17ee2b2c1ab836f095d0ad60178c3b19362fdc11f8c7305120ea49cb938723821b0c08880af172d00be0179439061e21b49a482b4861f50e401783b927d21c2c010407186a62f8a017d43906de135c01781fb00e24d24187864128c212bc1bb8c5c805f135c1b79439078601c433b83d50fc2145c0178b7e8a2f19dc1ea87e10a2e00bea0d86b5005e3f6a28bcb6d15ea12bc5ce402fa9fa00bc25c851689af0ee41b79439272e4e1c8e093e909fa03d407880211fae3f6c7428033087e4f6426b941a8e1f061c168470d969e12942cc81ee856b19dc386821d05691c369a08adc861f309c8dd8c4c80e32a5c553830f00e229ca385c65d042e2e3c0918b7e861f0c3c55a470998e61dac5d646fd8f8a0f349a545cf96da2f8c5f781d30b9d1bee5f182b717dd1bce04e8563039d1bc65538a5f15821bbe14481d10cfd1bb6144867e8dd30d8c00346db8e261cf236bc2e12a4d1b562a291448d9b151c2a846bd8dea331c00046b989aa158ca1741e9877a0e8c1ea87e303a207a2351c40108ed019e23f823500cd07a608a82b703d112be08a823f0d463e1a170c25326b612ba168c4ab095a1024240802885272b04553862d156907a63e5878b03d20b74170829705260b42351d05d1f6d1a7e33294f726cd08ce1aa82328d370a2418a93c929a51a4e595862d1689012e1dc85af26a2012a183c30726091546371915d05490ad69a08b6085431b941e183a10fd64ffa01dc03b18320a8415a437398320ad663483a307861b945eb933122ca19ea150c0210166127c62e40b3878630641aa83df1656501c1098b8f26925684642403b804202cc1b982b5054230c41d2803a854300840598373056a00f464983b701760a241d2859903a20efc091833b246e221c3c587bd05421d3a15ac6a3056a1544a2581228aa34dcc0bc83a30dca4d040f88cab0fc2039444193ff17390ad65a2937319250a8615a82a086e702cc0f1837318611196348925e83c70d54091c2f503e102ce01081230166078c24f8c2683c7078c144849f06670e7c5ce41e38426104a059c3a503c602cc5bf9349059f31344608bcc8167261c10980b283c716641df82890176078c16787e303e10b3e1d281d10f160b3c0f7412380421a6c23282890d26048c59c8af5057a0d940b0933b07a20ccc0698550824716bc9b983b927420f740918b9c88cb2c6c5bf85af07724e841ee812382461192349c69f15ea4d24349469f85120e841df85af07724e841ee91c1024602bc2328b6d047e1a7c14d469b80421a6c1f186a396364dcc613469f8f7a1f8c33d469b87420f8c5e6869586a20e6a349d5a116c11a3e051848b208118ee14483a106aa07c43f187bd053608fc31d445d88ba48c2344c3a7067a113c980410b82164cea343c0f3038d19065b68b0926920e9431dd341181115ee1e195108a2f09947ec4515812200a2273c28909cd049609281350051130e1af83d4894b30ec05d8b4e84670d7c5f14231846208cc98542d78d920eb403542298a2a130a0b2c11123d10366962888722de46f48ba8aac8043)) (q (ReplayFast.packedGroup 6 0x164c05441958a82573a0bcc5950ba504a6364871510ce21a4411916f0a3d04761e58202822b4dc40998686818f06540938186817b136ca954099812e06fc2504087842e0f52038d28505c10196144839e804b19aca27400d805e003464d8be3184e4a2c62e8289004a01940fd8333156a0a841cd4065801a01946134025801a3174017928b193605e41cd400d801a1694038800d09b6026461d8c73005e337c5fb823f017a021c0638acb01da2d3c08a859b07a20a241d492370d22221c012878b01a607bca4a9173015e15fc36b408780e231cc5fb82c9196d01c60178fdd00e22f3434a8c1880e300bc7ee8071181a1a546444071805e3f7404c800d09b6021c5eb83bf051201c408e844f0cd6031c0768a8505ca2c2208ec887246d01c6006817917de01c42bd81d118122c24084c2f90251021e0178fdd06a24ce43f08883246e00bc7ee835126721f8c3e5823f001a136c24289ad0786021c0848c69018e03b455382e5165504263649508810f08fc33586970d4e1aac9ad8087211a18c484140c7a2fe042499d4099813230ec1488c72817b1a5c355935b0d22423204cc099179a2f5c1f18b6c813300bc7ee835126721f844418099246e322204cc351005e3f7499c87e1110611041a8802f1fba4ce43f08883246e08fc1a883c3005e3f7499c87e322de1f84441800d09b612144d68b8f27fe4db431c80870cd60a1c3a2904723460dbc9c58b2a810f45bc3e587bd06a2113c332829f0e4a4f44146828b006a01443b880bc80e32fdc1df81790df6097c0f840398956483c203803880bb09bc751908104ea40d2006c00d00ba00bc5e68bf717c62f5c13d8353051205e41cf802080bb00bc02e8c51184e30ec60c83ad0d29017600681fb005e017462e82c1051205e4038833300410176017824906a20ea499c87e322de0bd46448bb119010036017805d0d621a9c82c800d181a2f345f18c0516da2f5c354827b075a2ec433881d3051221d49b49088801b017482c869d0d4e1ac4359800d005e021c038824b004209ac13b809901e211ac048921521c2428484a8f19090e0a5c6244099862e3b6c779877d097639e2043c2c1208e092411f83c3010d0176017805d181a2f345f18c0516da2f5c354825504f5017604c805d184e0d4461d405d813200bc02e80648133026407b80f110c2003401782c104920f0c7ee83d70fc2220c08e90471f6e3c24355868f018d02660178099049a30345e68be3180a2db45eb86a904ab0eb45d881d309cd0936125827904ee1d14775424b85c60d446578c27194e0b3c62e4099801a00bc160827b04920f0c7ee83d70fc2220c08e80990d6a096482b90468133003401782c104f609241e18fdd07ae1f84441811d0132415c3a28258823b08fc22040999d2a099482380a320721a8425b904280bb08fc1d4835119ae31cc66f8bad079a0a2433881d326be0a7416687c10239003619d802f058209ec12483c31fba0f5c3f088830882003407b802f06760b0413d824907863f741eb87e70f722184040823f01460a143a2836f013a0714158844720f5003619d802f001a196435986b10d4e1a7482c82c104f609241e18fdd07ae1f8c3f387bd0f720da4184836f030a021c11f80a31d4a0a0412a805d086610fc83192e720a5021e62884831891017611f90891d4a423481b843b00ba18f440a881d22fa1da412e8087005a526a006c33b005e0c9c006825504ca415c160827b04920f0c7ee83d70fce1ee412584e10d6a03d4158836f26e2093411f83ed01310936140827f0872418a125c02f06760b0413d824907863f741eb87e30f7a1f8444182650e8a0dbc35b8e552ada0ac488c855701f202bc1ab824b258a3132125c34b053d092661d823f05c50036193802f078e094c126824b0bce17a4006833109c21ad48f6824905610b8e61d82e319ad0cc6017874506610c3e18e830e878f00bc19d8745078d110691b8c18887700bc11f80a3099e122c1a54327805e1aac35693b50876099496b800d064e55b41b743278562486c193443b805e4d6c355833b078d0fbe008800d03050a7e9a7829f18b90f1e117827b981a2f345fb8c0502da2f5a137c3c704de09ec75943c7a15e09b4773434b875208fc3388cdf069632221b9c13303910d5e6248cd708e2320411f834b83e24f24a4d431d863a110433a431d8876111c2248ec886373b5c81684351d990c3eac78ed480e30a840388bf6856333a4621804118f6338422d8cd0818f2eec66b82b1018d0b8e6398cdf059f0a2412742c1995e309c6538c5d02da326a158d371016102666288c3b29da2c6a049c099012600a2150c35706ba326a14dc3a105c60fba119c6f5260e155c32982b082ab4c143d08460821f03ec2ba8573041608241c780e108c2055408741e98d065322017c02f107219a401741e385121be20a0c361268104ee15e933b02c20df41b280df024a02aea3981c680970d240a0403b87520a24232402f8096309c017818518760e8401d80ab01660b3a055c04b005e061401d938916fe0fb43b58c18807730ec01d8c48809700bc1ef804b16720ebc64d80ab02762e740598233268232aa0a0c6e504c504ee025802f19360f7c0a08b388157326c01781850076329a025c02f07be012c0558b4f196e074463980e38dca0f2409d40ab805e038c02581790156) (q (ReplayFast.packedGroup 6 0x43c5918595046631c42a08e4f03d213246374233849a318486f888d1022043c591859504f215740b2c52518d9057e54f81d918dd039602b802718aa2a7c0cb80e509b6057c0f48c7482bf2a7c6b58b23043e1654638832d107e16dc09d40e59ad62c8c10f85950a9a4d8c2df407f8be6538a02bc05701ca009c60f825f1662165403f8c9704de32642a0865e80ff16540e883cd09b61a4439f8889111a209c3ac88110a4a325404e828d1932150437183b502ca10042b184e5268611d423d95b902be0df403f86590d8608cc64591c3214d0a3604e8163269215741b481cc84df186c982425f8386325c91b888722de2ec41ef8c9c80af03940138aad032e136c02b8c99054a22344088325166209569f48d65019a0e1407682f90256081c128d47501f1015e0728027155a065c1e68aad246e1a44443878b22de09449c480571661094660f84db155a4a2c64e85930ba21ca4361866b02122cc410f9587243e463c057853d02224bda11bc595049504ee2d2878b22de463c99b87fb27a2044405786c30cd612b42c285a5088a141a072c027027603920ebc5412a8d04ee126813b038e1bd434892371112222c3e987c50272075c26484cb046e12c4659809d0ac634fc0e48bf30676050c1614237800216ec2db81e90e8a45342b18c35196218fc5f841d7849a04ec37a81c7021e16dc0eb82510b2a08da128c3b50a8248dc44688110d22149466784e122761a8489f41d783d2136c3a2913e838f1b8c28941b789962d220b2c3190a350556265853f0b7904b6408880b22ce16f2072c02701ca04b48ba8a56825b065c0f481971ad62d446b5859303ae136c58983b102aa2d3415286e3110e2224446916f0fa620442e887290d8619ac2928b49287610042e486070b0a162424e812d051a061c104837d028606dc59e41558b2648dc443888d22de20442e885250d8652dc5a440e58b2a009c0b280e502a9069623e81a482ab48dc446881103d205520b2c02702c906969cd850d097d05960728595159a0ecc91b8887111a1e2c8b788110e521c9c33586c30a4a2b140ac815580162b1c0aa8ac882b316942e48401287616140b2850682ab132472c40e5843e16540d240578b2a087c17f4027804e015c0ac8c590b2205540e38221163e039462d85410ca24cca0e3c02700ae056462c8591038e009c02b815918b216449a48c53099209420acc057004e05540e18b1f044216540ac81c784aa316a0acc057004e05540e18b1f0b2a088405480b318bd055602b80271536088c0cb8155163e4e24137415580ae009c3338a9a80af009c02b815902aa097c91b888f0ebe1a441df81c707460a2401e867b02162f6a0e3cc25184615043718591058105560ac81c3161e1a44144803d02162cba09ac22106ed015e0138057038e002c0cb8ab114a62acc09a82a502aa223c32e875f03b607c454541c7838e4e24529822306ee2c3a0e3c3bf053e071c1118a8b007a03b455541c7877e09741cb81c6853f294c59d8223072d015e01385950442015c0058197156609ae2a0864c80af0e941108595077e009c02b825d0d224694ab5921f099615048c4808f1565097e07293050c362cd20acc3a5053d04de07080df02b2030409b8460838f0ddc61441559952076455b4135a46e221c8b78bb11515009e0138155026a071c08782a7164e043c1268b2102760aac59441c7826a05540cb917514a104d60aa81c7049a088409a41c78442002c0cb82b104d62a920aacd6b04be09340aa8b21038e07a459641c7a1be2234408888722de164c30f84110d8619ac35c8b252aaa148a0aac22104be093409ac3c30522058c13c81550a7a025c09a81c706761632148c6f50966000212fc1e91ad60a44528822304bd0ac62a6854115490a4611085950a4202a40f48aa882f30f8459240ab8d022a52013c179049a009c055810f02760a4415842c189921892158cb1716322c442c882ab8a82188a148c03d16862d0415285410b22194209dc55704f102ae11080ab0dea000437286e306463302013c179004e04ea126c3d1057a0d94753413b83d2043c1df8e9d02760a4415288c11116223c3e2875f05560a2401e81f115fe0cec12642ab821e2be2148cb19051200f4348810b168504ee0aa8163012e04d40e3833b0735009e0bc82210156009c1db813b0dea000437183770981009e2ca82210152009c09c8290804f165411080a9093655f49b1833b0db21b8c0138cc8852314f42a0954503c20d9469f40ab82aa49a40b18279026a0e3c1c280ab0a7a0cec24d41798522065c0bc9237111a20448ba800b14ba296c2a08591065105e60bc822100161504a97841315ad05e611083bf02f10a460f48290854302a456f81570a8255f2148c2a1032e0efc005829122ea296c5308a4f05d22972148c5fd044202a414842a19ad63a74150829f28da088c52e88c114990a8674e82a128da088c9a48a4f007a2952150ce9d053f0efc110946a853b08840bc429195b6104c54c428d89aa0384230818708050a1e0b582be850b0e8ca4d424d857a093499d4281a2ea2982087d18525ca0324061810e84f3055409a827884f7136ca5e427982aa058c04b81c884eb0c8c549426f8406317a135c5f527f5097e1018b2c84bb080c55b42558bea566a126c2ab27dd092eacd933d107909263a294cc8407) (ReplayFast.packedGroup 6 0x45ac0e98201046205220cdc3c103350ac62c98595163909de13b86091d8109de13b94e1208d09de13b8e39210509be27b826e854f2bfc1a48b00803b0b1c00e42a18782092a0eccb3d03b230aa045cabd151a2ec4561408981121bd40458abe8157002c14e80ab14b90a7e27b84aa852f135491a408d89d60232140c5950b22296a137c1fd09f20c0a134c43322250226285808884bf07a43a2425984b21dbc18b41d9875e16540f541a3804e00748ba8dfa834350340a8916b107a4974acd85690b7209a209fc83d1106193a00ec039004606840d1802704be142c00e813f04de0a8209fc28103d216542c881d9027e296a140c3bf049500762a0801c84df1654140425f877e092c2ca91751495068e01c81a1004e29ac01183cb03462b342c98541065d068e0f48165158d06860118039004e097c13783bf034606849fb916b0fc24fac36541a384be45d40af832d108e1d7c12f826f062a0efc0d1426f84de06848ba85ac84df2ebc2c9832d107e45bc3c58543032e2ddcac683b10d861ca4335917515da0564137425f83d2065a0ecd453157902560a481fe80af025c28a405389960ed2011c02300ae00e4013829f04be076404a805304422bcc9b992e516fa0a5c5df4053854e2efc0298b7c854f4dcc579841316f907662c881d914e2086c177425f804e015c011829f054e2eac158821504bd0ac60118039053e009c1c58baa854f0764564429f8046015c01c802717723354623829f017e2d6a14fd3f9053b065c56b4297815e0fda04ac21b0715008e0118095052e00e204ac02300ae00e404a9175042a14a45a5410185de00e204ac0390ed6008e0118057001600e401385b7012a04041108557027245d49f1902715d60d240b683ec8203015c01380390046025414e953f0151025614e8095044245d457b4095853a0c8c5de4023804e015c5d4800b00720a745d780950aae04e49f18ba127f213243148549174e13845b3937904ae428401186710d56427204acbaf27f22bb40c283b303a2164423e85ef012a208441f878b22de07b408081ea853b11b4005429784361daa13dc28926ad015e01c8057004e09ec6b583e300450a361cc831484f7064402b413b8a9a295a02bc039004e015a098c22115e5015e02b8bab026208846b58af28263015c5d583bf09b635ac5798595074a19241ed81110fc61fa43c5916f1022557c05781e9177e04ec2928bb280af16dc0f4813100ae08846b5810f15ee057c27481390aae4c643618d610cf1015e274813103d2015c09c85570bc24c6436193f902be0efc74e85ed2456132c5db415f8b26165457b40578b4a13a409881e922ea057c29e861106f2134ca5b84010d9e416c02b415f877e0a740af413183d216dc5d781311ad6043c57684e90272155c2f0931900821b0c2a484cb2b6504c60f48baf0b2609ec1468aed09d2155c2e585a5016e04c45d3428d8d8209ee0f48baf14d615348ba8aed0b9609be5d38b7709b60ecc2c985c1099620fcad9878b22de1b0c99b918f0e5202bc08882972546028c2038eee84bf4fe45a6425b832e2b220c8c76b007106362ca817787960cba0afd5af15ed00e60258027170600e410d8c54826315249254039809631540258c0f02622c7c1d78595004e2e0c4c98039030a0f040bb815f18bd05de025802717060f040988b1f0b2a092c0258131163e303c62d817718b2062e30c868082ef012c0138b830782023c62b8549053904c60258c550072012c6078027170604c462f938b07fa3162098c3df0071012e01c8027009604c410d822127f22b9a098cb87042a45d4591404b8096164c0548039009605dc29e8549046631b42f08c6f02622c8c2e68c1282ef00e402585930b8220fc3c5916f27f22c8c1d981ed03d64f443358111015e0ecc2c98c130b9a0a5c63784db027631b4265827b0145057e188916b150608040a4878b0f221f8c41f888105ee06320a4c06104b607aa025c039004e012c0a4821b042a31d49b98b2282932e1c5c882210291012e01c802702be05dc0258c750a8215246438c7d0bc2320c2fb85ef0992211cabb93f90ebe1c1c9248b2c809711b4119854126e6127c594804b18cd05de5c8854108da2e320afc039004e057c0bb818b18ea321c1e0824b0b1e16548c28b2c831700e40c5937303d20a9a0c5c19100724dcc0c5419198e24c8c41e959b0b2207a46374177970e2e445c683c3049616440f48b8a82bf00e4013815f02ee0642119c54118e1064663a83c127f20a74596418b8b8220f444183c126660a74594417788da00e20afc46d172105269b98ae6807300e454d80271706086462a818b163e065c1e083972712317a09dc40128761cac951404593424c6a01cc027007201140058232808b00e42db810f03d201141018aa8808b35ac12f8d6b0a422b9a01cc5b7170e2a7c0af821909b615341378c750b26175c0a4883f18c21e2c8b78d6b16464cdc9e887fb231e02bc33586c30222169409d920f29864abc022847f080e0b442b5817703224e3c20c803884df07a40af425f8782062c1cb8b2c8467065c5528a671546086c1e081658b22092a087cd6b10d903961db873480af023419f401d8b260072013c057004e039462a810f164616541268c610b6e1b9486f888d102208cc63886f50a82097c3a2914d0ac6059212fc24d18c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c20aac0290786031c0aa818d0322066c0d7c52d0bdd066e0cd876b18ed069e3b58b2682ab086c11090270082055457385490c4d067e139950482c3190c62240ff82861162063c161011a03fc3b58595018e00e2033c067007103fe046816101fd04de09b803881ff03fc3b580390c8646ec596808f056103fe3b58b2500725554336408d80520f0c0b08163031a136c04e84010ac608d4324811101fe02348ee418d82ee06340cdc4cb0db906365c4837716f105de0118b7306ee00e20b1c02915ca0ddc57341618052008c2db83ed007a086c1108ae715c60d4409141598a9231b206fc21501bd05562ca859115e104de8dd8b28826b158c0d7413195c64a14ad340e38f121e2c8b58883107e12542e140df87c62c8a063c3c129de1f843f4819b2a71030683d8f4f0d4212ec01b406786aa1632032c4db007a16dc1f6952b2b4e2b8a01ec03d172a0854598404b8262085410d8b4c807b086c1108ae8807713247104029807602cc01e804b00520a3465a4029807607dc059804b0a3a00f4011824500ce4cec1be816101be0f0c09380c10052025c0cf81c9067614f43638221163201945944067804633046488c2f16860f0c1aa8221280d012e01e803b05fe012c2ca806726760df40b080df024e03040148097033e072419d853d0ac612c42de883d1082220c3ac86e3258a1c5c8df865b2b25019e0138595196615041d581d10a6e30ac63092c501760a24443874f0f1607bc16982cb0aa1012e17f803d03ee2cf45898065164500f605981f700ce00f4025802703a230e43768c70809702cc0fb8023048a012a01ec023166e00f45a640b3a60a038406f80c1016500f601e8b288167058c2ab838d05dd019e01d823300ce07442ca802706120aac0714067846600ec0fb80270612019c5a5407186860adc30540678b22150412f403b8046009c02a803b026a019c16884d080cf008c02a81350076009c0e18067059e0a92033c3ad0522019c11081a718c1019e28585930592221c446916f10221ca4393866b0d861ae40aa8b2480ab16948bf933b06fa05842bf80df018e049c03880290182025c02a403b804e070c01d8067016604d40c68b62826b16d40b1855709d214cc94982ef0c0652da059c03b00ce009c0e180b305c632e2059c50b00463f741124067804e070c6358b2d0b2a0d0c37290df111222343ac88110a4a31f404e84010ac6135423d81370cb25674643403b804e070c0bb80b30076019c5a68cb50dde30e2033c03d185e04d45a1403d874200f4025c22128a900f601e8b18807702cc37a84db0d06009c0e182ff079a071c39e8001110e22343c5881100762cf42a085950756014c658809d0b9210042b1806702b100ee3c5803b03a216541d586210a820d0c292855105ee012a01dcb130a8200ec7178e3d0ac606da17fd5a1004d08ce170802682ef008c01381c301661a0c0bb8c13164616ac630823318e21b8c86f83a90b2a221c4448e4f0f161d64265871518da0bde361815882ef02cc14881c3078608840bb4225844a2d8c6648c4f03a208843164137a4d24c141c78136844b0bdc110822506ee30ca17bc2a3168d0b8e61e82e316a10bbe274830685c7074401d42e187420a8a168d237059f185444342cd8db24e12164d2370cae2ca2112d13722ca0892158cb4d16520ddc58c41d98a820762151c33d0af50a3699d934901a633541c98c7081c732cc61b80e318dd097e32b888d111e20443af85bd04be132458b425f89920ea45938b4b16820cf443b41d98686114a0c6c1d119921bb46274177804e0e841f28b2080c348dc1d183c3067a1faa011c2c703460184011858f230a16441638177004e409a0bbc2c7004e0184011858f230a16542c9818d043605da0c6c1e90b5905de0f48af680470b1c01181a281fb223c3af81508047008c163802680972c541108c34804745d403082c7004605dc02580fd00a6010207ec061058e008c0bb80fd06ca04e437941778a164f5a07ec2c7004603f4030856302ee223440885bd031a1bac28585b70dea4534264825f204d06365d0822115d505de83982212b09057e1f7958323c60342098c131175505461d1867a827f140489b408b907a20fc441916f226e022a07ed17500c2086c10a83cf0b6e07ec1f680fd16a20ec443682c70096008c152854105d201ac44690270d8620442de941f036d03f68ba8061043608540fd85b710da127c0f4846d167a409c9eb8622816b20fc423878b0ebe0c54a984061816a0b1c01380fd00c2057c16440fd803a4fe407e85910b2a0184163802703d22bc207ec2c700461504163802700c2007424f8023027e1702030c2c70046150403040b5a7f20072030c01d27f205dc03082c7009616b414682b080c30b1c01180b50a82018205ac2c7003a4fe4a64866b093e1b4c1db804b0796074c09c80230a16165407e80b505120c541d1869b0fc24c2c11e946e816b06845884061858e00749fc849f00960f2c011850b030a0dd42e082a301aa20f441f884702a245ac3c5875f031a0c5459e81d92b0e02d4030418d803a4fe424f818d162105de163817700950636163818d00950b26163802304d6012a160c87510fe45ac3ae82c085871e2c0a4411f99ba068465c40fd967a06845a64061840207fc03080fd023e1dd424889d702a22802160c1ff0293) (ReplayFast.packedGroup 6 0x22e014804d01da008c0c980ff0116040e56382e11579022e264808a811b040c0b6408b809a0234045419386ce002c9cb8645077247049c3927109f603d407881db0dea11ec94790d5217a433486d843d0bf50646530822115990586014804d0316002c0c68541009a02640b083b482ef01340bb8aa2831f2a3c1108a4e831b2b241108a5c8117022c2de418b94a2088454f417d95322b0c56683a3054505de005804d153e2aa4544820f2b762ec207fc00b009a2a945648a9515be03fc1e18abf051219c43444167809a023404585bd0a7e2b545488ac515760ec4151416389922a8a0b0c161044203a20b0c4c914b5056634883b502b248da0aec065004e29a20acc88711161d6c0d2415585861f8a09fc6e30a2104d601c8ae72aaa086c2ff413187424cba093d2b9110d047e36194c682331bac09f41158016096a080c5a50e1d021e1e0808681830e8406040ff80160a7206fc3c504f5031e29e831c81330134140408d8bfa008203ac1850039019616381a2809b06140cb4045a6fa046201ec40f05e500ee2a08044806308fc1ac9046805300ec018803d005215042a48c39020230d2014c03b004600c460f803d07be30f49bb887f102200a403a8c370b2217042de84cd011a0102018c03b00ea00f4011803102663eb4064804d011a075a018c03d00ea04cc7d680c90062013608085708063008c0148075007600c401e83df009a54ec0998fad0b8220fc8b78bb1175e327408f806701e6053404881c90ac6334c5fc9285099a196c11f8fc700ca028a026d53b192e0bb466c4031809a00c45d8887d101219c401e81330c6e3eb2018c04d007601d401e8029004600c402080990202335204cc09d004600f403a803b192e076465981331f5a158c07981c8806300c464b404d807a0134080804d00ea00f40998fad019215c2026c03d00460134046c09d02663eb42b186f3039203cc1b4404d805200f403a803b009a164402081d7099a16f441e888307be2ebc98d8cdc809b0f7c66c403b8076013403a803d0046031c07f808d0b22008c7ee821b01321fa440885c30b82133429e80df02c1026604c808d80463f741e0821b18520c448b581331f5a2a0c0a1808d184a06842a08c1d0566019c19d814d0122045207fcc230c86312a06fc09d02661bcc0e4833b01fd00ee026807500522dec2c8802316e600ec5be8127018e2e0406f86c91b122de40c78111013a15748d38b74824f0134014803b16fa00f406380df00820406099903d011a3eb420280c302cd037e014804d00462dcc0188b80818f0f7c01e403b809a00a403a8b7b0b22008c5b9803d07be00ec5c040998782086ca77408d8266155c27481f51f5a072c0e483870186024404c404d811a01d401e81330aae40f47d6804d018615c40b3838c81830ef4ad4408d80520e8c03a803d0046030409983df1f5a02341e080df018e02a40998fad07be32b40f0835500ce03cc363814d0a7a05f206fc02900ea00f406083df02663eb404680230542164c2c891bb1951023605780232a7e0232063c5930a1d030601e80750052008c10d813307be3eb4a9f80af011b023406080df1771030606f8b99016b1b8c2a082d4811b54fc5df85412666223440885bd09922ef203cc4b905e501d69c5803c80cb1abc7de404b9b66145407c403d8052012c01e80c7016900f6011803d0096023406380c100ca184c2ca80d3079e08041ba87950f1618340f580af0222152409a817680cb136c2ca80d30d06019409381d500ea01e408092550aae26aa093c59500ce049c1d583cf298a49541ba87950db2071c29e878b02ba07b427892ba824f32543028c8a8183031c02580290181031e2db802907da023410a804b170e0a2422f803c811b012c5898b23051200a41808aec8097012c01e808d0442034c1e082010b2a1c141d282fa811b012c014808d018e2dec0148b7104420c8a063c0290096023411085310826031a033c15b024d012e0258067007a034c1e0820122d61f8401194ef0c8d019e0b1804b843600a42db83ed007a034c0368ae6807b019c014804b007a02d605a815502621dac0c58c6e82632c8c1c58b4a816b2ddc5c38ba9016a17ba01ec04b0052019c813803d042a14a4591403d8b6e00a41f68023007a0ea4025902700ce2bb45c381d101760a2433f8ba10b22189c91b853d27ae1524443816900821e2c04e819281bf19c41dd8bb0809700a4033804b0182037c26d8131045601943b58c748263165426d85b70202155c274815502ee04c434187450ed6132c0ac912c82ef1dac63641558ed6304a098c5950a92170441e883f28121e2c37b92ae82030f3c0eb85c1107a45ac44192c508a1037e0148067009603043b58b22818316945768b870b2a0f341258bab0aae13a491b809b110e2e9c05b808f175d026e1e6861c80cb136c04e8563080208d42d2868301361ae2025c0670052008c2db83ed00ca02f406f802915c616ec011803d00ce2e1c06085630aae0104025865b06b20a94371915a818316dc1f68023007a2b8c11f85bb0181031e0c58b7080cf00a4063802302aa0274270813100520f0c0bb818d00ce06bc2ca810080cf06443b583a50786019c1aa82fb234a080425d83f48323008c01c8377184506360d3819f032105de1e18177035e14c2098c5b707da00f481380f90992)) (q (ReplayFast.packedGroup 6 0x313c2cd91ad04262df49369079185d01361e186e3258a223c3af84211666323462b83a510ed010e0039381005d00fe18780c7007e19d421f90f8807f112cab2403d800e33441aa8ca08077001ca8d4029800e1c22013cb7305d22e62011d3190a0a15f425185d4801f151401e400b998e001e00580270442088c014800f14a20bd400580270442003c11180290436292c0038a5d0046294c9a480c114a9003e014800b004e088c10d815d001e00a403c800b0052009c111821b14ce48dc447875f0262298a013c0270052002c10f81dd00ca00ec00381d1153e06341e69349246e2ae403a8886807737ec0054027807e2c8c01d8721007e00a400585b710da008c598852f001e295c2c98007169a4d2459e8341056e48dc44387cb004e11a42a58052807f00a4049802900ca002c01f808d155900fe014803f05a200ea01fc00b153e08645c3403b80762d4401d800b0b6e00a40078007027621b43418b4d00464d242da8b31167a017c038811f02860e14105403b8116002c014800f000e4fa401d8cdd070a30f42da8c750512117c8b9403987c62942013d4b9294a52da005c00b009a00fc01c80270152026c1d08353078615e43f187e90f1645bc40887c700862cb42c982b30b8614f42a584c502f1010e01f800b0072009c04d85790fc61e2c3e380a907860e840268043011e149c2658b24813702a40058185007e040a005c007005200fc552800b153e026c5288a89033a132c550808f0b962aa204dc03f000e00a4552800b021200e201fc09b0072009c071803f06560134003854d0b8217142ca85ad036e023c5a640e3813601340c28079007102f61ad86cc813700e401380a9013600e4276802681370f340148a570d2248dc00785952442487c443809b098a14f43c58ac52b3213fc0888456815300e4014809380f2003a042c10904a901e608484db04a900e6014809300f200e45338085280a2b9a042c09300f200a45338039001e2e1c1e18353000e4e245c68b91010a185c159407980f202a4049802900ca02f45748667172902f603c80a9012600fc576949f0f8d01e6049802900ca02f45ca82030052019404980bd00f2003a05ec0a907d202a4049803f001e4e245d7403f8d2200fa054c029012602f453a8593015229aa05ec00f0052022c525859504d629c404d808f14d9024e3b5809301c602f401c40e38052164c0548a9e81271dac01c80e3280a1dac0078093165a001c594808f16462c94265813481271dac0718039001e001c0828085021e15643f087e922d620449c48c7d01261b7a087c00f271231d2082c00f2712321a071c76b0072003c0148aa9011629442ca80e309fe1a0c0578a9f28762a242d481ad0339021606684d50109040e01c8a9f280a2c8a07fc88d258903a65798b2908ba2c6201dc03b1599021614b84810109024e2658c7d24622eda042d4b90aaa100411d8093082e021206cc4db020102f621585d6816b1b8caa740aba50a41740f9404b812e03dc075804a813303ec1044089817a569a03aca9f155a548c547401d82b6046a003c01d000e0224046809900ea06549d38b9481330264007801d000e02240468075274e01e60668079173d026600e80070112023403a8099172a0aa45984099803a001c044808d00ea0c7c9d38ae8811b003c10c8223011a35ac5ca408d805237ea044c027000f007420a8006807708641118bae800f00ec163801d0b6e001c04587450052044a003c03b003a001c19285952392481a003c50b008602241e6824b0ada0f3400e8543001e136c1ad86cd23760a9400388871112223432c94d50f0a209c40882d3047249740d8840d036e02043514089a3762c4a021c137164500ee00e821f0446086401d8b51175e14640768cb88077007410f82230a86003c26d80290d064e246fd8b2306b61b341528519023e223459e838506fa0754348816b040e082c069857f025a50fc0db401d8052022400e803b155a010c12e808ba712003a03cc6830dce1d9427e81f8808700a4044801d00762ab41e1823714a500ee01d80890052010c2a08a6b0dc60f3c368925500f24fd2021c089237500ee00784db008602242858029011600ec2ca826a8113022400780290b6e009c0878a6904362ab2021c00f27d20e241c28d65019a142c17c8db3040e03e49f3804302090226007808d0112136c0078d65019a142c0148099027a04ac05a80ab01da0be41288298816b164c10d83cf01b102ae2c980b514d50266ad08acc811b00a40448191031600ec1e694ea8113003c0149389031600a400793891bf6063c34184db051200ec0e8859504421504152867f111a2ae440883d106fa07540b5820b0b7a15fc265943f08d100eead08a56801f003c014803b001601341f880290076003c02685f9001e0f3c0b2803b801e086c0078029009a2b1c2c88115099200ea007c02901120134007801d14d229ac00591bb14e102260468029001e002c02680ed011102360078029009a023404c82f501fe03a204cc04d0132170c41f88470f161d7c05580ff158e056452b40ff809a0c5413a408d809a2a7c5288a8902c60672045caa523762a7a007c029009a05740b0800b001e29c4ad08a6a801f008c026802901da064c07f817702fa040c045853d0b76003c0b384e10146065c11f808d14f9065e54782e11519) (q (ReplayFast.packedGroup 6 0x318c447875f037a58440f88c2c80031bd494d8000841f18ac10f4209a2023fc46d5862a8343166c0498597271602520c9d237032506760d0812c8267031c1048178824305940ce9175044e083c09080c702f20f0c97c41218db2089c39087450456067409086d9044e0f2416681330212437c443888922de1d643fd8bb10d8604b4a5b812b0a9e1c5c32d80e28243059c090821d0395083e0b287210e8a06748ba822902ca1c843a2822b00760db43a2819d01c23f94130820f035608cc10e812104ae0642119c17904ae024a115c19d00161bd4114c36d21cd089e1d383b1021108261d392f8840704aca2b817682cb001c098818f0226059406e83450a5604c20b9d17500bd03862da80e102e508061b2805e83f307e4101820104123b3a112c4d9095613e417e42238bd65782110c07f25a1087e06e80ff01521734052421b89120cdc911817c84330f0c1e6808c842b01d43648088841f1d141b690928413080c2188edc840f028c84d950f1d51080e0fc8201088e10bc76842018896112413441f9863640b42268437221507d62cd831283d715d43a641e186c20d3a0edc1db0a721afc6fb41db8a72076c21f84271da1076e764843321d9076609e812b01120ffc03841bb81ee06ec93541d78aee4752022cd4f008907569c98d6b0041072e1e1945881930d6c06441c18fc213a42a99408823f04c40c5821d023d06ee04880970376070407880eb00f506de056805683630d1c10e8b3e835f156c13c41298b3615f428182c12669032637185470251003e064800f15ca16cc2718b0d246e222441381bd0b0e3d345278b1516321b8c36a8143029e082c1e88b1080d716cc271859d0bb1003e0db81b1149e03243a184e316262c741e08e9d0b3a15847a68003027213d458c857d258a140c44386c322de01ac92385970cd62c5c0d7800f162906de0d88a4f269a03220d8cb13042e4e9c58c80c90aa62c4c10b83c101920d840d88e9d05b60f642c18b18836306140648743149e06dc0d88b18836f4d5406441b190262c4a0d7c5e50afe4a3205ec6c90179022e04581310426062a0d6c34d02cd06ae046825702cd069e1d392fc834b0d7c07f41a38e860452017c4d90201001e003802e8043001c01041a1800e12920cfc0070d79067600394448337001ca1c4197800e510a0cac0071831064e0038b8e8323001c553418f800e32220c6c00719dd062e0038b6482fb001c2674179800e2d120bbc007197d059e0038cb682cb001c6654163800e31320b0c00719c905760038b6082b7001c66d4159800e33c20aac007044d04f60038bb48277001c5dd4137800e2e9209ac007175904ce0038aca8263001c66f412d800e335a095c00719a104860038ac0823f001c5704115800e2b4a089c00718a1043e0038b7e8213001c61d4105800e3022081c00717ad03fe0038bcc81e7001c5b640e3800e2fda06ec007181903260038b1a818f001c5a740c3800e2d5a060c00716b902a60038b08814b001c602409b800e2ffa04ac0071901024e0038b2a811f001c642408d800e31ca045c007178102260038ce880f3001c5104075800e3282038c00718f501660038c4280a74dc409980670ac2030c0798057039100ae1e78429110e1e549ff81ff0db200aa026c00719be014c026855319b901360038cdf00e22ebc63a80530a7a013466986e302420a92029c059175e014c66e8071809a334c20783cf0a8a1b8c962888911162234413875b0f36146c2b7807518e901660038cdf0b6612f2029c0070642337a026c00719be137c0268383175d0136026800700a60ce466f4053800e167466f404d99ba0f3c02980fe802b001c66f8015009a0324833404d827a00560038cdf002a3d3466e4015800e013466f8f910b6613d48ba84f3159a327400a83d10a3232e200ac5b323064e9400a404d800e337c2d985a320ce01341ee81ab193a0e141068cb90416029407d80dd159a146466e4053800e337c26f850b0abe49fc2ed857f00b202743718c7500a63364a1f84010d4a08d490540598f362b340a5811d18e9014e00383cf03a611f42428cdf0d221d04443888b111a1d6c3cd82d9023a01d4669814302961f6c2af80210b3202741b98b50809b168c9ea4043800e31a422e8c30804f48dc8b281308047167c25a400d8b3602ec5d8867108fa21f443f88090eba125c8ec81ee8007001c0218003001a00bc6558b6119e20d548d188810ebe07c4642400d837a4e040218003001a0d541e1802300b22efc10983fb280e1f84676916b1106136424a80891815008e57983e3165100365cd83e318b5000e003800d2b42008c93686f5000615842ce856523de0132011c0432b42008c1e192c5111e1d7c0a8938117c9008e1d180710b3607440c283c30dc64b14443888d0f1645bc2e3879b0ff64f4402986c30cd6009c2b0859d05fa02bc38f802280e30f0c962888f0ebe054457e406584260f042cd83a507f611640aa87e080b3166c02c40438086017e003800c80a70ecc2cd83c300e1010e021805309c6017c59b8cad00f201945cd40798426166c27185610b3a13d42be8be1016e0d7c3f183fa80bf06f402f8b0e80eb047434880db0451017e1e192c5110e138c6148b730b3615842ce805f09e901c6109809524a901962d984f480bf15f410980b680a7010c1e195a11632) (ReplayFast.packedGroup 6 0x192c12c836500e9000689990f71db603040009111225a155cad240a380be45d43158dab09b607f420381272266028c330864b1c3d049e0fe805f22ea18ac6d5886d02621a7497381271de612dc76941278226049a098c11b06ca09da093d2e70cc2418c325826d213100ce26d90091d2600cc09480b702263fc480c92e71ffd00ce2428401026a3fc440b8033239a04c208dceeb0252044c880911f03fa142411740d9832e036407140f387660ec400740df800e047c10e837d0b360644010923709b6049c08040d9832e06b2054c671002e2d42040c55b000501ee111840a808f011c03d4043808600ec0e281bf013a025c27181eb00f7167434c40438076071426c85db262a15f4048859f037206fc0218057030e1aac3d8407586d20f4c17382f10739010eaa1811b06d100ee1008091012e027401d81b9037e0cec040804302ce042404681ab01360a0c3db87c301be034c03a80f100f5010e0df81c5037200ec04e809106d2508c0038097067602041e180a901ee03c407592e500f63a7406c8179026e084c02140d984ae0f5c3f387b9050609fc32c8dab047a3f2404f8fca8153001c0ca818f0342069c15f866b0ce2036404a403b83720da4048803b230a4b940a685752a8500ee0e283690676038c04e8091007603cc00380dd058e061403280a88077001c13c87450076041437a91ef00d2449209ac42502f904c621283f88003110c000412b898e0002094c43f000104662248000822b10d4000411388660002072c4310001030e2178000818310b400040b78896000204fc4470001026e32d800080ab093402a4089887a086a00bc017000d02169a2800681074b2c0034079845a090a03ac0db026901c60b782be80df01bca3a91cb02f500660e78181004100460088019013d00fe01f847b000101a6207800080b3085c1e0830c8093002c1244045808a0d8c1af834d157101160f08e96808304c4089818d078601a201ec083000100ae23c81f90001009674e818b0182003c05493a3078619c41ae92fc804711dc0ed80008037153c00040158b4a166c1d9878b22de02dc0f693d10b0a0092000c01b008200f400a80008037008c01e8ccf002a05dc09585b318da138c27a8ac5249e053c08c825717e10056011812b002a030c00d8041174e012466980450056333a022c0230256006c0248cd309c601045d389f3002a030c0228c9507660f3c9d38ac50b3a158409c812909e90126011812b00922b142b08023259604aa024c02300362e9c020803d274e333a01ec02302563d3401184e30255006e011812b0b660f449a4837d041646fc00b8ccf02d6008c669812b002a030c962888722de4f44335802f186a0ba466640158046006c5d38041002a00f466793a727162b1201ec023002a11bc095401b8046005409584d90386021200ac0230092010401e8ccd09c6006c61a8c6d0c6a0052024c023007a46fc61a8c6d199a012466785b1002e18d4669404980460ba43718cd328f6006c5d3403d8256008e024805900e201d401e87430046008456880e523762aba03ac07100ea008c9d3814917f901d602c803d0e86006c2d0804909c6008c5368b79074608a49a38bb280e306d401e40498092016601e84e31e9a07045fe802303821b8c9c18c0080934e0401e4023807a0104024926d02ee16cc00b802280930164061821d007a0104010841f0346008c56a81772692012456840598082087c10a403d800e00f40bb8023007a05dc1a4800701120e9c101403d80b200f400381d8807b01e4126803d00e1016602c807900824cec0f38070807b0efc003807901120e9c03a803d235a4f3c06181f7027901e608a807902ee0d1c0389237111e1d7c0f8805880f3026c9a480788137001c0448115074e0584114816100f2045410e80c30312026a03cc007011204f40208079033600d40b980c2831314648ba807480930e9c39083c3258a223c3af8189042a0f640cd9189009258420c4c3c3258a223c3af87210a160704061818914fd08560208023013703b40bb40238082026c0118215045601840de8a90845706f455042158136008c10a8c7d00c2311210ac3a10dca0f0c115409b8dca0d2418480410e8a026c08a821d018645d41b582150d75026e05981c10135008e1a48233008206f402080210046154c0e08a7e8467010410e80c322ea06146518c571842138c0b68085193d08ae36486da843f006c003414986ba07ec02083cf043e0e8c1ec82db0291087e0fd8041274e31020a4c7e11106087a050c0ab06de46e201ac3a707860f643f0888326da45aca0a84590fc645bc3c5918f0b364f443fd91ad266e183c362803504c605240a3814501421b8433184dc843f48dc63c41c18382339c1d383c306be51a463c41c1a33623020d8cbab04222d32061c0c303622d643a18b49043e070402080c3166646ec9aa8b54843f06c441c8b58838306c45ac801b018506c65a480c3036205dc0e0804107a2460c59280d300da2c520e0c1c1043d08a63718361039507060d8817701864d2457780410b6208a452c872123220d840e093ac8453030c0da80c3036205dc9368041043f1c848c88b550dc6072c1af8b028363030c1628041036206f452c41b181860b14271830903621c848c880c31e9a15ec5aa417782ee138c7a6800118c648dc65881770082)))) (q (q (ReplayFast.packedGroup 6 0x842b080090002008400281cd0032041c0c1807d09c64b24358802a801306d40004005800206d400083eb0009001e103848b1e223c5c1368e68800b00042718007000a077400085b3001241bc8b983d10016007c0de8000801700042d9800922e60e4400880f90376025c2bb80ad0131002600081bd04ce039c07580d3000e0014010800b00120874020812b1cce008c01e8bf48017001c010826701d6001400085b3002e559c01d821d00be00bc01e8e891d263a2c072800a80bf02ec10e8045063e305a022c361070100ee06980010b66001c00280410176304c61c862f079a00ec5e34041986e31bc1498cd4802341bc07c801100dd00be5e5837717a9008e0348f1c80133bfc78081131cc9001e00085b303ca1aac0178009000214dc26c80890b66001400383af00460f9c5e7835f26823d346334023875e01b41bb923701a6087444780f90ebe032c062815107ae026429d40098012001400085b3002e01342cd81e50d4213640448007075e4c540e88bd12b2601b491b86910512034c443888b0e9e41bc8b980f90f161f141e880af019603141568be724ce18340f7809906163af40cc8a7c8013000426c80890b66079435893150b3e008c00480e12692156c04d826106da011486783051d7204a485f4023800216cc0f284d901121aac3589315005e071c37a83eb013644c47748113223a5764133906e800f00040de80010b66079426c80890d561ac400393150b0e00bc1b6826f0956008c07395d920dd001e00085b3262a00140ee80172ace001c04082470736306c54482e5181d001e002804d182619f460f400580020014007804106f61ac40388f9100e6001a002c0010b6601cc00284d903ca4c5403080712bb21ac402f406180e600042d9800503ca4c5429e80610d421ac4355806b005e02d403b402f8b660f441be820b02d600ba03bc3c3011601dc57d408b813605441af85de80ef0e8c91b81e3111e034c3af917302a221dc1e882a680d72c8c5808b4d0d2201b404d80690dc6034c8a9911b0fee41ba030c00108de0016039800109c601ac358800500ee01c4003d5d91e9a01c400080ed26ba499c2d186f5037a45d4022817f01564a9474a813f0115001603586b1000216cc00b84e300e602341e1800526920f441be926d23de460c01080eb0056001c0308b0b160a0ba4583406186ba048a003cafb00762ca2002c08d078600042d98017000e2c845968b2715f60d142cb8004800f023400085b3002e001c5858b05054e05b2003c08d0002138c1af81f10fc21f8c441916f000e2ec45a091371e9a2d6a003c08d00020d7c0f887e50eb20e8c2d9801700e62d1c2bd86e500c22d8c59d8007035e0082046c06b0d561ac400086a10b66005c03981fb164623bc5a88b4b160202a414483cd01e62ec4127809b05d221d412090131c86453c5a6930b02aa1a2c34693490f3e123415d8b3c80d701ac000401f803e05fc0684005965a0014593408ba1a23afc08990c881130004075906f01e216cc0f293150d561cb42554075a682195202fc00127d2359402f820c80e70fac0004071800241bc0d480e708a9017e07584f9004501561d283a3001d006e04d8718800f006c003405180a2045c249404f982630f405e8c1e8097012c0278f7301863db2027c09f022a3da2025cf711ed603947bc4049825e003a020c0010b4616cc07a80ef055d00ee2af856101361ba40104033ab0603e2014c289023a1bf43cc402583fa3be468b91d080171ac4747400781361c5a002c671034d0006000805f22ea002c00280070052012412682870042009406e818b023e0102012c0210336012410c8007044e4e8c019803b034e009433880df1a6e058a024c21902ca036411393a3006600ec0d3867101fe23040b1403ba58a056a019c227110e223c8b7875f17620f5c084400b800e002c07f80dd01c6040c1448227005204149a086910336042c06c400b89b6017c8ba80070e8a0864014803300aa04e40b280d90092002c09986f5033e00ec89f8f9f1dea077c79680c5019603ec0e485630252044c05b9107224a4b9c08d40338432136c003819b02420a1c0278171020219ac019808d031e024c2cd81a68067136c0278171020219ac10c80070066012c02680c724264f42027c04f011a024c0c8831f011d013e1e880330096042414486e307e61be2025c033000e3a744604033800e058c0ac815d02b6089c06f83768053017c2da80b3024205d46f94005814a04b4300809506be0e6a000c05f22ea001c000820f005208640028109032a069408783ed1d3a4f3a014c12d0c02025409d80b1009e0ad2002c007000a01340c5808b233d00161138bb10ce221f444087c10ebe0544046819d269d000602f800709b60004078828f000a04e4021839500961e8403380d900910016003805f22ea136c07580f1000a21b40cd8745043200a48048fe51e860dc41b687e100e245ac441819303fe050c01984ab255e483c080840708fe15ac03940338d2e12ec810400590da1d148048f431e0e00143539019011212e47f88fff08021024ade4005a876159c0a9901101863ffa000c0070e8a017c8ba803310da000406786a70219000602f917510da18ac26d8dab01460004002820902523baa002c00500be136c2d286a70956457c2f184a70196029c4c6858b2542) (q (ReplayFast.packedGroup 5 0x1f2c1f18a7715361b249b340158782084c2cd91ad28261c040324011802600545448011001d005600a866b000e00046b280cd0449005600983c100020bac54581d5001e084c0fa4013800a299c53183c314ca03f491b40038002000c00384d90bb6033435585808007000c00a8a57010601342cd8013155a0014535800700024c542d882d71591005600b80150006020c54c83e31551005600b80550006000400384d9003a084c85180150fc5005e0018005002d004e00280030026005e5258005000629ac5328001000e136453183af11823d3453840138002001c26c859f0baa000c009800300020f3c00384d9002e19ac95780af0b62015400e821307b61f843f188830f161cf499b81e90006055a00ec039001d00669b58000802f005c00780030071005e00381e92ace000c1e780170027004c547401784260f6c3f1916f27a21a12009c3e3153d000e0038003000213642ed93150b3e4dec35586b1255e03c401580cf0272413c0e4401184260ffa006c0db00260122005cb67178e0f8c5e840038002001c26c85db03ae4c542cf937b000a020c35586b1004a4abc07880cd0056000c3d6804d019e203420d807f00163a6c103805d0232027c37f8ee880172fd45808bdd1a9e2d9a003c0010042002c00e801109c600047a680070066008c0789285015e000c01580010bb607ac002826501061aac309804d003201fc2ce80b90222003474d820500ba005c39181ef0f121e444418881237a1bfc9ff8b94801b00345f94007804600cc0008083007603ac0158f4d000e03ac00081eb003201fc05c40078066008c01d800101d63d34001802b003e03ac01f84fd01060134015826504a6034c30980010bb61aac0f58041003214d42ce800d000e3a6a006cb01001a2f1a003c205000e017201dc0f9013a010c01d827d02d2054a01dc00103d600ec2d88ce28077025c021809d000207ac01d8047081601ec0d985e72b6e0cd201dc0430002020c0eb80670c6600ec110807f2b6e1072011c0010046484201dc0eb036d00ce0298000803b002c00080210066158404880f701e203ac00081eb03ae00ec02b8125003900ee1b282bd015a0e441c494730366524a019c02100160d948c0801180220082005c00100421584005402f80aa4d0200bc00f0ce22d2a005c0010016005c0ea8368800f1bfc00340178012005a011c4e30001005e00580010042138c00b401fa3de099c0194017808600141b48139002e072200cc423264e00ca00bc15f1f2603e2005c0210012002c048809d01ee03ac00080110bb61a8435891ef00961bd489584b90976018c04f911a80231584000400b8002) (ReplayFast.packedGroup 4 0x18e48b594cb028e05140e9823129fa1f8c3de828904e2035434582b900f20a14a6980af03e6044414d860f091e119c01686ff00b1005e0068009187200145d583e318e100569188c16802706c410b821d15e5002e0018363001500467428fdb02523f5a005c0050016003e1b08002801b000c007800d074e0502006c00f000a004c006808500210036006800e8027000c409800e80232e045b783a31181003e0018011274e004400182110296004c00780291645004e0018011029602148ba804d0192013c0148c548023000c0028001170e2d9c1e685470022157c04d86e8802300145c3800109c6176c3508691006d00360018361005d001e0009049053e0062001c001000615840038a8f153e00141f18a6a800f005400983c1000614f40008007001a29dc2af808a801b001c1f18012800f001c0088a98800f001c9c48055002a004c1e0873d111e1d7c00690a2802b00540098007002e2a649c48055001e084c85187e122d648c45444017802a004c00b801b14c202fc554401b802a005c1d18013000614f40038001003a428c3f087e522d61d64a62874303d2016c42c82470d86157c00d401d80260036109800d14a1005e00081d5000e4e2455b8a87004e2aa200ac0130782001c00083a70022005401c81d51aca091c08883d70fc6))) (q (ReplayFast.packedGroup 3 0x13dc0788010801f005c0078017001200340028b7d003201540018013010e1f848b580148033000c00b8009001a001400c8b7d042e45d40428fdd008a305a00cc08522ea005c004800d0006001400c821717362efc1a9801b89de2e3200cc017001e005c8ba8009001a00641bb8c5a803300240028017001a0f0c00091750b3a000c0c2801901422daa00cc1d3002e0dc43f187cb0fc2220c8b5800122ea02147ee859d0006072ca7e94cb26da08c40a281470c72006400d82eb0cc619bc00e930b057211cc06b86c900f2124c08b829a803b0dfc145829505be014416e401b80120034643401983960dc43f0888326da) (q (ReplayFast.packedGroup 2 0x1c00d8bbe800f005c0008009001a002c00280030032004c231805503a20f543f0888300ea08c401a400180160014001800d00120064009801708c6003ca0380010b3a061433987432a3a0dbc0038c0300623292003c003030a19cc1b780010e86002c2718005001a002400c801301061a0c02d855f000e) (ReplayFast.packedGroup 0 0x28003001a002400b80190026002c0748001001600140068009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35363 : (runProg 6 (evenMask 217) (s35363,get4 s35363 0) p35363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h39 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7461 u80 80),(R u1 Z3 1)⟩,⟨(R Z748 u47 47),(R Z4529 u96 96),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u106 Z1749 106),(R Z5380 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,Z3879,Z7554,Z141⟩,⟨(R Z1011 u24 24),(R Z4943 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5554 u87 87),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2772 120),(R Z6779 u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4156,(R Z7758 u64 64),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5077 u84 84) u96 96),Z1356,Z1356⟩,⟨(R u106 Z2184 106),Z5976,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3056 60),(R Z6938 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z563,(R Z4336 u86 86),Z563,Z563⟩,⟨(R u29 Z1478 29),(R Z5220 u86 86),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2320 109),(R Z6292 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R (R Z7485 u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z793,Z4569,Z793,Z793⟩,⟨Z1815,(R Z5433 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4058 u84 84),(R Z7611 u64 64),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),(R Z4969 u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,Z5612,Z1962,Z1962⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6802,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z485 u42 42),Z4204,Z7789,(R Z485 u42 42)⟩,⟨Z1385,(R Z5103 u87 87),Z1385,Z1385⟩,⟨(R Z2214 u47 47),Z6024,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨Z580,(R Z4384 u87 87),Z580,Z580⟩,⟨(R u29 Z1501 29),(R Z5247 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R Z6341 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3472,(R Z7296 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7517,(R u65 Z62 65)⟩,⟨Z896,Z4687,Z896,Z896⟩,⟨Z1832,(R Z5467 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z6652 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z273 u8 8),Z4088,Z7694,(R Z273 u8 8)⟩,⟨(R u93 Z1292 93),Z4997,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5674,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2942,(R Z6838 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z506,Z4247,Z7819,Z506⟩,⟨Z1416,Z5129,Z1416,Z1416⟩,⟨(R u60 Z2248 60),(R Z6100 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7080 u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z606,(R Z4428 u96 96),Z606,Z606⟩,⟨(R u29 Z1556 29),Z5305,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2458 u47 47) u64 64),Z6384,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3531,(R Z7407 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,Z7537,(R u1 Z99 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4919,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1854,(R (R Z5521 u87 87) u96 96),Z1854,Z1854⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6708 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4134 u87 87),(R Z7726 u64 64),(R u72 Z331 72)⟩,⟨Z1330,Z5049,Z1330,Z1330⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5756,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6868 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z544,(R Z4295 u84 84),Z544,Z544⟩,⟨(R u60 Z1432 60),Z5178,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2281 106),Z6196,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩,⟨⟨Z685,Z4476,Z685,Z685⟩,⟨Z1659,(R Z5346 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2494 49),(R Z6448 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3614,(R Z7439 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R (R Z7467 u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R Z772 u80 80),(R Z4534 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u106 Z1756 106),(R Z5403 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3883,(R Z7560 u64 64),(R Z164 u8 8)⟩,⟨(R u29 Z1044 29),(R (R Z4952 u86 86) u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R Z5579 u87 87),Z1937,Z1937⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z6784 u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4170,Z7769,(R u65 Z440 65)⟩,⟨Z1360,(R Z5083 u84 84),Z1360,Z1360⟩,⟨(R u106 Z2188 106),Z5990,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3066 60),Z6948,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z567,(R Z4350 u86 86),Z567,Z567⟩,⟨(R u93 Z1486 93),(R Z5225 u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z6310 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R Z7195 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7492,(R u65 Z34 65)⟩,⟨(R Z803 u8 8),Z4584,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1820,(R Z5441 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z6612,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4065 u87 87),(R Z7617 u64 64),(R u65 Z227 65)⟩,⟨Z1167,(R Z4977 u87 87),Z1167,Z1167⟩,⟨Z1972,Z5623,Z1972,Z1972⟩,⟨(R u120 Z2880 120),Z6810,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z491,Z4215,Z7799,Z491⟩,⟨Z1395,(R Z5109 u87 87),Z1395,Z1395⟩,⟨Z2223,(R Z6044 u80 80),Z2223,Z2223⟩,⟨(R (R Z3182 u61 61) u64 64),Z7029,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z584,(R Z4399 u87 87),Z584,Z584⟩,⟨(R u29 Z1505 29),(R Z5259 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6348 u64 64) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3493,Z7310,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7522,(R u65 Z66 65)⟩,⟨Z907,Z4704,Z907,Z907⟩,⟨Z1836,(R Z5476 u86 86),Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6664,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4102,Z7703,(R u72 Z284 72)⟩,⟨Z1309,(R Z5006 u96 96),Z1309,Z1309⟩,⟨(R u39 Z2032 39),Z5696,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2959 60),Z6842,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z518,(R Z4262 u84 84),Z7828,Z518⟩,⟨(R u60 Z1420 60),(R Z5138 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),Z6132,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,Z7085,Z3318,Z3318⟩⟩,⟨⟨(R Z613 u80 80),Z4447,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5317 u84 84) u86 86),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2467,(R Z6400 u64 64),Z2467,Z2467⟩,⟨Z3563,(R Z7415 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,Z7541,(R u1 Z103 1)⟩,⟨(R Z988 u87 87),Z4924,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,(R Z5527 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z6729,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4140,Z7733,(R u72 Z383 72)⟩,⟨Z1342,Z5060,Z1342,Z1342⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5781,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3009 60),Z6872,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z548,(R (R Z4314 u86 86) u87 87),Z548,Z548⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5198 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2298 45),Z6212,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7137,Z3359,Z3359⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R Z7445 u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R (R Z7473 u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z778,(R Z4547 u96 96),Z778,Z778⟩,⟨(R u39 Z1783 39),(R (R Z5419 u86 86) u87 87),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2528 49),Z6570,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z172 72),(R Z3915 u86 86),Z7583,(R u72 Z172 72)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4956 u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1946,Z5592,Z1946,Z1946⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6791 u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z459,Z4183,(R Z7775 u64 64),Z459⟩,⟨Z1370,(R Z5090 u86 86),Z1370,Z1370⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨(R (R u60 Z3073 60) u64 64),Z6957,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z572,(R Z4363 u86 86),Z572,Z572⟩,⟨(R u93 Z1490 93),(R Z5233 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6318 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z7207,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7496,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4602,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R Z5449 u86 86),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6624,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,(R Z4077 u96 96),(R Z7622 u64 64),Z255⟩,⟨(R Z1172 u24 24),Z4982,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1976,(R Z5653 u96 96),Z1976,Z1976⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6814,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z497,Z4220,Z7806,Z497⟩,⟨Z1408,(R Z5116 u96 96),Z1408,Z1408⟩,⟨Z2236,Z6068,Z2236,Z2236⟩,⟨Z3206,Z7054,Z3206,Z3206⟩⟩,⟨⟨Z591,(R Z4403 u87 87),Z591,Z591⟩,⟨(R u29 Z1509 29),Z5268,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6365,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R Z7319 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7529,(R u65 Z70 65)⟩,⟨(R Z933 u84 84),(R Z4907 u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1846,(R Z5501 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4115,Z7710,(R Z298 u86 86)⟩,⟨Z1316,Z5015,Z1316,Z1316⟩,⟨Z2067,(R Z5712 u96 96),Z2067,Z2067⟩,⟨(R u106 Z2989 106),Z6850,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z531,(R Z4274 u84 84),Z7835,Z531⟩,⟨Z1424,(R Z5146 u96 96),Z1424,Z1424⟩,⟨(R Z2264 u42 42),Z6152,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,Z6420,Z2475,Z2475⟩,⟨Z3574,(R Z7419 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7545 u64 64),(R u65 Z117 65)⟩,⟨Z997,Z4931,Z997,Z997⟩,⟨Z1864,(R (R Z5536 u87 87) u96 96),Z1864,Z1864⟩,⟨Z2754,Z6735,Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4146 u96 96),(R Z7740 u64 64),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1346,Z5064,Z1346,Z1346⟩,⟨(R u109 Z2128 109),Z5855,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6877 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4326 u86 86) u96 96),Z555,Z555⟩,⟨(R u29 Z1468 29),(R (R Z5208 u86 86) u87 87),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6232 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3380,Z7145,Z3380,Z3380⟩⟩,⟨⟨(R Z718 u80 80),Z4508,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5363 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R (R Z7452 u64 64) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7478 u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z784,Z4556,Z784,Z784⟩,⟨Z1811,(R (R Z5426 u86 86) u87 87),Z1811,Z1811⟩,⟨(R u49 Z2532 49),Z6580,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z180 72),Z4052,(R Z7604 u64 64),(R u72 Z180 72)⟩,⟨Z1115,(R Z4964 u86 86),Z1115,Z1115⟩,⟨Z1950,(R Z5602 u96 96),Z1950,Z1950⟩,⟨(R u120 Z2871 120),Z6798,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z476,(R Z4195 u86 86),(R Z7781 u64 64),Z476⟩,⟨Z1380,(R Z5096 u86 86),Z1380,Z1380⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6970 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z576,(R (R Z4377 u87 87) u96 96),Z576,Z576⟩,⟨(R u93 Z1497 93),Z5238,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z6328 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,Z7250,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7513,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4674,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z5458 u86 86) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6640,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z266,Z4083,Z7628,Z266⟩,⟨(R u29 Z1261 29),(R Z4991 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1984 39),(R Z5661 u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),Z6833,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4234,(R Z7811 u64 64),(R u106 Z501 106)⟩,⟨Z1412,Z5122,Z1412,Z1412⟩,⟨Z2240,Z6080,Z2240,Z2240⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7074 u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨(R u93 Z1536 93),Z5279,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2446,Z6370,Z2446,Z2446⟩,⟨Z3512,(R Z7402 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,Z7533,(R u1 Z89 1)⟩,⟨Z959,Z4911,Z959,Z959⟩,⟨Z1850,(R Z5512 u87 87),Z1850,Z1850⟩,⟨Z2628,Z6692,Z2628,Z2628⟩⟩,⟨⟨Z317,(R Z4126 u84 84),Z7715,Z317⟩,⟨Z1323,Z5024,Z1323,Z1323⟩,⟨(R u72 Z2071 72),(R Z5723 u96 96),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2999,Z6858,Z2999,Z2999⟩⟩,⟨⟨Z539,(R Z4280 u84 84),(R Z7845 u64 64),Z539⟩,⟨(R u60 Z1428 60),Z5155,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2273,(R Z6176 u80 80),Z2273,Z2273⟩,⟨Z3333,Z7093,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1629 u64 64),(R (R Z5338 u84 84) u87 87),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2485 u80 80),Z6432,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3594,(R Z7435 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,Z7550,(R u65 Z127 65)⟩,⟨Z1004,(R Z4939 u84 84),Z1004,Z1004⟩,⟨Z1869,(R Z5545 u87 87),Z1869,Z1869⟩,⟨(R Z2760 u56 56),(R Z6747 u64 64),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4151,Z7748,(R (R u72 Z401 72) u80 80)⟩,⟨Z1351,(R (R Z5073 u84 84) u86 86),Z1351,Z1351⟩,⟨(R u106 Z2177 106),Z5968,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6887,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R Z4331 u86 86),Z559,Z559⟩,⟨(R u29 Z1473 29),(R Z5212 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6264,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7152,Z3417,Z3417⟩⟩,⟨⟨Z722,(R Z4516 u96 96),Z722,Z722⟩,⟨(R Z1734 u42 42),(R (R Z5371 u84 84) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R Z7456 u80 80),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7462 u80 80),(R u1 Z5 1)⟩,⟨(R Z750 u47 47),(R Z4530 u96 96),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1751,(R Z5384 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6544,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z161,Z3880,(R Z7556 u64 64),Z161⟩,⟨(R Z1014 u24 24),(R Z4946 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5557 u87 87),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2774 120),(R Z6780 u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4166,Z7761,(R u1 Z420 1)⟩,⟨Z1357,(R Z5078 u84 84),Z1357,Z1357⟩,⟨(R u106 Z2185 106),Z5978,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3060 60),(R Z6942 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z564,(R Z4346 u86 86),Z564,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5222 u87 87),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),(R Z6296 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R Z7166 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7486 u80 80),(R u65 Z30 65)⟩,⟨Z796,Z4571,Z796,Z796⟩,⟨(R Z1817 u103 103),(R Z5434 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6600 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4060 u84 84),Z7612,(R u1 Z206 1)⟩,⟨(R Z1121 u24 24),(R Z4970 u87 87),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,Z5615,Z1963,Z1963⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6803,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z486,(R Z4210 u96 96),(R Z7793 u64 64),Z486⟩,⟨Z1388,(R (R Z5104 u87 87) u96 96),Z1388,Z1388⟩,⟨(R Z2215 u47 47),(R Z6028 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3175,Z7012,Z3175,Z3175⟩⟩,⟨⟨Z581,(R Z4386 u87 87),Z581,Z581⟩,⟨(R u29 Z1502 29),Z5249,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z6342 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R Z7298 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7518,(R u65 Z63 65)⟩,⟨Z900,Z4688,Z900,Z900⟩,⟨Z1833,(R Z5468 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6653,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4098,Z7695,(R u72 Z275 72)⟩,⟨(R u93 Z1293 93),Z5000,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z2003 39) u47 47),Z5675,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4248,Z7823,Z512⟩,⟨(R u60 Z1417 60),Z5132,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R Z6112 u80 80),Z2249,Z2249⟩,⟨(R u120 Z3304 120),(R (R Z7081 u64 64) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z607,Z4431,Z607,Z607⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5313 u84 84) u86 86) u87 87),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6388,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3536,(R Z7408 u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R Z7538 u64 64),(R u1 Z100 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4921 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1856,(R Z5522 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4135 u87 87),Z7730,(R (R Z352 u87 87) u103 103)⟩,⟨Z1333,(R Z5057 u84 84),Z1333,Z1333⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5759,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6869,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z545,(R Z4296 u84 84),Z545,Z545⟩,⟨(R u60 Z1433 60),Z5181,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2283 106),Z6200,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3352,Z7103,Z3352,Z3352⟩⟩,⟨⟨Z686,Z4479,Z686,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5347 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2498 49),Z6496,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3615,(R Z7442 u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7468 u80 80),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R Z4535 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1761,(R Z5406 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z165,Z3884,Z7562,Z165⟩,⟨(R u29 Z1050 29),(R Z4953 u86 86),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1940,(R Z5587 u96 96),Z1940,Z1940⟩,⟨(R u63 Z2802 63),(R Z6785 u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4171,Z7770,(R u65 Z441 65)⟩,⟨Z1362,(R Z5086 u84 84),Z1362,Z1362⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R u60 Z3067 60),Z6950,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z568,(R Z4351 u86 86),Z568,Z568⟩,⟨(R u93 Z1487 93),(R Z5226 u87 87),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z6312 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7200 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z7493,Z35⟩,⟨Z830,Z4598,Z830,Z830⟩,⟨Z1821,(R (R Z5443 u86 86) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6616,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4067 u87 87),Z7618,(R u65 Z233 65)⟩,⟨(R Z1169 u24 24),Z4979,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1973,Z5638,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6811,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4216,Z7801,(R u106 Z492 106)⟩,⟨Z1396,(R Z5110 u87 87),Z1396,Z1396⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨(R Z3183 u61 61),(R Z7033 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z585,(R Z4400 u87 87),Z585,Z585⟩,⟨(R u29 Z1506 29),(R Z5262 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,Z7311,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7523,(R u65 Z67 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z4904,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1837,(R Z5479 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4103,(R Z7704 u64 64),(R u72 Z286 72)⟩,⟨Z1310,(R Z5007 u96 96),Z1310,Z1310⟩,⟨(R u39 Z2035 39),Z5700,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2964,(R Z6847 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z519,(R Z4266 u84 84),(R Z7829 u64 64),Z519⟩,⟨Z1421,(R Z5139 u96 96),Z1421,Z1421⟩,⟨Z2260,Z6136,Z2260,Z2260⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨(R Z614 u80 80),Z4448,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5318 u84 84) u86 86),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6408,Z2469,Z2469⟩,⟨Z3564,(R Z7416 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,Z7542,(R u1 Z104 1)⟩,⟨Z991,(R Z4926 u96 96),Z991,Z991⟩,⟨Z1860,(R Z5530 u87 87),Z1860,Z1860⟩,⟨Z2734,(R Z6730 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4142,Z7734,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1343,Z5061,Z1343,Z1343⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5802,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 Z3018 63),(R Z6873 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z550,(R (R Z4315 u86 86) u87 87),Z550,Z550⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5202 u84 84),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2299 45),Z6216,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3372,Z7138,Z3372,Z3372⟩⟩,⟨⟨Z694,Z4495,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5354 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6512,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R Z7446 u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R Z7474 u80 80),(R u65 Z22 65)⟩,⟨Z780,(R Z4548 u96 96),Z780,Z780⟩,⟨Z1789,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6572,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3938,(R Z7587 u64 64),(R u72 Z174 72)⟩,⟨Z1101,(R Z4957 u86 86),Z1101,Z1101⟩,⟨Z1947,Z5593,Z1947,Z1947⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R Z6792 u64 64) u80 80),(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z460,Z4184,Z7776,Z460⟩,⟨Z1374,(R (R Z5091 u86 86) u96 96),Z1374,Z1374⟩,⟨Z2199,Z6000,Z2199,Z2199⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6958 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z573,(R Z4369 u87 87),Z573,Z573⟩,⟨(R u93 Z1492 93),Z5235,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z6320 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7209,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7497,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4603,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,(R Z5452 u86 86),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6628 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,(R Z4078 u96 96),Z7623,Z256⟩,⟨(R Z1173 u24 24),Z4985,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1978 39),(R Z5654 u96 96),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6815,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u106 Z498 106),Z4230,(R Z7807 u64 64),(R u106 Z498 106)⟩,⟨Z1409,Z5117,Z1409,Z1409⟩,⟨Z2237,Z6072,Z2237,Z2237⟩,⟨Z3207,(R Z7068 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z593,(R Z4404 u87 87),Z593,Z593⟩,⟨(R u29 Z1510 29),Z5271,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),Z6366,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,Z7390,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R Z7530 u64 64),(R u65 Z71 65)⟩,⟨(R Z934 u86 86),Z4908,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1847,(R Z5509 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6682,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4122,(R Z7711 u64 64),Z300⟩,⟨Z1317,Z5016,Z1317,Z1317⟩,⟨(R u120 Z2068 120),(R Z5715 u96 96),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u106 Z2991 106),(R Z6855 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z533,(R Z4275 u84 84),Z7838,Z533⟩,⟨Z1425,Z5148,Z1425,Z1425⟩,⟨(R u106 Z2269 106),Z6156,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4463,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z5330 u84 84) u87 87),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2478,Z6424,Z2478,Z2478⟩,⟨Z3575,(R Z7421 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,Z7546,(R u65 Z118 65)⟩,⟨Z998,Z4932,Z998,Z998⟩,⟨Z1865,(R (R Z5537 u87 87) u96 96),Z1865,Z1865⟩,⟨(R Z2755 u56 56),Z6742,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4147 u96 96),Z7741,(R u72 Z392 72)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z5956,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6880 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4327 u86 86) u96 96),Z556,Z556⟩,⟨(R u29 Z1469 29),(R Z5209 u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z6233 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩,⟨⟨(R Z719 u80 80),(R Z4513 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R (R Z5364 u84 84) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6528,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R Z7453 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7479 u80 80),(R u65 Z26 65)⟩,⟨Z787,Z4566,Z787,Z787⟩,⟨(R Z1812 u103 103),(R (R Z5429 u86 86) u87 87),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6584,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z4054,Z7606,Z182⟩,⟨(R Z1116 u24 24),(R Z4966 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1951,(R Z5603 u96 96),Z1951,Z1951⟩,⟨(R u120 Z2872 120),Z6799,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4196 u86 86),Z7783,(R Z481 u42 42)⟩,⟨Z1382,(R Z5097 u86 86),Z1382,Z1382⟩,⟨(R Z2210 u47 47),Z6012,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6986,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z577,(R (R Z4378 u87 87) u96 96),Z577,Z577⟩,⟨(R u93 Z1498 93),Z5241,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),(R Z6332 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3465,Z7274,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7514,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,(R (R Z5459 u86 86) u96 96),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6644,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z4084,(R Z7629 u64 64),Z267⟩,⟨(R u29 Z1267 29),Z4992,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1987 39),Z5663,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),Z6834,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,Z4235,Z7813,Z502⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨Z2241,Z6084,Z2241,Z2241⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7076 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,Z4424,Z600,Z600⟩,⟨Z1553,Z5280,Z1553,Z1553⟩,⟨Z2453,Z6376,Z2453,Z2453⟩,⟨Z3527,(R Z7403 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,Z7534,(R u1 Z90 1)⟩,⟨Z960,Z4912,Z960,Z960⟩,⟨Z1851,(R Z5515 u87 87),Z1851,Z1851⟩,⟨(R u60 Z2648 60),Z6696,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4128 u84 84),Z7716,(R u39 Z320 39)⟩,⟨Z1327,Z5027,Z1327,Z1327⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5738 u96 96),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6862 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z541,(R Z4290 u84 84),Z7846,Z541⟩,⟨(R u60 Z1429 60),Z5159,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,Z6180,Z2275,Z2275⟩,⟨Z3335,(R Z7094 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4471 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5340 u84 84),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2486 u80 80),Z6436,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3595,(R Z7436 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R Z7551 u64 64),(R u65 Z128 65)⟩,⟨Z1005,(R Z4940 u84 84),Z1005,Z1005⟩,⟨Z1870,(R Z5546 u87 87),Z1870,Z1870⟩,⟨(R u120 Z2762 120),(R Z6749 u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z406,Z4152,Z7750,Z406⟩,⟨Z1353,(R (R Z5074 u84 84) u87 87),Z1353,Z1353⟩,⟨(R u106 Z2178 106),(R Z5970 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3051 u127 127),Z6893,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z560,(R Z4332 u86 86),Z560,Z560⟩,⟨(R u29 Z1474 29),(R Z5213 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6268,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3420,Z7154,Z3420,Z3420⟩⟩,⟨⟨Z724,(R Z4518 u96 96),Z724,Z724⟩,⟨Z1735,(R Z5373 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6538,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7457 u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R Z7463 u80 80),(R u1 Z11 1)⟩,⟨Z767,(R Z4531 u96 96),Z767,Z767⟩,⟨(R u106 Z1753 106),(R Z5385 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2522,Z6548,Z2522,Z2522⟩⟩,⟨⟨(R Z162 u8 8),Z3881,Z7557,(R Z162 u8 8)⟩,⟨(R Z1015 u24 24),(R Z4947 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1924,(R Z5572 u87 87),Z1924,Z1924⟩,⟨(R Z2785 u86 86),(R Z6782 u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u1 Z421 1),Z4167,(R Z7767 u64 64),(R u1 Z421 1)⟩,⟨Z1358,(R Z5079 u84 84),Z1358,Z1358⟩,⟨(R u106 Z2186 106),Z5980,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3061 60),(R Z6944 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,(R Z4347 u86 86),Z565,Z565⟩,⟨(R u93 Z1484 93),(R Z5223 u87 87),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6300 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z7169 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R (R Z7488 u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z799 u8 8),Z4572,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1818,(R Z5437 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6604,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4062 u86 86),Z7614,(R u65 Z221 65)⟩,⟨Z1160,(R Z4973 u87 87),Z1160,Z1160⟩,⟨Z1969,Z5619,Z1969,Z1969⟩,⟨(R u120 Z2877 120),(R Z6805 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z488,(R Z4211 u96 96),(R Z7796 u64 64),Z488⟩,⟨Z1391,(R Z5105 u87 87),Z1391,Z1391⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7015 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z582,(R Z4387 u87 87),Z582,Z582⟩,⟨(R u29 Z1503 29),Z5253,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6344 u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3489,(R Z7305 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7520,(R u65 Z64 65)⟩,⟨Z901,Z4702,Z901,Z901⟩,⟨Z1834,(R Z5471 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4099,Z7699,(R u72 Z277 72)⟩,⟨Z1304,(R Z5002 u96 96),Z1304,Z1304⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨(R u60 Z2947 60),Z6840,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z513,(R (R Z4254 u84 84) u86 86),Z7825,Z513⟩,⟨Z1418,Z5133,Z1418,Z1418⟩,⟨(R u60 Z2250 60),Z6120,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z7082,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z611,Z4435,Z611,Z611⟩,⟨(R u29 Z1564 29),(R (R Z5314 u84 84) u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2460 u47 47) u64 64),Z6392,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨Z3540,(R Z7409 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,Z7539,(R u1 Z101 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4922 u86 86),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1857,(R Z5523 u87 87),Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R Z6716 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4138,(R Z7731 u64 64),(R u72 Z380 72)⟩,⟨Z1335,(R Z5058 u86 86),Z1335,Z1335⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6870,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z546,(R Z4306 u84 84),Z546,Z546⟩,⟨Z1442,Z5185,Z1442,Z1442⟩,⟨Z2286,Z6204,Z2286,Z2286⟩,⟨Z3355,(R Z7106 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z688,Z4490,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5350 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6500,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,(R (R Z7443 u64 64) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7470 u80 80),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z4536 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R Z5410 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3885,(R Z7563 u64 64),(R Z166 u8 8)⟩,⟨(R u29 Z1051 29),(R Z4954 u86 86),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1943,Z5588,Z1943,Z1943⟩,⟨(R u63 Z2805 63),(R Z6786 u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,Z7771,(R u65 Z447 65)⟩,⟨Z1368,(R (R Z5088 u86 86) u87 87),Z1368,Z1368⟩,⟨Z2191,Z5994,Z2191,Z2191⟩,⟨(R u60 Z3068 60),Z6951,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z569,(R Z4352 u86 86),Z569,Z569⟩,⟨(R u93 Z1488 93),(R Z5229 u87 87),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R Z6314 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z7204,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,Z7494,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4599,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R Z5444 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z4071,Z7619,Z244⟩,⟨(R Z1170 u24 24),(R Z4980 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1974,Z5641,Z1974,Z1974⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6812,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4218,(R Z7802 u64 64),(R u106 Z495 106)⟩,⟨Z1406,(R Z5113 u87 87),Z1406,Z1406⟩,⟨Z2225,Z6060,Z2225,Z2225⟩,⟨Z3195,(R Z7036 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z586,(R Z4401 u87 87),Z586,Z586⟩,⟨(R u29 Z1507 29),(R Z5263 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6352,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,Z7312,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,Z7524,(R u65 Z68 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4905 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1838,(R Z5494 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z6672 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4104,Z7705,(R u72 Z288 72)⟩,⟨Z1311,(R Z5010 u96 96),Z1311,Z1311⟩,⟨Z2041,(R Z5708 u96 96),Z2041,Z2041⟩,⟨(R u106 Z2978 106),Z6848,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z521,(R (R Z4270 u84 84) u96 96),(R Z7832 u64 64),Z521⟩,⟨(R u60 Z1422 60),(R Z5142 u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2261 60),Z6140,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,Z7087,Z3320,Z3320⟩⟩,⟨⟨(R Z616 u80 80),Z4450,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5322 u84 84) u86 86),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2472,Z6412,Z2472,Z2472⟩,⟨Z3566,(R Z7417 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7543,(R u65 Z115 65)⟩,⟨Z992,Z4927,Z992,Z992⟩,⟨Z1861,(R (R Z5532 u87 87) u96 96),Z1861,Z1861⟩,⟨Z2743,(R Z6733 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u72 Z386 72),Z4143,Z7735,(R u72 Z386 72)⟩,⟨Z1344,(R Z5062 u96 96),Z1344,Z1344⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5805,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3041,Z6874,Z3041,Z3041⟩⟩,⟨⟨Z551,(R Z4318 u86 86),Z551,Z551⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5203 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2301 45),Z6224,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩,⟨⟨Z695,Z4496,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R Z7447 u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7475 u80 80),(R u65 Z23 65)⟩,⟨Z781,Z4553,Z781,Z781⟩,⟨Z1799,(R (R Z5422 u86 86) u87 87),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6574,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,Z4050,(R Z7596 u64 64),Z176⟩,⟨Z1102,(R Z4960 u86 86),Z1102,Z1102⟩,⟨Z1948,(R Z5598 u96 96),Z1948,Z1948⟩,⟨(R u120 Z2867 120),Z6793,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z471,(R Z4190 u84 84),Z7778,Z471⟩,⟨Z1376,(R Z5092 u86 86),Z1376,Z1376⟩,⟨Z2204,Z6004,Z2204,Z2204⟩,⟨(R (R u60 Z3075 60) u64 64),Z6963,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z574,(R Z4370 u87 87),Z574,Z574⟩,⟨(R u93 Z1493 93),(R Z5236 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z6322 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7241,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7498,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4604,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R (R Z5454 u86 86) u96 96),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z264,(R Z4079 u96 96),Z7625,Z264⟩,⟨Z1254,Z4986,Z1254,Z1254⟩,⟨(R u39 Z1981 39),(R Z5657 u96 96),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6817 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z499,Z4231,Z7808,Z499⟩,⟨Z1410,Z5118,Z1410,Z1410⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z3208,(R Z7069 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z594,(R Z4414 u87 87),Z594,Z594⟩,⟨(R u93 Z1532 93),Z5272,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6368,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R Z7398 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z7531,Z87⟩,⟨Z936,Z4909,Z936,Z936⟩,⟨Z1848,(R (R Z5510 u87 87) u96 96),Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z4123,Z7712,Z314⟩,⟨Z1321,Z5019,Z1321,Z1321⟩,⟨(R u72 Z2069 72),(R Z5719 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u106 Z2992 106),Z6856,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z534,(R Z4276 u84 84),Z7840,Z534⟩,⟨(R u60 Z1426 60),Z5151,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2270 106),Z6160,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4464,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1627 u24 24),(R (R Z5331 u84 84) u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2483 u80 80),Z6426,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3589,(R (R Z7422 u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,Z7548,(R u65 Z125 65)⟩,⟨Z999,Z4935,Z999,Z999⟩,⟨Z1866,(R (R Z5540 u87 87) u96 96),Z1866,Z1866⟩,⟨(R Z2757 u56 56),Z6743,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4148 u96 96),Z7742,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1348,Z5068,Z1348,Z1348⟩,⟨(R u106 Z2173 106),Z5960,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6883 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4328 u86 86) u96 96),Z557,Z557⟩,⟨(R u29 Z1470 29),(R Z5210 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z6236 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,Z7147,Z3412,Z3412⟩⟩,⟨⟨(R Z720 u80 80),(R Z4514 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1731,(R (R Z5367 u84 84) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6532 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,(R Z7454 u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7481 u80 80),(R u65 Z27 65)⟩,⟨Z789,Z4567,Z789,Z789⟩,⟨(R Z1813 u103 103),(R Z5431 u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4055,Z7607,(R u72 Z185 72)⟩,⟨(R Z1117 u24 24),(R Z4967 u87 87),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1957,(R Z5606 u96 96),Z1957,Z1957⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6800,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4198 u87 87),Z7785,(R Z482 u42 42)⟩,⟨Z1383,(R Z5100 u86 86),Z1383,Z1383⟩,⟨(R Z2211 u47 47),Z6016,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7001,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z578,(R (R Z4379 u87 87) u96 96),Z578,Z578⟩,⟨(R u93 Z1499 93),Z5242,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6336 u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3467,Z7285,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7515,(R u1 Z44 1)⟩,⟨Z883,Z4676,Z883,Z883⟩,⟨Z1830,(R (R Z5462 u86 86) u96 96),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6645,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4086,Z7690,(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),Z4993,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1996 39),Z5666,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),Z6835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4236,(R Z7814 u64 64),(R u106 Z503 106)⟩,⟨Z1414,(R Z5127 u96 96),Z1414,Z1414⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7077 u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z601,(R Z4426 u96 96),Z601,Z601⟩,⟨(R u29 Z1554 29),Z5283,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6378,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3528,(R Z7405 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7535,(R u1 Z91 1)⟩,⟨Z962,Z4915,Z962,Z962⟩,⟨Z1852,(R Z5516 u87 87),Z1852,Z1852⟩,⟨(R Z2651 u56 56),(R Z6700 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4130 u86 86),(R Z7722 u64 64),(R Z321 u8 8)⟩,⟨Z1328,Z5042,Z1328,Z1328⟩,⟨(R u120 Z2073 120),(R Z5741 u96 96),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3002 60),Z6863,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z542,(R Z4291 u84 84),(R Z7848 u64 64),Z542⟩,⟨Z1430,Z5160,Z1430,Z1430⟩,⟨Z2277,Z6184,Z2277,Z2277⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨Z671,Z4474,Z671,Z671⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5341 u84 84) u96 96),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R Z2487 u80 80),Z6440,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3596,(R Z7437 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,Z7552,(R u65 Z129 65)⟩,⟨Z1009,(R (R Z4941 u84 84) u96 96),Z1009,Z1009⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5549 u87 87),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2763 120),Z6753,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4154,(R Z7753 u64 64),(R u1 Z408 1)⟩,⟨Z1354,(R Z5075 u84 84),Z1354,Z1354⟩,⟨(R u106 Z2182 106),(R Z5972 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3054 60),(R Z6900 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z561,(R Z4334 u86 86),Z561,Z561⟩,⟨(R u29 Z1475 29),(R Z5216 u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z729,(R Z4519 u96 96),Z729,Z729⟩,⟨(R Z1736 u42 42),(R Z5376 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2517 113),Z6540,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R Z7459 u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7466 u80 80),(R u1 Z12 1)⟩,⟨(R Z771 u80 80),(R Z4532 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u106 Z1755 106),(R Z5388 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3882,Z7559,(R Z163 u8 8)⟩,⟨Z1042,(R Z4950 u84 84),Z1042,Z1042⟩,⟨Z1936,(R Z5575 u87 87),Z1936,Z1936⟩,⟨Z2787,(R Z6783 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R Z7768 u64 64),(R u65 Z434 65)⟩,⟨Z1359,(R Z5082 u84 84),Z1359,Z1359⟩,⟨(R u106 Z2187 106),Z5988,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3062 60),(R (R Z6945 u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z566,(R Z4349 u86 86),Z566,Z566⟩,⟨(R u93 Z1485 93),(R (R Z5224 u87 87) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z6308 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,(R Z7191 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7490,(R u65 Z32 65)⟩,⟨(R Z801 u8 8),Z4583,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1819,(R Z5438 u86 86),Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4063 u86 86),Z7616,(R u65 Z226 65)⟩,⟨Z1165,(R Z4974 u87 87),Z1165,Z1165⟩,⟨Z1971,Z5620,Z1971,Z1971⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6807,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4212 u96 96),Z7797,(R u106 Z489 106)⟩,⟨Z1394,(R Z5106 u87 87),Z1394,Z1394⟩,⟨Z2220,Z6036,Z2220,Z2220⟩,⟨(R (R Z3181 u61 61) u64 64),Z7018,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z583,(R Z4388 u87 87),Z583,Z583⟩,⟨(R u29 Z1504 29),(R Z5258 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6346 u64 64) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3491,Z7309,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7521 u64 64),(R u65 Z65 65)⟩,⟨Z906,Z4703,Z906,Z906⟩,⟨Z1835,(R Z5475 u86 86),Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z4100,Z7702,Z282⟩,⟨Z1307,(R Z5003 u96 96),Z1307,Z1307⟩,⟨(R u39 Z2031 39),Z5693,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2953,Z6841,Z2953,Z2953⟩⟩,⟨⟨Z517,(R (R Z4258 u84 84) u87 87),Z7827,Z517⟩,⟨Z1419,Z5136,Z1419,Z1419⟩,⟨(R u60 Z2252 60),Z6128,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩,⟨⟨(R Z612 u80 80),Z4446,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5316 u84 84) u86 86) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,Z6396,Z2466,Z2466⟩,⟨Z3542,(R (R Z7410 u64 64) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,Z7540,(R u1 Z102 1)⟩,⟨(R Z986 u84 84),(R Z4923 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1858,(R Z5526 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4139,(R Z7732 u64 64),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1337,(R Z5059 u87 87),Z1337,Z1337⟩,⟨(R Z2107 u42 42),Z5777,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3007 60),Z6871,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z547,(R Z4307 u84 84),Z547,Z547⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5197 u84 84) u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R Z2293 u124 124),Z6208,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3357,Z7125,Z3357,Z3357⟩⟩,⟨⟨Z689,Z4491,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5352 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6504,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3617,(R Z7444 u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7472 u80 80),(R u65 Z20 65)⟩,⟨Z776,(R Z4546 u96 96),Z776,Z776⟩,⟨(R u39 Z1770 39),(R (R Z5418 u86 86) u87 87),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),(R Z6568 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3886,Z7582,(R Z167 u8 8)⟩,⟨(R u29 Z1057 29),(R (R Z4955 u86 86) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,Z5589,Z1945,Z1945⟩,⟨(R u39 Z2806 39),(R Z6787 u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z455,Z4182,Z7774,Z455⟩,⟨Z1369,(R Z5089 u86 86),Z1369,Z1369⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨(R u60 Z3072 60),Z6953,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z570,(R Z4362 u86 86),Z570,Z570⟩,⟨(R u93 Z1489 93),(R Z5230 u87 87),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z6316 u80 80),Z2329,Z2329⟩,⟨Z3456,Z7206,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7495,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R Z5448 u86 86),Z1823,Z1823⟩,⟨Z2575,Z6621,Z2575,Z2575⟩⟩,⟨⟨Z247,Z4072,Z7620,Z247⟩,⟨(R Z1171 u24 24),Z4981,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R u120 Z2883 120),Z6813,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z496,Z4219,Z7803,Z496⟩,⟨Z1407,Z5115,Z1407,Z1407⟩,⟨Z2235,Z6064,Z2235,Z2235⟩,⟨Z3205,Z7039,Z3205,Z3205⟩⟩,⟨⟨Z588,(R Z4402 u87 87),Z588,Z588⟩,⟨(R u29 Z1508 29),(R Z5266 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6360,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,Z7314,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7525,(R u65 Z69 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4906 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1845,(R Z5497 u86 86),Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4114,Z7706,Z291⟩,⟨Z1315,Z5012,Z1315,Z1315⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5711 u96 96),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u106 Z2982 106),Z6849,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z522,(R (R Z4272 u84 84) u96 96),Z7833,Z522⟩,⟨(R u60 Z1423 60),(R Z5143 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2262 60),Z6148,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,Z7088,Z3323,Z3323⟩⟩,⟨⟨(R Z617 u80 80),Z4451,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5328 u84 84) u87 87),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2473,Z6416,Z2473,Z2473⟩,⟨Z3572,(R Z7418 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,Z7544,(R u65 Z116 65)⟩,⟨Z993,Z4928,Z993,Z993⟩,⟨Z1862,(R (R Z5533 u87 87) u96 96),Z1862,Z1862⟩,⟨Z2752,Z6734,Z2752,Z2752⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4145 u96 96),Z7739,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1345,Z5063,Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z5809,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z6876,Z3045,Z3045⟩⟩,⟨⟨Z554,(R Z4322 u86 86),Z554,Z554⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5206 u84 84),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2306 45),Z6228,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3376,(R Z7144 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z696,Z4507,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R Z7451 u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7477 u80 80),(R u65 Z24 65)⟩,⟨Z783,Z4555,Z783,Z783⟩,⟨Z1800,(R (R Z5425 u86 86) u87 87),Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6576,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4051,Z7601,(R u72 Z178 72)⟩,⟨Z1114,(R Z4961 u86 86),Z1114,Z1114⟩,⟨Z1949,(R Z5599 u96 96),Z1949,Z1949⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6795,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z473,(R Z4194 u86 86),Z7780,Z473⟩,⟨Z1377,(R Z5093 u86 86),Z1377,Z1377⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨(R (R u60 Z3077 60) u64 64),Z6969,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z575,(R Z4375 u87 87),Z575,Z575⟩,⟨(R u93 Z1495 93),Z5237,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R Z6324 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,Z7246,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7500 u64 64),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4615,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R (R Z5455 u86 86) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6636,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,(R Z4080 u96 96),(R Z7626 u64 64),Z265⟩,⟨(R u29 Z1255 29),Z4989,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),(R Z5658 u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2887 120),Z6832,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4232,Z7810,(R u106 Z500 106)⟩,⟨Z1411,Z5121,Z1411,Z1411⟩,⟨Z2239,Z6076,Z2239,Z2239⟩,⟨Z3209,(R Z7073 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z595,(R Z4415 u87 87),Z595,Z595⟩,⟨(R u93 Z1533 93),Z5275,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6369,Z2435,Z2435⟩,⟨Z3508,(R Z7400 u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7532,Z88⟩,⟨Z941,(R Z4910 u96 96),Z941,Z941⟩,⟨Z1849,(R Z5511 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z6688 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4124,Z7714,(R u39 Z315 39)⟩,⟨Z1322,Z5023,Z1322,Z1322⟩,⟨(R u120 Z2070 120),(R Z5720 u96 96),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2994 u124 124),Z6857,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z536,(R Z4278 u84 84),Z7844,Z536⟩,⟨Z1427,Z5152,Z1427,Z1427⟩,⟨(R u106 Z2272 106),(R Z6168 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3331,Z7092,Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4469 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5335 u84 84) u87 87),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2484 u80 80),Z6428,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3591,(R Z7434 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,Z7549,(R u65 Z126 65)⟩,⟨Z1003,(R (R Z4938 u84 84) u87 87),Z1003,Z1003⟩,⟨Z1867,(R Z5542 u87 87),Z1867,Z1867⟩,⟨(R Z2758 u56 56),Z6744,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4150,(R Z7747 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1349,Z5071,Z1349,Z1349⟩,⟨(R u106 Z2176 106),Z5964,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3049 u124 124),(R Z6886 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z558,(R Z4330 u86 86),Z558,Z558⟩,⟨(R u29 Z1471 29),(R (R Z5211 u86 86) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6252,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R Z7151 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z721 u80 80),(R Z4515 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1733 u42 42),(R (R Z5368 u84 84) u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2514 113),Z6534,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R Z7455 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7484 u80 80),(R u65 Z28 65)⟩,⟨Z790,Z4568,Z790,Z790⟩,⟨(R Z1814 u103 103),(R (R Z5432 u86 86) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4056,Z7608,(R Z191 u84 84)⟩,⟨(R Z1118 u24 24),(R (R Z4968 u87 87) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1960,Z5608,Z1960,Z1960⟩,⟨(R u120 Z2874 120),Z6801,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z483 u42 42),Z4202,(R Z7786 u64 64),(R Z483 u42 42)⟩,⟨Z1384,(R Z5102 u87 87),Z1384,Z1384⟩,⟨(R Z2212 u47 47),Z6020,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7008 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,(R Z4382 u87 87),Z579,Z579⟩,⟨Z1500,Z5245,Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z6340 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3470,(R Z7292 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7516,(R u1 Z45 1)⟩,⟨Z894,Z4686,Z894,Z894⟩,⟨Z1831,(R Z5464 u86 86),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4087,Z7691,(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z4996,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5667,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4246,(R Z7817 u64 64),(R u106 Z504 106)⟩,⟨Z1415,Z5128,Z1415,Z1415⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7078 u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,(R Z4427 u96 96),Z605,Z605⟩,⟨(R u29 Z1555 29),Z5301,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u47 47),Z6380,(R Z2457 u47 47),(R Z2457 u47 47)⟩,⟨Z3530,(R Z7406 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,Z7536,(R u1 Z92 1)⟩,⟨Z982,Z4916,Z982,Z982⟩,⟨Z1853,(R Z5519 u87 87),Z1853,Z1853⟩,⟨(R u120 Z2660 120),Z6704,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4131 u86 86),Z7725,(R u72 Z328 72)⟩,⟨Z1329,Z5045,Z1329,Z1329⟩,⟨(R u72 Z2074 72),(R Z5745 u96 96),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3003 60),Z6865,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z543,(R Z4294 u84 84),Z543,Z543⟩,⟨(R u60 Z1431 60),Z5163,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2279 106),Z6192,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨Z682,Z4475,Z682,Z682⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5342 u84 84),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z6444,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3613,(R Z7438 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7553,(R u65 Z130 65)⟩,⟨(R Z1010 u24 24),(R Z4942 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5553 u87 87),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2771 120),Z6757,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4155,Z7757,(R u1 Z414 1)⟩,⟨Z1355,(R Z5076 u84 84),Z1355,Z1355⟩,⟨(R u106 Z2183 106),Z5974,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3055 60),(R Z6937 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z562,(R Z4335 u86 86),Z562,Z562⟩,⟨(R u29 Z1477 29),(R Z5217 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6280,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,(R Z7162 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z747 u47 47),(R Z4520 u96 96),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1737 u42 42),(R Z5377 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2518 113),Z6541,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3647,(R (R Z7460 u64 64) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35363 ok35363)

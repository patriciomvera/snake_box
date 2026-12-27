import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 7969732108252646506510) (lf 57349)) (node (lf 55528357437477) (lf 1135001675037114412) (lf 55528357437477) (lf 55528357437477)) (node (lf 1466539) (lf 900806791993557022) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130511268005314572) (lf 1810643) (lf 1810643))) (node (node (lf 40134926082057) (lf 3375401) (lf 118760544075846) (lf 40134926082057)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512800755778) (lf 783720898263105580) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925349) (lf 14496235547) (lf 1925349) (lf 1925349))) (node (node (lf 1712269) (lf 3490145) (lf 8707908129171172032550) (lf 1712269)) (node (lf 1974445) (lf 9298023787849274884120) (lf 1974445) (lf 1974445)) (node (lf 8560226109437932765320) (lf 9298239972726016966702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 1130534360702631992) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13745439023113) (lf 819740898585133084) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 7896071240443822080028) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564237461) (lf 963880277192048712) (lf 14564237461) (lf 14564237461)) (node (lf 16175177937) (lf 107761266884616) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335443) (lf 3416479) (lf 108861718052886) (lf 1335443)) (node (lf 30239724199943) (lf 11677491246) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107741) (lf 9298167906335885885470) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717))) (node (node (lf 1006739467) (lf 3391803) (lf 130857453863016) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 5829873772398985314328) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 864785691555921964) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 16510050422) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876947) (lf 3342703) (lf 8781713129760258621496) (lf 10268876947)) (node (lf 8929043885775664726162) (lf 6641539521041959993372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415751) (lf 1080962874132234292) (lf 14027415751) (lf 14027415751)) (node (lf 62129722466349) (lf 1130522267014070342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307280507029) (lf 774708756708950046) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558553) (lf 8855401011470265925660) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 1080987063388209228) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549875) (lf 1153012773199069192) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 118758262374436) (lf 11074084997)) (node (lf 57727112241189) (lf 963875879145463872) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 7084360464600666636328) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 1130531059751780372) (lf 1843423) (lf 1843423))) (node (node (lf 11610988683) (lf 3342661) (lf 1153012775078117412) (lf 11610988683)) (node (lf 25841409253391) (lf 8855148807692109463576) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1130533259848810532) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044108140563) (lf 3391869) (lf 1153051260133146692) (lf 17044108140563)) (node (lf 134702859493557) (lf 8264898035527627112476) (lf 134702859493557) (lf 134702859493557)) (node (lf 1071978771065127054) (lf 7896107283534492270646) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 1130533263338471512) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 819747502097350696) (lf 1302683) (lf 1302683)) (node (lf 101717107974313) (lf 92369580261406) (lf 101717107974313) (lf 101717107974313)) (node (lf 1777753) (lf 1130481580922486792) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 1153035862943596552) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 114361557975096) (lf 4764852231)) (node (lf 15637749927) (lf 1135017070347386952) (lf 15637749927) (lf 15637749927)) (node (lf 141300197744825) (lf 9298059825442386935848) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 1130538756467507222) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1171591) (lf 3342673) (lf 8560262117887677497380) (lf 1171591)) (node (lf 131404458746023) (lf 8855220865286147522584) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614601) (lf 864786791067549742) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1130534359494672422) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171548823) (lf 83567984533528) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 7379481341585722294300) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843409) (lf 9298059838636526469184) (lf 1843409) (lf 1843409)) (node (lf 1657386792662138960) (lf 1130537662861443182) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 855771350710796430) (lf 783720904101576748) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 810734799445983262) (lf 1007677) (lf 1007677)) (node (lf 119311441666201) (lf 1130522262853320712) (lf 119311441666201) (lf 119311441666201)) (node (lf 1024123) (lf 129751768203276) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1106053) (lf 141304157438144) (lf 82473304375316) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 11543273516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056347) (lf 9298059819944828796958) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130522263121756172) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869319544422404) (lf 3440941) (lf 17181491270) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 14362001475) (lf 11611234443) (lf 11611234443)) (node (lf 11953940561512599404548) (lf 6715425585324827770924) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 15570526312) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3195235) (lf 9076680890955053170744) (lf 1543675923)) (node (lf 1974465) (lf 8855337958876459368472) (lf 1974465) (lf 1974465)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 1130512371275055172) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 48929945346057) (lf 900827138327379996) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 105563585773596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443285653) (lf 8265105225299742343240) (lf 16443285653) (lf 16443285653)) (node (lf 17248952529) (lf 130851011411976) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 872488965) (lf 3547567) (lf 135249997512726) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 963869282075697204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980123837) (lf 138549069316126) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 140754333843470) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476770955) (lf 3375425) (lf 135255768875116) (lf 11476770955)) (node (lf 11611234445) (lf 7379400274593406222360) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 9298023798844391161900) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 2097307) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657349) (lf 3482023) (lf 7674737355146901635140) (lf 86321931657349)) (node (lf 64324987412517) (lf 7895918118056491204636) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040845521) (lf 9298167918430513791028) (lf 16040845521) (lf 16040845521)) (node (lf 132507057873069) (lf 1130534361642156102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094446217) (lf 900806791724818462) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 9298167905236374257692) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 16912449612) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 7305793433487435923464) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 134151425392676) (lf 13221601413)) (node (lf 31338833158153) (lf 1080971125838446656) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292335) (lf 819747496258879528) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 1130538756333289492) (lf 1826975) (lf 1826975))) (node (node (lf 11611119757) (lf 3260743) (lf 8707691955289546227748) (lf 11611119757)) (node (lf 11142328850567594852390) (lf 7084306412609045069848) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259970569) (lf 123156845821996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1130538757407031332) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447000599) (lf 3506557) (lf 8560262136579375169606) (lf 47832447000599)) (node (lf 103915996881045) (lf 6420241642551826022428) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418185) (lf 1008906378532192310) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 1130538760896692312) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10478020865789331144716) (lf 900827139132686376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703129) (lf 7084324430306089467934) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401673) (lf 10402988040) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 1153049057083326472) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 130854232637496) (lf 9597689991)) (node (lf 12416524453) (lf 117660831105100) (lf 12416524453) (lf 12416524453)) (node (lf 17248559293) (lf 1134999473396219944) (lf 17248559293) (lf 17248559293)) (node (lf 141302345441489) (lf 16845684774) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671480971) (lf 3490135) (lf 1153049058962374692) (lf 10671480971)) (node (lf 12953444525) (lf 7084360455804573614104) (lf 12953444525) (lf 12953444525)) (node (lf 119311039013061) (lf 105564793733166) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 140754334040102) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 1008913529116033048) (lf 100615985488019) (lf 100615985488019)) (node (lf 65425170161703) (lf 9297942725255005323292) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948553) (lf 1080969471202000960) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 140754334679156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1335331) (lf 900814488306475052) (lf 1335331) (lf 1335331)) (node (lf 1007679) (lf 98966650126366) (lf 1007679) (lf 1007679)) (node (lf 123709622395033) (lf 1130534357481406472) (lf 123709622395033) (lf 123709622395033)) (node (lf 2072701) (lf 6789140486433576091660) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 118757188632596) (lf 1597573)) (node (lf 125906229502117) (lf 864786796906020910) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 1080950779504328734) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130537656284774412) (lf 1728715) (lf 1728715))) (node (node (lf 11342520455) (lf 3457327) (lf 130855843250256) (lf 11342520455)) (node (lf 24741897609229) (lf 15033983072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 3211625) (lf 8781587028970692018232) (lf 1220629)) (node (lf 3557187603) (lf 10201169944) (lf 3557187603) (lf 3557187603)) (node (lf 44535388872717) (lf 7896071253637961613364) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1044942876092203076) (lf 15906726091) (lf 15906726091))) (node (node (lf 48932092846101) (lf 1008895937198424092) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 8855337961075482624028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070428668052) (lf 9298167929425630068808) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852679219) (lf 6789140484234552836104) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 9076626829067826954262) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 864791194952532022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 774711499985092648) (lf 12684992669) (lf 12684992669)) (node (lf 2072797) (lf 1130493676355878932) (lf 2072797) (lf 2072797))) (node (node (lf 1155085) (lf 3506497) (lf 17181818990) (lf 1155085)) (node (lf 11611185293) (lf 9297861658262689251352) (lf 11611185293) (lf 11611185293)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268876933) (lf 3408249) (lf 1153030369411907652) (lf 10268876933)) (node (lf 64324987297813) (lf 86871887822876) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040681615) (lf 138550545711156) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 1130522267685158992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 828746454143238280) (lf 1008893184392585246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 138548935098396) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415255) (lf 131955757547606) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1153029265873731592) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 114360350015526) (lf 7231862348606289805445)) (node (lf 10920724715757726105608) (lf 12885426211) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581121) (lf 864783492532666408) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25840603750411) (lf 3539273) (lf 7969876235535350530084) (lf 25840603750411)) (node (lf 16040452267) (lf 6420241640352802766872) (lf 16040452267) (lf 16040452267)) (node (lf 57730333745161) (lf 8264952088618760306734) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1130504672680280102) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447049751) (lf 878287699444989976) (lf 8560262142076933308496) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 774704902915325980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513262256791060552) (lf 9298167919530025418806) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1080995317913796782) (lf 1130537662458789992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 990878240020267148) (lf 1008913530189774888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495992472) (lf 8855211861385427648542) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 747682759421771784) (lf 6510288921) (lf 6510288921)) (node (lf 7852466233) (lf 82472767504396) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 114362363281476) (lf 10134610055)) (node (lf 128105521160357) (lf 131954482479180) (lf 128105521160357) (lf 128105521160357)) (node (lf 581699) (lf 8855446054063609479208) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 13154607172) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722761) (lf 3391835) (lf 8560118003799113007142) (lf 9597722761)) (node (lf 1433769) (lf 98966247473176) (lf 1433769) (lf 1433769)) (node (lf 119310502109321) (lf 1008901980485681198) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274537) (lf 1130517868027969592) (lf 7047274537) (lf 7047274537))) (node (node (lf 118209782210711) (lf 10201096216) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 8855247889082935050268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 9298122889031309770816) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 8559928836122088685576) (lf 16175194345) (lf 16175194345))) (node (node (lf 417827) (lf 963864884029186092) (lf 417827) (lf 417827)) (node (lf 1548467) (lf 8855256897381701435422) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1130538755527983112) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 91268994875406) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 90170020102166) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 8855401012569777553438) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 738675560569667598) (lf 1663131) (lf 1663131))) (node (node (lf 13490266249) (lf 3408183) (lf 129756868477016) (lf 13490266249)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 7084369473998944649260) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 16846274670) (lf 1990819) (lf 1990819))) (node (node (lf 29139004465157) (lf 3309933) (lf 1153040264211398712) (lf 29139004465157)) (node (lf 12282405043) (lf 131951596797976) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 7896107282434980642868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 1130537660042870852) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10330573028832560988168) (lf 10940022812) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 1008892084881031196) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254343) (lf 138551887888456) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566579) (lf 6789149491433807593480) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 101166076067876) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 94569274638376) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1130511268542185492) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932933) (lf 3195205) (lf 6789149506826970382372) (lf 42333143932933)) (node (lf 130304812884133) (lf 7084261376612771282968) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745223) (lf 1008900880974053420) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 891802896575283236) (lf 16443613413) (lf 16443613413))) (node (node (lf 12147990677) (lf 3539321) (lf 1153035866970128452) (lf 12147990677)) (node (lf 101716973740197) (lf 6715371533333206204444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065159878) (lf 8855301946572114755638) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080994218402152620) (lf 1130538760359821392) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 972878684850651272) (lf 13087522846) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543145) (lf 756691603917439006) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571222) (lf 138553498501216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928128694) (lf 1153030365385375752) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 135251071254566) (lf 2617319431)) (node (lf 101716168335525) (lf 109956263641123) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028284) (lf 900812289551695912) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1130517865746268182) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10671480971) (lf 3490125) (lf 8560181053094384680996) (lf 10671480971)) (node (lf 12819226767) (lf 9297933715856727310360) (lf 12819226767) (lf 12819226767)) (node (lf 128106595147973) (lf 7379517380278345973806) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1044926383417786406) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 878300893584719896) (lf 1153051260938453072) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 9297933718055750565916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 900825483691229248) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 1130534364192292972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 1134999473396146216) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 8264925058224903012382) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 1130511267736879112) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862694456) (lf 101164465455116) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 130855037943876) (lf 13355901063)) (node (lf 15637749897) (lf 622627) (lf 15637749897) (lf 15637749897)) (node (lf 1630403) (lf 131952670539816) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 13288562758) (lf 827427) (lf 827427))) (node (node (lf 14026924169) (lf 3375457) (lf 1153029267886997542) (lf 14026924169)) (node (lf 1417385) (lf 100065759117336) (lf 1417385) (lf 1417385)) (node (lf 128107132035209) (lf 8265105211006091182126) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 1044936279022436408) (lf 7047028777) (lf 7047028777))) (node (node (lf 7896026202252887867526) (lf 878288799225069596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 819740899189112860) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443400389) (lf 123158187999296) (lf 16443400389) (lf 16443400389)) (node (lf 132507057856721) (lf 7305586267904576503816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1466531) (lf 1080958476085461027) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 864777994974527518) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 10403020812) (lf 1007711) (lf 1007711)) (node (lf 9445872513899808129212) (lf 130851414065166) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155653) (lf 141303419248833) (lf 8560027918612425900046) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1135001672419401772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1466523) (lf 7896107270340352737310) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1130512367516958732) (lf 1810635) (lf 1810635))) (node (node (lf 9740061028098481635332) (lf 3457321) (lf 127556637229126) (lf 9740061028098481635332)) (node (lf 7181017131) (lf 1080981565829988419) (lf 7181017131) (lf 7181017131)) (node (lf 11953832472922519257092) (lf 8264925065921484406828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990885) (lf 14496784472) (lf 1990885) (lf 1990885))) (node (node (lf 1712265) (lf 3514795) (lf 1153049059096592422) (lf 1712265)) (node (lf 1581225) (lf 105563317338136) (lf 1581225) (lf 1581225)) (node (lf 8560262138234951729288) (lf 131953073193006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461608) (lf 1130537659237564472) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 31337759301653) (lf 864780749122306076) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443449493) (lf 1008916274136842312) (lf 16443449493) (lf 16443449493)) (node (lf 141303419314385) (lf 108860778528776) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1597587) (lf 3449251) (lf 114359276273686) (lf 1597587)) (node (lf 56628540203047) (lf 819754099167117364) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 123155906297886) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 1044920335231418382) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885787659) (lf 3473723) (lf 135255500439656) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 6420169582758764707864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430036103) (lf 7896071249239915102252) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 16509788278) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626131) (lf 3375473) (lf 1153051259327840312) (lf 99516339626131)) (node (lf 1482805) (lf 7084261378811794538524) (lf 1482805) (lf 1482805)) (node (lf 14027415695) (lf 1135006070465986612) (lf 14027415695) (lf 14027415695)) (node (lf 68726792233005) (lf 1044943975603830854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462601) (lf 774706001822973982) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 9298122869240100470812) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 1135030259721961548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 8560117987306438590472) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 127554355527716) (lf 13221568645)) (node (lf 31338833174537) (lf 1008911880586788928) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 8264952085320225423400) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1130533258775068692) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3162439) (lf 7305739405685070168100) (lf 95118293049483)) (node (lf 61027123585063) (lf 9297870665461944008728) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 117659287601196) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830433718291) (lf 3416479) (lf 7969930297422576746566) (lf 47830433718291)) (node (lf 101716973625493) (lf 8855193845887406506012) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978770662473870) (lf 8265042165009354391606) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856929839) (lf 1071975468972752984) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269907) (lf 864783498371137576) (lf 1269907) (lf 1269907)) (node (lf 101717107974297) (lf 6420241643651337650206) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913369) (lf 8560262102494514708488) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 118759604551736) (lf 2617434119)) (node (lf 101716168335497) (lf 13422362691) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559295) (lf 109962437656616) (lf 17248559295) (lf 17248559295)) (node (lf 123709890961617) (lf 11007123492) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11745353871) (lf 3359063) (lf 9076770951952484466724) (lf 11745353871)) (node (lf 131403384938639) (lf 9297942723055982067736) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906183) (lf 7896071250339426730030) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 1130537658029604902) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 107212584878104) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 783712102170083356) (lf 65424767508503) (lf 65424767508503)) (node (lf 1974481) (lf 109964048269376) (lf 1974481) (lf 1974481)) (node (lf 1657386792527921232) (lf 1108016360619688046) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 999886538786652302) (lf 810742494416699427) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 15101272265) (lf 1044920334828765192) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 130851279847436) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 1157563658807279808) (lf 90169885884436) (lf 1138821)) (node (lf 99517413531813) (lf 13087637548) (lf 99517413531813) (lf 99517413531813)) (node (lf 9224227824150015983770) (lf 109961766567966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1044920335097200652) (lf 1827019) (lf 1827019))) (node (node (lf 9740205152083657170950) (lf 3457325) (lf 118761215164496) (lf 9740205152083657170950)) (node (lf 11745452171) (lf 14362894422) (lf 11745452171) (lf 11745452171)) (node (lf 13490495621) (lf 7084360466799689891884) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 15570264168) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3309923) (lf 9076689898154307928120) (lf 10134659219)) (node (lf 1080969475363537064) (lf 109961363914776) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1925323) (lf 8264961099116549947444) (lf 1925323) (lf 1925323)) (node (lf 1080992018976014504) (lf 1130517868833275972) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 48932092846103) (lf 89620667269148) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 900805692481929244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269854691524) (lf 8855401035659521736776) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9445818464107210014928) (lf 135249057988616) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 17181098006) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1135006070465912884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058221) (lf 6715389554328785485864) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 9932333076) (lf 1843421) (lf 1843421))) (node (node (lf 13624254603) (lf 3408193) (lf 17181802604) (lf 13624254603)) (node (lf 15906218155) (lf 702645109854011416) (lf 15906218155) (lf 15906218155)) (node (lf 44535120453701) (lf 105564659515436) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 2097275) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339658901) (lf 3277173) (lf 7969885260326791331908) (lf 99516339658901)) (node (lf 31339638464533) (lf 8264852999531353325596) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988943) (lf 123157382692916) (lf 14966988943) (lf 14966988943)) (node (lf 139104127639725) (lf 1130537660177088582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119307280490633) (lf 900806791725080606) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 123155772080156) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881991) (lf 9298167937122211463254) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 7674728314962298044424) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074183301) (lf 3211543) (lf 135250937036836) (lf 11074183301)) (node (lf 57728185999397) (lf 1135012667535654947) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292319) (lf 8264961092519480180776) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 140754333892628) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3293511) (lf 9076626836764408348708) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 7379454317788934766616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333810761) (lf 9298239971626505338924) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 140748495478820) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650327059) (lf 3539325) (lf 1153040265150922822) (lf 30238650327059)) (node (lf 134702859460773) (lf 6641602571436743295004) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192781) (lf 12214435894) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 1130533264412213352) (lf 16175194347) (lf 16175194347))) (node (node (lf 10478164998020038606868) (lf 92369916100648) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101716973658265) (lf 7379472335485979164702) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973401625) (lf 16845438984) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 1153051256106614792) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 135252279214136) (lf 10134560903)) (node (lf 11342749833) (lf 123156241842252) (lf 11342749833) (lf 11342749833)) (node (lf 17248559289) (lf 11274911784) (lf 17248559289) (lf 17248559289)) (node (lf 9445746397716005191888) (lf 12349300792) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11745222795) (lf 3539287) (lf 1153051257985663012) (lf 11745222795)) (node (lf 1433773) (lf 7379508360984463310872) (lf 1433773) (lf 1433773)) (node (lf 128107132035269) (lf 900815588086579246) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 882806692436803640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532435) (lf 1080971123154092056) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 95667980976156) (lf 65424633159703) (lf 65424633159703)) (node (lf 16175079633) (lf 1135012667535753280) (lf 16175079633) (lf 16175079633)) (node (lf 16175194349) (lf 140754334695542) (lf 16175194349) (lf 16175194349))) (node (node (lf 303139) (lf 900827139401121836) (lf 303139) (lf 303139)) (node (lf 417835) (lf 7084369466302363254814) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 1098963530357309448) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347548) (lf 1153012773467504652) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 135249863294996) (lf 1138823)) (node (lf 6641602578041397330052) (lf 900815587818102830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 1134993975838081054) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1130538755796418572) (lf 2056403) (lf 2056403))) (node (node (lf 10268778629) (lf 3391797) (lf 135253889826896) (lf 10268778629)) (node (lf 59926403964965) (lf 1135039058432458864) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027664485213765386246) (lf 8855247897879028072492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 15972810779) (lf 1925315) (lf 1925315))) (node (node (lf 15944596496403) (lf 3309929) (lf 9076734934150581715000) (lf 15944596496403)) (node (lf 3691405331) (lf 8265105198911463276568) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162573) (lf 8265006135112823734324) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059))) (node (node (lf 48932092846089) (lf 1080953531236483100) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 9298059818845317169180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269451923604) (lf 123158724870216) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 1153049058022850582) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 864791188510081078) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980091053) (lf 8264916056523206393896) (lf 16980091053) (lf 16980091053)) (node (lf 1810589) (lf 1130494775867523092) (lf 1810589) (lf 1810589))) (node (node (lf 24740957888523) (lf 3522881) (lf 135256305746036) (lf 24740957888523)) (node (lf 15906218149) (lf 85772107743256) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852103) (lf 9298059827641410191404) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 12147957909) (lf 3424633) (lf 7969930296323065118788) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 6346436651858344083484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966907023) (lf 7379562420672666271798) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590573) (lf 1130531063778312272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972861642219094152) (lf 1134993975838007326) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639465) (lf 6715371534432717832222) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 7674737322161552801800) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3490073) (lf 127554489745446) (lf 1105927)) (node (lf 10920940896786378440740) (lf 12886237248) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1441187619047702584) (lf 8265006128515753967656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1130504671606538262) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25840603750407) (lf 3375437) (lf 8560172045895129923620) (lf 25840603750407)) (node (lf 12819226791) (lf 6641602569237720039448) (lf 12819226791) (lf 12819226791)) (node (lf 99135754527527676485877828) (lf 8855247898978539700270) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631))) (node (node (lf 84022336846697872777953286) (lf 711652308504789016) (lf 1153040265822011472) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 7895981168451274506268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513271052884082760) (lf 123157516910646) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 1108013062084804712) (lf 1974385) (lf 1974385))) (node (node (lf 990895282651873428) (lf 1080956280485314600) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 833265998702641304) (lf 94568603549726) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973286937) (lf 1130494775062216712) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 9076473701182937939980) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 118760409858116) (lf 11208351879)) (node (lf 128104447385737) (lf 138549404860492) (lf 128104447385737) (lf 128104447385737)) (node (lf 614467) (lf 9298167911833444024360) (lf 614467) (lf 614467)) (node (lf 1153045214564909264) (lf 13154345028) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1171597) (lf 3490139) (lf 8707691956389057855526) (lf 1171597)) (node (lf 16174669993) (lf 7084369463003828371480) (lf 16174669993) (lf 16174669993)) (node (lf 128106595131529) (lf 1080959575597350958) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 972878684984377400) (lf 7584161865) (lf 7584161865))) (node (node (lf 118209782145159) (lf 13087473688) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407757334) (lf 9297969746852769595420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 117660629778496) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 81372987424776) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1351843) (lf 1008900885470511148) (lf 1351843) (lf 1351843)) (node (lf 1548459) (lf 9297978755151535980574) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 140754333794312) (lf 1007709) (lf 1007709)) (node (lf 141304224719085) (lf 101164599672846) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 91269531746326) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1080959575597105187) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 9298122870339612098590) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130493675953225742) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261243017) (lf 3424567) (lf 135254426697816) (lf 110512261243017)) (node (lf 11068316684945203691532) (lf 16107724912) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503794375) (lf 8855256905078282829868) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 16375832692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182836929063844724740) (lf 3162479) (lf 8707908139066776682552) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 138548666662936) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 109963242962996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 1130538759554515012) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10330573028832560971784) (lf 10469531676) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 1080949679992700956) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106488855) (lf 1008923970718318668) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 7305658325498614562824) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 107763145932836) (lf 4630814725)) (node (lf 1384489) (lf 12214362166) (lf 1384489) (lf 1384489)) (node (lf 4362592303) (lf 7084333443002902364200) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1130512368053829652) (lf 6510338079) (lf 6510338079))) (node (node (lf 42334217805837) (lf 3227973) (lf 7969741127546529169444) (lf 42334217805837)) (node (lf 130303739076749) (lf 7379409281792660979736) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 1135001672419475500) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1130512369127571492) (lf 15906676933) (lf 15906676933))) (node (node (lf 12147925125) (lf 3187075) (lf 8560262135479863541828) (lf 12147925125)) (node (lf 99517816152213) (lf 7084306414808068325404) (lf 99517816152213) (lf 99517816152213)) (node (lf 999913480043151502) (lf 9298023804341949300790) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1135039063399415980) (lf 140754334384208) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 237595) (lf 774711505823563816) (lf 237595) (lf 237595)) (node (lf 4362543129) (lf 8264898036627138740254) (lf 4362543129) (lf 4362543129)) (node (lf 9076770979996205891734) (lf 138554572243056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 7969930263337716285448) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 17181229094) (lf 4764803079)) (node (lf 128104447402149) (lf 109964249628744) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028280) (lf 7896107275837910876200) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 1044920335768289302) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11745222795) (lf 3178833) (lf 9002902910864219226148) (lf 11745222795)) (node (lf 16040583343) (lf 94568200896536) (lf 16040583343) (lf 16040583343)) (node (lf 110514274869385) (lf 819750794793762862) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1130531060959739942) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 878307490654584856) (lf 1153049062452035672) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 7896107289032050409536) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 1130537662727225452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960965571011592206) (lf 1135014319756378152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499763) (lf 8855220868584682405918) (lf 499763) (lf 499763)) (node (lf 14564384921) (lf 1130512367248523272) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338057388088) (lf 107761535320076) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 135253084520516) (lf 13356032135)) (node (lf 128105521160329) (lf 1335372) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 138549740404776) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 16845946950) (lf 843843) (lf 843843))) (node (node (lf 1712271) (lf 3408225) (lf 8707800042780114944038) (lf 1712271)) (node (lf 16174653609) (lf 864774696439644184) (lf 16174653609) (lf 16174653609)) (node (lf 128107668906121) (lf 117659421818926) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 1130531062167699512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7896026205551489900678) (lf 756694358065217564) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 9297978754052024352796) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836805) (lf 9298239982621621616704) (lf 14832836805) (lf 14832836805)) (node (lf 16175177961) (lf 90169080578056) (lf 16175177961) (lf 16175177961))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 16845471756) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 135249460641806) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155659) (lf 141304157569248) (lf 8560117990604973473806) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056371) (lf 8265042151815214858270) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1130517865075179532) (lf 2056413) (lf 2056413))) (node (node (lf 9740205143286557491204) (lf 3375405) (lf 130855172161606) (lf 9740205143286557491204)) (node (lf 7181033515) (lf 1135024762163740707) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 8855220876281263800364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 14496522328) (lf 1876163) (lf 1876163))) (node (node (lf 114358739894408) (lf 3539297) (lf 1153051258119880742) (lf 114358739894408)) (node (lf 16174817449) (lf 900803493458673688) (lf 16174817449) (lf 16174817449)) (node (lf 8560262142083443769480) (lf 138550143057966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 1130538758749208632) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 48929945346069) (lf 878307490923020316) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 8855301932278463594524) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443482309) (lf 1080973869248512072) (lf 16443482309) (lf 16443482309)) (node (lf 17248952553) (lf 118756383326216) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 118757322850326) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 864790095440904244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 9298239963929923944478) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 1130533258372415502) (lf 8389369933) (lf 8389369933))) (node (node (lf 5033287691) (lf 3506491) (lf 17181769832) (lf 5033287691)) (node (lf 11068532865973856010252) (lf 6641530511643681980440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15503777927) (lf 8265006130714777223212) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 16846340214) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537312403) (lf 3408241) (lf 1153055657374416952) (lf 10537312403)) (node (lf 31339638579237) (lf 7379409283991684235292) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730823) (lf 12080218164) (lf 16040730823) (lf 16040730823)) (node (lf 110016824881924623630630988) (lf 1130531063107223622) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 119307280507017) (lf 783715955963707422) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 117658213859356) (lf 31339772715033) (lf 31339772715033)) (node (lf 103366625961301253300994070) (lf 15033172044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 8707691939896383438856) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 129753378816036) (lf 10000375941)) (node (lf 57728185999399) (lf 1080969471201902627) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 98967321215016) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 1130534358286712852) (lf 1827031) (lf 1827031))) (node (node (lf 10537246853) (lf 3211591) (lf 7969822192339821985828) (lf 10537246853)) (node (lf 61026049777679) (lf 86871619387416) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745221) (lf 8855446056262632734764) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455))) (node (node (lf 30238650343447) (lf 3441021) (lf 8560226107782356140102) (lf 30238650343447)) (node (lf 134702591025317) (lf 9297915703657241051164) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 109963377180726) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 1130534362850115672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 900812295390167080) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 6641602572536254922782) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288983) (lf 698140414741495816) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 1153040260990173192) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 127555697705016) (lf 4764917767)) (node (lf 128105521160359) (lf 13423370312) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953559225) (lf 1008898681950797864) (lf 12953559225) (lf 12953559225)) (node (lf 141302345474265) (lf 16845668388) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1302671) (lf 3408215) (lf 1153040262869221412) (lf 1302671)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125705) (lf 8265006131814288850990) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879239) (lf 963853888912908312) (lf 118207768879239) (lf 118207768879239)) (node (lf 30239992635415) (lf 8264925057125391384604) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353737) (lf 963875879145537600) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 1130538762373087342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552459926) (lf 810742501865848876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516139) (lf 8855247890182446678046) (lf 516139) (lf 516139)) (node (lf 15101272217) (lf 1130531058946473992) (lf 15101272217) (lf 15101272217)) (node (lf 2056435) (lf 135249326424076) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 141303352131776) (lf 101165002326036) (lf 1204357)) (node (lf 99517145063557) (lf 819750800632234030) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548349) (lf 963857187447865374) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130531059214909452) (lf 2056415) (lf 2056415))) (node (node (lf 9740205152083657170948) (lf 3506477) (lf 127557308317776) (lf 9740205152083657170948)) (node (lf 8633859947400709554314) (lf 1135030259721961539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907571875973) (lf 810742496027377708) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547))) (node (node (lf 14161191059) (lf 3342691) (lf 8560226100085774745656) (lf 14161191059)) (node (lf 1466419) (lf 963853888912982040) (lf 1466419) (lf 1466419)) (node (lf 1663115) (lf 100067638165556) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 972885282054144068) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759285257) (lf 107212853313564) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 7896107269240841109532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990910679371776148) (lf 117661166649416) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1990771) (lf 17180983304) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 9076536757075279380502) (lf 2483101701)) (node (lf 100617059377319) (lf 12080144436) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058205) (lf 7084324435803647606824) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 10403086356) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624270987) (lf 3440961) (lf 134156391448686) (lf 13624270987)) (node (lf 130303739125925) (lf 7895909108658213191704) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964805) (lf 900814488574951468) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564517) (lf 2097403) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537345173) (lf 3252619) (lf 8560181070686570725444) (lf 10537345173)) (node (lf 64325255864357) (lf 8855148809891132719132) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730767) (lf 9298239976024551850036) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091621) (lf 1130538759688732742) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 119309428007061) (lf 86866519416862) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 9298239962830412316700) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 7969876220142187741192) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 17181212708) (lf 13221666949)) (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819226783) (lf 8855256902879259574312) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 16845553686) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 774704907278172292) (lf 3342663) (lf 1153022670682914852) (lf 774704907278172292)) (node (lf 11745452199) (lf 8264898033328603856920) (lf 11745452199) (lf 11745452199)) (node (lf 48933703852041) (lf 131952938975276) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 140748495216676) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830836371475) (lf 3383707) (lf 1153049061244076102) (lf 47830836371475)) (node (lf 134702859460757) (lf 6715389547731715719196) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192777) (lf 8265105215404137693238) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1071984265065775208) (lf 16175194343) (lf 16175194343))) (node (node (lf 10478164998020038606860) (lf 107213658619944) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7084382990303170461848) (lf 774706002426953758) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510288969) (lf 738675560167014408) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 1153056753664835592) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 17181376568) (lf 11208302727)) (node (lf 15637749925) (lf 123151745384515) (lf 15637749925) (lf 15637749925)) (node (lf 1153027620231151800) (lf 8265105207707556298792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714764496) (lf 16845832248) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480967) (lf 3277145) (lf 1153052357497307172) (lf 10671480967)) (node (lf 16174669997) (lf 810731500911099928) (lf 16174669997) (lf 16174669997)) (node (lf 114912455598217) (lf 8265042160611307880494) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1130511270958104632) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488007) (lf 1134990677303123992) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7379508363183486566428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761491) (lf 12885524544) (lf 1761491) (lf 1761491)) (node (lf 141303419363561) (lf 6051171642093026263048) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 319523) (lf 94568939356204) (lf 319523) (lf 319523)) (node (lf 94905178124558540946620442) (lf 819741998700740638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130537656016338952) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 9076626823570268815372) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 17181081620) (lf 1204359)) (node (lf 8412526040113757855906) (lf 95662612267043) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389140541) (lf 10603823134) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 140754333827084) (lf 1728667) (lf 1728667))) (node (node (lf 11342651529) (lf 3424565) (lf 17181573200) (lf 11342651529)) (node (lf 33538124849165) (lf 1135039060579942512) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027736542807803314182) (lf 9297969755648862617644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 15973179502) (lf 1925283) (lf 1925283))) (node (node (lf 29139004465171) (lf 3342697) (lf 1153035866164822072) (lf 29139004465171)) (node (lf 7717969971) (lf 117657945423896) (lf 7717969971) (lf 7717969971)) (node (lf 59928551661581) (lf 9298023803242437673012) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330428896601853558792) (lf 1080971123422527516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 1098999269854576788) (lf 9298239987019668127816) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 1153051257046138902) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 900819991971561526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091037) (lf 8855211866882985787432) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 828747553519894548) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143932939) (lf 3547567) (lf 17181868148) (lf 42333143932939)) (node (lf 12684992653) (lf 6346391613663047041048) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874311) (lf 109962706092076) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1130504672546062372) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626117) (lf 3449251) (lf 8560226106682844512324) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 6420223628153316507676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 864791189114060854) (lf 16040648847) (lf 16040648847)) (node (lf 1135039063399416036) (lf 1130533262801600592) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 972878684850667668) (lf 10940039198) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639449) (lf 7084306415907579953182) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 7969885227341442498568) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 129753513033766) (lf 1006706695)) (node (lf 10920940896786378424328) (lf 12885450816) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441187619047702584) (lf 9298023796645367906344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1130511268676403222) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1215988393071165446) (lf 3391821) (lf 1153029267752779812) (lf 1215988393071165446)) (node (lf 11745419407) (lf 7379472332187444281368) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614661) (lf 98967723868206) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546404981246148614) (lf 774702703288090648) (lf 8707908152260916215888) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513271053890756680) (lf 131953610063926) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946281) (lf 1130538761970434152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282651873420) (lf 1080971124227833896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495894168) (lf 7379481342685233922078) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691792317210438467608) (lf 828747552714588168) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1693418338862825560) (lf 90169349013516) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 127556503011396) (lf 13355835527)) (node (lf 12416524425) (lf 138546787221571) (lf 12416524425) (lf 12416524425)) (node (lf 680003) (lf 123156577386536) (lf 680003) (lf 680003)) (node (lf 1153045214430691536) (lf 16845930564) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 14026924173) (lf 3539291) (lf 9076626837863919976486) (lf 14026924173)) (node (lf 1581231) (lf 7379517368183718068248) (lf 1581231) (lf 1581231)) (node (lf 128107668971721) (lf 1135002771931103278) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584161833) (lf 972878682836893752) (lf 7584161833) (lf 7584161833))) (node (node (lf 7895918115861830975622) (lf 734173611149213724) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 98966515908636) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352197) (lf 8855446067257749012544) (lf 14564352197) (lf 14564352197)) (node (lf 17248952559) (lf 82472499068936) (lf 17248952559) (lf 17248952559))) (node (node (lf 1368227) (lf 1008900880973979692) (lf 1368227) (lf 1368227)) (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 1130481581190922252) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 127552879132686) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 101165136543766) (lf 1335435)) (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 117658348077086) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130494775464869902) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793297612932) (lf 3522871) (lf 17181638744) (lf 7379454317793297612932)) (node (lf 11068532865973856059428) (lf 16912449603) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512007) (lf 9297978762848117375020) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 16846323828) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657363) (lf 3211631) (lf 8781695115361749106744) (lf 86321931657363)) (node (lf 16308936883) (lf 6198817663272125448220) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 963869282075770932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 140754334285892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84122774184073) (lf 13087506460) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 1134992876326453276) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 1135024762163740748) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 8560036922513145774088) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 108862657576996) (lf 9463472261)) (node (lf 31338833174565) (lf 105564055633984) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592287) (lf 8264925063722461151272) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 1130517865612050452) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887797121270128132100) (lf 3260741) (lf 8560036937906308562980) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 711652309108768792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 11543347244) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1130522264732368932) (lf 15906676901) (lf 15906676901))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 1153040265016705092) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 7379454319987958022172) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071971074081079438) (lf 105565330604086) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1135037413930598572) (lf 1044953871208480856) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 253979) (lf 783718705078321192) (lf 253979) (lf 253979)) (node (lf 3825541145) (lf 8855193846986918133790) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 138004682096667) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805122822326) (lf 8560226073697495678984) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 107764488110136) (lf 1543626759)) (node (lf 12416524455) (lf 963880277192015939) (lf 12416524455) (lf 12416524455)) (node (lf 175926223011896) (lf 8265042157312772997160) (lf 175926223011896) (lf 175926223011896)) (node (lf 123710025179345) (lf 1130531059885998102) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1171595) (lf 3211601) (lf 9076689887159191650340) (lf 1171595)) (node (lf 16040452239) (lf 7084333434206809341976) (lf 16040452239) (lf 16040452239)) (node (lf 119311039013063) (lf 8264961095818015064110) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 1130533259983028262) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 900803493190197272) (lf 1153056759033544792) (lf 87421443301511)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 1712329) (lf 8265042170506912530496) (lf 1712329) (lf 1712329)) (node (lf 1657386792662171752) (lf 140754334613612) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10551960982613777399830) (lf 11275624488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499755) (lf 95668115193886) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 1130517864806744072) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693417238545760312) (lf 114358605185036) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 17181474884) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 622659) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728707) (lf 6715398563727063498796) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 13959913552) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155209) (lf 3440993) (lf 1153035864956862502) (lf 1155209)) (node (lf 1581229) (lf 8265006119719660945432) (lf 1581229) (lf 1581229)) (node (lf 8560262142083443769540) (lf 9298167915131978907694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1130533261190987832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026205551422750854) (lf 774708756574732316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832836757) (lf 131954281152576) (lf 14832836757) (lf 14832836757)) (node (lf 141303419347153) (lf 91268592222216) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29140078370853) (lf 1080971124496269356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564827) (lf 9298023791147809767454) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224686305) (lf 17181032462) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304157569216) (lf 9076626824669780443150) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 11544059948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056363) (lf 8855337962174994251806) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 972862741059141644) (lf 1810587) (lf 1810587))) (node (node (lf 9740205152082650513412) (lf 3391789) (lf 135253218738246) (lf 9740205152082650513412)) (node (lf 11745468587) (lf 1135024762163740739) (lf 11745468587) (lf 11745468587)) (node (lf 11953940559313576148996) (lf 95669054717996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 16846094424) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3162467) (lf 1153056755678101542) (lf 1204243)) (node (lf 1974441) (lf 7896107267041817853976) (lf 1974441) (lf 1974441)) (node (lf 8560262142083443753096) (lf 7084369478396991160372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 140754334187576) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759301641) (lf 900805692213452828) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 9298023790048298139676) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482261) (lf 13422395464) (lf 16443482261) (lf 16443482261)) (node (lf 16175145169) (lf 127552476479496) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1089541) (lf 3514795) (lf 130851950936086) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 878307492533633076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 131951999451166) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 1130537656418992142) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3350935) (lf 130857722298476) (lf 9597722763)) (node (lf 11611234469) (lf 7084252369413516525592) (lf 11611234469) (lf 11611234469)) (node (lf 8486466154191170060422) (lf 8855301941074556616748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 2097179) (lf 7315693637) (lf 7315693637))) (node (node (lf 12147925139) (lf 3457393) (lf 1153056756886061112) (lf 12147925139)) (node (lf 29140480991253) (lf 711654508132024348) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027382927) (lf 117659824472116) (lf 14027382927) (lf 14027382927)) (node (lf 110016382146554406048989228) (lf 1130533262130511942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007063) (lf 864777994370547742) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655849) (lf 8855446047466539712540) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 16107044940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1153022668803866632) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 130852890460196) (lf 11074117765)) (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 7379517376979811090472) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1130537656821645332) (lf 14967038111) (lf 14967038111))) (node (node (lf 11610988677) (lf 3227975) (lf 8560118002699601379364) (lf 11610988677)) (node (lf 11142112669538808283150) (lf 6641584554839210524696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166948361) (lf 9298167914032467279916) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1130537657895387172) (lf 7449944167) (lf 7449944167))) (node (node (lf 47830836387863) (lf 3473789) (lf 8707800060372300988486) (lf 47830836387863)) (node (lf 134702591025301) (lf 92369446043676) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 963870381587398710) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648379043718709350) (lf 1130537661385048152) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1286173) (lf 900812289283219496) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 6715389548831227346974) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348761) (lf 1130485978969063432) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986815065) (lf 8707908112678497615880) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 129754720993336) (lf 4765048839)) (node (lf 128104447402121) (lf 117653516156995) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728441) (lf 1080956277062467624) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474257) (lf 11141341222) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1433743) (lf 3424599) (lf 8707908128071660404772) (lf 1433743)) (node (lf 11745468585) (lf 6715425574329711493144) (lf 11745468585) (lf 11745468585)) (node (lf 128106595147913) (lf 8855301942174068244526) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 140748629696550) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 963877532842246168) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258023) (lf 8855220867485170778140) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206729) (lf 1008911876090331200) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363565) (lf 1130538762775740532) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999903581552459918) (lf 864785697394393132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516123) (lf 9297969747952281223198) (lf 516123) (lf 516123)) (node (lf 14564270233) (lf 1130533257969762312) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 17181016076) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 107762072190996) (lf 1335429)) (node (lf 99517413499013) (lf 864786790262095907) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 1008893184392658974) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130533258238197772) (lf 1826971) (lf 1826971))) (node (node (lf 10268778631) (lf 3359023) (lf 129756331606096) (lf 10268778631)) (node (lf 1417261) (lf 15033172035) (lf 1417261) (lf 1417261)) (node (lf 1026930679425286276) (lf 7896017206044386557996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 8707800052675719594040) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1134990677303197720) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 864790089602433076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130522266879852612) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945329673) (lf 963877533110681628) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 8265042150715703230492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854691476) (lf 8855446071655795523656) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986913395) (lf 6125057697579801018376) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 7305658333195195957270) (lf 4630585349)) (node (lf 100617059360903) (lf 864791188308672547) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091061) (lf 7379472340983537303592) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 16845537300) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 135255903092846) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 8855139800492854706200) (lf 12684992677) (lf 12684992677)) (node (lf 57729259987013) (lf 7896107278036934131756) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190661) (lf 3375481) (lf 9002902928456405270596) (lf 99516071190661)) (node (lf 64325255864341) (lf 9297870667660967264284) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 131953475846196) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823917) (lf 140754334302278) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119309428007049) (lf 107212987531294) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543157) (lf 131951865233436) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 9298239994716249522262) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896951) (lf 8560172030501967134728) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 101166210285606) (lf 13221798021)) (node (lf 57728185999369) (lf 1135014321366990912) (lf 57728185999369) (lf 57728185999369)) (node (lf 864796144030826654) (lf 100066832859176) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332555800657) (lf 738675561106538518) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1171471) (lf 3457353) (lf 7305793448880598712356) (lf 1171471)) (node (lf 11745452175) (lf 92369177608216) (lf 11745452175) (lf 11745452175)) (node (lf 57729796874249) (lf 138550008840236) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 828753601303609382) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836371463) (lf 131952334995523) (lf 1153051260267364422) (lf 47830836371463)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 117659958689846) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 1130534363923857512) (lf 16175194287) (lf 16175194287))) (node (node (lf 846763051944411276) (lf 1008898686447255592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495992488) (lf 7895981169550786134046) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287234073) (lf 1130493675550572552) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852597305) (lf 78074720927756) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 108864805060676) (lf 13355786375)) (node (lf 101716168319113) (lf 131952334995532) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 117659019165736) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 13153894427) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11745353871) (lf 3359067) (lf 1153056755543883812) (lf 11745353871)) (node (lf 12953444521) (lf 8264952076524132401176) (lf 12953444521) (lf 12953444521)) (node (lf 128107668906181) (lf 109962840309806) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161895) (lf 1130512370469748792) (lf 7584161895) (lf 7584161895))) (node (node (lf 118208171532423) (lf 10200834072) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 8855401031261475225664) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 6789041405042750504968) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 352291) (lf 107213927055404) (lf 352291) (lf 352291)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1107970729612066824) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 90169483231246) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1153051256911921172) (lf 1335431)) (node (lf 8412490009117514285188) (lf 95668450983982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 10403037198) (lf 2056395) (lf 2056395))) (node (node (lf 13490135177) (lf 3359031) (lf 127557845188696) (lf 13490135177)) (node (lf 59927477723173) (lf 16107044899) (lf 59927477723173) (lf 59927477723173)) (node (lf 98531217821732469624815622) (lf 98967589650476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 15972917358) (lf 1990851) (lf 1990851))) (node (node (lf 29139004497941) (lf 3244397) (lf 9076770962947600744504) (lf 29139004497941)) (node (lf 7717937171) (lf 123155503644696) (lf 7717937171) (lf 7717937171)) (node (lf 100344827939109294114947140) (lf 105565196386356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1130534361507938372) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988180) (lf 1135014318951071772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 963856087936237596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 131954818023496) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 91270471270436) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 963870381587324982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 9297933724652820332584) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888517) (lf 3178821) (lf 17181884534) (lf 24740957888517)) (node (lf 15906218125) (lf 6420178589958019465240) (lf 15906218125) (lf 15906218125)) (node (lf 44535120453641) (lf 963864884029259820) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 1130511269615927332) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537312389) (lf 3506553) (lf 8707800059272789360708) (lf 10537312389)) (node (lf 93091568025198314593222676) (lf 6641584557038233780252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040845455) (lf 8265006136212335362102) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167084) (lf 1130537660848177232) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7969822186296669536392) (lf 10603749406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 7379454321087469649950) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191327264458147414166) (lf 131956428636256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259766) (lf 8560181037701221892104) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 130853024677926) (lf 1543577607)) (node (lf 11342766245) (lf 13087801408) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702584) (lf 105564391079976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1130512368188047382) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1215997189164187654) (lf 3457357) (lf 7969885242734605287460) (lf 1215997189164187654)) (node (lf 16040452263) (lf 7895981166252251250712) (lf 16040452263) (lf 16040452263)) (node (lf 119310502125765) (lf 7084369475098456277038) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 1130522264866586662) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 810731500307120152) (lf 1153049061915164752) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 8855211860285916020764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 138550679928886) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 140754334580840) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8117414155484147122316) (lf 1134999476013858856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845361676440) (lf 783713201681711134) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101272279) (lf 1130504670667014152) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825528) (lf 91268860657676) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 129755526299716) (lf 11208417415)) (node (lf 15637881001) (lf 138551552344140) (lf 15637881001) (lf 15637881001)) (node (lf 1614019) (lf 9298239969427482083368) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 13288824902) (lf 843877) (lf 843877))) (node (node (lf 1171593) (lf 3318163) (lf 1153022670817132582) (lf 1171593)) (node (lf 1974447) (lf 8264961083723387158552) (lf 1974447) (lf 1974447)) (node (lf 119311039013001) (lf 11677564974) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 1130522266074546232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7896026205551489900690) (lf 711654507528044572) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 7084369465202851627036) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564352149) (lf 9298167925027583557696) (lf 14564352149) (lf 14564352149)) (node (lf 141303419347177) (lf 6124994647185017716744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1400995) (lf 1008913530458210348) (lf 1400995) (lf 1400995)) (node (lf 2056381) (lf 7379562407478526738462) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 1130484879725854732) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 129751902421006) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 107762206408726) (lf 1597579)) (node (lf 30239724216359) (lf 11678277678) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107757) (lf 8855446048566051340318) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 828747553117241358) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3359035) (lf 129757942218856) (lf 1138699)) (node (lf 11068532857727317475340) (lf 16913031292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118210990497927) (lf 100067101294636) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 16509747227) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190675) (lf 3285391) (lf 1153049060304551992) (lf 99516071190675)) (node (lf 12282388627) (lf 6346391615862070296604) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 1008905279020564532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1130517868967493702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094462613) (lf 756694358199435294) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 10469605404) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003847) (lf 14362001484) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 8707610875103090622472) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 114360215797796) (lf 10000343173)) (node (lf 22542605918217) (lf 963875879145439267) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309039) (lf 95668786282536) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130522263658627092) (lf 15101321431) (lf 15101321431))) (node (node (lf 10537246859) (lf 3293509) (lf 8707610890496253411364) (lf 10537246859)) (node (lf 1433647) (lf 8264852997332330070040) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 8855401020266358947884) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3375485) (lf 1153049061109858372) (lf 1237015)) (node (lf 103916265447589) (lf 756690504405811228) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978771065159822) (lf 900819986133090358) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135039063399366828) (lf 1130531064315183192) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1286299) (lf 810740302842593320) (lf 1286299) (lf 1286299)) (node (lf 106115288719541) (lf 9297915704756752678942) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 8707800026287440527368) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 108863999754296) (lf 2617368583)) (node (lf 11342766217) (lf 1080973874818842696) (lf 11342766217) (lf 11342766217)) (node (lf 12953575609) (lf 8855337967672552390696) (lf 12953575609) (lf 12953575609)) (node (lf 141302345490649) (lf 1130537656955863062) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10671480967) (lf 3244369) (lf 1153030367264423972) (lf 10671480967)) (node (lf 131403384971431) (lf 8264925054926368129048) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035271) (lf 100067235512366) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1071947981182058534) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985504407) (lf 900827138058944536) (lf 1153051262549065832) (lf 100615985504407)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 8855337980866691924032) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 1099009161364930670) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399822) (lf 13087604776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499739) (lf 7379508364282998194206) (lf 499739) (lf 499739)) (node (lf 123709622509721) (lf 972862740790706184) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056315) (lf 127552744914956) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3326247) (lf 114362497499206) (lf 1122313)) (node (lf 1400875) (lf 1597516) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 7084333445201925619756) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 16846028880) (lf 1892581) (lf 1892581))) (node (node (lf 14026907785) (lf 3473761) (lf 9076770953051996094502) (lf 14026907785)) (node (lf 16174817453) (lf 8855301930079440338968) (lf 16174817453) (lf 16174817453)) (node (lf 7969930299079227113608) (lf 123156980039726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 1071957876786708536) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1253401) (lf 783715955829489692) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 864776895462899740) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449541) (lf 138551351017536) (lf 16443449541) (lf 16443449541)) (node (lf 17248952557) (lf 101164197019656) (lf 17248952557) (lf 17248952557))) (node (node (lf 24741763391493) (lf 1135001672419213347) (lf 24741763391493) (lf 24741763391493)) (node (lf 2056383) (lf 105563719991326) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 141304224686273) (lf 6789140487533087719438) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p32568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c41b585a1251249ee93d88caa52f1ad494b52a98d9a4872953c05b25054a96130877b0e054a8e26c8704921324f4484867ca3df1fcc8f752a183ea08da94fc6db09b21ad4383529da412021294dc8c5243d4a669438084a44707b402c86d38da6488a046c70f0e71022e045800101194a5e26c8700a52b0dfc11b529388de4a32948c7710e11482690488b8a51f00bc2de528d805e121a945c6dd04c21e14381528983da1b5411451d38dba474a943c831250b229c466921ea50711c43688599092d4a0616b91cca4ff15b42df42b5856a0aa4205527da35a231293dc8f710f949e636f919724ef1a443a85275a3d6243a2dec46f0d56121a2ddc5bb0c1216f28e7c5db239d000e02b815500060222933c36b24cd168636885a1092d49ce044882f91ee20ba938c1a500d602721c8c6e500de129a1c7c38f07f20e42937c6b30e0d477e0f591dea4cf07b4933526d81ca05da43cc879107f24b441f526b8b5e129a934c00902e9499e36580630451247e0f6810903060d7c114815510f6213648f884c86b715848f0435786b60fc41ab52658c8a12642da52638c5618fe31f866ca35701ec8d55261825a18cc2c7525f8abe49763208670a4b710542078411192905ee0bd900d031e418a0bdc18d032640420bbc17b002a05da92cd25924b6410c1249064a4b709341279038a4b33e1c7bf824b1ef542d685a904d0662405292bc1f3008e084a92ac43d0c7617c2929c3bd07722ba2928c10b0279493e315873f8bc619b239dc73f0d021cea926c7fd0ce1492e4a3888b9252222a924c6c30435491e31981d0a48b1c3c3a852438f261eaa0f3c3f507de190c0f3524181d2009291fc62b0cd948f62248388a477042c0ba51118cfe443e3408750a21b44348888755221d48e6306853a83ab06fc0ea4915914e2452409c813121d08160f58033053208120eac63303a948de09c8354a46b191430d47bd8fc620223dcc7b90d161ef28f9c3ed23e624fa919c125245948c62ff86030a7119d631591e08ce719d42ff8672913724d444d522f8f622be2916c63308b946c622691b0a4571edc3da83870b6d0e061c085b6a45306fc0ea52278c8619b2912c1f7051200926f5cdeb0f86377a901c05b24051186230880ca4470d8411448c39056204e40988c32439488600b869aa43f1b5490ec47109290b6e16d8750a43706a41eb521988e2019c24b52178f3e21bc495c91f1255485618c840aa4270d641eb521183ea1b8c34d520f90ea20aa906c6410a75482e13186e300da08d2435c86b241324f4416520790ea243a902d1eb11b5480e23884952403021c8ffc8c3127620aa8fec4cf096a376a8fdcf030656391a3cac69b0fca1e5430d51f98d721d9c3f98734a3ef1b5c38151f5800e21a449d8810a3e7253444f51f183d6468410451ef8bc6203a4a0c43b08a920864a0882111f61952499c41308ad208e4118932a3db10543f6448588de12128f5c93b118547a60f582048fdb1f843f647eb8fc21faa8f3cea11d061f1c74451e588de1a8c2608484a3c720dc43651e18c8219b28efc32b0d4a00dc10351dd8f521fda8b8c44b22e117c62f88654a3b706f4220814503b9471e21d91c68f431e943d0869aa3b3107c39187f0a3af195c2f8c4590a3f240448188b083cb07040f245198a3217c428f51d58b4e205e47388648ff31f8c3fb87f90f261ae434d426f83e60104360834504de086240ac007102e2052428c93510a1474e0fa837d04ca08da8e8c6a50409473e2b685b8a39b07d436e82610469472e1c391c0a3930c641c551c7882a1162421c93d1085246e49d891aa38b1b0c027848e917f23dc45f51c3927a21aa8e0c7930f7546fe19183d090e716b43dd481f903e21ca8dbc025015f071405742cd85a60b3420548ed923e23b2414c8670cae20a44824861a36e21828dec6bd0e7146ee3738236a37310c40e951b7929a23e28dac137024a0092098c121026200920e9c63303a546ce8d28656a36319240e080ef03cd08e60fa86e9047120de4968836a34706fc8d14847923e211a48bc92d122d46be3f187f8a35b24f445c51ab8dd208da8d4c917125a22ea471c94d11c5469e42b88fa910f250c44351a5a2ce23ea474c90311d1239e41188e6a33b06fc8ce51a3884e07528d0c8bf11ee21c28cec6352339467e45c893d1221467621a81d48e171e7420d87ee8e131c2433f870aa33707f481c5199904e25228cbc6df0f6d249e4a0871f104224943b14825904a249a8c2c41d230946568b3918f8832463a8c9c1f703f2102a8c8c6f50ec145d63f09174a31f1f84314879d0fdd45de21c9176a31b22ac42bc94310ad462e8bd84549127250c449518988f611f430d5169a2d21d8a8c3c1110f2e163a8c2c6290e3e1fc28c1c319050d460620a841317250a1e143842b081545fe0dd8629039545f63f083af0f3a11543f6917ba2ce22aa8bcc42d0256117266cc43b087233628bbc30f06dd45d631487eea2e704cc0dc51718382057c0f24875927621d2459c8291165241e40989070cf922464948890911f2534447516f821600928b6c1c103cd45ae2b6858ea2d324948b3c94312814596454885d929a2182413c82710b9458e21a863503a706fc09681d288bb06fc0e9445b88ba0f6422d51618376188c20981ca8cb706f431d843d03b9196632d85ed0cb1) (ReplayFast.packedGroup 6 0x15fc3e790daa673010c253867f091d40b61af836120594cd68d68482a633144424252d3a5a61212083c10700d64c648c29334a66f204445b5319a632041e0358107001a477298cd319266b041c021803f034a4cce8c18cd30b194c66083800d00d647742d981a3034a432e98c90caa1a7132c25f90d2a6634cb4351803912224cbe8d68486a65b1a8c37d532b8dc2129a994d0c7096a430a993d043098240ea992d2050aa9041e083806b264a02740d19038a64b09d481c5323a08641043e3904aa643410c2659040a197431486587c7218d49ee93d9288a63b14448f2410780d6041c04e9271033a4c648c2853d2306334c36b931d0e0a1db4826531d8d6a1632083c279020d0d361a6858a8da7144424141078da64c640d2931d020d4c7e35d848e820f01ac12f80fd1fde477481e90371faa0184083810b08e207b490f80a1201623140188814a63b16cc98dd0430f92412a98cd0410fa6410a98bc10b23b9334e30486110a751b4e81f8cd30da54c5682184b52079334e0d2839500d609e412f830705e23fbc821903723ba12d4260810b207a40ec80584a70afe1b841ab9049208e0cbc3ac82c519a51b4e369903ea60f4104259903c8da708ec13c825f23b216cc36984cb20854bee3ba830aa59f02fc01252c188964aae321916ca3b3476486b84b521c14a96466887f044d48ae8f08641261147e629e90e385ae42ee3718234a003400486b84ab21a1400625f84b3219d253642380068da7400487090bb21c6017c4a686d2a3bb05d40bc844b0c9245b24a6c6cb00be21f4465894d21ae12d490e51d9899612cc86c51d18dd2129a8c2c6db094d45de0688814929b16cc3e490e292870614960493d8dce48aa49dc25d25f524d638791f88a831b5c2a0467980c619e2496c6b1254924a603392aa8b4311c42d0490d80ce4b3a485c77505b5240e0f591d092031f848ec48f78fc647720e5c1bb0395077e0de81de841307ac104420383d6080a103c1eb040d07360dd81cc839306ec0e4448188de1202241c46f09051226237848891eb0e5c8bb41dd837a07720edc1bd03b508ae0f6822a844b07b4112449788e2125a113c1ed044d23ce3f091848e171f8438547ef8fc21fba3f8c7e10fe122d62629306913b22d444e4867916a219a42fc8b510bd229648188a491b3240c48048a792062362429c90310a520c64538830903b23dc40e48cb91ee232a41cc8f71071235e49488d6919f24a446748839252220a44ac9351129228e4a188a29037250c40d48d592862352477c94d11dd225e4a6889691bf24b446f4835927a20d2408c93b102119f6486867c91e3242c33e45fd91ea17f2477c8ef0bf9229647985fc914723c42fe43ed914a0fb2450c8a307d9206e45083ec800f206c00348199032001a408c811000d207640e8006a48f06fc92352a980c24aa2989c62f244d498e2eb9262a513019c944439188f20e42953c4bb254d49260f99248840b1aa4102521f80ce487a8efc24b23bd043e0e1810e851b07dc146423583ea08d2119c1f50465073e0df81ce83a306fc0e841d7837e075a10dc1f3043508660f98218842b07cc10a421783e6085a118c1f504611fde3f187f68feb1f8c3fa44a788f2129a190c1f90641084e0f9821283c707040f141e1838207823fdc7e30ff545d62109174891f11dc247438780ee0e1a2d9c6e50b65474e03b91d2a55f01cc957423980f608e28e2c47723894c46012868d04694c3e0ab8024a61b098c8d5530b80da07d412f82d504694c26301853ea5d71314975530780724baa905c4e508f216b41c851838bfe180c29d42e18d764af216fc449230508de131806d03ea482c37182df05c208da982c06d04c64a5243fc8a710fd4afe12292be846f08dc981c37508154c0636f87b4a40f481c37d51bb808613c493848138d92204a1c3c1f5070e46ea93ad2750df54bfe30885bea5fb0afc06b52fb83ea08dc11a837505994a560fa9294a5f309748d552f7a31a114a976c47125d9121e2378486a51b11bc351928c845307b411452bf83da1b2c95f449588e20d7424a9288a5eb09741be83d4a5e71b24461449590fe229c4668494a5e31b2490e51ab83ea46aa977c02b031e0222976c59b092d4bae23786a3090d46ae1be91aa815702ac30d52958dce4a5248ac831122a1bea974d20901114b9e084818502a94b8e0d492e2a4d701e493545778aee186a299c5330c3516ce23c80790b66129a48fc063123d150613c8540a52309e49484005800a035a2a0c7710e0914f629e860b0a8120ee49d883aa5cb06ac971c03f01394b8604f80d6913f253444f83eca52f1b6c94b52df8d121c0a96ec2b502094b6e3c987b4a5b34b1495452d7a5a2021296ac6b10e1e1d9439c52d38cee4872968c831114e2334249c47109254b3e1af9288a50b019c9429288a59b07d48d54595833a02722c8c5910c02165295cc06725714b2e03386d3250b4a1443f52c98d661db48fb52c7a43a4b1606b883f118d4b0e36c8702a537184430585b4917322e449e806725354b0601c8109090e055445b88499276212233cc6790cee4afe1af8228a57b11dc024848ea5770afc3a452b9a50649ec36952b780b64a1e94380888da707b436952b58e1a1c9a959c5970f714ac60848154a4d71b6c23c84e324d54abe16a91cca55b1a343478024a557)) (q (ReplayFast.packedGroup 6 0xce415382cd08160de4118536d855e0cfc109536b89b2123a9b4c6e904694d9e153840aa6cb00a49b1c055255247fc042536180da0272419c811106602f29afc485233e1bea9aec0390656081a9adc4fb008209cc938535980c60d7c11453578d8208629aac31908920e329a9c6b709ce4d4636d8706a2d704cc8b5534f82b6043a9a4c06b034602729a3c273008201b497653378d6e085a86ec6ab0072437291ac56d24694c9e460881f040d4c7601d86af265d4c6e4638868935326a437d52a5a54a125a98ac56f021d4c1643788470235468635791e92342121a976c6dd0d6e4b6e950823504320b7c10b52d38d860862945c7870e0947e63618216a3cb0ac410b51cba65e2312870c0410425437645c8486a1b719240f250d98076121a86bc6cb048e089a193c82d1056470c43a820723d2089c1148417064e0a0421f881b11320dba85dc059048e4bba241c039090515f6085924124750b8e17190ba8aef15f42bb41538212060c0a950d180ca4bb2824c6e72395041e0838feea08300d4288903aa07b195445188faa077154c46e88db235a47ac969500b86320d42583c6e7046908de30486110a7d041e5838107046e40f4982904b201613ec82087c320924134359928aa0170184254930520961b4490e88c5235a410c8f287c120824124278903b0d46160c2438039201540f611b8491160e041c81c903d09f641043e887cb23f140f681c90430f921f3c82590d920913ae630786190a75300e93e92a888cf1a2439a4237960e041c81e8c0321ae11fc37690d11d723aec27e90e1035e098c98290dd0f82436c86f853d046e0d061a0846707ad438686187c90f9e437486d90d98dce4b6a054c0a9051940f698a931b2079435e87090d909f6435a870c4e509ce4382868d0d1020d47968f29042a637041c2739042a62b2c1c37691e5a68e1f1c982904aa1a3139482047658dae1ac43b28702960f40dc08384a9207e434490f88c5235a2c1c27980fd20763f5401a86d2a1a3041c58384e720792c1e58390d1206e4104821810709e212a481f921f118a46b481d839101fa3f52869c50f23c9434608390d109ca40f2868cb072081362e86985529807300c2728d8a9807435c26d90d0960f4c5460181070b8211fc27e90430f9a1f1c8258b0720914c5624890430f8e1f348fcd1f90a79300e81d810709b643643e387cd18064372983d21f240a154295fc77123ed4a463588702a50b215c8b0527587e648a28fcd04b02864122867c063257d40661a3858aa00319049274d8b89e2433a601d0db028614f2583c6e525b5297690e875924e926a648788c7a3d6487a41fc69f0eb61bea083c10700da20fc8e891f8907f097c0834127824e043a1c8c0352639050e3c99300820f041c9a092908283467c24041079fde40dc81f810720024c1c0a083911352050c07e903d160e017490f88c7107e300c52e80d498074c1c81f921f118e237c82181471faa14f437a85531b16144c3b59044960f2c1c2cd9043206e410490f88c70bd6237c37a864b0aa926a6083901887230504983810704ea08ec80c903d206e4a1481c4141a60e4004083903f00de4cac1c8809d004e010c01e803f0281050e98a933326350506994901900ba4c9c0a08c031356050c4d48a5d81423f520a0c05d208640dc0a081471faa40ec0f68a5d01424cda993c05d12ba40dc7ea904726920284162883d01ad4c6e5658c5b028e2eda98acacb18b60524623439184ea0e4498d48199032035a983d001264e4c5498385eb0c561c249a1925ea64f09e498ad03f262a01bc8c284a70cfe40fc9938043091d4c8636c8706a60f40fc983806f230a4c82948d2910a794d36213845ca68b111c0f05339807216f2800c0fd20014cce22581e0a50b0d7c942531ba63640e28ecc31b021d40b636c92daa003041c8ec9001035e40b499981ab0a7a460c66986d7012a49bc2c953339faa40fc8ec9001020e06bc999902d2076144499c5337a66e4c7299cc53d012a023c81c904318b2438c1229036a05b01bc1c8918523a240b24d4c0d513522062999d333207a12ac81d533380de46149934819907e2062800d0011fdd4c8e93e8496a00340049a091d92306334c99186b30b15432e12f806d21c5400699981a9207e432c8ec9001020e14f481c8095011e438c99c9036a66747648659332a1a7237c45d50cba3b2041c037839123a2434c0d490caa1a74064820805d2086402c81d8fd5206e22d4084803108de02840f69336a0034004037918521a6434426090e0a3b33fbc8ec86b526474d042a051b783c618248db51d9a6464d140d491d8a697190c0f151d9a3b2041c04a808f0a7a4d2c8719036a69740f4238921f118a4d2602f81ed20163f5480c81090062028440a5345a6464d14036809523f14d1699191d9020e40dc81c9339a68a4ce4942903ca68f410c3e99038a68b0d7c80c5323820e01bc1c891d1264606bc816532387224c8a816c09520594d0e3c28708a68301bc8c2533f8dae14f28ecd1d9267b010c35a848ea36f07840f183f907f6182c08791b68a83150429e51d9a07e47640379314a3b340fc8ec9314a6773ae475d861aa3b34764083903f0722474481681af264140b61c79039206e40b46279339848a410a8ecd03f23b2124498a53298c92078a8ecd03f04ea4ce48ec90d92652) (ReplayFast.packedGroup 6 0x12dc9c847798ef214e24a6c94d0235539e3588704a77f06242cd93bea9cb1a143438024a96752cc73854e388f214e2a70c7770e05537e2738706a9bb186430794db8eca14e2a6cc6dd0e05535e99085b8a9a31b74a6854d59ce212c473b54d38d9a480aa68c2650e05533e35887390d121c028f1d1e301791e9e02587a6a99b016c90092a6a99708ec38154c98d760232963c061258d531e0269250a98b016c24b5019838606fc3038615203204f2a61c6bb09d2123aa5fc05b049252faa60c243297f064c04452ad8386071495654bd8ef24ddaa5dc6890e7952e63608592a96f010c01f858ca96b15fc1ac54b39cee12bc74454b18c0e18542c654af8a2a132424254ad890a482404354ab89d614e2a54c63b29054ac62cb835d00ae060495854a78dba08d2a52c5ad0719528e23c8542a943026437f8500a93f10f422b549d828e076a47bc631085e23da96dc6e900f64b6aa4dc3450429526605d81cca92f11f423c85b6a92b1884a0d489b913622b238ac7e70e2a186a056c633015a029c30d83f72451524e31193e4a92346740228944a8ef05ac0b780248f4f0d3ca3b47a38f461e9c34d548f8896191c0b881e4a91b18e46b9548b8896057c0f054898c8e05840f154878c8e05840f25485889605b40f0548383be0a964308654853f0a941ee829ea903176ca3952ff8c8a4bfc2a151458c762ffa3b4d1351f7a12c48a2408d8ed20232a3fc4c309823f2289cd1391f62133c89f547d81c2128c29e547b886a1fdaa17c635285d251631a8944a85717fc301942aa8f31044a1854778d82086aa13c635284d51d60969246a89f10b4a2749018c3e4fb44805473825a1632a38c62f22f1509e0958945886a117244ac62d284d0cce3ce841f0e3e1fb44a28947112a222c199546f8c5a497aa36c6e7046551ae310870aa8d315cc087546783fa0ecc37a846b218d519621488011ef119be2f2866ea8c710a48d75461884e074aa2fc423079211b2a2ec0730461516e140872128b302ec15054578c5a4feaa2ac5b323a20e2aa29c56124c50c96192889ea8a31434057544f8256073aa26c6bd042d4ffe08893fea4ef1a2c93b544b8c4a1fc2a24c62f06b5511e316880127f5511644f88850539510e31793faa88301dc118543f8d7a0852163c21f058d50f6315925ea877146c2fb8650866707f414e83eb066550e6140893f128e223c445882505920a74120875ca86f1b7c3a85435842a50ce36086bd0ff550c614082a0a85f10d48d7542d8c4a2402a14c411285222ac22a83e507c60a8419a8895111150a64438893285150ae2b1874f01ce14faa14c2a107d60cd2a13c7fd24bd50969f188aaa83f1434a0f422f845e48f2a11c81d11e11cbe39787290d35508606380c10049507e06e80ae91eb1ec447a541da3161fbaa0dc455283345ec3f85417900e19ca9e9d3d30a2d5056315835a8d7f1afc24754138dc608caa08c6410abe19b2a05c431281524e64598938a81f1ff4a06c56b0ce5502e31793caa8131bd43b1540784160d4aa02c56d0b6d0cde44a8336a80703248ce540189421a6a9ffc79706a94ff606481cea7f7158492e45df8bbe47829fcc13306a94fde31585e506b54fd6320866ea7e719042b093f18c5619c29f7c731235d4fb64a488d90ca14fae3219170a7d31c7c479924ba4960a729ebc44d27ad4f9e2e28658a7cb045c0e553e3a2ce1c2a9f0c13908b94f7e3918baca7bb18bc9a653db82920dba9ecc30f113d4f5e07192aaa7ab1b7411953d3914e25229e8c6c104294f3e4a288230fb94f3623f8516a797032491453c98d721eac3488734a78f012c10953c5827e1eb41c653c38d6e08529e0c62f234540be10a82130cfe002411a4f9b8c5e48a27bcc445078a11b27bbd02f1ef2019c0328f769ef340bc7cd80631ef140be02b805900b640ba9dfc05909761b5404491ff092d4ef60ce923aa7771adc0208216a683139c9a052a38d6a4a8a9dcc18d26ba21ac045516f80e245ba450c6d5044d2246352802d105a20ac8e188751206081c86b841705021b2c02c90d704520c3c21f82cb112222824d4c75313511dbe3b78704a76f00bc0c992e9a5d216f29dac6b70e054bae01592ef24124baa9d5c02f26e10b8e03982e2a6b31adc95f517780564eaa33dc047042d054e415884910ea20b40f6935906be042433d822522ee054a9d9c86b040d4e76025939ca7631abc86c53af8c8e45b29d6c00904314eae2638486a5b71b0c02792daa753012c360834f04314e9e0178088a74b00a402a8086a74709a41a28218a74300a436389158eb22454043539f8af616ae29085a98b5616a430d5305a60a081a2bac2c521ad14ae0c080888a4715ec2ba85230a56186a52ec6c714b94af635a84eb25794dae02792ed84b64bb2299c6b526d514be2978532a73b09c435b939b868608629cac32d27294e663598700a72f1abc24253798d9e00a49bc53958d5a081a98cc6af26314e463669390a7271e1c2758704a72300a4901538f8f0e1c229c6c6db0e094e2e18c838ca71312a438448c3918602229c3c10b03c94e163678226a707231c41553818d6a13bc383537f8db61364937537d80f624ea9bdc6cf00b24de61628087241e089a9b8d37101114dde27a8708a6eb1b6c2718706a6e7028416280d6a6e34cbc416536fa6da24ec33f8219042e))) (q (q (ReplayFast.packedGroup 6 0x121a1b8c37307c60dc275fc05921ad3abe273933c9d3701ac085819d02f13a0e3f98e4f8cd2201271ac331040d38b60338a5c9c4709a41aa4e1f80764cba70cd207044d382e7388e83095a39da4e2c1c3038a27244e280248b7b1abc01d85bd06624c9a12dc25b057537be00c92209bd7377c0c6927310e1378e35793b89bbf1abc9ae4dd182fe46fa6e6c6a3090924b68d987f08577011c15d40278d625382002ce8f004e001230ac7f307fb11ac4034027804e0ff46e88ecb125a183c6ef86db0c2a1d0430c853907fa374401e823b0ef63734384846b0ab220326efc77b0d62532a6e8c23b0d620acc96f4dc58d121ce2496c77b0d6208ec961461584761d941fe80270d62396c11d8edf1d863d0c7b1824305663bfca4d87c31ebd0ff611d86b10ef65362013c77b0d6208eca6c803d004e37146e88e5b1bbe1dec358823b0c1e0ff42018615258616e41c98def06d616746a74027807a08ec013892d1b9a37560259506925b396c3bd86b10476070c307861503824b0c0cf892d203200240ba94fd0b6924b601e823b0d6224b2013c03d1cb61dec358823b004e24b69618def1bd608ec30c860f26fe1c243b294aa8ef3013ca8340279cb652c2002ce8f000a1af411d82b3004e526c72d9507009e0e1e0258590800b484c11d8e5b004e00f476783871c9e1de479e800500f63c8c2cd84bb1d7e00b40c4805725ad001611d8e5b004e00f476783871c9e1de475f802d1e7a062402b860f0c2a4a547a985b9000a20ac04284a90976474479140058b3a062402b823b23d620ec42492a71e464da496682bf05aa0d7470c800502a90e1e0e1860f0c2a070403b838706fa46ac2da817c8ef309347314027807a009c4968779255924b66ea892d1bc5009e01e8e2d1cb608eca83804b008e0024013804f21c63a6c07d8dc9007a38b411d8e1f1c46015471a8f3d1df2382c78884c703260284042936310563c8c41d92fd26d138d602a8f0d049e38d47758ef3031e4a7445a4e9b9c5a08ec00490e31db1396e01e823b1cb63a6c75786bd05664b7c71694f51dcd38b67168de31ba209146ea4ee78c32396c757823b2a0e002430795009c473bfc1278f4c9c3f388c1278e1e9d5f3a6c72d803d047618643078dcd29ea3b9c6ea892d1d5e378a773ce5b047600f474d8dcd29ea18643078ee71d5e4ab2773ce5b047600f474d8dcd29ea186430787791d5f1c14271853a9b9b3abc6e68dd1047a375274dc23b1cb63b9c9e482b704763a6c00495071cb600f48f38ece9dcf1ac49ba94dc9d873b7c11f8ec29d973b2c11f8ee6a79308ec74d80092a0e396c01e81bf038a03348f38ecf0d624b7a8f3c07302093a6e72d803d04760fd43038e9b23ce541c1598047293653cc39d87f708d60c2c0738104a5bf1dec96f9508a3cf3a6c72d823b0c32183c8f3937529b5479e11d803d1d9e438c72d8ed98c1e1864a7a853e9d3700f435886bd1d353b3e76c91e71bc53ace02281049d374f246e44e5b8aba3acc90987810476396c35e82b326ee08ec7448247049e399c735929529363a843e08e9a9cb7484c9e492130476396a759d21304760024a838ece9cb7540c7594e199c46093470c4e4f9cb609347275213807a3722716ce2d24253b3e9e4950309ea3ace3828eaf9d6609241218eae9d673b3c11f8eb2a793398c1268e88a55b3be41268eb28ef3093c3bc4ed9a55a3b6411f8ebea55b091c1268eaea4273be41238ecea3cf37441208dcc9c5b093c1218ed8925b092c1278dcc8ef3378c1248ebe8e57059c0da47058ef61b74a7342bb8d7a0aec10b403d8e0a00f473382098dba24b201ec03d1cd608ec11e82088e531ca412582451d5d1ca675982411d9d1c1601e823b1cd63a241258208807b08ec01e81af0e0a1ca494a91e7035e183c0d18615252a16e430c86b126821b7438187650ef11ca601e81a3035e08ec30786150e561ca435884e729ae4d02395c7290476539411d84f929b91c1611d806900da01bc38287298476542c104c2091cc51c1630786190eca150a104c0412a0d00f611d92ad004e010c020803d007e484c34086892a1a0a3c394872b1bf2398c73886af020639f42888e2d041221c445f9397072212a43828e889c5b38b4191833127923a6aa86d2ad007e010ca7986070e76185475487f30b25484e956823b242653cc01f804107ea100ca88846b0e760f5c3f98358aa131dec3588738a9cb1dec384538d8ef61ac49c65213a55a00fc020823b05fa0c04a72867f0e6a484c3f988f707ad484e1fa840324255396956803f008208ec1fa840329ca1ae490954e587ea100c39a9213001e00443d183d6a55b08eca84950d255a543ca7994e50e720bac381823b255a08d4a858e62a9cb070c0e294e4aa230fd4303873b0e721ae43fb550f8386071434986950049543603780f702063ae2a85ce6704823a22a84c23b2a0f0acca2652efa4124bba9d1c6c127454c1635683312609541635b878704da1c1290ec4b12439540e3c3827726ed5406871853ea9ff033c29d54fd8db61c0aa7ac2d500e6438ca7a54fb847e021aa7cd3a304320d0c2c754f78d3e091c37d54f58c32183c9b48538a9e71dfc75454f1848240faa77c4130c464952a76c62908421fc2a75d16508ad3c3626484d11e194da603d9368a743133c352824d274153a644588aea723) (ReplayFast.packedGroup 6 0x571621e8458ab871adc10c55c1876634aa801c2492005473e0b38645239d501e2209406ab7f215c0e552d3809e4b4aadec6b30f5556eeadd8d0b075634daaddc399073e344aadcc04726ad55feabf9064ab6f11f423b858aab6b354cad9c7b11b5956c6208829c9c47388c1ac55af8c924622ad5c4110541543ea8795aaaab310b4aac55ad9efa01041a85559825619eca27550faa1e5562ad5d50f1a6d56a6405917f8e7642aa7d0c2451f4136863918da088a710e4229494d884245fc4a68ecaab4f1264aa6c6452a99305e0a48145182d56961459450ab2f142c91a4f7d86a2565c10b416d82da05a40124f7b9f0e3df41208f7aab47354c63a821f19fd54cea99959ea7b71ec49ed55a18ada164c2c785d905c108362168135041954e632491892a71567e2088458ab3b1ea491b559b90ca56664288196a80314fc29e850b280119eeacb867b06a1565e1a886c106a9565603c8178a92b0c64a4a542382222512111d5170541088611182212845564e140829aab231f846dc558f8a1e4b0aac6c6f30ec5562e9b4853cab131b943db5587887e354a7cec64922e13e66a8b829a9f1f3e647c7824b1f39561630986050b191eee3dd8f7f209e091c8324eff8c7a3bfaac1c0590451560631a919d056e1feaaa1d54315ee314aabfc241209d08be0b1822ea9eb53d462983bd15f92bde1d383bd15ed55f63718750aaf71ffc47b5571aae22192abcc42122fd55de24d853caaeb087c82d5573895e3ecaab8c851033155be0f2807122d955b6186881aaa8b12647fac6450a713dc6aa28fa09edf19147fa4f6d9eda3dbc1258f70aad71b643db5569aad209241219036aad33df411e8f7a8f771eec12282431f0d1eee829824f1ef91a0e36c87bb0d061c0aab3c33b08155586402846c9db3057cab08ed8aacb43dc7d082492181558e1259036aac30e34373823500e60782aafc3a5209d557638e8d66aab701ac0bc555987522bf2950c06d2541555e1868358aaab33c410f8d48aaa711341435551827e0792a4ec6332939551ea099546aa9f189428987f0a5ff01dc97f554d99a616daaa5c30d06a15526a368239046201dc2dd55478472517429e55459f2e09047e45543aa860edc1d08c4aaa872bdc1cf8accaa83203c836552b8636042c1a84d51aa563542a9fc4150fdd54f63de8eacaa7722a422d553981da45b2a9bc80d20d954d632291d08e570f0c3954ff59fea16daa99d4e928f154c615087211b493d4e1e183191ea554be40688f6841b08341a8552d8c6210bc3d487faaa5731cc10f8cfcaa53126429e55278772116aa92c1f929b9548e8cc8ecaaa43229c28c530f82ba4c3aa8fc71f05020a72920c157262903b60769240a4c3176c2b69260aa3318a42109519039554760fd8350aa37087c8275519a33245d2a8bc88b10b5545603b8234aa2746a43935511824604d4012550f87760e8c57b550d8f2e1f62a85d18d08b154068b28458a9fb10f41dd94eb1de553de1ab91f90b2148de2169236a9eb0ee41dd8acca9e710ec21e8bd8a9e304cc1ab4b138292065a55fcb1302a22afaa72c11f0049528e23d94a297df2bdc6a6814717dd27de41288ae93e727cc4fb869a90a7065c42988b0a9c71c7c65c54e18c4a18a45cc54dd86360092a6dc2bb06b13fd630885389fe3423481f824120a13fbe7f88fef04823fd2a6bc43d08722fbaa66c047266d530621d94c0a997463422d54c188723372436c91710d952fe23d94e2a1f753c487d536788560ce49b354b1803605e2a55c06d0461527609c81d6a03318cc80c549b82221e5c2c854738bce51caa4cc63d03bd5256225840aa903222ca3c547b827e06d28f2c04723c9512e5d59273885a49caa03c15127ff18f40ee53e9916638229f2c71d28954f8637a90a4a7970edc22d53c98e3e42aa9dec74b0e9a1a6a9ddc42d08b9054e322853e80c7018c0a9536f88424fa2820c4ab2081096612c936e86e712bc1b94e2d896a38b230ac77f0c294ee636594f6815b06fc0565397882a52529c9c05929814dfe25d94bea6fb12eca6652eb898a4baa9bcc6e926f94b6603092d894bb12d452e536d80be4de271ac6ad1c69487602d921ca6bb15b4a40533d8c7a5272199c3b306654cbe20c93e4a64f10aca0350bb89a242ea98cc6b5272515d602c8574a5fb00cc98c51a18076468296fc41d23653b2e2108ecaa58700ec9cb470584c21c12450c06711414ab6360949aa5471b6c951528f898e4a3a953c06b27794a5621893caa4e718cc9f050498b624122924c26926d9168603285a0a443111c955517d882a45f28fcc04f23f1484e31a947aa40f09cc9dd44f389e64cf28e8c07b23a1479e0279248a3ab111ca4351bf8c3e152c32b51b38c4e5262337c6430cdd46ae3138457231a526286bc6230832174432a91a72925406622e9229014e46d27b1c13703ad3d7e210862910ae459c0e593ff22e93d4e21781330f520d52116c22d24793d3620884529e870324a274f3d8c7617140a885a70cb617bc1524f23828a196a788c6390c461952704c3bb08b5381e7048e070c353c360b893329dff47540ee4ef9885a074a4a6c0a100622532779c63d028e0772775c0e502093b9e3248edf81ca45b276cc15f08960e22765c62903993b0e41481de87c70104135950686e700bc35193710d9200bc35185cb2646)) (q (ReplayFast.packedGroup 6 0x5596321844703c90e6e0a291db0736566a8f8c02f0d4e121a8a5c6af23e13f161a295b88b2b01ac01f8594938327047e28fb8a27b5594121823d1f2d3f1689884c7229527064e08fc5096244f24e0c4ad09763ec24dfc9c113860e5c4df567786ba21d494454cd84da5332a7dc02d29f559d615891f8a99b0ac4a66528b89f24a2a90cc6d5243109ce13982baa51709e49455673a072413c11f8f7eace3542c8b0566f8c56162ab36d66d1f2a3e9411e8f9eacdb59b41248243217d59b6864823f21e547c68f88488acd7448c875823d220959a63908c36accf174432c5665828a1104152566390021fdab30c55923c14fe618c83c327f1597e20a871f2832567a49bc4572aba22c2474c8e9126d597620795c6acb718e42e28654acb310640e5562f80e6529a7ffd62f0a793db67b68ffea75b08cc118867f27595606459845aa8e710ccac04e838c6651ca3bec77d1d050dce02d8372a6ff00b49bf549d88265272116c3c7045949060909240a9c31884a70466f8c5619ba71ac0371c69569635994d0a9271064a4940eb81d65692193c037064d22461238890a07712ac81d457d80e215f24a1c46f12853cf63d88f3c925b1884496545580f2515297bc41325ed58de2d79636acaf1dfca96864b06122022b2ac43b0872337ab29cfad09823f0ab28c41f0fdd265e3108623132d593e28680ccac9b10740e6564b8c762f02a4ec41d29395926097820f06a1591e009800901994c460fa9310a5ef4bdc0e64829823e20a2b22c63b0c723072b21c57f06a946668cc942cac8310f4779523b80ee48ea499c43d126558fe26b85eaac7b183430b853eac771e0c3b6853cac7319142db563780f2129ab1ac8610cad58ce374869aac6317442e68b0aac5f054c253562d8826475ab06cfad2c1a3f0a308c6110c06163ab15c41d039558a61fc916cac4f143429d56258cb2588e28f845a9fbb14547ee56218c6a1feab0fc4792c3b183430b8538ac371f4c74656198c42188c5c9549d884232a22b7c42d2939049e2b78126ac2f1324899549583825252b0ac7312a59584e23e86970d1a1edc2da5611aa221172b05c41303994526b05913b09624522b07d60b1f5a58362578fb4ac1712f4264912aac131af439e56078b9a2e2a5b0c5cd16c158162e68b3cac071acc35b8352a35710748d55601885a54941aa835303e65442affcf93293d4d3e09f82a49793110c15248298ade4d3a0edc63b1052076a591c5cd1ab50c6e5e492df1645049e18d81269877110c61d534f86364d3aa5dc67f297515e62c285790a5d57de1a195f6abfb04cc0d9557f8c42188c30f8b9ca9cb55fc81c50f1882610542e28ba2a17b0114a7250b990ae4b7a5dac39508ad2ece5da83b907462eca7c9c413082210545ac486190c20772152c63b054a07727c7cf93217a42e4120824d1f1d42f67c9824f048a3e3a85ccf91048e42e27c9cf93217a08f41248f8ea17b43c411f8fa29f27431c85e82431f2554ee42e953aabf705842f085b6abf3188430f8c12aa7f1884a9f55f7a38a57d61a28590abe7188430f8d6aabe310b40df94dda326537420555efa2f6116aaf2c63b11dd570631d843d1d8556eea7581de97d7110ca544bb5976a0e9c5f5559187462f1aac6c8a90bf217ec44f54838c7610f4a41555d91b21962a98c5d10fb552c639193968b4718e42d15489802652c2a22c0e5291146ce2a4958c9d9b4b7c8c6959e9113112c7734881887a308a3fac0bb0e4246ca19bc4431de50a7681c93c320c9072669581c9060631d46db842705ea33fc6d295c105fa33245f781fd082e0a0439087f5053a484c4a288890f2e044419b47f5998a1cec87541c9839234aa164c281059107260e48edf2bd20c0c17e82f52a6236dc63a8bab199233fc6a9841903fa0a041cc830f043e511421487f50dea094c4408ecd113d5116ac88db90e3e51120e4cd2b060607241d98c74a6bb18c43d087f68393579417a82fd19fe2eac6648281039202ec6d2510fa3ee1b5c88751c18c664a5276fc649088e3b7a5f7d257278e073a1c2c38505992afe55f8beea00b1b043d547938f261eac33f91c09bd718cc9ae4d75805e37aa60bcd752aba35da55fcc17157d400eadd8c4b18860e5c6294afd819604a40e74aef95fa2bba7b6cf6d049e400a7ffcfff200a09347b6452d8a6a14b427e55ed83fa1bd486355d18e2e5742af5c231295601dc0d855e9837606f4595422d82b208b2af3d17b1281554632495509ec718cc21880cb1ec557961e2906c8feb4f44a1f87f4abc702c48ce55e19fb2495c81c47ed8e3e1fb219ac40f0669577e38f917cabbb10543f855db8c6648d23cac6e50f29538e140841710351fb63ce87eca997221c40d8329053936862fa87f0998b33146d18cc70e4236d2662ccc50e3a538a662cda11989226e1d694cb265d0db6187843908a6226c1b655d98866102a8cac4192329575e35e8734abab1bcc846436f87360dba589c5cb1625574e1cb84529a17574c6858d12aba70ebc1ce8d36a61317fc98455d18c6246baae7c41308b157361d692f7265d572e18f838c95fb0ebc1da8afcab931e4c3db55878db61a6a577cd1307762bba685c3a31a1546cea189517236554c6ac38cfe839310746db8b17022e072442d888b2a615666acc8858a32b465445595c7875e115a116c31f0459) (q (ReplayFast.packedGroup 6 0x1f943f196871e8e3d9c7b48ee30b624c0402c87b51ec21b947958a5d1e6e24a63c48e4e89d339b44948e5d09d239143e987cf1e8d39162c48e450fa63b5a722ce47097a016c24896970dda09ac11d8e550a0a4a1c25e802b1cc238fc71e82e12572390c724869f0dbe38b47224e559c8e433c0808e609c8f064c0c68e3e89d339b427487cf0afe3b8a274ce5d12525a5c7368e550dbe15fc11d83f7080a160471191e705f60acc1588e471cc2433c0bf818d09d24e446fb50cf897a4ada730c029005637da723c7cf1ec113a625e87cf1e6e391c7ad84e9031a1d545844e55925239747368e55097a08ec9654e5d9cda39742bf826b0f9e37b272ec26b0fa63782494c6c308ee09ac73687e70c2e1024306860503e624a46ed87951caf1f246f849299252395c7938e5f0efe3cba72bc9291cda1b0c23b87e70c2e1024306860503e61e5472b8e5f0efe5aa272bc7c9215124a673686c3009e24a472b84d7091d395e30686c303e611dc30287e70c2e10243ca87c92d223d22494c23b1cda24a4b4b86c500063b5402c87c91e5a395c487891310ea20bc114835d1cba3c842688193011539762d887b89caf4ee426887cf2d1524a6b4b87531cbe24a479387551e521b7cb4f4929ad2e1b0c23b87e70c2e1024306860503e61e5437087c91eca1d54854483f8f825a642bf8f028f7f00a404347a78fc6393cb4c452b8dca1ed2001c26b04761f941ff8405071209b40018dd71da23bec72980590d9614ac782883f0f4e3bb472b8913125220bc777890d0dca06243df85ad1ded395e3f2932d0ea6397c8cb8e611df924a63658059121e244c43a91eb105e4a2424b814912191e9e1358dd704da3bec41f80590fce185c204860d0c0a07cc23b86c30f2a3bbc40996970dbe3c0430681f308ee18143f3861708121b0c3ca8eef009e09ac6eb826d1df620fc11d87e50fc624a478187a704164012494c6cb0d421f3471686fb1dee3bc43aa94c31df91e9e30681f308ee18143f3861708121b0c3ca8eef0f4e38dc01593bf0afe3bda41fc4c9097a3bb477786e52d2d14ae13580031bae3b4402c8e5304da3bec11d83f7080a499c43e882f107e14ac26884c91dee3bb42c0964323cd14ae3e08f030f4e38dc015852a907f09b40018efb1da208ec729926710ea243c365826b1bae0acc4948efd099e20fa494c26d00063bec768823b1ca6499c43b91ad04d6375c15982b11dfa37fc72e8eed12521344b478ef692531a7c7688e5324ce21d448787ad0d9624a437d8e571cc31d547804e5d80521a7ca57487b8a2a1212001c26d0476000c43d8e611db6397402c9223030e21f441790cf1e2600bc04150cf84da1f143e58f510afe3cfa730c7c90005397e3f387e32bad395e37096972d4d21ee136826b0f9237922dbc7e70fc61d4c3aa95d71bcd000e136840507fe0e24135823b0fca000c2db95891be116de23c87e70c2e1f94204860d0c0a07cc2db8edb1ca23b9402b81870dca1e54b4b87bf0d823b4c2d68ee3121a3b5c43d882c8b6f01642db86e51eaa3984867818710fa20bc4868f1b011613447a48e558afe5aca486c4c9274d16de02c84790fce1f940f996970d361b042db96b30f7e16b43f2860d0c261edc2dc45b78b6e1f9472e8f551e263d440c387bf005e02242d6882d1e7e21ee8d6928e8b6f1f942db8f551e261efc26385ad1e7d16de3f284d109923c6c4398f0e800709b420283ff071209ac11d87e50b6e5a5c00196bb2d725a24b5b87bf2d26165c43d84bd09923c2243dc26b2d7e376a001cf770fca000c3db8df0800721ec0018e5490f71f943db8e6080070d7c0c38003121a433c79240038fca21ec43e884d105e000c0448597005e1efc78d4e558fca5a822dbc26b1eee09b420283ff071208ec36285b71db6374c7288ed51dca12f472a882b23d64acc24b4e55830e12f404545b784d609b411d85b70dbe3d546f88e611e5a12f4867818710fa20bc04545b784d63ddc136840507fe0e2437596c106be371c72e87b91cae12f4362860d0c26165c2db8497118a46b43e78e5f0afe4a3472a56c18d8a09b4135823b0c1a184c114887b10fa213441788cb0f72165c2db96c11e4a395c6ed891f030e38ec00184c90b023c22b60c26b0476125cb5f84bd1cba5a2448f85811c815afe135823b1bca371c257891f1bb216046e156bd9e3a12c46f956bb9be23cb42588f1aad73374c76a84b11da524a67688e531dde24a478256b7ad6a378479084b11e1d5ad6b5a8dd909763c22b5ac4ad098e376aab5c7e52ad55ac6b588f0f09823cc2b46d68d1e0a5ace3e78f66ad1b1f24b4656b1898a132c78556af9e725ab63e48ef0ad571f2477656a99e0e1f247b556a78a4a3c2ab52ce75095e39eab51d6a3096a130478456a39e3e12bc78556958c0a184cb4a56a18f6e3b92b4fc7c91e595a7677780671da15a6e33687bcad331f243e38ef6a4db16bc0d2926cad2f1f9c3f281f308ee1b0c34d56958d82162ab49c6c90d963b52b48c7d30f8e3c12b47c57f2d1b1f04781568b9e5615fc79056899e4a3c4c2588de4ad0f1a8c3508f18acc710a4b3156858a961c7449656838d6e09b41598214ad031d5c38682990e4d4bee23592faacff0d0c92b4e198d963862b3ecf7b049a091c81b4eb3807e3acab3dc43d0c76475ab3cc41f0e3e24b2adcc3a308a5) (ReplayFast.packedGroup 6 0x914734800327521b0400d87e70fca07cc0818df11b86412437392671b8e1a6c2ec85db0306257a1c0c01b1e06392c12787b6835b1e9c785801b070229740d68f511ece1b24b4385b11dc60f4c4878e411c971bec3a98e4f1ed1390612387b7820637b21e9c5b11dc6019c36487e510ea47ac24b85970f6a1ee436f835d1ec24a2495482471c4e03dc6f641ad8f4e3a941c081ad07a516c63f286e706fe1eda0d6c78914ba181430981ad0b250f4e1c08f0b00361f9472781ad07a61b2472587b50f6e165c2d8837f1c823b4c7198e51267201949914e4b8702393c3738ee90702006c7858e4f035a0f4c720c38114ba393c033801b25e21a7646291ad1c950f4e7898e41267222dc8f583d30dce487c76d43d38fca1ed43db859706fe486476d41ad9e16006c00187e527360d0c0d693c70d3a19fc35e83d30f6a0dfc2cb810321ba3c4c6f28f4b1db600bc90c88c5235a0ac424285151c1943766f98ee9048e14aa49ed5890df50e063d384910036000c3f2860d0c263c3c7a48a5d1e8e24f471f939b0cfe1ed41c087b6927b12443f286130c1a24f486e8ed6ad17181430985929c0f3d048f28e068f4f1e9c730cf0b1d191e9e3d38f0b0f123982b21c7c11c9e590a626cedb0f5a0ffc2028efb0716090c1b08c4caafb1f9c16b957cad13010427b9270ab1337ccac1c2471dd139863d693a714ba5aa23d3d5892c661e9cac14e4b9ed23c747308e4aa737012c9cd564394ba3d1ab19c7c12baf47f47a355899e163cfc7278f568f4f29743d687a72d51560e7859582ab0f393c7ae55839c9e4e9e7ab87c11ed1393e3f18e4e9e173c2c27a86130c0a47f42c552238486488a8fec00327525612703c5151c0d3c2e001938e88ff1c74748401b895211fc00d91fd238a5adcac18f0b274e5af2785d587096e12c478555879bba12ac6ec5583803612a48e2847f23fa5adc6ed8f0909863c7ca57cf2f274f19a49d3476f8dae1dba9d3c7e30f0620128fece8d08fe006c73d84bd1b9524a68fe8ddd097a3c7a00dc01b00d2183423f8617020614ea2dbc60d0c2e150a00dc04108fe12a4001809d003611dc342868d0432040c25483f7080a16dcb5193a724de19ee7928f1309563cca00dc4a90006010404e84070c2e0fdc20295832b0e006ca57892925a5006e30b8407000612a402095832b0e006c04e847f07ee10140f985b725ca06bcac494210cf6084aac4c617080e560c07b80aeab0f03fc07c80aeab07000c02084a9080a184c0f98025294a560aa57c4a908fe52baac1c47f0952040ca57d1c50b6f16dca578f2109563cc2a57c4bf095a3c7a2dbcf091e1612cc787447f8952000c2038617080a184c0f9847908fe16dc020806f2722040c07e80f7015e471401296b1294b49c4972810e925315fc9d3447f88fe4dcc2548929238a3c4a494c47f099e134441fc7e31cba52943e487c1107e297479b8f4712523da2a52c60d08f207cc30287e70c2e102436187950fc63d2479c89291ed539763f28f0f1242397478d49218f921f047768a5d1e311c9e38687550e4d16de23f8dd9094b12a48e2447f88f21f9c3f281f308fe1a6c25281f30fca1f9c23c847f0d361b84362860d0c0a185c2048795251a4e4426084c509921a8c23784a9294a37746e98df11bd2149c6e082c500be07b42db84951bce1c343a4891d1242242443f878f044e37b41228a5d1bad52960f984790006101c20286130082085ca52927125ca043c0129421283d52960818f30a74f4b940d7835488ff4e4426084c5099211fc25480030d8219f46ee96b11e6e0104037809d035e1f3c778467d8d821af4351846f0a4e4e9c029807900f601bc6e38dd31bc2379c6f68dc10d9614946f4870d058a19f48cb8df08cfb07b43c7836b0cfa21fc11553a78cfe129c36081031bc237b42d687c11be14e46746937383e61adc1a748738fca1b944395371a59a52948e8530180ae061c48652cb9d3a1f3c73652b39e061f3477b5293805e434a946c7e70fca11e4b19400384ae000a943c5b124cd49ee4168e55a35a3952933c7e50dce1ed2867d0cf1dae297477191970f823b928cbc7e51cb9433e23c87e70c2e1024306860503e61f1c77287950d821f3477150058fca5622730c4af2671000e13480029cbb1b942d687b49cab1a8c72a4e5789923c2a72ac4c9252529763f287e314b9392641591eb2566486252ec345200914ae3f287b50f6e165c1ae852a8007000c1368e8c935301649b948138f063cba295d27b243113a62d887b4869f1f9c3f284792b0d000e736800304d613a41a78dd31bb209ac4098ddb0fa637842d78e570fca14aa409c6cb04d608ec25787c91be2204c3e9932d0f9e37842db8ded0b62050c6f44813895e019c40944958f02397a1a7c4e91cda000c11d87e50fc607cc3e987c90f9e29743609005069e56144d484951c8a132494988b7118221d44188e490b621ee43da835d0d8a1b94ac18ed49c933b947248059031a2432722c7e70c2e102430686051e363c2423c879493531a8c34f8f1d1e2a1dfc72f4495897a016c11d800309d239b43e987c90f9e29743f287e3200a0d3c24a8e331da600ac0c69370892b12f402d86c92b0a1f2411d84951352391224ac6c92d5216c424a87b89c8b561411d87e3100a175c722835d0f723a92722d28910ee46b49498e7494bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc24a80030fce1f943f181f30d361edc4ed881313aa1c744e647b7800607cc3f287e70d6e1a6c00893370046007c6f7800104863b5417593108efb0f4c9c8467d8fc61e241fe43d387a624f471e85251d3116c612380591c310f4e49e85b11c7a040c36384950eaa1a7c00d80030fc60f4c33e91ad0efa1edc2e084dd1cda093c6308c5f0f1220fc017887b1b9a1c8c61782b11c291ede24a869f0002006c0f98dc3049e1bec487891310ea20bc3db8f190d824a3472292231da51ede34f801b005e21ec6e68dfd1e8e1b043db4dfd803600bc1278193116a4e4c48680551bfa38440798e269bfb000c0f986c1275238a26e1c0031dda3bdc78188b5275238da3bec93d092a38f42d887550d8e040c1e9867d235a1df43e78eed251e3bda3bec93d0b621df233ec6c70eaa1c3434f801b0006244448e86fb2772093c70e8ed087a7125434f801b1bae19f448886fb0f9e1f243e98ded07a6378233ecdd9092a1a7c00d8003235a21ec6df91e50fa619f22d8ce3d02061b1c24a87550e1a1a7c00d80030b62244448791ad10ea246c52e8e331bfa37646f6887b267236fc7258dc29c67000c70ed2bb26d137f652e91ad092a1a7c00d80031c3a15d47698ee310f64ce46fe8e331c970ac4b3f4e1d8d8e3874123805904520d748d684950036393c80291f11e3516c652e8479092a006c3f386170812183430281f31c9e39843e68e4b0f2a465c2d88ed7277219f472e4e619bda3d9c9dc85b11dc5393e52e86ed274e1f1c3c496429c973d241c08f6a9c7b000473d467d9bc2137433e4e1d8a4e3872714d28d1c6512560008e29092a3c9a714d3731c5212547a54e29892a38f47144e419eb61f048cb90a89c7b12541c08f5c9c533d043e691fd1eb537d678a86bd12432484722493d80023c7c9b98f330d3a000478f93731e6611e43f386170812183430281f30d821e5452e96ae91731f9c3f196088d3b3cdc3e087cd1e72465c7984143aa2621ea000ce4f0006392c9ac8e4b1cea22e42878511127a050c00084910036000c30b860d1bfe1dd42d08f4b1c1e3b7415891e501e6091492b86c11c4a3bf41a1869d1b8d24f600084910c2e183472f8e291c1d22e67258e75000224f46fa8e5f1e961a9c00d957d1db638f407988b91c1937d649e80010922006c6fa8d850a0203dc7204df59c9624f4abe80011cbe050c24886170c1a1d6c76e82471bce03dc29d493d927a392c0a180010922000c30b860d0b4239847838df501e637f412380f71b7d37d670e8df5048e03f46e04f078922185c30694fe9cc3124430b860d1c1a38a6079853a927b1d4c7258e750002124400d80030c2e18346ff87750b4224f47a58edb0d4e22e645c887a927b183430b80030922000472585a11cea39641c891ad122239d435186c9003638a407b893c9cb301848204e538dae39463a882dd85ba14ea725c49100025872720c0011c7b124430b92389c0b144c2a94dff8fce1f8c35e8e408287050c73a4dc780c24bc22d0c2e30a75121e36b961c8287000c0a18e511c0a1adc0a186a71bfe00e408880010036000c71e9585090e297445b88c11de247ac4188dc71bba010427d9271264239642d08f389b8f016c6e34e3d82225a2a702cdff0222181430994b91c0938e6869919f1c7938160a18001000638147288f329c0b38e40a180031c0a143c3ad8c669c0b050c000800323ca381428a8c6a9c7337fc00d87531c721d4c0a186a71bfe00e400084910036000c3f281f31e66143c62c89cd090a140445d8041122e085c14792b5277a3d3a0a1cdff0002006c3f387e302863cd435e87350ea6392c7998e398d924cc20a1cdff022256146ff81110002006c30286130b261b0452e814303e618343f286170fce000c00d84910d8238e42ec85d71392316462e869b0a96317c3a685389c7329743608491000638e463787ad0fce1f941ff84050f62277c627838b2422587271cc6c10fce1f8c71c8e4185661cf271ccf4b205a42a20a1c7e70fc61b2499887530eb21cd47ae8efd1eb220143e49263028642a26ffc0031c9e37fc2888c6a9bff393c0018e391ca237fa71ec6c90eb64cb26ffc0031bfe4e6c1a186bd278e0ac47074dff80064ea47298e411cc20aec71e8dfe9cc33bf43e78f4a9ca7000c7ad82bb1c2139060258e530d6e000c8f28e409ca7000c728c50f18d5393e0008e7e90f700d443d4e4b8eee3cea720c0032a0e383a71ec7cf1c1938e60008e3d1c72000c6354e398006143c2888e43057637da4afc6d90a5506b63e681ac800300042e091fd000217043d3c6050c26162a0d6c7d31e0500060d680011cc21e9c3e78ef68f4f398400081ad0efb0e043e78f0680033c2c0008e8c87031e24727400180021a8c34f96871e1e3c543be8f1c80030e04488890f122646b441795d700023a7224bc6c9243900068f581ad0f4e006c00181f30d824ea424b80011e363bb471c895f09ee3764703c05b0056371e0c6808892bf47ac3f387e513921a6c373921f1da5000600d848700024bc23dbc0030c2e18343028613092a381a1c0d5d70d9206b400d8381092e1bec3a98e4f1d59125e00193a90d9206b43d3801b07a63c147768e370072121c45b91eb0f6e41249338e530b2e019424b47b78d92124400d800307fe1014b4e8ed1092e091c2cb8dd70f725a241c443d3849e) (ReplayFast.packedGroup 6 0x4062243c6a710f506b60d69097211612d4840436b86d640842ce908686d7166c2cc9028857704248fa41ad835a423425c907e835b132c25990828287236432a401b803631c43798c5c80371bd437c8d8e800718b4b314001890e0aec00d8f3100025a5c00192d3035a3bc41a28f370f9a1f0c0a141ad8f961f4c0a1cf390db23cca00dc00300360004969814327520d140d691c509aa13ac27696972c3638dc77d8dd71dde5a443738ed12176091c1b541ad8006050c9d484871c7e000496983451dee5a5c362801b238a13b427584d51bc23cfc7908e470056093c02d88c28287000c000848702861b0c9cd86050c26163a0a1c4870002050c27581ad25663bea0d6c001028613ac24381ad090e126a0d6c7cf035a3d1a24dc49b1ea1135e30686130b6a374c6f88ddb1bc20d842cc8d4089371f4479f4487890e0e0475644878006000415d91f90fc647142f18507100a3cea204c421231653b215dc00300021de415d8e9087a7192c402436b905659dc72442bb8a8a0004b4b82bb26e6121a15dc0010a8a471430686050e7e00041b591c50936135c2a883d32d2e1f8c40282bb0dbe102226bc7e309e220146f9449b800247141b5849b09e2372a24dc003000247e417f83d30a8a1c5c30b860d0c0a135c2d0849a89af151400083d32d2e135c36f961c8b631834302969a89af00041e996970d8611dc3f281f3277a1baa204d6a91ead0f4e00091c506d61b0c23b87e70c2e1024306860503e61e5426b84db1bc21544b488de486d71c5c2a280012d2e000c8fc860d0c0a01fc1b583d3238a0bfc37e85050dc2126eb4d878a87a70dac03f854500025a5c8e2855109361d5c2d885050dc20f4a2d8c6d70db23d947a287cb1e01126e1b580010a8a154400191c509365a5c361847703e616c49b986d7057516c603f87e70c2e102430686050a0a4a343ca8c4d1ea9126e0a186ed06d601fc2a280012d2e126c282455180021b0c02780030c0a184ca7c436b80025a5c00187e3028613bc1b586e30aa259d42f188050d8216c4ac18f568d831d6c7ab45b198ce144c70a455180020dac36184770fca07cc9de450785fe54f21e9c75b0eae3d3a1b5c0010286135c15dc5452c39050e8e2800180060f4c2a28e3d00024da403d89208003050c71e937300020f4c00d82bb1e263b6c01786a70a1e016424288bb1182237c418808704863bec3f185510aa6192c3a98f5708d6202a15dc14300020f4c00d80030fce1d6c34f82bb1da6091c9dc85b1121e0afc43a836b0a2638048f280f30cfe38842ba8f170ea21dd478e436b9c7a4dcc000807f07a6151400d800318b2141c2e08e5c85770f4c0a1875b1c7a000400d9293235a24449dc82bb049e433c76842bb803600040a183d30eb64a4c8d689112772143c0018c67265a1b1c77487751dc1050e71e937308f200041e9801b00061f9c3f281f3028637fc78a8f4b005e1444707804705763d64370869b0d823d6c1b58edd048e01641588213010e20b48d693390f9e390c1a18efc86d737fc71e82bb1eb2000c03d90e2857737fc1e98e3d05763b7400193690e82151441f42bb9bfe0f4c0a18f150a22383c71e93731e960004017801b048e4dec0798e24828738f49b9878f000201fc71e937307a615140a18507000631ac71e8001049e37fc77e8a5d1c81050e71e937300020f4c2a2801b0006185c62c8dff1e96091c76e93690dd201ec87182d51ffd00060a1800126e6376c903828f1e121adc1e985450036000c3f386170c1a07cc6ff91e51e4e380c353850f10f622ec48b82bb0ea61d5c7298f2885771f9c3f292b51e521b5c3b88a710d35050e0008e7b02861e9c15d8dff1bcd0aee00081f31bea0aec23c87e503e647f41b587cd0f8e3d6c7b38e5f11721b94397436b88f21f9c30b84090c1a18140f98f411e8e1af43e087951e910aee02083d30036000c1ff840509ca482c40982bb24e24b342888e4d1a7e39a41b58ea48577000c74882bb1bf51e9e0a1878f9bfe3d2a0a1c1430f6e3a3473a804100060ffc202878f259a204c3d34921a1c620fe16a963c902701bc272920b013a49c40d7838c8f4f07cc3c7969525191e3e74c83d30a1e39a40f987e50fce11e4370869b0d82006c00186050c261e9c122878f18b11e9e0f987e50fce11e4370869b0d8201bc02080030f4e139404e81af1cd91ede0a184790fce1f940f98de51bd21b8434d86c102a737b43e087cd1be2465c6f0414387a6006c0a18de51bb2054c6df83911176237c3ab8e0482a70f4c3a0854501e658f20a1c3d30e8215140a1867f0f6e01bc30b84a701ee054a3dbc1430d82184c302878f89ca162a0a1c1430082000c10b82b1000207cc49080410006085c147860d08f207cc30287e70c2e10243ca869f00de0f4c2878727123222fc1c890d31c2600e43e396331bee1df627292e4828701041e987570e1a006c0018f130d4e143c3be821723ca0a3c0a18e0c8efb01bc02084790006101c202861303e61b043d384e5294a009424ac0fd283d0f4e000893d07a612543be81031bc91df69b981031bb512561e9893d092a000400d80030efa3c24792846f0d4e1adc3db939d14ba38ec7959339116e1e3c79787830e051e3e36286d70db21b747948f2d1daa1c343c781ed120d1ede0008eef295e3c843db86d90f963cb23dbc0011dde)) (q (ReplayFast.packedGroup 6 0x188430f8a769b9b194c8d394929b8b0efc2364dc3822e065a4c6c6230c3e26324b3c5d10b8a259a6a0d2730f553136a018c4c9a7f10cc9f74c6785024dba630d17b293d316621a87aa989b1ce4a1741d7886a075a2c9c6330b2530be064856e86ab108c1aa48c38ad2230a540d05f1efe12f48324a6989623e1a52ec42307920c0ca2f83f905fa3df24fec415283927be32395fa93b7025c0dc49d58fc606fc31a918886ab0c641df8354931f158c84a497988f242244d784af2149258e8d3865892a3296c2a58a5e8f8325444c7814712f11cfe7c6823f20b51cbeab496728dfb11e423b85690df9159639789d50aca258c3e086728e5f2754259872f0ce61ff439f49d592c61a34342870113a3156433a49c194b6297c349868508f611f453087350e3a3a3c7ae861a92d329fca168a0a92c712cc532847908ee156427e48b9917229c439189fc91731c7438f89ee8e7f11fc530472f8ab21bae2598a648973111c9d744b38dd6258c25988b9097226bc39744b98dd6258c25c88b90e7e12a4346868508ee25a483a496388ee22e423c906e91731bac25684c5097e11e44d790828e7f1bac23c8477211212b483e472f88f211dc397912d099644a2397c4b9096644d2375c72f0dd609e484b873f095e11dc839473f88f24202397c479210212a434686850e0e11dc84b84af20e51bae23b84790e5e1cfc254868d0d0a1c0423b84790e5e1bac39f878313811cfe8a484bb09a2131c896472f8dd61cfc45c87830e5e258a45cc47708f22702397c47908ee22e425684b91f5d1bae375872e939b00ec8a5496388f211dcb06473f8d0a1a34254873f08ee11e4b0787011f851cfe342868d095211e44b184ad0e7d258e23b847909521a343428fa91f5a12e43808fae91733ea42628fb68e7f13143808fb68e5f11e423b872f1f5a3ed42558fba8e5f11e423b872f096e130c895472f88f211dc89984b12285198631d84412c69157e2ae847908ee157c27f465f889a45b22afc47901ee460a23fc7a70fd21a4c342847908ee06b432f847f0abe1984397873f0cca18bc39a898d09fe265438e9077211e14447f080f123051cfe3d381ad0cbe11fc2af872f0bc611fc8f0472f835a262431786930d1a11e423d847d0c82186c728961c8cc306b432f847b08fa3ab433985e3131218bc330455f8c56497c39f87a7035a197c23f855f0e5e11e423b84fd0f831db4333473f835a2992333c641297d157e23f847908f6183475687750a7111fe2af8559035a1e9c32f89890c5e11ec23e847f0cc3190430d447f8ab206b452f87e90d261a1452d873508fd197e0df89890ace183c92741ad88f211dc39f865f035a382c73b84ab0f81197e23c8e7b095e12ac4d78e8c835b22e439f847b08fa19840d6865f0cca186a0d6c47912c626bc0d6466188f611f433086670c3522e639f8479211224c425687c121391cfe39f847908ee39d483e906f1ce212cc39790728f4f273423b847920de1e9c45c89af20ea12f47c0810320e127363d388b9135e273425784b11f0e040c84649cd8f4e22e44d7847920fe420c26481031f0526be254868d0d0a11e44d7907f12d242224d7c9af0962273484a8f8d0d0a1a3494549cd89521a3434287850e0126be254868d0d0a11dc83e907112d31e0c3804963897e12ac84048b98f4e24f44988785117124f623c8477127a41bc25a9074927b12ac2609082917322e43d3493188f211dc83e84ab211122e6254868d0d0a1c02375c6eb08f211dc45c4921899255ca45cc8b91f5212cc7d548b9897e12b47d946eb898e1baa43dd19925bd206e0f781f11035213e31493d329d91f063c78e7d1cfe1cbc84a47a794ca1f042f187a68f8316d454846fd812e13fa2dac6fd10f616d447d885722ce3b2c28a94ec8b6b16d431486590cae170445c47958aba1f5a37ec5b514ca18a44278a6508ee23e447d885d0dfa1e542f385d912c629a423c855d0f81230e23c84772941213e32b863708f211f432c865727ce174431d8a6912c657ec4d7473f909e1cfc23b86610cce39d4738918890f729942ae85b5109f11dc83845b58b6a2992397c6650cbe46222dac5b50e5e178c54847d788f211ec32487d68e5f16d42e0862914fe204c47d872e8faf039429d47c1a306033c072933d135d1cbe2ec86ff90f619522dac7a70a8a11dc23c84fd11861bfc3e0872f1262213c37684ff00fe27442da809712d116d61de85b5022255e40ca819b10be04fc2e5894b150245d4a4b87970bfe56da2dac47908ee11f42c8858d0f2e17fc3eb87dd0f5a172c2da8a809187151423b847909fa13fc346868501321c0a3e1c51320ed1f0623b88b90f821f0a45cc6370c7621ec0b8d49708f2584c0b889b890f718e454547c38c521f0c32a481388421f1e42b91672a9e3b2a3e1c54508f211dc27f85d1012e25ca3e0c8fb0dfb215c8b386fc8f4f11dc23e862b0f4e16343dbc797022254623d3c47708fa59ba3cac47708fa215c8b3957922ea04443cb85928f1f19a475486690cba198c75691888ef3548ca76473f88ee41f2397d16710ae11dc37ed175293655e2375c47908ee133425d91288dcf13e49c746e586f24c0a362c67f1b891b0603692e28b43015426780868aa3015c2a8459d8eb6317a2ccc6a50df51546016818704920222283c41f0e3e18843f8449b884e) (ReplayFast.packedGroup 6 0x1dcc83e90891f1a1ddc3b980ef08f211dc2af809b0726140a04dc68d0d0a13d4381909d0476026a2afc4a908f211dc2af85008eef00bc02d8067216212a423c84770ea615a4280909529a6410481d824304923f9c287905b209a096c8554773803203bc349866300222a4439fd65710191a4e008847908ee417482f8f7f20da00bc02d880d0ea615a428090610eee419c287903a8cc7198c00883bb076a289a331c01112b60ebc4ac455f8022019c346868508f211dc4068703216241f48448f8d0476157a1c9c01101de0064254806708f211dc2b484f5101a4294858907d21123e34836824f0abd03be03385670ccd008e1248d7480330044033866307ae03bc2b480190cce595c548401981de15a4033847b2a8a004433183d707aa03bc2b4847708f21e543a98319072a019c346802300321a5c0ba866701ea039c54887b5046a49cc47b907d2112425481583931eee26144cb90410f8210dc97b40ef8cc61a3434280ee8cc709dc708455f805e534a008c2fd002114e622285388a530efc8e444658ba2258a0b8d059215e0b147fd40f580ce11e42b1853c802306b4548855f0c46119400888fb10ae14a2008c01101ea15140d68a910cae196431b863b0b8205c44b3455f88ca267229cc3bf2715119631980f50202468a190cf71047e093488140a58e7e413200fcfe3208e0a648534011860600640118011003e0bd4988830901ea040c3428217014a1a3438189df00461a5c7c78ecf078a0f24190846485bb174432a40f5835a2a4407a853906120b744a845398a72423c34995090d261a142af83090e71157e29c80f522aa11e48a38477226e12bc34280230032004400f82f506064c4410b90fb139114e62af80f500ce1c5c3318773127a14e23b9c7ff0f15198e18486628abf03d434686850e0203d43468685060a1c1a29cc9eb14b61c8452f4529933a29fc96f8a0a81eb11e403392310ee611ec29c863701ea0c242e081ad152214a46ed855e8ee711e4033853d019e11ec29c86490c6e551407a85c1035a2a44346868508ee2634184847f012e2624280447f8caa23e442e847f12e5157e2af865481eb019c23c853d08ee03dc27f40a580ce11e4b0e87e3035a029434986850e6e198c07a40a58ab6029425987e314c227ac34986850e7a296c39189c081eb20147ae40a5835a1dcc461878f0f0e03d430291a31186156c3f18a911c1e02924e0c7891eb9230e34987e30d0a1cf433195868f1f183403394a28ee7019cb0f446588be119417a8e048acb12d42678fa888ff26e499e8a8a835b15943c7866700cf019c3b9847f1521019e3b98a910aca06b446187731522019c32089d4835b1dcc0d68a9092d3200ca1e48c38bc62982033c7731522019c4b487fd0ee62a44a3780668dfb170437e89668faf160c1a8477380ce1dcc1848a568ee7019c3ba806714fe187c3b987d71382151c53288c313be1dc423c84771c2213f404b85c112e6271632a83b72c4527063b990948faf1dcc31d87d713711dce03385450ee6156c70a459388ee11f4096859292c7258ca4946ff9f621bfc7dc465f81c6197a4cac5110a1e3f824c4c3030e0522e621e959e8dff12bc7e446d1932a1e9c54a466391722a54502872114ed16d6909859f8b062512077c7031c2102964c485b514c102368388fdd211d019e052806708fe2a7a033c0a5011a1a34349875100ce03bc2e082f51522295c54f8dff13710b762a6854714e1029634680a509521a1438082dc8a6f51fc89c42dd814a023449e40a58d261a3416e8641152214dc32286370bfe1d4415f80670b8211e434b8529131a198c7fe86ff1d563a9c84488fb0f6a42dc36892c7014a228c2cf8a8a8cc71a4c34682dd0c821d4417a880c8a531a4c34284352806251439c85830ff50b7634686930ea2023423c847b05b9023634686930ea2019c34284790032004423b8529153619a42ac866313821f8c8c483f50e0246bc72d808d05ce27124e0c6630cd227046e491890d1a1a143808e0f88f211dcb528e8c9b931a34342847908ee52cc945847908ee372254dca9b0d1a1a4c3a88a910a52151403385c10cb2383c4ea82e90abd2716a5989c495372a442a280670b82196447d91670a52383c4ea8a9b14ae384c53f4e1592f22992709ce0d153d1fd620e87f492d32a7c3d3899c8dd718ec4dc455f91f6459c4b48a9e81df11e423d864901de14ea033c56515222a6c53f854b00ce2a6c2b28a910d26384c3758a7f0a9606fc3428735153e1c748478e910a52157c8c440678d261a343a88e130dd60afc4ea852900cd384e2b28a911c1f1a4c346875123622a6c4dc899d14fe18ec8df88fb120a215c45992df1c1e282c1748a56813711e423b90b71f1a41f4844802f26f9019e845847920fe159454884b30d1a1a1423b84ff09fa026c38189670476099c2cb90510daa019c952409b8d1a1a1423c847709fa026c3814e1188f211dc2ae85009c1f10f4ae74e0d882a4f92705c4150be137363118dcc949f59048b2949e930b2614527493d927a11e423b907120fe12bc8464e058d26007c20582fd0519380e31184132cf5380631084152cf525e623b897920f937fe3108dfd882a49526fdc4bd1f5537de46b88fe9beb484c4a28583213937ce28f84569bdf42e447d4dc9a9aa37224c2c7a7130937969f188fa9bb7))) (q (q (ReplayFast.packedGroup 6 0xbbc17990cb01ee16da179c15309d20bcc75682e5080e16c41978613250e5a32309c001080a0fdc1a881b11c9a2bac6e581811c5d16c6000840507ee0d4417786ed0fca1f8c1c087ab0afe1ae492c85b08c0b160c1a945b1800239ec7328dcb1cea39fc748802d1c7116b6036825f25c913a60a982e5080e160c96542f385e63ab40a982e5080e0bbc37684e9070224a2274c3ff080a01b412f84e92376040c33d438d80da069404a84e885e73ab40a9840705de0b5c16a85b685df10148e885ad07fe1ba4b1b838d04724dc43f182ef05e6201a274cb07071a08c226bc02d00ae02221b0c00109ae0d8475a44d78002092c1228eb0880f0b940a98e870fa639b21b0c24b04823b42172cead1d1a1e1417282790e110d3e1a78361191a1c7464943618e461c7c690434f9a4632543908d2c85cb3a34756878502a60b94384834f1bc2375c3c280010fca0fdc1ff87e3080a09841b08ded2b7a4e641a886d90db616241c596b509ad0d866f087d11bad0d3e6eb93430d1a09846f684e92ad61f146f842e59d1a3ab40a9934304c20b94274868d2ad63a7475287c51cd90b967468ead02a64d0c130823b000216c475e82e50cfa181476342e580023ac475a840707fe101426684c7097640fc75b8ebb0a4e149435a86d1069e386c1728ec507163b241628361141918160008eb100b23ad430b860d0c0a184c9db8eb70d6a1a4c99d92b912be3b22349c0011d623ad41ff84050da20d3c1c58ec906c228d22d8ce8d1d5a054c9a18261047600b42d8867d0d261b4437586fd1e923c143668ee48dfb00b434986d10dd610141ff838b00020fdc1a986fd1dee3b5c19683611a111bf63e58e6c8dd73c0c7a38ee31ece4e4c90792228da30ffc20285b3071255aa349ce871cda00b43498f2b1daa1b369ca886b27251a4e016805b26fe20b441591c323d64e549418ee312be3d9a33ece8d1d5a1e140a993990db239b474387cb1d4916c62d88e87097639ea2d8ce8d1d5a1e1494b8e87098e39d2197c0010b623ad4763832f1c6116c68fd832d066238da133c06d04ce4b922ccd2fd24121efa1fec06b013a0c1c181880686d3097c9b0428580b253ea141c6df1d31054e756867d1d5a00042d881530d4a1a7c36886151d81054e3498ead0d9a054c2d886fd0b3239a402c835d00020a0c1428911121e244c8e191eb105e11ac1fe83691d910ff602c8001200a1ee42cb92191d760da601682071ba20222142c6cb0fc60a12141c5b11d5a1b340a986930dfa39a436587e305062444142c3fd0df50a0e1b482850b621b3473486cb03da0a0c484436982a6298a142c6cd0b621a4c37e87af0b310a0e75686cd0dd6054c2d886930dfa1664734836706d20e543ef87e31b32318c2358d63082a115445488ab22ce0a0c65a82e705f633bc6cb82850e8636f444f428385061c6c6d0889e8dfb0004123824d1d61166634985b102a63ab436686eb00021f8c37e8ec51dc211ac3658059045221d4403890f0ea6166237ec6930b62054c75680010fc61b1c39e805904521bf443a903f121e11ac3ac93b9100e1dfc760473d8d9a39a237ec6c7045221d448787e30b320ff63a983fc8d271bf42d881531d5a1b3437580011bba374c6f48dcf0d961d6435282410b3224448e186931b8203cc0008dcf0fc636fc01982051206379c147877f0e751bf675686eb0df91a4e162805f1c3116c63498e8c82a71a4c7468ead02a611ac2d841538dd61bf40a9857f0d3b1a7426784c11bb11a7672b8ddc82a724a40a984cf0d391bf630b860d01ee14fa375c46b0eea12ca368c0010d4a1a8476346cd9d5a1b343ba957c8cf75a8c33d46cd84ba587441f93688283050437d4697a65a387c48846939d5a09dc9a144e98fca0ffc202838b07121b64274468d80021f941fb87e3080a1f5cade46858dd258da333d50b0399198e1d68a4e87e710041f983508b1b028496c44b38fc6201a23fc1fd053d11f600880c5259d11e680e8f7f0302403223bc0111d66009405f813c835b06b456483af158d06b61da83bb188103be006926880cf0eac22d401987864d52008c01108fe11e44dc843d035a2a44375801908ee11f474185e700ce2672008c1ad00222994077880d096626bc2b1893c896706b4548854714fd11e625987a708f22a7a259c4b3133911e60e087e30c6256ba033c47f0826188c033847908ee11f4b3891d702221514918858c8b27104cadc455f81c6522a259d27300321a1434b81d318b2164a23fc01114ad11ee3108e0a87274a1447d40f5881e0eb422b409b8c8e197a00cc019035a2a4200cc09b0c960064008880d01dd006600c8a6481370064532809b01df24c44bc409b8032026c25985eb0022202407a87bd01dd03d6033847908f615147fa40ef8c6211e423d8477135e52cc91a409b80ce15ac333401981de004404d880d00322a4404d8393131a15a4033847b01ea033c3ca95450dd61bf423f4393802220248ce80f101e9026e1c9809a8a07467439e4393803215a4033847901ee14f204dc01100320264033868d0d0a1c0c85890a5013625ac52483bb20da0f5c93988f70da1026e3ac81032129006604d801101de2a4400c84a90d1a1a5c3da86930b2e198c39f806708f211dc858907d21123e34366802f00b653144668831010a0ef4043409b81de006423c84770d26) (ReplayFast.packedGroup 6 0x22bc41281e91ff20b2c16c80f3143a27847f1829907ba1d7443488751d7d07a60f99047047e42c418886950d0e003c00e81e9062f3f8c08090910e7203348538635128a1fec2c490790a1e1dda0f4c0cf00fe42c40f99047062202c4082854503d10c4635486ad06ce429a160c291058226ec17889e083d302840f99047005a08fc02f90b10fd21a3c0f483dd10d221bc4388365125620bc8508761274a253c254881127320c4418b879f21590f761028207214e0ca41b3c7f321590d96365805f10d221c443a882f04524e941b38365095212f485790270b66421214bd0b1004e1a5434387392162009c52b89e7148e22448534293a162009c0f9904714b6295c21b83ef110a22a44918293052e116452389e707ba22463908a3c87bb3a5c74981f3208e42c4853875d05421d7c3f98241016200cc2a290ad13860f7483482751f12041402c84cf019e224404343dd83f207cc1ca832d06a6289214bc1f3208e295c34a868707ba279c14b899d8e72429a1eec6950d0e07e40f9897d08b610444ce919d128a0e541a981010b121ce44f6909120f2143c8534293924622a41ee8459148e279c140829314221d7417882411385296e34a868f03ea416c485905692fb1044209897c94af295c231868f14ae1a1c518823b0e0610a43f181f503ee07e40f9840b08d61ca47444a5788521f8c0fb81f914ae3aa42054a5783ea07cc518905b209a08f422f906c94630c0c4ee4a278d2a1a1c6264335872e0c3c19a4a2383ea07cc7ea8fd71f9e3f7c7f182c5048226f250fce671c2e0b1474a4a0d882659c21ccc399144a0e7c511478f89321e3a4e7c34707a1267e21d8a1e92731bcc49c402787de07dc0f982f9004e0af407e8a0c92f7270c4e9899f12f6273c51a89ca8bbf429c848875b214105860fa81f320ae411c12090a0804f058417c84630bbe15142b08103144e009c4e1899f12f6380c4e745df856e28c417c86950d1e242c231868f0a7a0414984801714ae025c25385df1019295e08293090a7a003c00b809d09ca0d6c4064a498826189c0e54a358a96380a0b0c44b056e28c417c86950d1e242c0108103004e2772010d3290d1e005c01081050a7a05840bc8097094d0586007801702c2126404e4a3185f203dc5064a278d2a1a1ca018734804f1a3c0fa81f3004e259a506c68f0d0e07d40f9870312ce2772505c46b20b52816210839f08ad28062f2923e93d757bc47947b786a61edc1a849e58c8607924efd2df14f5275607291dc939307d40f989669383188420a83af18c21c2a4dcd1a52cb526d631d85d1135f188432a47ab8b961eaa4cec40f082227920ebc63503ad24e622b89390fb5265e14091f28cd7178c335497992f228044fd871d13d926362b3924e931308ec4c2c68f0d0e1c0a4bcc97915261c8453949798e461c7c537497389824d7a4b5c1a71185259eb3e8f7b20a608fc821495f887a26d23d5c63d028e1eaa1ccc399075628c2335c6410ab219aa4adc4192b990e2e0fa838a8d3706fc3f1843523250e2e0fc838b0d0e1a6434d87e31a811a6e0df8687001e07dc00b81f9003a1a6c2058435248525660fa81f31faa3f5c11e8fd892a310ec8be436f861e0dba49ec7a922d524c60388079230524a6a7581dc907f004c004883e921f10ec7664909828e171c15248c381ca4ca2439c44d01c60782435c61f087a218639187c4907f190c33d80df03c51fe612690a48fcb171c32a47c9884e18bc7cd87c908b91f7e32487d7a2da55bc30647cb8b8e3c423e4d565002248823e2c415283211623e0c4992c711efe38b952c8b1f163ca63858a8f7b217432d47af9bee145a3d5c43d2b3607723d3c3bb0f47105452747a190ae459cabc91870fdd1e56261859885730df4a5542ad855a0ae4205478f99a649922a7c4b50a9e48149784777805e130c02c94ac8023029c02280108ee745b439fc3ef24511cf63d495a12a591c3e3168643086a11747cd949125560794053801087fb1b7c8d7870f07f9135e0c084d68dc31abc26b920921b10fde38786e107ed1c6e20a95c48ca718ec43086528dfb1e0c38446e38dc60b5c3728232802300448b746eb80225842368c0112c011b3600895248d3b0044a6e469b802257c2349c01126b91a3600890bc8cfb0044a88416d802205b233dc011261d185e00894008c2700449de40ed802203b2306c011203116de00894768263004409845b180221e8a2bec011236914ae008942089d300442be449b802246da203c0112449101600887a087fb00443fc43f780221a6a012c01100490e06261958e86c312d49928dc6865f010c26d848e85df012c97642e584ae4b6a141d2ef22ed09f63fe85b5281d054e756815305ca101c177828307020d8437680010c2e0fdc30683ff080a0ff424d85b32c6e0e2c370853f24da09f434e858106a215fc1978c4489370ff41ff8405071221cc24d857f09d23ce42608f1a89d313a426096ac89d315fcb55449b87fa0ffc202838910e65a321fec40512521bb433d857f00860ffc3f183fd07125a343f1849b0f7a0c2440243fd834a0ff224dd2630f710a0e177840705ca1bb40a98ead0002126c13e82830fc6201418287bc85070d8400086691cfe39a47328e6d0d4a1f24752920b1cf638b4141852a8937054c17282ef06c2318a179c01109350bbe7568153080e)) (q (ReplayFast.packedGroup 6 0x1f4c835827509da232442688c5108642dc2359013006e010c9a4902906d616ec0848065030a4b9c6ad8c5b023609041b644ed80e2428c364804321a240a49a484ed01ee1aa6849886f1ff519de84d80712146010c26d87cd0d7e42ca2a0c0712146132c26cc1032125080e03890a32136297c137807c8107487c82c407d8f9a42ca038c0710d6a404c03e84ef0406020c7c58eaf0a81020e809807100fa080c8498ffb0106136499f93808a474d8c85744d98d6a4dd2041c02b00aa08ec13b826d04c241ac825905915260cac041882d00c6470c814820724d619dc54d9086840713bc7fd92bd2a063f9483580310dce3e2c54984d9047609b4130904b0656080a26cd2bd1fca1e1c35a93190ede4a8c36e90af210e4164121887880fb01f4170c4f31f1501f684d80711ff6404c03f80550056063c03e8747047609dc136826120d6412c1958203212613340428523105a421c8e184d9040e1aa41708104840741647fd8055257a3f94041882d1056470c43a8203040e081414786772152089ca6481708e8f3fec35a87470f0e4af4275876f25463f94857908709764d923a3cffb21261334291908725461e1485b452380aa021441591eb243e4d8c82c9281215d01f6809909b031e00ac0388ffb00aa01f4814807900ee421c82c84bb253101f6809909b031e00ac0388ffb00aa01fc09f81b300fa08ec13b826120d64164031808280fb01fc84d852320961b0482c807d047e1b6c26c8acb2632133484946c19ff6015403d908706d612ec96b4523801201fca66853300fa1b7498c810480e3404c291807100d201d403990291f16421c82c818100562a5482586c12136289425d874723fe4862360c26d09de15e69a190b68a47148c8258579213613bc8e245799d42148c8258579210e1b0482c901301ee3e2c015818f09764e0c3a3c059010915e602785328a47404c29192af20b1148e07b8f8b047e148c84384d9230a14d42938597215e424c36780f31fca21b4854938d04ee41ac2bc891f099a1d1c814452381ee3e2c01b8ea11d4a2a7c8498ac7159212ec291909a959308fc95b4ac7831a063c835950321352a7e36a80f71f1608fc54dc4b724052a5607b8f8b047e00b403880752052421c9df909b0b0215fc80990b30302042498248c7918e421a2bcc0f71f1600b411f80591526022441691c3272a42cc41591eb1d423a942cb92190af2421a549c193031a426c2c09012952315fc8098e3521652a2e2bf8a7f8f9e42ca53bca71215d29ce29a8ffa85c30b848544a718a4a424a532c10903064c124b9d3b120f51d1e2d7909a86971b1c3ac823b09824cb448891ad0d4625cc961802f209609ac7c5433d84761d1c53290b3255a4f441a5833d20d656b4537c24f1f15299636386a308de1e6447881ed1c3a41623a3d3a9278e42cc1a187cf20d5120628787590d8e130435184810e1a22dc48d87468d3f432c857906b04be092c825804107c642a453084f109ee41ec849850f0f9e42cc9d4935706960cf480995ad00720a3c86991a90d3d29863e9909a91bf01b402082588aab41ec351909b047612a47508ea50dea1f4c3e690b720d642cc137904b0482416407b8ffb14c2138498692cd26f2424c814835d068201740d490132762250c45d85c511be1552530c6ed020613f252fc7d320d52896038807506d528761da879d279e0f724e1c4352c411cfe0f181e10bfe1cfa4d4c02f098e4ba2450c4c7276d05e6006800902f10d8e084836303060552436c5130d520814436968090f30b144d48879114126fe21e80f4933b104c2f8494f875e0b2a49ec4152a0124ae20988a91156217442b865b030a072a1b6c40f06d90ab600082ac9243176c49e473d8c621cf2331c40f0cc50b9600082e485df000417748918382554a244c03909111c9e12793008d3f1a7c393488589822482387c399137d1b06000936a8cd718ac335469b8d361c3a294c4450a51099e27d826684c7098c36046e784f21b9a437c4b51b8d1fb600093468f3f00047604777882e532a110c1ed04411bae0e095388c2f00e499a436d872e0db22efc6450c2d16ce21d953287d710b437543dd882e1fb21b3c3a927b50d961d48b12865300049b34317883e547a188c2491bc50966000825885b715b42ec87c085b3188463d42cb9be61952160c43d18750a5e18f815924790a562b5864327e10a4e1f78ee683d31f8caec40a383ea416c0f9904d058a3ff4180830701ee03cc07d8f8d1fce425411f8059274226ec85282990ef642aa019c415238e22ac8b393e514f5007e34a868f05b6007c11d898502c1007e858802701463e2407e8fe3020642440f480f71ff202840f990470066296c18882931d2e3a4c3f484370582007c3f990ad052e0a5444f83dd0f220ca490b429780660d9200fc1f3003e27ec4dd82790bbd07a634a868705b1028e85881f3208e0c440138a5b07de1a54343800f003a08fc18b82970162467452d81f3208e42c401380a3047e0b041498e971d2610dc0f440a383e6411c0168a5b047e42c418880270d2a1a1c7fc80fb01e642447f182cb01460b66289899c85973fe4079919d05b20a4c44790b1004e3a5c7498a57086e0b2c50881e983d225f444f40a38522028c1b2d1e323d107a60f99047005a296c11f90b106220a4c4478027086e0fbc1f583db08b2) (q (ReplayFast.packedGroup 6 0xac369907a80ef01847c58037202606340c0906b23a640a2030c02b20f600dc80980391d421fb4036904b294e0afc07e8fe5255e3fec05086e72126144486590af00c202f414c90a90e0a12a4273858d210d018628886af107220dc48c88bb2d024bf485484a90e09014e86590ae806f1b740fa802b1d423a9401b859700a601847c5826700da4a8401f93412136529c224836b021606749538383004a13a48b6828b0c1217fc305840b015e0d3423b406180a6424c015907b005e130c03b902900ae0184825939d275241ac85981870d56021441691ad090a143c28890a904b63f92030c077205200ac83d80532126130c03f86dd1d423a9404f906b255e022c119837906ea08248548061215e42dc96e92fa813f00ac83d84c3030e0924370407780a6424c36e81f51d42042c8e980772a2a41ac17782bf013e412c101908724d6426c0c98219005641ec261802f00aa1e540448fe51056011441d92e10049080e750807705de412c8e9906b0dba545404f802b20f6014c84984c3005e016c043931d1059014e01b86dd005641ec0298f8b0af213d426f909b210e0dac02d91d32a2a41ac04f88a121661acc3c3870280a700dc2cb826709f24d0484d859506d500de01b805304063e2c27c8262840700ac83d91d32052080c45e88ed0f0e4ddc84d84c70312175432590b708d62032101c0db0f0642da06dc02b20f64ddcad2909b251e42ca029c02b20f600dc9ce904b2126036ca53936900a601b48438f8b0962124c46291ad070242a4358877b29a1036e015907b006e4e7482586af0076474c81480db1f16098c25484e7210e01948e5849281b700dc9ce904b2126022e015907b09860b5c857808b00c3143cac787571b1500de36e802b20f641ac01b8f8b00c24abc7fd82032126130c06d809f05ee1c1416b8c5f21521d5c85740db805641ec2618055005e4da4a8a80db210d080e9c78061806e3e2c8358ea10952018484384e300f64da484d82ef013e412c957802b20f61abc7c581931ff601549d54061895200ac83d80371f1600bc83586dd00b60184a8a80dba052061c96b4061a0d600dc7c5809f0952018204fcea11d4a0924825804b266e570c169833b050d01867c5805b005641ec01792d1010d00de0fa806d007e529c15f80370b2a042c25484e7004a036c843809f1ff601849628492806f01b4a5386dd25423a843f6904b20524d5401b84a909f2139c849908700ca080a10cd2af1ff5080e015907b092623148d6958f011708248544037807e01b436e92a1294e3a843f6904b04ce426c015907b013a0bac01b9087239e4d0201bc491095a16ec62d8d1903fa32ba015c037214600ac170407184f23e2a015c02b006e428c2c0807120964e7484d906b0b1201f63e890b280e300b4015803721461ad40268533091e421c275909300e2416411f86d5153501c601580372146160484d804d0a66421c2c490b300e241ac016826523a640a40c492af0d821d1a038c6ad005a4dfc1968249276500de0158589216600dc027c7cd213500de2c0802b80fa00ac83580711516428a015c071214600ac3648541210d00ae03e80712146404c7508ea50406416412e808b1f1600dc015904b009e1b0c92482e504b2085c843807300ee0a9c25e8ffb20521b8c0c08522806f080c82c825d00fa022c7c580712146093401b408b808613c40d79360806f00dc15d90b2806f080c82c825d00fa01c485190131c6a21a4424803701163e2c0218218811712a412e84bd210e4be496691d1256240a201bd0131c6a21c441781eb0406416401b8f8b09ae022c85b902902fe11ac97a420383da080c82580712146090413480371f16404c15d90b31c6a21c44178284857715fc03e4037a02600dc03e804309e215fc13a80f7035e46ec04e80fd138e42cc7fd902900a63f9471a80a1057509a6101904b00fa01c485182691f16010c13a821884d301c48518241043a016425e84cf210e424c292836d10d221d4134822686db2a4403e43278b52129a134c52702e1080e2528202843312a40d7809d020601bc84984b5210d080e03e80712146080c1238f8b09e24712101c04f0d8609a410b8ea104320ca422f950721524e8c859807d00e2428c80982031f1613c408183010b3a424a101c6a1216e080c045882f12261bec3a9875b212619a4230420382fe06041ea837b205101f603890a3213613b4835807d00e2428c1b6908709da41ac2a0909b04063e2c809802b1d3e3a8c352824d09aa416402c90bb064e20b4415813f238621d40d9820704520c8c1ae83d108d642da26ac0712146080c7c5824d0d4a0db484384ed20d61504809909b031e134401592f900f6097481481b321c62b2c02b90af09aa245484945418d961b1c82c90af00f6097487144ed80e22984851436da026426c1018f8b00e2428c268805b06da41ac12792f31c0d0db603890a32026426c1018f8b06da01f6825804f274601f21b6c39500b61b24248818f09a200ac74f8ea30d4a0934044882d105642dc8e191eb08d6081ca6290d106460dac193905904ba0df41e74203a13601c485190130406412c2a08677210e1f4c83590b704ea13b423588c9119a213443f836d0b3640a40d192f507aa41641ae82412511166e032859b25ce0d7404b83d486db426c101904b0a8219dc84380712146) (ReplayFast.packedGroup 6 0x230440f804f0082412c8ef906b261a40a402e8942809f01b40fa8369004a059c18f9468807f00fc2ca8025021a16e201ac0fd04be4da407582d3057e4b341ae86e926163fec8e8859700da07d401190a30b5a16bc80990290212017401a906b26e2060c18f8155004a212c02091c323be412a01ac0fd1fca0284015907b006a11bc75088df209607ac40c40378046428c01b904b0082018411d824520d609bc8598071210e01bc04e81af009d01c6015907b006e412c01190a307c642a407e8fe5090e22dc8f580f702061aa2030c03720960184031c3e32151018601190a30d9600ac83d86a300c21bec48891ad090e03f47f240618046428c3ad84d8806f008c85186cb005641ec1208037210e01dc488932d00c242a43ad875514ed018601190a3048200dc843806f00ee018c8598877043a03dc7fd805f00c201a649a90b680c700ac83d802321461f342de87cf2136404c835827525c900ee015907b00734c74462403789b200ac83d8023214603f407b8fe51ff60e4493e886e804700dc82c8063209600e40118f8b005641ec9d888b723d600ec273808a807700ec2bc4063807200ec0118f8b005641ec35b804126a6421c031909b09f601c4809807d035e09bc04e8707216601a436b93391ff6020e60190ae80fb008c7c5806321364d6c81484fb240e00e401d803720b241ac1c7835f188e1c2417f83b91a6501c60118f8b00c6426c9ad902909f6481c01c803b006e41649ce81ab20d60e3c1af8af5188e0edc17e8d3280c7018c809939d00e1018e0118f8b00c6008c7c5803b26a6421c01c803720b200ac83d921f118a46b4241850f0a2242a41398fe480e341ac01d93a900f900e601d80231f1600ac83d8039213612fc26c403b804601c201cc4a90072412c35b803b26a2421a01dc02b20f612ac84980230dce3e2a01cc03920d612a40118f8b005641ec01d90870956018e3739092807700ac83d803b006e416411e80231f1601bc36d926b25ca49bc814901314ca42ca01cc4a900463e2c01b802b20f609ec38480392096040c3b880fd01ee0bdc3bd8301212605c47f290a90a220a64640403980463e2c254827b0e120c049034023805641ec011906b0072131c261909b2a06424a01cc02320d600dc82c802b20f600e403180832026027c82586b704e24afa04fc0590d5e08fc141408380c600e4011906b006e41649ce904b010609dc35992be810700ac83d90b3251e2304418828480c700e4011906b006e416402c802b20f6018c8548083013e4e7434386b3209642cc11f928f1352468445b8189053221d48148fe50022018204fd0af00c642a4386802b20f61a9c01b90590d9e00e4011906b00b200bc0f6846f1d3e3a8c041939d209608fc04f90b3251e26a48d088b71182062443a8907103e089c1148791040e0b0ca71889906dd027e01b9059004641ac041939d209608fc13b90af00c642a4386802b20f61a9c367805903da11bc04f868b0f1a1c0c4838787116e0e04849409f868e09dcade8587275605fc1eb846b28c5020e01b9059007200ac83d806321521a9c809917700b200bc0c7929c80c700e42e0802320d600dc82c802b00c608fc825939d2bea5a0a031c039004641ac01b905900b200ac83d806320964e7480982830d5642cc1a2968280c700dc82c90af00c6424c0808fe526da03ec7fd4063806e416402c802b20f600bc2cc937b01063f9201cc02320d600dc82c8059005641ec017909b0072412c11f9503212616647f28063215e4dec041c0f31ff5018e84d802320d600dc82c80392096540c8498277005641ec3b2877121521c241c084e3118e22da01cc02320d6426c35b827126ea421c011906b273a404c13886b7006e416402c802b20f65334a818fe521264afc857921f208223143a98757235a1c2485490b7267211ac8f790b2804700dc82c8059005641ec0178243004600e443e882f11964e4c044909b030e40a4935808a8047008c825802b20f612a425884c3210e424c36d9504807300dc82c824300b200ac83d802f007222dc46088312726022484d8187205249ac46340398072421c011904b006e41641218059005641ec01780831ff601842929093010e027c814867900c61214809850f04da3754854409f806e416402c8243005641ec0418039210e0184011904b24d6426c94790b3013e404c14186a721520acc96a409f84da4ea2041c039210e008c825802b20f6149c849826d299a3f942888487090642a46ea9012807300dc82c824300b200ac83d802f240200dc04140238072008c4168077a35a01da045d21f210d01de015897280c3416485781712709008e01b905900b200ac83d80390046404c121802f2726154484d902924d6421c01b905926364e542c190b2807300dc82c824300b200ac83d802f095212c426384c3210e426c84986db24d6149c3c3902927320d7c859939510d221d4112852502e100de130808b00ee01847c5802b20f600dc80980390dba4abc3c38ffb00aa027c41691ad2386036c835818d276a412a0c6c2491bbd027e3c393890109022e01b9013005641ec0308f8b2126130c045906b0622412c03b8039255e53347fd8fe500aa144404286171059022e0308f8b23a640a402b802b20f6130c03b8037202600e4042882d235a4ce4859808b1fca3f149d8904a8117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd430c8729007a14fc03887fb25923a22034c021047600fc032801701fa1a3c343806900e2467438181f503e62564a7283b900ed021e04689950f8501c60108807007d01a60fb81f9004e07a44034017807e11ac03280f7020608ec01086950d1e003c00b880d100e1f8c316835b035e02741eb84e5085e3ae429e890b2325019601081f503e626244b34057a27a43dc866823f1f4d00fe11d802103ea07cc4c2904d214a090482d402183ea07cc0328021007e03f4052403f80ae158c0828021007e019403480570ac60c2418380710ee218cc0434089847a440a043c1f503f248a40e883ef085a02240438399071206741d99252811348a4216921b03a1021e0fa81f300f7447c87b8241219901c634786870a7a537c3c5406986021a543438502807f0074180800f019a01c417b8069007e25fa038c0211fcd01a618082f7007e278405d8a16807f008403281f503e6416c82680a3048242c43b890a48043008403280570ac60c24180830705ee07d40f987750efe1e1498482370a7a01a407e8a2302c23fc47f7807100ee01ec03e8083007e0b142899037053227b2041c9e11d9a285a03ec43b087a269203dc2f7131625fc289803e80ef279c4c180bb147901c634381f5002e07cc91481d1065e0fbc216877d00ee162c1a0838b00e101de0fa81f903e606740d4838900e31c3ca7240698f0a272403240378d2a1a3c3438699148627cc5358a19121e2642010c8891dce019402b8563060e07cc01b80fd00421d043ba877114b6413412090a480cb0c1c4ee4057860e015c4ee4063883e50b4391924a80c30c847b890c1048e43a202bc0f7006f07d40f9803680ab509422d40538c56190c33785e50f1219b2019c6950d0e1cd4855871d147a272c01982e7142d013e3cf8edd047a3bf201fc1f503e6411482a8ff704820b1484f8771214d00ee31087c4806f259c3c280a4806b062c0c38f84805f47e41c3402b8bba18fa011c20f0d99004e02e80a11031002e01190a3005641ec00584c91f16130426c400b805641ec01190a300263e2c01d9093009e41ac005882d235a4a4c1c890a91fca42dc15b877f0e761fcc53f400b809e41ac011802b002600d401d8501212641ec7c5802f0016428c35185a10e4e3fec814803f00b241640fa86e905aa545401b8257215e412c363834b0eb2144437d8fe5122200448e191df2025013e0098f8b004600d4015803b0a02013c83d90a324f600fe015801320f63e2c017800b010d00ee0098f8b005641ec01190a324f6004c7c5800b006a008c851802b20f600ec26e85270932127484d8ffb00aa4bac486901302fe062498b9028807700ac83d80131f16008c851908700b64bc401cce55118900de02a8a728027002c015907b0046428c35180132152040c849875b0a1e050401190a30d961b1c029905880270f8c8258013215e432c82c803b0046428c01a806921661f3484d84e50115004e015907b07c6412c005802321461a8c36386970046428c015907b07c6412c01a87592126138484380f71ff600e4954400b806a008c851802b002642a401b90af00163e2c02b8759212613dc2aa400b807e416411d802321463a84752824f049a41ac005904a80af004c854803f20b200d411d8023214600ac83d80572096092c835855509ca13dc843909301fa3f9497e8e59116e3fec8f582d525e20ae4032902880af004c031403f804600fc85140378046428c01b9059007f091c1208f8b07c6412a01bc23b0046428c7508ea5006e002c865904b049a3e2a009c23b006a00ac83d802321461a8c0099059048e09041228f8b209641ac2aa84e509ee03dc84390931ff61d6c287886f1cb223147f291ad0562495c24483432025004e01a802b20f6008c8518013209609347c58555219613dc85784812125004e01a8037047600ac83d802321461a8c750801321c642bc36387550e1a237c12c8f8b008e3f942438515116e22ec45f91eb1236245c95a8725051e0cf401f40378046428c835869f14dd004e11d8023214600ac83d8ea11d4a004c004807300da01ec7fd8f8b210e093c8359249006e0ac41538fe50dc6020c2434037a492084c10b83390cfe1a041668233051a1b92005c6bd0566541c10a800b00120cfc19c893b059a1a2414686e5046100d601a8f8b005641ec01190a31caa00d47c58023214600ac83d88c5123a00dc11d824f048e093437a86f120d64164825803f1d423a949b49379057e0b5c157833f215e50fc3a4870d215100de43b882d006a3e2c015907b0046428c351803721360dcc3e687d3210e42cc83590b70a8211ac027890d050605fc0c4901320520d1c97c83d120b20d74114404f80b2015c82c92f9205100de416802b20f600d47c5802f216e00dc0bf808900b2015c02d905920521a14843403fa43a421a01bc911105a00ac83d802321461a8c01b86fb0d921b1c843803f215d00de416802321463a8475287530dde00dc843803f215e1d6484986690bd6201431885aa807f00ac83d80351f1600bc01190a30a6a3fec2d08a70806f2314015907b006a48747c54035806a421c01b90590046428c015907b219603f407b8103215e3f947fd90930eb2396201ac03720b247442cb86e92a6a01b40fa802b20f6008c85186a304be03f498592cd26d23fec1ae80eb006a426c01f9013116a) (ReplayFast.packedGroup 6 0x1da17fc62113721c2a141c47508e60b2c1f383e920790506213922d028e26dc09f9345028201d603a846f08e241bc2c0908082db1c8c28e416785ca266c141847108ea18e42d288e711fa195431082ff02ce26cc0b68a4c82cf11c423a86390b4a239c47e86550c3e26b452a843502cd0bfe172863908e211d42d293e911d50a0e23884750c7216944758867037a07741f4828305e7187c53e42e580062a3a134c04f248d05b62138167888e003a00bc427088e05b2001c01714aa059c4cd862b08de15848f085e512e209a454e8801000623dc2c1857f145a045c80742698c5615848f085e512e2514c54487e10c5209a412bcedf136d059e17981c704b2518493982ff10020b9454e816712e2298c51685c9076a1bcc3ce863d04ae23a43ee42ff8c5e4fd431785b524ba18bc9a685810b0649cc0df846f08e219745168a9d0f3a3c6489785210aed0bcea298a8885df45e44b842e590062a62141c47508e20a0a00bc01714f90b5e16b81dc85c30544a0382d7902e169216ac3ef1f35005e31582d5002e504454c42d585aa266c2eb8a890b8217944b882e1136e49cc51683bb002e2a6413e93d7153a2884312879d087627f216ac5d71512005c54c85c10bca25c417089b7004e2a7443d830114110b4e3ce83af0c4a27f200bc2d5050e0b5c172846f08e21bcc00b896d0776174c269958111a1005e17282d705aa0a1c00b82d30de610f4a388a2b075e46e450187211e9a27dc3b142d785a60b541728017087a096423784710de60b5c38b8721138654b450487a5145a3d8c20783af091e115445788cf09a617242e98a891bd625c216bc2d505a611bc177892511aa0b5a177d1b305cb096453142d7abc61462143c46f08e60a1a16ac25905ad0b4e00b941505a6266c2e082d505c20b94313843d12b6175c47b8a2885cb19a49318a8885c318f412b88172c810b4e12c801713360b4c209941505aa175ca7e8a8685a71c7416942d5a82a17944b8401785aa266c00b89b704b211bc34d919d089a02c45318a210a920b84a058a0885c31c8420894312a42223200bca9d136e190c16a825908de11cc38e8625082a4f944a388d70a2e14742a480b1130e18bc00b42d584b20b5416bc54914c50b5616a825913561d4c23784710ac241c483f92972ba90b5612c93d70ac21d4c237847120e241fc94b908d0de61bd450989c70fea0be44f442d394c629f423784730a92213a015c5dd005619cc166c62d100d0a1e20a8625050d0b0e8c783af2bdd0aee237847109321434119912b091601c215cc3db06cd00ce3dc8032850f1c749e993e481171264b1c8f6f2a9a15c42b9876d0a5a022c246807c850b12644f74283840623942d2427ba85a1c8c4a3827991ae147213bc56704ed059e4db8167133509de321924e84e7190c317867084e34b7c4f8426f837a11d423985fd10ce0772136c415293d09a60de847508e618f42e588a311ca095a133c62504cb1c743e24263812e06ca130c0970209097604b81b684b71c74a7642598c56178cb30425788ea11c40a385a48467191ca0242298776065c9e287d8844f1e5cb2842258f2e1f7210cc5d12c49085ea9687a929b5082688f8fc90486440a103c207227e12c48a64207899212f4898420388e611d445141f9884224b20fbc3a307520e7457441f5a0ba4194257905e83e718b43fd408782c249d4057401f810e007a0f6c11d02c107a632180db03c906760af948b0362036406f8068801f003c3ef4011801e00420c9c00f107d063600783f682e3003c1fe416d801e1f5a0b3c00f0f910586007847c8283003c1794131801e0faa086c00f0d2503b6007868c81d7003c33e40db801e05b2051c00f0cf5027e00785de8117003c3094083801e1baa03ec00f01d901de007860c80e3003c2db4069801e04c2032c00f0b61013e007857c807f003c295403d801e126a01bc00f08090096007802480671ec400540278c860086316856b2499007e4ca8fda803b44e429b915709923f0200bc0e50ee5003e0278027002e008434a8687001e1cd4855897905f2274c01989d6801f07d4013905b1d5a3aa402780170042289c01b9193086e007ca2b800f01ca11347fe8a5313320b1404182f91379003e513800f05f225ea007cead1d52464c00f8a2703e6413434a868f0d0e003c34c801d0e72033485591af1fce18743168077053221b44f9897d2cf6268201bc0270042289c0f9904d009e005c34a8687001e00741f784331dce1ce406690ab1fce00f414c82f113da00fc28980370ac24252027c027002e008434a868706060bf452b89d31376275c39b93c8804f005c5188021004e201a01fc61f007e25f403e804f0a9659ec4d08ecd12e9013e4c98ecd13f500fe52380651305009e0108017007e009c4e1880d0b3e5122013c021002e009c02791b100d201c45238983142228f43fa89e680e325f44cf845880d3281c53d88ab10ae4b7c4cc404f8042005c013804e80cb279c3fa8a10809f294c4be8a531332257c22c88ab10ae277c5034027807e1a5434781f503ee07e40f9802705d60be40f48433137a0af40798751143d00fe34a86870e720be44ee403d93a6272c39089ba802f008434a868703ea00fc00b803d14ae0bf423484630e6e25e4747804f232500f600b806501ee040c01f823b03ea07cc03486070c1e)) (q (ReplayFast.packedGroup 6 0x23c21a6c00310390d2e0018814811b0c64711401f803e02321a3c42d00890d168b387e12bba47b42fa8776868310ec67d433f8a1201e42a1433dab66002a19dc41b2d090ce63118ba2866b11ac81c42e5843e43da170d0f7275a43320f4c539247614a2022c62f1f36117402280a7889607a405392aa85af17b42fb87a92a5a164438b93cc85273b3439080bb25be0f94a8b95aa828310bc38b87f302810a1e4558592850b47141ac427b8856082c18c87b684f300c405e421987760862138c3bb059509be21d91d683c3215c8b381e084af22a447c893f08ae080e4d787d12a7d078600184210c5255e40e693e5021200c4419402f84264f44017414186b207ecad840ab8c9654ba008cdef237d000e53e81e10c621f8c00181c105ca02ac1499235002219342a3828714c50046008820314aa104c00182e5288a03944b88f0d0ba228ec32c851f2b7102ae0f0820314aa000c00882e50c4602aca968a2d21ae0ebc4b881410b8a17345448a630ada0a120f0c0110406295420982e50c4606ec23a8473153a1f8453e82570406295417281e11532004443d8a090826000c311829305da51145108971087617441dd845725ee4e5c45885132ab9095e477885511f224fc765954f0cad000e00189b68407095c001c00305ca18ec0088623037611d42398a9d0fc210842fe88a50406217c4a488fb039a195caa78a7c80070b9431d80110c46000c137827b0caa0fa41f088f911f60a9442e88570396044413885db12e24cbc8ed8183145a28ec0a087a906aa2952138c01105ca188c1378e8504f509be13888f70c620b9431d8011145a29f40559463235e295421983af02da2822055c2e50e2e09bc0558a9884e309e421e800304e2170431882e50c7617442e6897114c6248451683af1252191416b427985ca18ec13c42d7827e1264a02427980220b943118a550ffe2a6413c865711f6215c53e92df05fa282213cc2e50a9629f2138c63105ca004420c85d112e22484516400380220b94311827104f209ec001846f08e23a14739963f1cf109e617285d10b8a2592138c2e50c76004413c82d71482104c21e82e108ae22ac458885711b2299c13891bf06022a0a170c3a3075e28dc7a98a2885af09e4172863b0b8a0b84008862304f60fa41f0965b120a22cc16b425d8bce097216bca551476571c16b427985ca18ec54485c505c228ec13c82d79ea628b213cc01108320b9431d862308ea11c454485c52cb609ec47c88fb07d22174471885704f2077c2d19659039a033c3d68111016204fc1e2838f05ae040c0d842d788e239e408281b509ca4742149c2e50c722a2213cc2e50c7611d423882d684df0044172862308de11cc38b873104dd09c6008827114cd09be50480bb25be09e442d42338826054431e892882db189c05d843d25ed00460018a8f0022266a09bc6b30d62270a055c46f08e6187c2a587af237d00460558011026e458c54e41378ba225c2055c01108de11cc31081370c6649cc2e8895701561c2c923845d128e02c421888d712aa05b44b040aba4e618843f085c108ea11cc4ab85cd0b8a1c2c4ae8965127e02ac4a981bd2bc904de008946114aa074c206812d0c421f842e0847508e604dc0de863b087a09bc477813f11522ed40da413783a60fbc09b9487136d04de2e28a88824b0a4c0e940ad825620a4a27816102ca023c0d940ab8c8e15b40928137015602b40388025093e08ca055c6470ada18cc0df81e322da1dcc03883ff01550cbe21893fc8643379432a42f3837e48d4a3e850d009d0bbe32382ba81e31ecc01b40758bb64272008c00300222a3a02ac1d70c6a56844e1401782721cf40eb401185e601d44cd8017153a01544cd847508e603c400889b7037a18ec81e846f128a3a142c08e728023191c25c8447233a251400881e481e3295402a899b01e218d419083bb05dd0c860a086370c760aec4db40f180aa266c07881410bf217ec31d8a2d136e103c4a2948f2362044451d8a212caa114c18788ab1126538c19a8a090f2e51ca15dc63501ca078c3b99491017e01c2078c3af1459015603a8a88802f2a2417280f1136e191c02a801714a9015602a927314590a1e2ec82ba80ab18841d7805484f711d423981bd0c7640f20f0c54b050d059eaf3942c820f15cc0b5812323b103c631d832080eb266c03a800328c204b477c91632372074ca3a83f107de031405f81e101e2041c53a861f1519041e00186210c4a29b2078c0b1000611bc23a847301e22a3453689b113ea1f840de863d0e4623bc469851c81e318e413d81670c72165c52682e114720cbc0b181b101e2041a0b1c15902c60582083ca03145603fc04a90e1020e07f44ec432f872a050213dc27b13650786920807d01460782196c07d0e7d09ee05880c5017e032413d80a3118509ee2378473134609ec4d641678fc2059a190c1bd08e611d431087e120790b8623a847105c101d603a897086230a0c225863303c245b40b4860b02c2021c134428381be52120b3c47508e606f481e407582ce051c03a8977029226042259550828311d42398655050623e41f083df11dd01d60b38149028e0b9431c814106220c844db8149027e2a7451d807526650c86237847508e61f843108415207a0a0c7378e81030616047154311827e269c519844b21b501d621a894500ea) (ReplayFast.packedGroup 6 0x26d421087c711f5043621a8635037e13ac08682f3886a51f403b82f285f7191422640659ada02d403285470c3e358c6748bff0926110c152808b827e0b6a032cd6d016a151c6b180e51e1a0bbc04580b50a8a0bec581864703821264257952919a634fc38a874d00ca0f446748b891a7a124c65583a925be215429585d91de9019621780650fed022e05a82fb0a8e358c2ec808a85f735b405a854b1af90aee15294a9027e033c25a422995664b7c56d41718c8a12640b78cd302e216fa10cc5d1213902d610c80b50a7d086605a8ce880ab013c02a40e987e61e5c0888228816b0aec10c80b50c3e35b205ac64b01d220244c780b5228a35b40748d7f06ea32ac32b88fb22ce0fdc6be825b185e2e22074c2fb088602d422f80cf01d2451432b88fb10ae35b42b1830119564b7c5c481bf0c6a10d427582f3021b1d3408680370ece270a179c1bf0c6a13ac3f1853d05e612842304225837e18d41f540e9816a451432b88f910ba0aec17d91db1a7a35b422181dd027e117c06788fd104623fc4128d7d07c2358c0748519195503a66be8d630de61744325880d11ee345c11280e887c312642ae8eb909710bee05a8bfe844b0ed411283e085772c0c21d80b5158a0bec311861f04722aac00b8aed0576597217dc0b516062b147008b1b160602d4562847505f6119457844758c76195c48288b308e9119631d865706bf241445984fd2c2a2b6a17dcb03016a2b1431d8657120a22cc21d864b101a597447b8af0857718ec45488b110ba23640ee8659027e173416d8b04844310ec28b403b8e3a00ea003c847000d05be2ae952882d7149493f40b5816a0394786816b0576341457296550a2905ae05a816f06be088405a80e5057605ac6678da9121e2ec20b7c221016a05bc27c4221816a10ec110851505f50d7e21d851485f7088415d80b50876192c404847d0a662ec2110c2bb016a2c6c11083011631088621d803b0e3a2c4205ac0b519d1044e6558b8910f635b205ac2bb0c960394786880908fa192c4048d7f160635b42498d3d1712196429088fb10ae459c765957922ea53b412d80b9016a044c3cd87990e3235f417d82210ac60d7a15dc2bb08ca14fe10c8ae48a5b10ec5598b1123562b6a15dc64705761194296821909f313e4588452d81ca3c3432382bb08ca08642964537887614ce209850a8a5b2acc180864b101a2be42c983a3116223dc46c83d10cb244542e6855d161514ae0dd8d3d1956345c21f8281083a4f62291c635101a0faea1792130d720faa232c64705762e2458184650ba2148632c88fb10ae35b428fd2df19551196a018b030a3a2e242328d168a3b585405545198e4246ca28bc7230075145620a850b8ba20eec49b450395462b8c12d8ae089fb10ecacf44f995b6243c559447d809611f20b3c7210ebd04d62088940820f10540b3404b8c8e041c02580c5017e01f403881e28097191c0838135065a01c403e804a87d713ac39c4135885a04d40e7408b8932158c072808b2c7612220b7c0e502d73b9c46183fb02d605bc0b0945104d1086e666871d199d075e6d385071b51012e8b683fb07d61dca023c21b0096011c0eb418da222063227bc1bf2bb513d62228dc489db0acc85544eb8fce565a252c4991d72129209bc1370e01129624c86452a5212bc66984a489d34294273cf8d048e416a24fc0cb093d0dfe1bf927e89c317643c74023815e008c15e44df8a0a13fc35a91f6896b126475c84b90969137663d8f5f168d1366a3589631689135e2ed908a89ab432cac544d38932176415744c595662c6c8c78af089834c7c2c487fa89731914257853d19a616fc3d984a4896b191429e8cd324f216fa257c49923050abe322853d0a764a6c28594368113539404482452ac50226821823d20a501ee03d8089048a092c860420984120abc7d3824721ed022604490e8895b45d43f58b9f0e3a2eba0bdc17b1ee63dfc0c88f8488cf19fc23342398c42187c587423184725174a09823128da4bfa252c7150ea1030e01280c3015d127e2f087c0893713442628faa89271744581448d8c622482244c4fd00861412243c5d11621121621c8bf4890717345c944818c42188c5c3447da91e0f440fb906c81d3358c5818d171712173c4b1408b8ab61264322808b00e203a4b134477806e1fea23ac43b2cb911ce2398475095e29a223ad08309923e0a239d06f20ea12f47c0447187a207dca9b446f887a5972230c03700a9117e31d8ec2889b334c2df41f7889a07dc1dd83af15cd11360fb8af3076a341a223cdeb0d7e4982157c2af04111016000956687fb1da44428dfb22510fde68b946b1afd0fd61d083ad1a19081e10386fe87d7180c05743e991661c6a0b2c40f2ba5056e48288b32cb9032e0b2815a8187030c06543e78c42187c6d443e1a426270c398880c82b7056c012408b8ab6022a1b9c3a7043e1bd41b943df876607f419a40838c924e1c041439d889a1a6a1ccc72128f10e4620986668197032c012438ba36230721c4c84d000d0cc619887dc870f49448064383883207321c0c43115f90d7eaa390fc869b0d341af43758c42195c8d2942c86e7413c9ea9064855f093c7d042a7854e0abc205436f8872353a1b6c10f0049004e21e8c1c8007000c009436b80062532110c0030441001e001800686d3000c408435f8006))) (q (q (ReplayFast.packedGroup 6 0x5ac5cf863524524d343b1871713861e5c2c187dd211603fc01a416b8caa23f441188fb10ae04fc86b8d25077e0c6429c87ad2a621f541de81830f2e31ac0e59327083a32f204fc63b0caa23ec8b3850700aa019417e8cbc80ab0dd404f854b00aa01940ea816b1a022b84a168edf12922f6c46c89b482d701541ba828f03aa1cec04f854b00ca36eca16894911b224fc42e87231dbe152c2a385450c3e0e240b5834f0bb242621c4cc07136a2c220b5c63b0886077c0ee8655019e04fc0b5437583aa027c2a5805500ca36ec76f854b06ea470466643758a962c646138375175d0dfe614942d17a50d3e2e88ac0858b3414a168c86813f075404f80550aba192c402909485771574ad341d5861201920c3c5d1158905ae2e095a681730bf4643409f80ca0c24b18865911f6459c42b818705761c2403281d51dbe015430f82fd017202d404f84431792117c09f834f212a19141188a0b058a05ac858434fa12a41b408182311f1a08241c4409f8c3e140cb32809e82d749e40b5418785761c2403281d51dbe015430f96310cb223ec42b916705fa1cec05c80b5080e2f2409f8187077e425485290ab069e040c3228f8d06fe416c12384d9159d061e222909520da11b408184231f1a061c2624389830e2b3a05cc427017242521bfd36906fd0d8e8b38b311852096c61342bb860601920eac05507a502e608081d4813f2d7496f8c7c80ab0194184809f2c6202e201bc7e309ee143431881bf09d61284251803700a902e604f80650fc6187c157865911f618c446a80b9269a13dc8ce85090162146c38b89c30b06040484540b9813e0abc32c88fb10ae019476f82bb01722ebc96f82fd19990aee17e84068173027c15780651dbe10a42cb80b90cb223f441188ff104a23ec42b842905fa02d431d82bb06c61c5c8d9438396fa4b7c64f43638c621feca9687970de646cc3ee8721076a325a15dccb500222e5205cc2af0cb223f441188ff104a23ec42b86310c3e2c2c5628ab312de1bcc22194a90ca6034c06891b30e2e1feca96879715e21f543ee83832cb202e41b1811507110abe2a3854b1b2d027e0328309013d076e1da8dc2816b2f4c96f8b30813f15740328edf0c3e02d42a58c271a062c642e8809e816b157405a919d01e6134a05ac55d00ca3b7c17e84990c8a187c20382bb0b820abca0280cf027e076c05a44079a062f746438b6b0c76004215dc61f013e02d65988bd30fea309a04fc4430575022e2ae909480cb02d4032808b089a027c58884059b52305431d8460816b02d404f864b101211f21fbc411082a32ea1c9cc110a9a3002172c18307250a1e31d82ca816b02d4032808b089a103404f84652afe305431d8270816b103403283bb013e022c14380b50a8a0394786864b10120c1c6a58cf72a8e0f541728c6a850f01940458287081a02d41fb806501160a1c23b864b081a027c23280b5101e0eec22b88a910ba0b6c2ec813f213a196c3268492850f022c05a828707d504362b1810c809b013426040c3880e030a119c4410465085e2178216871b188c495418da4ee06321a4c34908090c7621e848485e710f44944141835e0e32078c4391409027e078809f0116019405a8545081a043423b82f2813f02d4032808b01e20bbc588854501ca2e7c1dd844d0c46104c4ad845719ee3494455961511ee54b442b8887197a1d9c39691610502027c088831d02810fde23b85d107ee30445cd863b0c461296209827087ef153460094ef171503c605a808b01e20fae6c3854d1b4d03c605a854500ca022c20683eb08ee03c408682f3982a18ec1fb8b9e81e31f8c05a854501e206fc2b685d905e6576c93286df0a621292078c64b0ada0b6c2ec863124ca203475488f709d6163c078847088ef10ec21e8bd687d702d42a283eb050d10360458b1082e354a425286df0f1d022e05a854700ca022c23b81710c3e302c2e8863b043319549f4890482e3022c10c806508ee05c417dc43b087a2f720b8c08b00ca0eec2e884990972187c05a854509c218eca5482a504e21954067813f081a23f4257952905f605c441187670f5a54343fd44e1811611dc25c806509c202d42a2810d166113861dd861f12b646ac5f4961517a512e605a854b0a8e365c03280b50a9611dc25a808b0c3e15142e882bb184d12d621d843d17b511de04580b50a8e0194325847709722024072847d096a3c3466c854723020eec22b88ab1b32204c5ca44b988ee022c05a854700ca12e407282ef1e1a33641dd861f172a256c8d58d1b2c2a32d225cc477016a12d62a283eb8bb20faa23bc0b50a96151c6cb8287816a15140728f0d2a5249e4270408b816a151c58580b50a960a1c58c8065158a11dc04583b9060e2b3a045c43d0c76022a23bc41106022b6a045c08b12510a1e05a80650c9611dc4048b1b01ca11f47868ab315f2204c1434477816a151c58584b5016a01942a28ae501ca0bbc257952909f21d2c3a684330e6211da25ac0b50a962c62230c62108c1124e55e8bd72bf2304c21d84608913188420a82ca88eb10441384465882a104c5ce4461882a09c62e88270889b10ec67b43f78826188c243827087e7188c20982ca80cb35b405a80650a8e358a10cc64b04310196032864b1606086640485d904310fae322849901ca14ec28695292b4e01c43b8848886eb) (ReplayFast.packedGroup 6 0x82e07a84110c3e09c20fcc4110c3e0d0413840f591125912074c017016a03a430f80f5032f18e42e38218826f0eb422d40f58c3e2e9466182df0176243c96f8cfb10b6235c07a81370bee065c3df851a832f152c17b8db0826f4b7c42b88fb05b903d65d2861f1136349a074c61f01d203d431c85c7026e0cfc20985f105d6595209bc6390b8e195447c8897087604dc1ed841306ce2df209bc43b04e103d630f80f5174a0dbc6a784130742114c45588b110ae235446c91610222065c09b8db2832f58546d8854b237e19642e082d6826f0e8420984531156204c28540f587ea065c31c85c70caa23ec42b80f5087204dc5be40f58caa241445980f50596104c5ba419786de065a074c1f905ca03a4228851c81d3187c31c85c70caa23e442e964101d2082c19fc2eb16d5082e30f86390b8e195447c885d2c8203a447d831908561144325820b069e0cfca9e8890867f0c64682833f187d082e30f86390b8e2712074c655120a22cc47e882310a20c64215843b27960d943f184a516622d1c225949504160f04074932686cb195448288b3279610ec1b2846117610d9632a88fb10ae10ac2099161059604441ca8351041613721a7c319166230a45e0833f87823d7a172cba505ca14dc2a583011b6107e60fc861f05ca18e42e3865511f6215c1758cd529262daa172c2eb19f507e630f843b032e18e42e38655120a22cc07a84a516e9065e693895b1749020e3f186352922020c4a241678ffe37d201cc039092d02d630f801705ca02d40cb948d1ae635f42e3854b0ca223ec47f88d5104a07e432480e51186470465587211202059c6bf8741233a25140589317067e146a0fcc01705ca02d40cb948d1ae6171c30f8d7d0a96194447d8887069e2ffc48483e507b25a141758d7f19561c848ce80b10541065e76f80170c3e0bf4181836505ea59142a5861f07a6171c32888fd10a223fc41288fb22ce0dfc4a28111032e2f4c0fc8bc0832f171c0a38065032e0ef461f437f8c3e0e6c1bf43d38a9659146618c6f0e4246fc1bac37511fd0d966d882f506c90e36071831086cb309c0328d02816b0b9405a83650c72171c76f8b891afa1f2c2a588fb1b9a459c68b825b015635fa1b2c0b5002e0d8a05ac2e50c3e005cb2283650b8e195405a88fb071a0d3a05cc03317e902d630f96450b8e195447d885701720bf405a40b98c3e01941e980b905ea2daa05cc01105ea02e21e9c2f51a050d96b228db11ae62e9400882fd19850b9617b82e50c3e005c184948d0ba2195447d88fd22ce21441e98d73238232aca168d7f128a0f8408883651a790f868ce80bf128a0a0c02743d38c3e005c184834e87370194162438d90ae0bac1c4434f97fe33a40328d7285cb0d3c172861f002e0c24a4685d10caa23ec42b932f0712585468b43639dbe35ca172c01706020b941a7c30917110b9630f82df2cb623ec42b830907110b7e6d9887b198501962218908802f019400b8b10850f22a4acf40a98872352a00bc01701360a1c05480170c960b7c1cd834e8317104c311863b087a062c32a82cb05ca0a92176c54d1ab10a1e143836305d90dde208841316a10d8e05480650c9635b45cf880d0c46226c47b8d2485db005c143806501520bac6b68b9f1b4e36a465e83bb13d50a1e00b809b002e019405482ed1ada2e7c60a8487197a10f420883bb0c460a1a16fc0a900ca35b460a843d0809075608887a906a9061e3908d7a80cb005c8d8818700ca2b120c3c0a9073618ec032801716062c648df8905116622e41758ada82e7112490a410d8a961962032c06503aa05cc2a5810c82e7005c613810d0a8e05ca086c1870cb1019647d916703aa019405480170c960b7c086834e85bf0bac1bf41d58c96005c054806507360b7c1a7863b087a0bac30f81d485bf0e6c03280a905be005c325834f837e0bac29142df873618ec05480171afa35fc2a5967905d632aa0eac27108c206462088cce8317104c0c8838d293e21540c587bc83234584209838d0322527a032c2df073601940ea416b91722d2a032c2df0152192c1cd861f101a0f4c47d890510ae22cc0b588f711f6215c39d90ab04364b7c03242df81520e6c16f83770c962034238834f11ee0d8a1a7c8ab11f60d3c8a28bf50b262cc21a7c61f069d0dde31d864b101a11c41e988f706ed0f4e31d82dd8c3e0b721bbc8f911f621748b391db1aaa2df412d8d5685bf005c054864b2a7a0e6c4068ea905be0bc41bb434fa37e0d3c32a439b85ee005a1c4c51f171105ae0b58b89137e2dd21bbc3d720da06b60d683b124a50dd6412940883f31c84a0441d5984e152cb33818391f6215c05a41739816039c3a7816e82d74cbc96f8c96826f4cbc68640ff8e3a07e2054c2f5002d027e20e80bb0e42152c04f888d2861027e30f88d9114e50ea032c72127bd01563918dba806f4b7c05d8222806b188c5cf401780aa33dc0328edf03aa015401a8b11182a188431185ed0c3a19140328b9f1b5206fc2138945233a500c00b80370fc613ac9198111015234942438161076a0e6c6a5844502e6102c16d927f06ee361c02687b3026e07d201ac0651dbe015460a80551622174402a81d51b4e18ecb328beb1792033c09f809f006a352c1f083ea806b01546a5806500aa04fc0ea83e10caa23f441188ff104a361c6d486f30852)) (q (ReplayFast.packedGroup 6 0x3622097c21905ee33fc013829b025e34ac6649427175602ec6a983a30502104409a88ab110e1efc150412f99920a6c013812f08760c8c196429b8536243c66443719f3a2f8a187c0d9012a047c0d8429b84320a6c013830f284e34aa14dccc905362eaa1b7d03f0a26432214dc307233a02c4140840f075e04d44558887053607f463a432d9a1646aa188c3c30621086610c8da48187032403e832d02ba030a1b3c0e100490d960b181b0807f3b9c46183fb02ae0574051803f283d0d3e3138390868314d40824219843235e2182c5e70371086610c830505d636e420a8db727ca252c45991c719fd0cfe312941a866b023c012431186325562182c219198a56a2138c28104e108666db8027060a0bac67f9403175610ec209880d08b20be44558c7510ae1bd410c90a501621c242ae809704c24254957851309da0292187cf5316dd0c166db8027025e0a4c664412fa2c62eaa08fc11f025e0092130c55d04c10a26144941e85d30e8c8d542e78bc20aea172cca501762e0a119c3a304650b7e1dc8c4285bb15248c841f1800e046a0f7c1ef03e2227a165c70922bd0b1610780248573230c072893126124cac8c1428b8e460a2ca1642ada4e2041214fc56b04e618bc3218ee71186039444483ef0ee6117406280bf021601c4aca87750a790a2ea40894684e3018c192893e84d3201c9f9402b805650c2133c0cd020900aea748134804f00ac58b8969004d085e9398ab282db10843d0402780560c0401582f7004d04e613f8172824710b49dd812302c248a2013cb11004e2b9456d80db1605009e58b802b0272009c58d4139962e00ac588813916361ff413e816d11ee2ba45698aa503ab10f47664139963609f409c816d95722ad4550890f156d04e609c83af160504e609c8add15a205b455141398a5a2c0a098c0bb1f324b7a06dc625027100ae58b8131288e04c40ea8b1916062c4456d821700561c848ce80b10b662b92015cb0304ce2c441ce84350fc6467405881bf15b62b1439088b9115222ac457885d110e2094ad5829f236609fc585856700562c54a038af902e62bc40fe80da84cf085c58842198c4e582a10bcadb05262aca105c4df2a8907e638487ba83ab2c6458881d5200215640ea41d788661ccc35987fa83ab2c2c2a482f90e121bcc2b0908c833344d48a884c71f7904c658b8b1102622c6458d82fd032e4f04058871d15b6107ca168947111650c417a8ae4832f2b6c43d8ab282d30f54a8d416582120daa09cc43b10c104c658b8b0316222c6458d841527ca252c45991c715ca099c21e93d71589036e1788ace815333cc67a8507190101de03b932e811b07e4997408388720fca032c149028e2fb2007c087002e00d46cf86390b8e003c6b680650106352c054814907420fcc5cf84350c6a117422d811110a5020e043808d173e005c6cf800f1ada00d4032804f010502360438035002e367c00780651ada188c3e5841311f6241442b88b303964cbc9e581111a4a31ac21787a90119020e60a86630316349407a8b9e80cb35b42e386391b5226bc47d890522ce22cc0eb91c7279632f467b82e718d5003e00b8087001e352c0198d9e801f111400b8087001e019460a80db01062e7a06dc087002e00d40078065182a070421487e3088a367c31187cb11f6215c99781311a4901966cf8065173e03d46cf8065173e34941da8d2528060c0c8ce8cbd18d6495c06d40658c461f2c48488fb07b2215c99781cb03aa3492007c445002e021c6cf80351b52188409c88fb10ae459c0eb8cbd084a019460a800f173e12b4abc932f0f2e04441aa8d2480cb188403282e919ed04c61df8319292a54b43d4871306a60ab48de40db83fa0cd48264035810e036c00b8d9f0b8e17bc2f683091ada00d46a581490f62169c47588b3113a04c201ac035009e021c01a80db0c4236a400b8d9f0b8e17bc60a814702ce05946a5416788821ec477f41659b3e03d4692866302ce35b206dc017010e367c09c890511660c247048d6c806b021c01a8017010e036c0cb8d9e81b7021c01a808701b605940b481651ada2e7c09c88fd1046214447d916710ae23e444b85c71b5255e48ba81110f2e0d546a581490f620ea40cc83710fb6091c1828c6a83f3045c1da959882d355ec6b64165827223ec42b8b9f265e349206dc017010e367a03bc1172b31013e141831101b201dc134804f07e203140b080db262904e631c87e4826f03cc8ce413188720ae4adc40f5863204e42b7959d0782085a074cca92d0a329a071c3d5203902d61458172810f03a405a8017010e470493980e301ea0fd430f81310c72171c16591b1063904c61b78d4f08ae22a442e8f230715038e07a83f50c3e595407186390b8e0b2a07ac411081e325a071d6551a9e330c6938cfb061e10440fc816505025632043c0e9016a187c00b91c1026e082c0cb8cc301ea0864071865f050621cc2ff860b02d2021c09842198822187c00982708417470430f820b0c72171c32a88f911f6241442e91671166590410c8283058a18d48ce80bf02610b161418319058a13f49e58ccf187254fc1e0820d0f2e1b4406c83108417187c661834101ea11d209bc017016a03a48e0861f041618e42e3865511f2241442e88b32c820b741c6813717d10b76444821997a613f45ee420ba382330c10588890025) (q (ReplayFast.packedGroup 6 0x31945dd8c3d058209143f0841b285a1c8c0de8281127e0c94875401d86020c1c01493c30ee21dec3c28787003a0bdc184804b00b6043c0318027047a015c07e84f3011e4734b3590fd21f23fac28782991971015e02b92af2b15016e19690cd049e07f4440805880530bdc18383090602012c0148c731866310c6328bbb187a0b04076824480530c24183805b00960c0417b802905bd016e02d83070602438400e82f70612012c196824f00e640e202dc2f7060e0c24180804b00b602146398c33188631945dd8c3d058203b63f0841b285a06f4138408580c6092c12488091f91018e19f83ab1a52324468f806319a1016e00e82f7060e0c24180804b065a0914127807300b61e24104902f2199016e00e8301060e0bdc0258309065a0914127807300b640bc404820880e7220402581fd00b1016e18382f71f1e4da43a990cd218e3e4481f80ed21861dfc7b6805b01e63fa41b7854e80530eac6bc401d872a0bdc18383090602012c1968245049e220402c830106120c1c17b801d0206012c1ca832d048a093c440925b08aa22bc44190e100fe07f481f825510120f5c04b81af06fe132c872401d872a0bdc183830906021d4c025801d0dda1e1c3c2877b0ee24f0c1968245049e220492d8455115622bc4438883079e0d741eb817f00b207f481f8f9704a6087401484b70986437c94f90d480b3331c1698cb8805307f48758f9721da43041ed80590d9e236c4708875106208ac04280292b2500761ca82f7060e0c24180804b00e6007410e9369205e0cb4122824f1102496c22a88af11060b8c2b4878902020dfc1eb947504a207f418f425184a6094425e90de85c7012c1ca832d048a093c440925b08aa22ac44388090f160b8c08280b107b233241e9838c849f32940fe833e803b01cc17b830706120c0412791e724ae158c00e433f994a0cfc6b3401d8096202400e434187620e6a00ec01d0f160d041bf424f80960c04184830705ee0e54404824e87b7012c0fe903f0aae144c1e9434186821402039c2f7060e0c04025876b0f0252ec1ed9369046a01cc29e43db80960c04183943f0efe0e5417b8309049d0e9e006800902f90e36a18847f19a1093e030824598e630cc6298c65020e30f2120c241048a092c11e9100848b439c12290be8483446c864824121e5090e1d38243048a093c7cf4243a202090c7e3424d871a0934124824b1f8d09367d2824d22350e3686490e7049e3e5203bc38d00ed0f4e20b81fd0e4635dc1e98cfc87b332e46b383f719e207f41e9c13529d2564a1d8c3b1093606621d8c4bf099613347d743a7a2363e9412390f28313404480481891ee50e6eb298fba871b31cc632871d18e1043e087838d18a50dfe6c88cb119da360c06d8d5c85bf344c16f832c81db03b481f433f99ca35dc031c28100c50cb66948c911a3e33440838d12863f331c65282c316a9079610c817f07ad043e1d883b71a2501de6398c531886319461e843b082a0eb419f406d8e2e203c03b8aef2522433488f807b049a08d40368fa681db431c1b090c280ef31cc6298c4312a230f2025c04b05fa03b447b807681db203403b9615009501de03b82fd009501de02582eb1af2012c03b94c12806043c07640779af20794076817f15de01dca478c2280ef0c7c5d580ed1a5601dc3138da480ef256c21b843b17b233e486d85cb027e01da0f2c43d01da0c7c087cda51a560dfc5d540ed80960cb417e8d7881bf028c30085ff03ca078c1fc80df00fa03b4087432d9b4a1144196431fa806012a112c0930145012e664831f009655ec112404b809635e21b9c21f074e04be461954721ea069c87f404b825e0e6c02583bb06e5012e025831e86e708941ed843b06e50e6e1cd812f825e35e21e0c1b1012b0254ad6412f863e0f040bf9427025e303c1ec83d3074610f41ed43d99ea60c7a1e0c3c12a1e0f64a6b83db9b4a46ac5d543d9a4e60c7a1e0c31f1102009c07a8da517560eec8d5431f844a0c2418f437385ee33fa18fc37302fe0f02090c31f02424c521a6c0d301a20d3201bc41d006d0f4e69b812f1a910f066bc812f1b490dce112830906e50e361d68c4286e70f041b983d729ea332463a8b171a560e345d543c186e6011c1eb94f518ea33248cd8d2a86e70c1c112c2251b6d0c1604b8304867b1bd488d429d877e0c64b01870329b21b642944123883a516a025c6350096048c141833c844b33241e0829d07a608941e483d91ea633fc63a83731aa50f0617a8224853b0f6411283c105390f661818224853b31d469581fd07661bd414e43d39992089417a83d319fe36943fa944a87a7089417a83d3175633fc3fa8da487a708940138047060634ac63a83b103fa40e41e0c46b039108961128d78871b045c0fe838d20190e764a08cfe87370e6c58b9445067b1ee419e8d5287373e7458b43918b9224e21c6d3c720710b7e1d782de87170eec3d54225844a3692177c28109fa53a4ad842259b6e3324112829317550896228880d04320e34112942f24261b14ae4921308a205fca878c2305de25142c189cf224e44642e5838a871b08944448c2280571044015422588a2203411288f71a550e2ead98d4c808f10d431a9433008d089621e8451043208941bfc62712b5089622882190cc611446d68bab101a0892196c219060204ba14dcd4302a2) (ReplayFast.packedGroup 6 0x2e2a101c4430c7601cc6ff8bb080eb064403a8d7b170a080c2e085d10b9a2bfc06e8d5e840710843108a45088618ec15294a90caa23ec42b816501ff05fc00740758c7601d42e08b89002e173406e82031ac203fc6ac40dd8ada191424c855d012e13fc245849f0a1a037429d40758c96203c03a8016841723cc0f042038a960bb2045c035032249cc0458b2918322fec209843b141a04441018c1b00763032101c43b08b222c446c88ab11aa080c2e08c0d0a960b5c8df42038876116445888d90cb2152c606408b806a064493981e517fe309c21d864b101e092c2e082030b9a15b4afc841308b222ac00b808b2cbe00ec0b68bcd1802180c17c84990aba025c105408b982630242a5808a849710ec325880f002e080c20984591162236432c854b0726178484e4203964e00ec59741e5891a005a0c8c0a919a902b631085070a9a4fb2054c191015a092c01a8bdd0c760bf41e48133060a51840f283090151025604a9172815310840548251190902a61e48133060a188443d80a911f619542e68cea815321ec3f49167015107963108b4916c2195447d91670a0e0c245b340ad806a0644125820317ba18ec056843d082a095c42e865b027e07942e68ef904a60c04127425382660f0c12e8cee849f064431d8415087a095c42e865b03be09540e48b5d16920e8ca5841e58496105431d843d04ae217432d81df0c4206f43f0819102fe195447d88571036059477c8b6a815b06441258203049e17040f28ce1015a2d7c43d830118fd093e50780350322092c5ee863b0c4205fc32a88fb10ae459c77c8b5f084245d43cb824f08564fe466b8441054a0594a54424f98fe21ec6704203806a06441258bdd0c7618840bf8ef9049e286c6738b67087a105412b885d0cb6077c0b2885710be22ac47d894b040609b20b2c05d02ca072a127c0350322092c77c8bdd0c76093c2e68253087a105449e81dd03be5a1409f813304aa0f0c12e8cea84ab05fc02e841516c6336c50a95b9029622ac42b836a84a72d7c210968519c10946b428c80849f18ec310865511f6459c6fe8b5f04b63382125c1911a0a12347a9812e83e300c40f841e58b8a338a0abc031000500d60f2803502ae33a48ea8f9d025d092623581030371079676f81e5006a345a123c681051909162a6967883cb00d40ab8edf032e037c3258b891a7a188ca2288c3291a1ee46b98d6d0b8a1ec4122880d1afa45742a581a70ca2079447d8cab110e048a122cd3d288a35cc3d88563060e0dcc62b42438b8a2c8a0aec00f1605055e01a800f1dbe2c0a087c43f2ad900d6087803519a9043e01a810f02ae04945ba4157821e055c01a815c845717341f94157806a043c0ab86230485043e01a810e82bb188c21d94451a5e34941158d2681870cbc94a8381023a180c06141579186158c0ab815d044a05845ba4243882610ec2b182250162199a112cee707f6230c775941f044900d601a8191032e5114097c7b90016337c3d88cfa810b4b7c56b403588a2192c01a80df032e04bc406808516fa0e8ca228ba50f7217143d8915d12d6449a042c4510c9604bc4068035032e10ec3119445010a36c46a783a325ee41b405883cb18de1bd485280e504c21c2211ec6390b8a01ca097c035032e037c11e8b7d288a2e943d885c50f720e8c1838b470ac6087c097423da88a1ee40058217121e0c0410cccc30f62327a10bcd9f0f62352a0cbc44b0632522c1e1815f1db20a0c187403588a2192c0cb952f032e585401a8219042d065e0cb800f042e071c11e4197860200d410b81c70486065c5884243961e243c56c423d8876003c00b8b11162a2acc58c861f0457152c31c962c84332c444878ada83cb10ac773803f07f259220e4c4130c460d3c3e2851323ad037e8bc944f018a02fc06f41a9801e2c420c8c00f15c9043e0078af081db2364b2d40858c72104c311843b0b8a17c203bc415032101ce311899c80db51d4096836480c7109c5f7405b812606a41b6405982b2572a02bc43d005318a4b2f401d805200741818c74803b34ac014801d05e231d200ec04b003a0864014807705f2015c1d68d7880af012c66280571972368c6b383f719e211341ce8281068a22aa02bc04b198a01646dc40298052015c17e8cc880af34ac014805705d6332202bc23b003a0864087817f0096202c185806303f60acc02d8c1700da22241e682e100ae555202dc23b0432043c025880b00b6448a031c01d04760c2c10c804b00c6305c6d280578096015c6dc406d982e36e444082d31b49018e11d8219021e012c405805b2246016c11d821902fe012c233806c80b708ec0f24059883618943f8894b11660e746bc40578e3a189444d91c1174d00a600e804b051e1cec662802905ea015c695804b051e331439d81fd100a43aa02bc23b21c240bc0e493c308d6090a014c04b051e331439d823b0432202c0bf810f22460f3401490eb03fa34aa014c23b278e4f0c870901722be3f2c0c08247206a0df4882401d86020c1c18482f7003a00a402582451112400a014c2f706120c040258057192200a46524057803a076417b830706120c040258057065a400c0878371004d015e180830905ee369420b804b049e0eac1ce88ab22ce50b46dc4029990610ec02c401d85ee0c1c1848301009600a43c2877b278600746398c331886))))) (q (q (q (ReplayFast.packedGroup 6 0x1884b2f8165050e21ac5cd42878c4210f431d828704e30ce43de4165801e04cc42b885f1156252caff953f072a0b1a0abc43d2b3e22c446c957f0c7619540bf80b304e103c67c9843d0c760b8c18e865b03be052c0ab82d316ae326c4fc8c3502ca463407842d38c76195c09f843d2d0a153438d88a91156215c19c82d282af0fa4482414b8c7610f418e81df0cb60b8c64e8b5913fe30dc1cf814b25ee055c50640e98646003c77c82f5091a120431d817f01d20cd420f832f127e252442e8827061e34e45c28441067d0c3e191800f05ea120431d885d02fe5a145bf830f067f077419cc85d0fc206f40ef81ef02c90cd65c38d7b002235aa074c63b169e32a421080e919410cbea1685071ad10cb6b2d8d70862f23e447d831710ba459c19685071a72501c6b7432d9ae2054469d43259932059c651431f85ea54ba18ec85d11523e4c12b8b590b26327218bc63b11f223ec42e91670cb607742208d391a762ddc4798c98861f110469e41b9885a0f2c0dc8001201508b617a830e841b2dec2838d5483730f2c2168319045a02d4117820d004906c60dc81b10b824d3a10dc21b19790c3e6be85071afd0c3642b92df18290ba618e8bf505d23052173c293184d035e5d282e7172902ce311843d0c76567c50688a91156217442b865b03be593402e8109016e02cc08d80d710762102176c41124a909b631d865511f606f43f08421103609b2171c6210c462d6216fd1b117a50b6e8ba9651163d0b4e16d8b8a858f1e5ca7b4239a80e21944738f3c84530c6411780b5023d07a6271853c838b1234099952d0f5206c41ab83a7289902d60e280b481eb2ce41d18b3a810b0e246b64073985a30ac2c98b32801f003c19182eb00e5003e042800f0b8a005c58a4085802e07a4b22800f0646021407a82390caa23ec8b382d305c649cc00782c681eb021407a8228810b07a493980848453005c0f49645001e0b7c32a88fb10ae08a458842c7858e2c6c581896f156610f413642e384720efc18c84230c76195447d916716362b6cb288f5f0f2e48dc55942c196ee0b0464c42d3957a2b0ca168ab481db03b445841e585a62c52042c00f05be005cb228655001e23e447d885d10ae0b8c0428b11280e0e0a042c01703ca021455642e3957a2a8496f8ab484471074111964c85c32e8ca038b7a85bf188c30f8aaa85af56fc47d42d38b2e1ee4917800a8583107431181ca83d30c8c8d8807380e6021c01a82c106120efc22284230c9655841df83190846165c3d4952d06aa0d4c35e81e905fa1ce436286910f690b1e310862315610b060078087032200d49398ac51566188c2e28443054a054457c4167a80e054442e88f927ce596c2f7864f02cd0aee21184f485470c341f6422197e2141c5e341c987520576815846b203901ce0c8808700e6003c0ae8035158a072458d85c50442187c58842218c720d7c32a41c98b8a37fa039c087032200d4055800f039249cc110843b0c7217146ff80731561088621d86391586171423d41c98c722bfc5809273154e1084b428afa81b7003c58a4087810e0c2406d408781b60bf40c8803501b6088460e84430c7606f421182a3010e0f2415d873b058232fc6d782810fc221ec5d0812b289e02c40e442c19986152c3fa87212cf2423c5d18101289d0aee6d894270c762e940088cc2854708846cf41c9a85a107c39181c88443036c18480db002e0f24325822084ab249c283425381260cd2110c48d0bb604cc8b98805012629720e4c93f128e227c445830d2a3a0a8a06dc0db0076064401a822104aa021c60e863b0876094c77c8ba5039236ca043c0871629095606d8d7284a7595c47b422181b6367a0f2c00f1619036e11082530322005c01d81e504aa123418080da84e3170406e848281b7005c13885c10b9a037465a80db121e120a138c63b0c3e195448288b309fa09c42098b5a84e3187c92a41e58442094c01d825503ca0c04abf84650322110c31d827110ba196c09f82db0533361c2e6925484e322a427e82571975094e00b848d2be6176c110819104aa09c406e82530b9a358a138c48d1afd09b6210863b29520a9432a91a702c9094e3f084430c7606f40bf94a9054a195447d88571712108440d8164844300d40c8803b04a609b4138830104422f4a146c5cd01ba2f2a138c035182909b60f28c2884ab3be400b4253806a2fe400b803b03ca176c325856301ba20245fb85cd0a8e454a128c281058d093e09985db0e55092e3108623165d082ea3d865a8407188419c41eb812600920c5c18b0a960faa0c5ce032cf6022e2088b5a807700ec6d8819124e6022c01d8203088618ec055820b21e2116445488ab1162217442b888711b2077c32d91bf01a2034c5cb862303162834b0581090062046c420884506d220dc0f58a85062e02f2105c63b00e637fc5d142038c7635bc5c080ab1ae21084b428d6480eb188c221863b054a52a432a805d01a223ec8b3820a80770644045927303ca01d401d82030b82092c2e684430c76005c06e8d8503923652125c5c1088618ec5d684610b9a2abc06e8b908407110c31d8073175d00ee221863b0406170401d86230316104c7018a0d08b2152c2a688a91156217442b81df0cb6582c06780d101a604fc08480310576046c4208a5906d100ee2e08443002e173406e84830076) (ReplayFast.packedGroup 6 0x196a001c623057e10f431d817f01660a4c45c8a0d115222ac08c811510ba215c32d81df2c1629e4001414b8c7600640a58b511696057c8df414b8c76170445c88b111b246fc2e28b9701ba581a087c5cd1729019e018802500ce043c5e88b2d096a3b34608410f803200940a5840f030617040878bcd1786152c13786390389043e0d8816a80cf009400c810f17ca2f445968c1125be215c4558066821f00c4012810f03622f4a0e2c28d179d06c614985c1004a171460680dd0b9a3002087c0250032052c2e08b27021e46fc31c8b290b9a0374592419d804a2f4a0b5c025166100c60188623013f187c5cf40318062009404f816b17a20b9c60841838c46187c593416b804a05ac5e6854b030619620b5c09f004a046e1498c14821b176c06e409f80320094086814a806318ec32a8905116623ec42b843d054a520c0bf88b9013e001e02e801902d6278c8b0960b0062042408d80a1000d019e03382f11779059631d894e82bf10f40ad414b97ca2f145f08293164104360128b2d164e043c08640d9875e0fca04fc40f24a9026e2e2908a80a3122c2c893d100a10096a22809b004a22246a74069875e46aa012c09b029646c401280691a96327c66f85c50612027c6aa4069a9160a0c0af83c501b204840f5819c804b026c01288891a7900960a5863901360534a45855f0506057c06c812100d20094049819d03660e542e083f31e2210ec22688fb2172321a0a6c6231a96327c6f7965a8297026c092888916f9026e0a6944506c610e40a6801901360e5c0a594451986055e8d58d9e829b0d742cb803282970494a228ba4813700d404d8d26821f0ebcb1140f188762daa076d4451ae5034e3d88b7c8173309405c87210202456205ccc250a96304a054c1330609020e390854b06ea194200cc0d301da0c8c00c80350172020c12580870152596c47d890510ae22cc27e80f106362fe2078c3230032021c01a80b90106092cb2d88fb22ce003c09980f104060d52078c323003200d40418b31061203b420e81bb0646003c1e484230032021c01a80b90106092cb2d88fb22ce02a41408c290fc23d7c087822081db0c8c00c803501062f4a05cc323003200d4041800f1ea6021c2cb80b881070c8c00c80870b8a020a069cef9001d020e0078ef901a6188c31080831761034e0078ef90646006404386390caa241445988fb10ae02a422182a5029a23e4a5480d301a203b4041800f02fe03c427e8b89293a0ce4b15964d149607c2078c4430646003c0bf8b5b293a0ce40e581cd13fe07c2076c3230032021c2e28323001e0f242119461010604cc00c80870b2e03b4310862302960c64222900b060a0c0c1e09619061256b48fc9455053a11ca076c323001e0f2421180190152110c09982a5027e0c140d883c102a6024c04783f90802100c24a869c81070c8c00c808701da171404140ed8646003c77c80ed2a5a1c5c7a987a9085e00640548443037a04cc04385970be6188c14380f1050213f420882ef1152227c0fd955681e3059c5a640838646003c77c80ed1ea600640548443010e18e42cb817f2952195415280d111f223ec482815110ba215c459808309fa2ddc160964d016e03c2041c00f1df23d4c0418b4c81db0c8c0078f532a5a1ea400c8035079253c418183e30389020e1918019010e02a42218623054a054464f40198032003c8d88ef91662003c106824f05e2055c041862302ca00648d8822710f630340768bb8845b0ee44f54227983603b45df420d82ae059400c91b1041a2fd431184390b260e8c8d588b111b2596c606420d8ada003c2ed808302ca188c00c91b1041a2fd42c988ab185250ac0b6420d82ae020c0b28451003246c41788bb3041a2fcc4f58bf0841b020c0b28157003246c421c91ab182627ac60842038f2e0b6c6144083a36200640b2800f1ea612341748bcf2b222f1c2e286390105059600c91b105ea2ffa0abc01905bd052e5bd8167174503a642b833880e735c40b38d3a80330bdc0078ef902660bc4074822d087a01cc7a983c31f26052c0ab959f1152217432d813f003209743d681650c42080c16c9619175a0ee41c84165801e01cc1e18133045a3be4178843d01d23d4c0a581572b3e22a442e865b027e0974455916705da1704241822729ed055e191800f1df20bc4074822d00e63d4c1e1814b057e05fc059414b85c6052c5a98b3301db03b4a93414b85c63e4c21e863b0646003c099817f029619542e094f70f2e055c3f7816504e224fa0abd65b1981052e1718f9311f223ec482885d10ae22cc32d82c72bfe0ee461b4073845a10f40748323001e3be415f817f02ae01ccacf88a9115621748b380b305c20834310965f280e2e82039c22d0646003c77c81571f2610f407482f105ea18ec15f817f05c6052c18e80730472196c2e08165058e596c5a942c7887a18ec19c8256847318ec03986550c462d3411c8b5280e72414459952700e508b6074800f1df20bd41638f53090232ac116832d065e252441382d32cb62e02169d2df1ad908b600782f5058e3d4c65588fb22ce08b2163c0e9001e3be417a8325050e188c0ab8317065a21ecb2d8d64850f2ddc0b38b8082af192c18f40f183be077402e8109023621041b48a2f02a228fa074c2f10646003c77c82bf02fe176c246824f01d210f47c980f102ae)) (q (ReplayFast.packedGroup 6 0x71202dc007005e333a028c019197632345e68cad0c76019a017c003000e0c2401785e701ba15746618cbd199a152c04d402f800e32d4008863b000e000ca3080310c6201442e6865511f6215c00c8b5b192e32f46619659055e176c088802f04924272028ccb50c7610a400c85c30caa23ec47e8857104633343798b5b192e596418194350e120422018c6230c3e2d42017ccc30b9a135a008c02517a6001e00385e701ba000c1848051005e18ec0188db10022367a018c003000e0144017841d0c4617140b3806d029a04441e28304805f01cc00180070bce0144a3080dd0c762ebc5cf8ba50c3e17140418303168d001e0018309000e0c0c001400780a200c40038c6318f218ec1228c7a800f00bc01880190c96016c68d81fd100a4134a1f90ab000e1c84073405b8062192c38488050df24292017c031000651840128b95005e581402d402f80620064325806923ce084c9e1821521c200bc004867f0bb6129c402820680d300640019461006201a438480c480d32dc45b98b3716da153403440318006014400c84290c621c24a1a80cb083a00c40688c630c4618ec2e6806d0caa23f441181090de631e2084d04306560cc2068c1fd015a410c37c8d968063032c3848d1b188a1074311863b037a173437c86551d16410c84b88fb11b2176c42b80312c9a0f14222829105ea496404481910282110c15140cb8e1251845ba8b47018b51840568bae80a30144039c309000501460128c2700060c0c0019461004a006432580c5012e179c03988050306014482681fd019501461099257278e0142039c00328c2009400c84290c6250d45f480cb03fa01ca065cb1d2c9600445dc40c5804a192c38480cb100a4f8406240cb80320094001870917d210a43189435015a2f02062d64b177e09145db40ad8dea02b205cc1fd07664312056c1fd28ce43a2039c3df2099016eb25805a80db18ec16b865480b72d0c5a280ad167900c669381671a19000e001805b1955000e02d80030032192c018812d22c6491c0628073017201b4084824281731cec40780b9215501ce2e285cd1aca032c6ac4031800604b492380c5006201b6065844680630064012805b0006458c08795f3025a491c068865511f6459ca168bfd1a2a01cc059816302c2023c0d9806d0bce0f1c6b08c5524ae151c37c81fd209a00c481f410fabe62fe46878d6b0c760c82084c097025a491c2f383050366058c18383ce81a318e431d8bfa81731c8c0c340b78c3e034202dc1090172000c00c80b70242016c30f801924b618ec0a188b111b2195c32a85470b82043c0b8414388de016e00c925b087a18ec64a825710ba04b4923865b027e016c64781670b8a322424480b3072a0584047806c824332344e08cba821f025c096830503660e540af40cb825a37ac02d9247091602fc06541098172067202dc12d0bb615b40e99247036a06cc1f880bf011e016a05cc0b9000604b42ed8deb248e012405f84470196098a06bc639021d03462e2843d02c902e60128003025a458c92380b901a2035c6cf40d1804a000c8b1812d248e02e4b22801907ce10f409680d1024250b408489490b82050a090c43d22c61044698810f8b8a253a068d1631b52270469240b98162034432588090e7642ac05c872318290426a168723127e4e5c42e83950415039e6d380d98e3e36a206bc86b1b6503466148c1505160bdc5ee40b98172304a05bd163000500c637e9042800702dc31180030061033e2218ce8816f000c5c440698dee0952001c00300d218ec067843d03be217445480e7016e59740e240b7887a13f4b2e819080d3067401280690006039c05b82fb2cba0c3445540b780322f145f0890f032102ce0ac812080d3000c067801902d618ec21e81df10ba22a445c965d1695019ea3585cd1041000e0018b890c4600c60129145010a35b442b88fb0cae19542a385c11ac6037405940038062000c01282fb00ce179c06e9645031602dc0688069121e006464b80d9198501a66438191004a0bec03440d189522dac5ad861f09fa22a4458885d11b2196c09f965b01ad02de0c580250bce0374b2284a905f61d4c1bb8b9f0c4633dc92a80b70b8a32da05bc62309fa380c50688a91156154c42e885711ba196c0ef960b00ba042406880b714f20d2a033c031004a0bec0c6863b0362043c0a5890f038a019c65a41c58032325a087c61f038a103c0879254838b187c00c8b6d1696151c208967a83630ddc5cf862305310636018818b804a062c5988bdd121e2f4a0c5c0251829060e5908bc517c221ec5f34171938232ca0afc13f05e503662e280d8829718ec01282fb032233bc033c3af045500c617b8003800600c431d8067170a329c6b4862325be215c47d86550cae17040a5415b846e0634669414b8a8e357c06e85c51add019e0338031000632ac31d80111ad902ce2e28d7280cf000c5c44031804a2ffc001c031199a000c0188baf1a06243c6d3403180ce00c42e0814b02b617142e680b3146a32b20adc03100ce000c0a586230b820a4c70185450b8a062c0b88d9e800700c400185c50b8236c42e680dd1b2d001e6c2887b1b29000e033803102fe052c3118003000e000c21e863b0b8217142e680b3195a056c8df40b381ba28d465b40078c760064646854b237e570447c88fb120a217442b88b3000e) (q (ReplayFast.packedGroup 6 0x31600e802501a6031408195fc81a7038407b80d2818b007401280c5024e094a062c01d07860be401f804b05fa203c0868025018a047c0af86b5023213fa0afc70323ee55da08fc0c50a0a046624e80d3823e06ca062c7090036455c8ad90331f9213340f8816a8187034c08c816b018603140af871d087a1022086c04b05f20c0417e880f021a082e384820780364292102c4152835080e025880b00c2043a0fcca49032d000e00194f283e3000c14d41eb8006568a025c0030095009e001802683cb000c17241e380060d8200dc0030035077e0018abe83a7000caf441d1800633120e6c0032a85072e0018af6838b000c6a841b9800653020dbc003260d06d60018c828363000c5ec41a980062b7a0cec00319f906660018db4832f000c6d1419180062ea20c6c00319b9062e0018d48830f000c69b41838006366a0b8c0031b5505ae0018c0482cf000c59541658006303a0b1c003183d05860018d6682bf000c6ae415980062c5a0aac003198d05360018ca48297000c5664143800631b20a0c003186504c60018bba825b000c625412b8006314a090c00318e504660018b8e822b000c5cc410f800631d2084c003168103fe0018c6481f3000c63840ed80063172074c00319e1039e0018b6481bb000c67240db80062e9a06bc0031841034e0018d9081a3000c6db40cf80063692065c0031b7103160018d8e8187000c6c140b3a8ea04b405985e5017e058c12981b281832cc45d29641156502f62098a4e805b3dfc8328e6b1cda133c54084c909a2418482e9063005a4e7c8e8402d9efe41942679061150200b42938ff2805b1eec8278f7f20ca134483184c920ba133c8308a81017a00b443b40bd8aea1494834402d9cd639b48e191c5207200b405e890320ce0a3c3c094c30d761b1439c857b00121c4419340bd840a04047ec40b78586302205ac003175502ae9fb801d80060072051c561014501d621e8629082624cc17980751151028e3218a00813f000c6c940518682014404f8199098644ea04fc4cf2c2d019e0338310812f000c6a9408380063322034c0032b6901760018d788077000c67f402f8432002a00cc42b078602d40438319201608bc162401781a62e92008d257278e0742007c7b11a79001e05181e28007000c003801701b5001e00380030351001e008800f000e18ec07f80030c3e2c642e2801915b6020c1818ace80330bf400740118612003e00180ff1606000c07f8007002e2c540078af1081e02dc5884007800603fc5628003002e03fc44481e48007000c175800305fa031403480190c9620340088007032200ec017805d021a344202ec63b0c46104c697826f0a96349201dc03500320764311817f2cb6241445980cb018223dc68b4007802200d406280690076001c0868d72800f006420c83230c7601a404b86230006001c0bf846f075e027c45882f325ee0fcc05082f911b204fc02e85c1141a044408c8115036e0f3c1ae8155109620d41a580bd237e2a5a01dc011006a0064062864b101a01a42e280cf1afa15742f391530a9635b2008c0c5000602ac00880d70076030c06840d780222fa2068c0ab0006004400c823d17fd033e20c862301ad02ae05584371dce030e17d8bfe8157000c03480c30aba00fc05540c380321064311800301ae2ffc2ae803f807e031c11240c18c4617141368d7e8157043460e409f8c7610f404f407581d222aa034c00305d6000c17e8075018a00643118d6319de104c21d845911622364b2d8d8d288a302c0348e0280eb000c175807505fa000a03ac0c1018a00642e680cf015633a46be8d7f14a201d45ff40ab8c46104c0559255018502ae17d83af01560fcc31d8c28819f192c40680030022033c6bf82ff01d9033e2e6909d000600441d7896b20d9030606280030c96203403484330b9a196447f8905104a22cc06080cb1afa35b4ae891b28197006420982fb08b103062e680c50006192c40680690cb2241445980190022106484a909d0182230c77382f90206069ca20843708b207e462b40c58602000a061cbe9018618e401740c397fe30a417d847a818307040a99171291618242ff852f01f242247c684b1097641f484e91c50b0215fc85a401980060c0400c40abacba45eca35409f875e56ea00cc00305fa006204dc02506cd006600191b917122ebc0558019013e18ec20780c3173e152c1378b6a8033000c59880e51112511401f809b018e152c130801881572ebc06080ab173e18ec8df88fb22ce38345d840c385d6000a055c0ab16e9030600180111661006600180110186026c30f8ba50c722e542e18651120a22cc00c409b8006030c5cf4087878608a2039c423053901b620e813080d30abc1f54067825606e202dc43f04a101462e083b0800300041534035887a033a018c55f032d001e1478006805f0c8c043402581820a22011c401004500665c4840f2ba62df2008c2eb0069000e0018309002218ec01285e7000e000ca30801900a200bc01884212d0a324c17f80dd197d00c65a5833b16ad00be02880110c7600942f38097000600bc0039461006200645ac8c95199646fc2a588fb10ae596408889db03660f1409f86611939014601285e7005e001c00c8cbb191a0bfc06e8cb6804b001c001802528c200bc5e9803100a2016c65a863b0a8e195c47d91670e16) (ReplayFast.packedGroup 6 0xacc00f4025804a3e3c2f191c4804b13bc9a140238036008c01285d70315009600d802300a20be4175823105fa0004013802500c205a407440618036175c011405185f2175c07f402385f20bf40008027004a005c0bb802300c2502c0288d4716f202f45f64061809605940cb87a303050146000801705f20bf4013806102ee0142030c065028a3032028c027004a038a011c001004e005c17c82eb05fa05846288ce11a6a2fe42b08145043e551c80d401780020be417e8889002e009c0118025804a0edc1d28d34804b31441d08c4880470bf417c801b00c2008c00088c3111205e401280fd0ac2192402882b9006619c49a183d50059014600d85e300c100962b080e5118604142f19270804701842eb801a802f014400080271dce10dc175888905f2230ca2080e50036009418082fd07aa0184a0585610776008c05880fd018e0ac403887b9069e005c89383d50cca201c0348f8f168d01a69a181d702bd008e17e806105f22224000802700a20eec2b0940b07aa3b9c21b88c301ca006c08291bb0bae1ee40118017069e4174288906080c3000417e82f91112017e1ea830100960734aa040518002230c444801b004a0c0417c82fd00be01840bc85d700a1018644483d501ca230c03887b9001e01842f185610559018602581cd1016449a02fc8891186009417e80c700e21ee4007800a80a3009446180711dce0fec1f782eb11120be4a2080e500360c0417e804b003a202c095820f00d20af408294bd00c1008e8898fed0a22442200dc01b020619d400d80f701fa040c03f800106020be417582fd051e012c028802303b2222446181cd2956202c09f80691fce416c84a8ffd08b6017c0e280a1115622b406a841522ce214441e954f032a20d413c4069a95603740959575030d008e00d810301fa03dc00e80c5004600fe17e804b06020be417580f90256048408480030c521f1438e80fe80470bf402e801b020603f407b801d018a014401f93cb115e2094455885705d6000c1db804b01ee040c18080a900d20444011918319a6032ca70816c80470c0417580030002012c054801d01ee03f417c80a3018653844fe87970c22008a061c06f02e212642b694b70139028e18082eb00060bf402580a9003a03dc07e81030c06187498487410046028c0b8819709320b74061402380de10ac4fe84090f2e1c5c2c8802309b60a1201fc04b06020bac01f40c58856009494a81cf01d601bc8c1403f80060edc05493cb082622ac5279167007d0146000815880370004013941500a2058c062830105f20bf4025801b06861c24069810e80371c2407080d70036447a028c0c902f6058c062830105f20bf4028856101ae082a028c0c52bee000418082f905fa059c38492f512ce0144320814282cf10ac062800106020be417e81670b0a1c2497a835b0405059e1ac831907a9058ea0a801c818b15740628675003903260c480c90302063c81240c99f0a06147ba40c588561574000830105f20bac17e89d10096203c08680c5020a058c7c6909d20da032480a818f02b103261a180a5021d031600082fd021a012c180880f05f202c406482a9056241b4025880f07aa222406280a51d5254f43724163a6d258bc282415587fa055426184ab1f6d05567d784b7225900060aa85e5000105560aa862b000105561ad8000807b040c01e922682932e1403b8ba081b7104ca7e407780ee009c9fb80d0812b17a40a1407da8e2009a03bc07d00ee012c0b187a7033101de03e8baf281601dc4a281110716309a03bcc2700ee53f203ec889012a036c6aa8baf02920e840bf85cb0f6210d4a4885970f72114493992331a5e0f4403e88f5222e40c480388970b6a19a4aca892f2226442c0f187da81b7114440393f3012b05fc2cb845101b6012c070880f24e6013c0cc8d2f1aaa0f443ce80948147012c0cc40958f62449c3c99124811f00cc3a980a3012900f60478093034a06ac07e80f7007902560258edf1dce000446183f907de202c0e8873b0156055409980950796006c16541558342069c0d283511f9647148a084c90962457c935914e801f003c6b94033813e22242b08d4524c600cc6c641438ce60b3433641318e3e107c21c83a1283504a60c986430c5e07b4094807d0ee504bea2993d7111204ba08fc43d2a02526208cc04b02a901660e18297070a016208ac2f50075021e043900a81db45a4a7640d98e5e529c92c40558436015439080d880ab01546d340518e120144076410d82b203861dd805c81af012c40740d390163e343fc904c8153064408a80db29c20992034d57903f10006000801d01520c0417e804b101e01a2062c12b026203fc084843d069d01a618082f9041500061808000807f035c0b3816304b60592000c04b003a0be417582fd0786203c000803f2a8e540c2ae8206807f012c17e801d101e0be400081af1e86069c461803f021a0f0c08c806900c100fe17c82fd003a000406981a7035e0ac41078105024e026a000c04b05fa007440783c31e860bac17c810d004a03140d1819f2882034c01f83a70232047c070809b0d9a070c274880f00d2113c00040698d0601a48779107047e3f3208fc04b05fa203c00e842b05f2009408282b1041601840af86b50d6613fc1ac80790d9904660a18109026204b4119812a81a7012c407855d0415)))) (q (q (ReplayFast.packedGroup 6 0xb600e804b057e0184211802d008220147bc4041857e018400e802d079204cc18287090002108c93980d1003e074c02595eb00ca20140204065828204840968109013a10fc0fd954b00c901061e48a5d00f60104104402d857e0184000802d08d6012c01cc1d122fd00b615f803900c2034400f809f012e000400e927301a2007c15f80610072027c0168231011100b6025802c8113072c04487bb01a2012c00083e303a20cf204bc06100721c242ec8096813f077c0bb809f0396057204fc17703be04b40e4814a813b05040908c67021100e6030801d009600e204bc2f52a92043c0ac809703d6557a04dc411149d021e3918721170e00845c24081acc21564257400b8dee002a03fc6f9001501f6379800a80eb097c26a406f8786021a035c11d02510086010804a80d309f40254067825e007a032c4210fc2265c479406180020c2a02bd52b06a2402cb14817c802b01acaad92c102e900360068015013901462a4800a8013002400689d502e90116040800a80671404028800a8053049414f400b813e002c9318561013d0066a23804a8017363400c8b0b008a2e540058d6301b600cc605400b808a2e546c680191616172c04f800b05ea33bc0198c0b028e0cdc431886510a2076c68d82bb08460c641df88011ebe366200cc019013e01145ca800b28ca366417e8cb510f6361a00cc0191b32002c7a980aa8033358c04f8d8d008a2e5400593eb181610f43f491950032018468d8c63072a09ec01483071b2d011600580451ac6027c317927306060c240008d1b0022318c6cb8709015a32d2022cd8d008a366404f80650f4e013c60540459b1a027c21a80451816019c02b8b0a80cf02cc04f406581662c2a02bd423071500666c68d99013e0ee411d845100c2302c00593eb0032011431783470862346c00883d7233632d200cc00b077236646c680611816027c1ae801900ae365a030c415013e10f4527863d16160bcc0a88d4501662e548ca807480b30f5c8cd40578ad6498c444800a803335140198001003100a602b8cb48033006402c8b9500ae00a202ccb8d00ae32ba014c63d087a06f420a87e1023e116445488ab10ba07bc42b81dd1d96053c05081e0803300a4a05802900c21fa45928019016e2f7a00cc153082a0f0c18c842b1ebe22ac8e3845917aa10dc02c8018805301845e5806500ce51c45ea8b25087600a2033cbcb00ce0bc4592822d176d0196055806180c22aec70488ab22ce3834600406180ca018421e8aa900fa502c57595df15a9019621e802900c2000456a406180c222ac38d4061882a459c70683bb149e3602005c7b9001636343d88d4480bf012c0ce801d022a0004183927301ba06d406880e7003e015c0d8405d83ca0582021c415083e053201fc17f038e045c1c3403b876a34ba01cc805057500c601880392cd231a201cc71f0e3a30c2018cda7186a1c8c63b402d82420504084887b01fd009602e843b0075008e2358fd8803f007c76f805c803f007c011843b004a00a40008082804b02d4939801c8047007c00e8001236206d401180e701be06a40748625026222240c64023a36200040da801f0052007c8d88001036a007476f81b9006204344f5401f8096032a00dc75d0a261d8200bd10d002e44843ad911c802f443400b87592235005e3ab910c8003000401380230cfe00fc17e82f900020f5c012940b003e005c00d830105d606b42f18039005a08d4a8a8015001204f423c402d8e1206b41eb802c80730f5c2b080f709aa0184888853c80470be4012801b0602008c2f18708804700fc17e82f900020f5c012801f002e006c17580230086009c0d6806500be417482f80391efd019617e82f9000200fc0128027035a0bac00d8017003e008c1eb93690bc600b63dd802d18c5010e17e82eb05f2000400d8017003e009401f80230bc60f5c0138581091e06b423c85d701dd008e1eb856101fa03dc26a80610046010c278848e80c31394905806f071e02742d780ee8047009c0d683d70ac24174827905f03ea3f64011906080bf009c0d683d720c901460aa83fd110a159201fc2fd0602018402882b3003e0c64215801b007e1604a5a403f803600942eb8001004e0acc15582b706020bf401f80610966017c00f831908560c8c2b080170b820a3c034840b0c2a0dec1ac8127022204ec04d810500fe066c42888ad08b635b40328bff028e35ca034ce711cc639f46fc851113990196811901f0a223f42030d3f3004900fe02f830105fa00fc028906c80bf009418082fd072a00fc9f98051aa5a201a01fc01f063210ac00d82b30c0a402a012c025003e007418c804b002e000418082f905d60bf406b810d24e6082ca9e8ea920da157401f805106f20ca415a81052c5e034a028c2fd06020be406b8025003a006c10580a520b6139c254855d05620acc10890a5212a3f9c85593750a2606dc844402580360c0417c82eb05fa040c07e80f709aa035c105909520b63f9c25484e509e2422483e80238a2206da00fc01f05f2000417e805e803f0be42b0801f24c61ee40058c6f0f62313a00fd3f305f2006c012805101fa0bf400083d505d61584aa380230bc602241f191c5003d014627d9342804b0bf417c800100360f5417585612a8e00947c785e32685009617c801b05d61584aa382fd00020f5401280230562) (ReplayFast.packedGroup 6 0x30a438f917d0666005200bc001000e2f4c5f4800d0776000c317817f0032467421a8945008e005c0588111005650a45ee879705e21fec1eb8bc10d8a4a44af6401b800e00645ff401797a61c8460a401597820bc417d400d80064fdc01340099986055c5d240078006514c00182770006158444488c3001a009c00b8007003605e400480151a5e00ec01f40098012006400391b100c209d477540158012006400391b100c23bac001864301ee09ac0488e9b03ce015a006c2250013006c0e380030c860004079934b22da112c5008008800f006c0e380030c860004072934b22da112c003800900a6000a003c0030c8603948b683fb060e0034082803d0126180c0578006801b4d2c082800d0029006e001800100362d6c014800100362d6c025801e8037012c00b80030032006c00f94530291007e02a8003003e4c4c139862f00320004403804f292210d48ce894501fa02fc035810b00e25654019401b800600a444491b1005e03c4001864300420c1c0188b5d16d22d8c59a839f0c4a006a018c02f0006190c0108307003200c45a28b3f01ea041a018c02f077204d44559167006250b45cf40318006190c0108bb0805f00bc3bf87850006190c183804b00322dfc59d808700fe427a017c2950005006e5b4804116c5005e00d87530006009c444804300ce00c421d86430032050c2e0801700921d04017804b07763d3445788ad104a208c03e87610fb6014410b404b84ee000a017c04923621d4c444801724f2000401740498086012200bc0030c86010c00c87530286222407288c3003646c4030805b0a7a201c2d7807924d64c5c4a2804b009a0414a96827503ee005a00dc04300350156001934b13ca03cc16a4031800615840188049a4c6000a018c0490062023c3a98ee707de0fe444480e5118600648d88061009a041413a826b1d360d4400787b903ee41aa018c7530006222407288c3003246c403080990062041400d804d8002002600494890199012e3a980031dce0ffc07288c3003246c403086430382000439d86c502b64914316861b0a7a48ac28696370b5e006c04c800904cd0126001801f262609cc31780190ea6000440389452922467409b843500d603f405380bf269601c4085959504ee00ce02685830066533c0f940438ac2000a005c051001601147df8fbd0d8a539a01cc033241a0124b2740378826022a018c5dd0101008e5f08a4f1a39007e001862f0c86040407d87728037000c32187530032025404740198072006c01180370e3e107c025828100620c2400c80010e761f8476f830305ea000c37a833300aa11ac02181bb11e603b46338a79182a349449f854503f607fc1008443111e50e444f87430e8a007c6a580730482093407b8074808700e45cf8023003600dc38f804280ab1bd48af866b0e1100e600d8023006e1c7c20f803100064f944a3882504b200e201bc001197a008c00d871d006e010e00184271f36040407e80f300620c2400c80010e760c0c17a94432892118c2358063049a1c2488781e8806f006c011871d00621bd4001800116b6015407640318032000418483030062006c011804b000600dc021841f286202c49e08c6b02462d1a021c88b128e50b4635403780020c0c61c401b806e010c00d405584b20142021c3090032000439d8043000611ac231846900463b7c0258303199e30a463d8bb100aa110c37a8f9b00c61d7407e966d1246087444782c88087000c235846308d20064184830305ea00043a08c7b0ac21cec02a803717623e6c03180f301fa562cb364037809600640008ccf05020c2402a80371b51008e18480010086008c00c8cca8047010c1848da70006012c18182f500020a0400c8c77003611ac02e8027004603f402f8bad2892178c1de870900fe01147d14063817e000c9ee81bf06060bd4000806323ca091c1a4405f838e591c03681fb01b1008e9e08bad0176008a02ed3f70005008e1de802280870c246d3804b000601741408723083e50b44a3888b00860a8405893c1175d017600083091999016e2b0930927f5012e17a83091a06000c00d880105ea341417a8303187e0004643833319aa49cc5b5871f19ee02ec3bc401ba7e6000a002c2f505ee00146be800105ee46c40028ccd175e0754613400585ea006c6bf800505ea00760008caa800b10bc3f182f505e21c8400e8925110e2e2462b8043000a04e2021c41d28b10076390801d00050096390801d84b200b200dd1b105e2012c3f1842f00361c841498b31168e10f4002959f02e622a445588af04fe0b44167885d110e2094ad8802d03f601bc0b780c0803700045ad842f0fc60bd48d882f105ee000c61c8bd3087a549c37a834f115222bc42e882500361d043df8005003a00e40b982cf2a52010c0128cc2809700046678293176100762a285670039010e32085610129010639182048073014400e4025ac82009a00fc05b06260c541a6401d80161d8a001c025060e034400f830305e20074025800103a249cc02f8039029a046400194e10f8900e602580391afe064414981968073007c20f94e10fe2251c445943100ba000cb2f402d80a201f43b14025800200b4184801d24e60bdc06780250106012c01c8d7f1d9a064201cc043285a1c8c4a3894b111622ccacf80dd00ba50c2016c04b000200b408a880f0071)) (q (ReplayFast.packedGroup 4 0x44a005c0030036001417b8307001a006400585e3001f172c0a3803518ae4ffc1de80452ae1002e001940d000b006400182690032001c0068017002a165c0bf80010042051c00f80051ada003c3dc8177195602ec7e940058032003400580171afa1fa42e58001003e32ac6b686270fea023467480051a2d008600c8007002e2ffa00fc01900162e2400bc007001600341dd8001002d0056005800d000e000400a83bb002f00dc5278b3117a6046c6134015800e00645ff80b10016003400c8001171232ac00a80850b9618f40a3885510b2217447188511de616940ed83e50bde345c3df8222802b000400c800b001a03f407981010006005401a82f104b212443848038802b3bcc43188570109002e005800d002a005c00f80191af9002e010800d002a005c00f92730006172c0bf80190002009c8ce8047020203f401482f107ae35b462b8721001600ae2f180b88053003400f801919d246740588417001a007c00c80031ada1c843209431131a221c492802c804f005c010800d002a007c00185cb003235fc50e807d0ace178ca0b4021803249cc0068015002e345c00fc3bb0135005e00a9273001a00640008017191600761dd953b2c81005e0068015076a005c00c801c802f103c5274015a4e6071c00d8077000e00045f48bd3002e) (q (ReplayFast.packedGroup 3 0x5fc00c80011b620c1c00880168037012400280691b62012400280011986006c0019273001e012400380050026002c7a688af104a104400680250045006e8ce9273001e002c058800d02fe0064000801b001e012400380050026002c7a688ab110e31bc1788cfb0732367a00dc23b03fa0f5caf0401780b231ba00ac00d0776003e0248005003235ca005c3bb00190016002800b05ee0034003800100062254007801d1851003e20a94fd07762f4c5ee81071829002e00685cb000618ac00d800505ee0c1c0bf80190002002c9398cab18ae003c68b801107ae00aa005c003000a006400a8d7f0ffa002a00ac0190002) (ReplayFast.packedGroup 2 0x1000a000c024800f000e004c00a80088007000402480051986003c0059273009200146938003001e116c4559167003601240028007001a0f7460d400d801e000c21e80010ea6006c39d8049000a006400688071b3a1c84855400dabbe003a001d27300920014693800324e618ac0248005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32568 : (runProg 6 (evenMask 217) (s32568,get4 s32568 0) p32568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h102 h103 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,Z7088,(R u1 Z3 1)⟩,⟨Z896,Z4362,Z896,Z896⟩,⟨(R u93 Z1493 93),(R Z5268 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6064,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z161,Z3508,(R (R Z7454 u16 16) u80 80),Z161⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1733 u42 42),(R Z5422 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2507 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3762,Z7618,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5010,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1867,Z5582,Z1867,Z1867⟩,⟨(R Z2675 u124 124),Z6520,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z567,Z4143,Z567,Z567⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨(R u106 Z2177 106),(R Z5755 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u88 Z2882 88),(R (R Z6783 u16 16) u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R (R Z7298 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z953,(R (R Z4419 u63 63) u127 127),Z953,Z953⟩,⟨(R u29 Z1510 29),Z5305,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R (R Z7475 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),Z4904,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1808 103),(R Z5455 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3825,Z7723,(R u106 Z489 106)⟩,⟨Z1304,Z5060,Z1304,Z1304⟩,⟨(R u103 Z2004 103),(R Z5621 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨Z595,Z4194,Z595,Z595⟩,⟨Z1419,Z5179,Z1419,Z1419⟩,⟨Z2209,(R Z5807 u102 102),Z2209,Z2209⟩,⟨(R u106 Z2978 106),(R Z6817 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R (R Z7404 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z993,Z4531,Z993,Z993⟩,⟨(R u29 Z1565 29),Z5341,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6212,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3641,(R Z7500 u64 64),(R u72 Z276 72)⟩,⟨Z1160,Z4933,Z1160,Z1160⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z513,Z3874,(R Z7762 u64 64),Z513⟩,⟨Z1346,Z5083,Z1346,Z1346⟩,⟨(R u103 Z2028 103),Z5666,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,Z6636,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4266,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1441,(R (R Z5207 u63 63) u127 127),Z1441,Z1441⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨(R u60 Z3054 60),(R Z6862 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R (R Z7436 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u88 Z1022 88),Z4584,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1639,Z5380,Z1639,Z1639⟩,⟨Z2469,Z6288,Z2469,Z2469⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3696,Z7546,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1192,Z4975,Z1192,Z1192⟩,⟨Z1851,(R Z5533 u102 102),Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6436,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z545,(R Z4087 u102 102),Z545,Z545⟩,⟨Z1369,Z5105,Z1369,Z1369⟩,⟨(R u103 (R u72 Z2065 72) 103),Z5715,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6692,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4314,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5238 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2277,Z6004,Z2277,Z2277⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6941 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3313 u124 124) u127 127),(R (R Z7173 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z908,(R (R Z4367 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1498 93),Z5275,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6076,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z165,Z3530,(R (R (R Z7460 u16 16) u64 64) u80 80),Z165⟩,⟨(R u93 Z1076 93),(R (R Z4691 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1737 u42 42),Z5431,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2511 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z7695,(R u1 Z408 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5017,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨(R Z2679 u124 124),Z6536,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z574,Z4152,Z574,Z574⟩,⟨Z1407,(R (R Z5147 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u106 Z2182 106),Z5774,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u88 Z2886 88),(R (R Z6789 u16 16) u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,(R (R Z7305 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z960,Z4447,Z960,Z960⟩,⟨(R u93 Z1530 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R Z6168 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R (R Z7481 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1124 88),Z4911,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,⟨(R u49 Z2529 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z496,Z3830,Z7733,Z496⟩,⟨Z1316,Z5067,Z1316,Z1316⟩,⟨(R u103 Z2011 103),Z5645,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2764,Z6588,Z2764,Z2764⟩⟩,⟨⟨Z605,Z4213,Z605,Z605⟩,⟨(R u60 Z1423 60),Z5185,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2217,(R (R (R Z5816 u63 63) u102 102) u127 127),Z2217,Z2217⟩,⟨(R u106 Z2991 106),Z6839,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,(R (R Z7408 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1003,Z4540,Z1003,Z1003⟩,⟨(R u93 Z1590 93),(R Z5354 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6228,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3647,Z7517,(R u72 Z287 72)⟩,⟨(R Z1170 u24 24),Z4941,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1834,(R (R Z5502 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6396,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z522,Z3878,Z7776,Z522⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨Z2042,(R Z5675 u102 102),Z2042,Z2042⟩,⟨(R Z2810 u39 39),Z6648,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z692 u16 16),Z4276,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1451,Z5211,Z1451,Z1451⟩,⟨(R u60 Z2250 60),(R (R Z5970 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),(R Z6873 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R (R Z7440 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u88 Z1026 88),(R Z4600 u102 102),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1647 88),(R Z5388 u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2478,(R (R Z6300 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u103 Z341 103),Z3722,(R Z7556 u64 64),(R u103 Z341 103)⟩,⟨(R u88 Z1229 88),Z4980,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1855,(R (R Z5541 u63 63) u127 127),Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R Z6448 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,Z4104,Z550,Z550⟩,⟨Z1378,Z5113,Z1378,Z1378⟩,⟨(R u72 Z2075 72),(R Z5721 u102 102),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2869,(R Z6708 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z830,Z4331,Z830,Z830⟩,⟨(R u29 Z1476 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2286,Z6016,Z2286,Z2286⟩,⟨Z3158,Z6948,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R Z7195 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z927,Z4378,Z927,Z927⟩,⟨(R u29 Z1502 29),(R Z5281 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3540,(R (R Z7464 u16 16) u80 80),(R u72 Z173 72)⟩,⟨Z1101,(R (R Z4708 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z459,Z3794,Z7708,Z459⟩,⟨(R u29 Z1260 29),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1937,Z5602,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6546,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z581,Z4170,Z581,Z581⟩,⟨Z1411,Z5153,Z1411,Z1411⟩,⟨(R u106 Z2186 106),Z5781,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u49 Z2902 49),Z6795,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,Z7351,(R u1 Z40 1)⟩,⟨Z983,Z4470,Z983,Z983⟩,⟨(R u93 Z1534 93),(R Z5318 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6180,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z247,Z3618,(R (R (R Z7485 u16 16) u64 64) u80 80),Z247⟩,⟨(R u88 Z1133 88),Z4919,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3859,(R Z7740 u64 64),(R u106 Z500 106)⟩,⟨Z1327,(R (R Z5072 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u103 Z2019 103),(R (R Z5652 u63 63) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,Z6604,Z2775,Z2775⟩⟩,⟨⟨(R Z612 u80 80),Z4235,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1427,(R (R Z5192 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2225,(R (R Z5859 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u60 Z3009 60),(R Z6847 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z87,Z3434,(R (R Z7415 u16 16) u80 80),Z87⟩,⟨(R Z1010 u24 24),(R (R Z4549 u63 63) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1606,(R Z5364 u102 102),Z1606,Z1606⟩,⟨(R Z2456 u64 64),Z6244,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z314,Z3660,Z7524,Z314⟩,⟨(R u88 Z1178 88),Z4952,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1838,Z5516,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6408,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z531,Z4052,Z7797,Z531⟩,⟨Z1354,(R Z5093 u102 102),Z1354,Z1354⟩,⟨(R (R Z2052 u8 8) u39 39),Z5700,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2835 u127 127),Z6664,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4296,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1462 u124 124),Z5218,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2261 60),Z5978,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3068 60),(R (R Z6917 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R (R Z7445 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1030,(R Z4608 u102 102),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5408,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z6310 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z380 72),Z3735,Z7582,(R u72 Z380 72)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4990 u63 63) u127 127),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1859,(R Z5554 u102 102),Z1859,Z1859⟩,⟨(R u60 Z2637 60),Z6504,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z557,(R (R Z4119 u63 63) u127 127),Z557,Z557⟩,⟨Z1384,Z5123,Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z5741,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2873 88),Z6742,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4347,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1485 93),Z5254,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6024,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R (R Z7069 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R (R Z7293 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z933,Z4402,Z933,Z933⟩,⟨(R u29 Z1506 29),Z5299,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6114,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3574,(R (R Z7469 u16 16) u80 80),(R u72 Z186 72)⟩,⟨Z1114,(R (R Z4719 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u103 Z1796 103),Z5443,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z476,Z3816,(R Z7717 u64 64),Z476⟩,⟨(R u93 Z1281 93),(R (R Z5053 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z5611,Z1947,Z1947⟩,⟨Z2742,Z6560,Z2742,Z2742⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4186 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,(R Z5160 u102 102),Z1415,Z1415⟩,⟨Z2197,(R (R Z5788 u63 63) u127 127),Z2197,Z2197⟩,⟨(R u60 Z2947 60),Z6807,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,(R (R Z7400 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z988,Z4507,Z988,Z988⟩,⟨(R u29 Z1554 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6196,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z265,Z3633,Z7490,Z265⟩,⟨Z1139,Z4926,Z1139,Z1139⟩,⟨Z1826,(R Z5476 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3864,(R Z7747 u64 64),(R u106 Z504 106)⟩,⟨Z1335,Z5076,Z1335,Z1335⟩,⟨(R u103 Z2024 103),Z5659,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2783 u102 102),Z6624,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4252 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5199 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2238,(R (R Z5868 u63 63) u127 127),Z2238,Z2238⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R (R Z7421 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1017,(R Z4553 u102 102),Z1017,Z1017⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5373 u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6264,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z328 72),Z3677,Z7533,(R u72 Z328 72)⟩,⟨(R u88 Z1182 88),Z4964,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1847,Z5522,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6426,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,Z4072,(R Z7811 u64 64),Z541⟩,⟨Z1358,Z5100,Z1358,Z1358⟩,⟨(R u103 Z2061 103),(R Z5708 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2846,Z6676,Z2846,Z2846⟩⟩,⟨⟨Z724,Z4307,Z724,Z724⟩,⟨(R u29 Z1468 29),Z5230,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2270 106),Z5992,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6935 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R (R Z7449 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z4617 u63 63) u102 102) u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5414 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3758,(R Z7596 u64 64),(R u72 Z386 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5001 u63 63) u127 127),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1863,Z5572,Z1863,Z1863⟩,⟨(R u60 Z2648 60),Z6510,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z562,Z4124,Z562,Z562⟩,⟨Z1391,(R Z5129 u102 102),Z1391,Z1391⟩,⟨(R u106 Z2170 106),(R (R Z5746 u63 63) u127 127),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2878,Z6770,Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4353,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5259 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3208,(R (R Z7078 u16 16) u80 80),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3310,Z7089,(R u1 Z5 1)⟩,⟨Z904,Z4363,Z904,Z904⟩,⟨(R u93 Z1494 93),Z5271,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6068,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3512,(R (R Z7455 u16 16) u80 80),(R Z162 u8 8)⟩,⟨(R u29 Z1051 29),Z4679,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1734 u42 42),Z5426,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2508 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3763,(R Z7622 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5011 u63 63) u127 127),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1868,(R (R Z5583 u63 63) u127 127),Z1868,Z1868⟩,⟨(R Z2676 u124 124),Z6524,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z568,Z4146,Z568,Z568⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u106 Z2178 106),(R Z5756 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2883,(R (R Z6784 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,(R (R Z7299 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z954,Z4422,Z954,Z954⟩,⟨(R u93 Z1527 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6146,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3594,(R (R Z7477 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1120,Z4907,Z1120,Z1120⟩,⟨(R u103 Z1809 103),Z5458,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z491,Z3826,(R Z7726 u64 64),Z491⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨(R u103 Z2007 103),(R Z5623 u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨Z599,Z4195,Z599,Z599⟩,⟨(R u60 Z1420 60),Z5181,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2210,(R Z5809 u102 102),Z2210,Z2210⟩,⟨Z2979,Z6833,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,(R (R Z7405 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z997,Z4534,Z997,Z997⟩,⟨(R u29 Z1567 29),Z5347,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6216,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3642,Z7513,Z281⟩,⟨Z1166,Z4935,Z1166,Z1166⟩,⟨Z1831,(R (R Z5498 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z516,Z3875,Z7769,Z516⟩,⟨Z1347,Z5084,Z1347,Z1347⟩,⟨(R u103 Z2029 103),Z5667,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2791,Z6638,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4270,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,Z5208,Z1442,Z1442⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨(R u60 Z3055 60),Z6863,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R (R Z7437 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1023,(R (R Z4587 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u88 Z1641 88),(R (R Z5381 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2472,(R (R Z6294 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u72 Z334 72),Z3716,Z7550,(R u72 Z334 72)⟩,⟨Z1193,Z4977,Z1193,Z1193⟩,⟨Z1852,Z5536,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,(R Z4088 u102 102),Z546,Z546⟩,⟨Z1370,(R Z5106 u102 102),Z1370,Z1370⟩,⟨(R u103 (R u72 Z2066 72) 103),(R (R Z5716 u63 63) u127 127),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6694,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4317,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2279 106),Z6006,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6942 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u127 127),(R (R Z7188 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z920,(R (R Z4368 u63 63) u127 127),Z920,Z920⟩,⟨(R u93 Z1499 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6078,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3531,(R (R Z7461 u16 16) u80 80),(R Z166 u8 8)⟩,⟨(R u93 Z1082 93),(R (R Z4692 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1753 106),Z5432,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2512 113),(R (R Z6327 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,Z7703,(R u65 Z434 65)⟩,⟨(R u88 Z1249 88),(R (R Z5020 u63 63) u127 127),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5593,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2680 u124 124),Z6540,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z575,(R Z4154 u102 102),Z575,Z575⟩,⟨Z1408,(R Z5148 u102 102),Z1408,Z1408⟩,⟨(R u106 Z2183 106),Z5775,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2887,(R (R Z6791 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z962,Z4463,Z962,Z962⟩,⟨(R u93 Z1531 93),Z5315,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6173 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R u88 Z1125 88),(R Z4912 u102 102),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1819,(R (R Z5463 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u49 Z2530 49),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z497,Z3847,Z7734,Z497⟩,⟨Z1321,Z5068,Z1321,Z1321⟩,⟨(R u103 Z2012 103),(R (R Z5646 u63 63) u127 127),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2769,Z6592,Z2769,Z2769⟩⟩,⟨⟨Z606,Z4215,Z606,Z606⟩,⟨Z1424,(R (R Z5186 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2220,Z5855,Z2220,Z2220⟩,⟨(R Z2994 u124 124),Z6840,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,(R (R Z7409 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1004,Z4545,Z1004,Z1004⟩,⟨(R u93 Z1591 93),Z5358,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6232 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3649,Z7520,Z290⟩,⟨(R Z1172 u24 24),Z4942,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1835,Z5504,Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R Z6398 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z524,Z3879,(R Z7781 u64 64),Z524⟩,⟨Z1351,Z5089,Z1351,Z1351⟩,⟨Z2044,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2044,Z2044⟩,⟨(R u103 Z2816 103),Z6656,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4278 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1453,Z5212,Z1453,Z1453⟩,⟨(R u60 Z2252 60),(R (R Z5972 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R Z6877 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R (R Z7442 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),(R Z4602 u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1650 88),(R (R (R Z5389 u63 63) u102 102) u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2482,(R (R Z6306 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u103 Z342 103),Z3724,(R Z7560 u64 64),(R u103 Z342 103)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4981,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1856,(R Z5542 u102 102),Z1856,Z1856⟩,⟨Z2626,Z6494,Z2626,Z2626⟩⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,⟨Z1380,(R (R Z5114 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u72 Z2076 72),(R Z5723 u102 102),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u88 Z2870 88),(R Z6712 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4332,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),Z5247,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),Z6018,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3179 u64 64),(R Z6970 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R Z7200 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z930,Z4383,Z930,Z930⟩,⟨(R u29 Z1503 29),(R Z5283 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3564,(R (R Z7466 u16 16) u80 80),(R u72 Z178 72)⟩,⟨Z1102,Z4714,Z1102,Z1102⟩,⟨(R Z1787 u39 39),Z5439,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z460,Z3799,Z7710,Z460⟩,⟨(R u29 Z1266 29),Z5042,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1940,Z5603,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z585,Z4174,Z585,Z585⟩,⟨Z1412,Z5155,Z1412,Z1412⟩,⟨(R u106 Z2187 106),(R (R Z5782 u63 63) u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R Z7387 u64 64),(R u1 Z41 1)⟩,⟨Z984,Z4471,Z984,Z984⟩,⟨(R u93 Z1535 93),Z5322,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6184,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z255,Z3619,(R (R Z7486 u16 16) u80 80),Z255⟩,⟨(R u88 Z1134 88),(R (R Z4920 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3860,Z7741,(R u106 Z501 106)⟩,⟨Z1329,Z5073,Z1329,Z1329⟩,⟨(R u103 Z2021 103),Z5653,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2778,Z6608,Z2778,Z2778⟩⟩,⟨⟨(R Z613 u80 80),Z4247,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1428 60),Z5196,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,(R (R Z5862 u63 63) u127 127),Z2235,Z2235⟩,⟨Z3045,Z6848,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R (R Z7417 u16 16) u80 80),Z88⟩,⟨(R Z1011 u24 24),(R (R Z4550 u63 63) u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5368,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2457 u16 16),Z6252,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z317,Z3671,Z7525,Z317⟩,⟨(R u88 Z1179 88),Z4953,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1839,Z5517,Z1839,Z1839⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z533,Z4055,(R Z7802 u64 64),Z533⟩,⟨Z1355,Z5096,Z1355,Z1355⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5701 u63 63) u127 127),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2840,Z6666,Z2840,Z2840⟩⟩,⟨⟨(R Z720 u80 80),Z4298,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5221 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2262 60),Z5980,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),Z6930,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R (R Z7446 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1031,(R Z4614 u102 102),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5410,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2486 u80 80),(R (R Z6311 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3739,Z7583,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1234 88),Z4991,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1860,(R Z5555 u102 102),Z1860,Z1860⟩,⟨(R u60 Z2645 60),Z6506,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z558,(R (R Z4120 u63 63) u127 127),Z558,Z558⟩,⟨Z1385,Z5125,Z1385,Z1385⟩,⟨(R u109 Z2122 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2874,(R (R Z6749 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4350,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),Z5256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),(R Z6028 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3195,(R (R Z7071 u16 16) u80 80),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R (R Z7294 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z934,Z4405,Z934,Z934⟩,⟨(R u29 Z1507 29),Z5301,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6116,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z187,Z3575,(R (R Z7472 u16 16) u80 80),Z187⟩,⟨(R Z1116 u24 24),(R (R Z4720 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1797 103),Z5450,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3818,Z7718,(R Z483 u42 42)⟩,⟨(R u93 Z1286 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,(R (R Z5616 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2743,Z6564,Z2743,Z2743⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4187 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,(R Z5161 u102 102),Z1416,Z1416⟩,⟨Z2198,(R Z5802 u102 102),Z2198,Z2198⟩,⟨(R u60 Z2957 60),Z6809,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R (R Z7401 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z989,(R (R Z4511 u63 63) u127 127),Z989,Z989⟩,⟨(R u29 Z1555 29),Z5329,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z6200,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z267,Z3635,Z7494,Z267⟩,⟨Z1140,Z4927,Z1140,Z1140⟩,⟨Z1827,(R Z5479 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z6368,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3866,Z7748,(R u106 Z505 106)⟩,⟨Z1341,Z5077,Z1341,Z1341⟩,⟨(R u103 Z2025 103),Z5661,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2784 u102 102),(R Z6628 u64 64),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4254,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1432 60),Z5203,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2239,(R (R Z5871 u63 63) u127 127),Z2239,Z2239⟩,⟨(R Z3049 u124 124),Z6856,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1019,(R Z4556 u102 102),Z1019,Z1019⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5376,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6270,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z3689,Z7536,(R u72 Z329 72)⟩,⟨(R u88 Z1183 88),(R (R Z4965 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1848,(R Z5523 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6428,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,Z4080,(R Z7822 u64 64),Z542⟩,⟨Z1359,(R (R Z5101 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u103 Z2062 103),Z5711,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2852,Z6680,Z2852,Z2852⟩⟩,⟨⟨(R Z746 u16 16),Z4308,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1469 29),Z5231,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2272 106),Z5996,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6936 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,(R (R Z7451 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1035,(R (R (R Z4618 u63 63) u102 102) u127 127),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5417 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3759,Z7607,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1240 88),(R Z5003 u102 102),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1864,(R (R Z5576 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2651,Z6512,Z2651,Z2651⟩⟩,⟨⟨Z563,Z4126,Z563,Z563⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨(R u106 Z2173 106),Z5748,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u88 Z2879 88),(R (R Z6779 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z883,Z4354,Z883,Z883⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,(R (R Z7080 u16 16) u80 80),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3311 u124 124) u127 127),Z7122,(R u1 Z12 1)⟩,⟨Z906,Z4364,Z906,Z906⟩,⟨(R u93 Z1495 93),Z5272,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6072,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3527,(R (R Z7457 u16 16) u80 80),(R Z163 u8 8)⟩,⟨(R u29 Z1057 29),Z4685,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,Z5427,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3764,(R Z7626 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨(R u88 Z1245 88),(R Z5012 u102 102),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1869,(R (R Z5586 u63 63) u127 127),Z1869,Z1869⟩,⟨Z2677,Z6528,Z2677,Z2677⟩⟩,⟨⟨Z569,Z4148,Z569,Z569⟩,⟨Z1401,Z5144,Z1401,Z1401⟩,⟨(R u106 Z2179 106),(R Z5757 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u88 Z2884 88),(R (R Z6786 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,(R (R Z7300 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z957,Z4426,Z957,Z957⟩,⟨(R u93 Z1528 93),Z5308,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z6152,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z207 1)⟩,⟨(R Z1121 u24 24),Z4908,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1810 103),Z5459,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3827,(R Z7731 u64 64),(R u106 Z492 106)⟩,⟨Z1309,Z5063,Z1309,Z1309⟩,⟨(R u103 Z2009 103),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2755,Z6580,Z2755,Z2755⟩⟩,⟨⟨Z600,Z4198,Z600,Z600⟩,⟨Z1421,(R (R Z5182 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2211,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2211,Z2211⟩,⟨(R u106 Z2989 106),Z6834,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,(R (R Z7406 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z998,Z4537,Z998,Z998⟩,⟨(R u93 Z1580 93),(R (R Z5351 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6220,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3644,Z7515,(R u72 Z284 72)⟩,⟨Z1167,(R (R Z4936 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1832,Z5499,Z1832,Z1832⟩,⟨Z2575,Z6388,Z2575,Z2575⟩⟩,⟨⟨Z518,Z3876,Z7770,Z518⟩,⟨Z1348,Z5086,Z1348,Z1348⟩,⟨Z2030,(R (R Z5671 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2794,Z6640,Z2794,Z2794⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4274,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5209,Z1445,Z1445⟩,⟨(R u60 Z2248 60),Z5966,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),(R Z6868 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R (R Z7438 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1024,(R (R Z4588 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u88 Z1643 88),(R Z5385 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2473,(R (R Z6296 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3718,(R Z7551 u64 64),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1200,(R (R Z4978 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1853,Z5537,Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,⟨Z1374,Z5110,Z1374,Z1374⟩,⟨Z2073,(R Z5719 u102 102),Z2073,Z2073⟩,⟨Z2867,Z6696,Z2867,Z2867⟩⟩,⟨⟨(R Z773 u80 80),Z4318,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),Z5243,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2281 106),Z6008,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3315 u124 124) u127 127),(R (R Z7191 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z923,Z4374,Z923,Z923⟩,⟨Z1500,(R Z5279 u102 102),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6080,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3533,(R (R Z7462 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z1091,Z4703,Z1091,Z1091⟩,⟨Z1754,(R Z5434 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,Z7706,(R u65 Z441 65)⟩,⟨Z1254,(R Z5023 u102 102),Z1254,Z1254⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5597 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6542,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z579,(R Z4156 u102 102),Z579,Z579⟩,⟨Z1409,Z5151,Z1409,Z1409⟩,⟨(R u106 Z2184 106),(R (R Z5778 u63 63) u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2893,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7318,(R u1 Z38 1)⟩,⟨Z967,(R (R Z4467 u63 63) u127 127),Z967,Z967⟩,⟨(R u93 Z1532 93),Z5316,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R (R Z7483 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1128,Z4915,Z1128,Z1128⟩,⟨Z1820,(R Z5464 u102 102),Z1820,Z1820⟩,⟨(R u49 Z2531 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3854,Z7735,(R u106 Z498 106)⟩,⟨Z1322,Z5069,Z1322,Z1322⟩,⟨(R u103 Z2013 103),Z5648,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2771,Z6596,Z2771,Z2771⟩⟩,⟨⟨Z607,(R Z4219 u102 102),Z607,Z607⟩,⟨Z1425,Z5188,Z1425,Z1425⟩,⟨Z2223,(R (R Z5856 u63 63) u127 127),Z2223,Z2223⟩,⟨Z2999,Z6841,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z1005,Z4547,Z1005,Z1005⟩,⟨(R u93 Z1593 93),Z5359,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2440,(R (R Z6236 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R Z298 u102 102),Z3651,(R Z7521 u64 64),(R Z298 u102 102)⟩,⟨(R u88 Z1175 88),Z4947,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1836,(R (R Z5505 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z6399 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z525,Z3881,(R Z7786 u64 64),Z525⟩,⟨Z1352,Z5090,Z1352,Z1352⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u103 Z2819 103),Z6658,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4280 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1460,(R Z5213 u102 102),Z1460,Z1460⟩,⟨(R u60 Z2259 60),Z5974,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),(R Z6883 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R u88 Z1028 88),(R Z4603 u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1655 u80 80),Z5403,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2483 u80 80),(R (R Z6308 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z344 103),Z3729,(R Z7563 u64 64),(R u103 Z344 103)⟩,⟨(R u88 Z1231 88),(R Z4982 u102 102),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1857,Z5546,Z1857,Z1857⟩,⟨Z2628,Z6496,Z2628,Z2628⟩⟩,⟨⟨Z555,Z4115,Z555,Z555⟩,⟨Z1382,Z5117,Z1382,Z1382⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2871,Z6734,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4334 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1483 29),(R Z5249 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6020,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),Z6990,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z931,(R Z4385 u102 102),Z931,Z931⟩,⟨(R u29 Z1504 29),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),(R Z6100 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3566,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u72 Z184 72)⟩,⟨Z1112,Z4716,Z1112,Z1112⟩,⟨(R Z1788 u39 39),Z5441,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z465,Z3800,(R Z7711 u64 64),Z465⟩,⟨(R u29 Z1267 29),(R (R Z5046 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1943,Z5606,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4176,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1413,(R (R Z5156 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u106 Z2188 106),Z5784,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2933 113),Z6801,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R Z7391 u64 64),(R u1 Z42 1)⟩,⟨Z985,Z4474,Z985,Z985⟩,⟨(R u93 Z1536 93),Z5323,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6190,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z256,Z3620,(R (R (R Z7487 u16 16) u64 64) u80 80),Z256⟩,⟨(R u88 Z1135 88),Z4922,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1824,(R (R Z5472 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6360,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z502,Z3861,Z7742,Z502⟩,⟨Z1330,Z5074,Z1330,Z1330⟩,⟨(R u103 Z2022 103),(R Z5654 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2781 u102 102),Z6612,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4250 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1429 60),Z5197,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨(R (R Z3046 u124 124) u127 127),Z6849,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,(R (R Z7418 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1015 u24 24),(R (R Z4551 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5371,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6256,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3672,(R Z7530 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1180 88),Z4956,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1845,(R (R Z5520 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z536,Z4063,Z7803,Z536⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5704 u63 63) u127 127),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2841,Z6668,Z2841,Z2841⟩⟩,⟨⟨(R Z721 u80 80),Z4300,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1464 u124 124),Z5225,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2264 u42 42),Z5986,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6932 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R (R Z7447 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u88 Z1032 88),(R Z4615 u102 102),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5411 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2487 u80 80),(R (R Z6312 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z383 72),Z3741,Z7586,(R u72 Z383 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4992,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1861,(R Z5557 u102 102),Z1861,Z1861⟩,⟨(R u60 Z2646 60),Z6507,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z560,Z4122,Z560,Z560⟩,⟨Z1388,(R (R Z5126 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u106 Z2164 106),Z5743,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2875 88),(R (R Z6764 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4351,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z6032,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,(R (R Z7076 u16 16) u80 80),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R (R Z7296 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z936,Z4406,Z936,Z936⟩,⟨(R u29 Z1508 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩⟩,⟨⟨Z191,Z3579,(R (R (R Z7473 u16 16) u64 64) u80 80),Z191⟩,⟨(R Z1117 u24 24),(R (R Z4731 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1798 103),Z5452,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,(R (R Z6340 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z486,Z3820,Z7719,Z486⟩,⟨(R u93 Z1287 93),Z5057,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,(R Z5619 u102 102),Z1949,Z1949⟩,⟨Z2748,(R Z6568 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z593,(R (R Z4188 u63 63) u127 127),Z593,Z593⟩,⟨(R u60 Z1417 60),(R Z5163 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2199,(R Z5805 u102 102),Z2199,Z2199⟩,⟨(R u60 Z2959 60),Z6812,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,(R (R Z7402 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z991,(R Z4518 u102 102),Z991,Z991⟩,⟨(R u29 Z1556 29),Z5335,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z6204,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3637,Z7495,(R Z270 u8 8)⟩,⟨Z1146,(R Z4928 u102 102),Z1146,Z1146⟩,⟨Z1828,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z6376,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z506,Z3868,(R Z7753 u64 64),Z506⟩,⟨Z1342,Z5078,Z1342,Z1342⟩,⟨(R u103 Z2026 103),(R (R Z5662 u63 63) u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2785 u102 102),Z6630,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4258,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1433 60),Z5204,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2240,Z5938,Z2240,Z2240⟩,⟨(R (R Z3050 u124 124) u127 127),Z6857,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R (R Z7434 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),Z4567,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5377,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2466,Z6272,Z2466,Z2466⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3690,Z7537,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u88 Z1184 88),Z4968,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1849,Z5527,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6432,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,Z4083,(R Z7832 u64 64),Z543⟩,⟨Z1360,Z5103,Z1360,Z1360⟩,⟨(R u103 (R u72 Z2063 72) 103),Z5712,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6688 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4310 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z6000,Z2273,Z2273⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6938 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3505,(R (R (R Z7452 u16 16) u64 64) u80 80),Z139⟩,⟨Z1039,(R (R (R Z4619 u63 63) u102 102) u127 127),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5419,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3760,(R Z7611 u64 64),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5007,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1865,Z5579,Z1865,Z1865⟩,⟨Z2660,Z6516,Z2660,Z2660⟩⟩,⟨⟨Z564,Z4130,Z564,Z564⟩,⟨Z1394,(R (R Z5137 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u106 Z2175 106),(R (R Z5749 u63 63) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2880,(R (R Z6780 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z894,Z4356,Z894,Z894⟩,⟨(R u93 Z1491 93),Z5266,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3304,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3312 u124 124) u127 127),Z7126,(R u1 Z18 1)⟩,⟨Z907,(R (R Z4366 u63 63) u127 127),Z907,Z907⟩,⟨(R u93 Z1497 93),Z5273,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6074,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3528,(R (R Z7459 u16 16) u80 80),(R Z164 u8 8)⟩,⟨(R u93 Z1070 93),Z4687,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1736 u42 42),(R (R Z5430 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2510 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3765,(R Z7632 u64 64),Z406⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5015,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1870,Z5587,Z1870,Z1870⟩,⟨(R Z2678 u124 124),(R Z6532 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z573,Z4151,Z573,Z573⟩,⟨Z1406,Z5146,Z1406,Z1406⟩,⟨(R u106 Z2181 106),(R (R (R Z5760 u63 63) u102 102) u127 127),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u88 Z2885 88),(R (R Z6787 u16 16) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨Z35,Z3337,(R (R Z7303 u16 16) u80 80),Z35⟩,⟨Z959,Z4428,Z959,Z959⟩,⟨(R u93 Z1529 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6160,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R (R Z7479 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1122 88),Z4910,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1815,Z5460,Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3829,(R Z7732 u64 64),(R u106 Z495 106)⟩,⟨Z1315,(R Z5064 u102 102),Z1315,Z1315⟩,⟨(R u103 Z2010 103),(R (R Z5642 u63 63) u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2757,Z6584,Z2757,Z2757⟩⟩,⟨⟨Z601,Z4211,Z601,Z601⟩,⟨(R u60 Z1422 60),Z5183,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2212,(R (R (R Z5813 u63 63) u102 102) u127 127),Z2212,Z2212⟩,⟨Z2990,(R Z6838 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R (R Z7407 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z999,Z4538,Z999,Z999⟩,⟨(R u93 Z1582 93),Z5353,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z6224,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3645,Z7516,(R u72 Z285 72)⟩,⟨(R Z1169 u24 24),Z4939,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1833,Z5501,Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6392,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z519,Z3877,Z7771,Z519⟩,⟨Z1349,(R (R Z5087 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2041,(R Z5674 u102 102),Z2041,Z2041⟩,⟨(R (R Z2808 u39 39) u63 63),Z6644,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z671,Z4275,Z671,Z671⟩,⟨Z1447,Z5210,Z1447,Z1447⟩,⟨Z2249,Z5968,Z2249,Z2249⟩,⟨(R u60 Z3060 60),Z6869,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R (R Z7439 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1025,(R Z4599 u102 102),Z1025,Z1025⟩,⟨Z1645,(R Z5386 u102 102),Z1645,Z1645⟩,⟨Z2475,(R (R Z6298 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3719,Z7552,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u88 Z1228 88),Z4979,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1854,Z5538,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R Z6446 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,Z4100,Z548,Z548⟩,⟨Z1375,Z5111,Z1375,Z1375⟩,⟨(R u72 Z2074 72),(R Z5720 u102 102),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2868,Z6704,Z2868,Z2868⟩⟩,⟨⟨(R Z774 u80 80),Z4326,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1475 29),Z5245,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2283 106),Z6012,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3316 u124 124),(R (R Z7192 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z926,Z4377,Z926,Z926⟩,⟨(R u29 Z1501 29),(R Z5280 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3536,(R (R Z7463 u16 16) u80 80),(R u72 Z172 72)⟩,⟨Z1095,(R (R Z4707 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1761 u102 102),Z5437,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2514 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z455,Z3793,Z7707,Z455⟩,⟨(R u29 Z1255 29),(R Z5027 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,(R Z5599 u102 102),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6544,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z580,Z4168,Z580,Z580⟩,⟨Z1410,Z5152,Z1410,Z1410⟩,⟨(R u106 Z2185 106),Z5779,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u49 Z2895 49),Z6793,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,Z7323,(R u1 Z39 1)⟩,⟨Z979,Z4469,Z979,Z979⟩,⟨(R u93 Z1533 93),Z5317,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3617,(R (R Z7484 u16 16) u80 80),Z244⟩,⟨(R u88 Z1132 88),Z4917,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1821,Z5467,Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z499,Z3858,Z7738,Z499⟩,⟨Z1323,Z5071,Z1323,Z1323⟩,⟨(R u103 Z2016 103),(R (R Z5649 u63 63) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2773,(R Z6600 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z611,(R Z4220 u102 102),Z611,Z611⟩,⟨(R u60 Z1426 60),(R (R Z5189 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2224,Z5858,Z2224,Z2224⟩,⟨(R u60 Z3003 60),Z6842,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R (R Z7412 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1009,Z4548,Z1009,Z1009⟩,⟨(R Z1604 u127 127),(R (R Z5362 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2446,Z6238,Z2446,Z2446⟩⟩,⟨⟨Z300,Z3656,Z7522,Z300⟩,⟨(R u88 Z1177 88),(R (R Z4951 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1837,(R (R Z5508 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6406,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z530,Z3959,(R Z7790 u64 64),Z530⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨(R Z2051 u39 39),(R (R Z5697 u63 63) u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2823 103),Z6660,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z718 u80 80),Z4294,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1461 u124 124),Z5216,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2260,Z5976,Z2260,Z2260⟩,⟨(R u60 Z3067 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R (R Z7444 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1029,(R Z4606 u102 102),Z1029,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5407 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z6309 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u103 Z346 103),Z3733,(R Z7566 u64 64),(R u103 Z346 103)⟩,⟨(R u88 Z1232 88),Z4986,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1858,(R (R Z5550 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u60 Z2633 60),Z6500,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z556,(R (R Z4117 u63 63) u127 127),Z556,Z556⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5739,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2872,Z6737,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4336 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6022,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),(R (R Z7068 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R Z7286 u64 64),(R u65 Z26 65)⟩,⟨Z932,(R Z4386 u102 102),Z932,Z932⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3572,(R (R Z7468 u16 16) u80 80),(R u72 Z185 72)⟩,⟨Z1113,(R (R Z4717 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1789,(R (R Z5442 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R (R Z6335 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z471,Z3813,Z7716,Z471⟩,⟨(R u29 Z1273 29),(R (R Z5050 u63 63) u127 127),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1945,(R (R Z5607 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2734,Z6556,Z2734,Z2734⟩⟩,⟨⟨(R Z588 u16 16),Z4184,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1414,(R Z5159 u102 102),Z1414,Z1414⟩,⟨Z2189,(R (R Z5785 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R (R Z7398 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z986,Z4491,Z986,Z986⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨Z2382,Z6192,Z2382,Z2382⟩⟩,⟨⟨Z264,Z3632,(R (R (R Z7488 u16 16) u64 64) u80 80),Z264⟩,⟨(R u88 Z1137 88),Z4923,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1825,(R Z5475 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6364,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3863,Z7743,(R u106 Z503 106)⟩,⟨Z1333,Z5075,Z1333,Z1333⟩,⟨(R u103 Z2023 103),Z5658,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2782,Z6620,Z2782,Z2782⟩⟩,⟨⟨Z615,(R (R Z4251 u63 63) u127 127),Z615,Z615⟩,⟨Z1430,Z5198,Z1430,Z1430⟩,⟨Z2237,(R (R Z5865 u63 63) u127 127),Z2237,Z2237⟩,⟨(R (R Z3047 u124 124) u127 127),Z6850,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,(R (R Z7419 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u88 Z1016 88),(R (R Z4552 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5372 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6260,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3675,Z7532,(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1181 88),Z4960,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1846,Z5521,Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z6424,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,Z4071,(R Z7807 u64 64),Z539⟩,⟨Z1357,Z5098,Z1357,Z1357⟩,⟨(R Z2056 u8 8),(R (R Z5707 u63 63) u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2843,(R Z6672 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z722,Z4306,Z722,Z722⟩,⟨(R Z1465 u124 124),(R Z5226 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u106 Z2269 106),Z5988,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6933 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R (R Z7448 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u88 Z1033 88),(R Z4616 u102 102),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5413,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3756,(R Z7587 u64 64),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4997,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1862,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1862,Z1862⟩,⟨Z2647,Z6508,Z2647,Z2647⟩⟩,⟨⟨Z561,Z4123,Z561,Z561⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨(R u106 Z2166 106),Z5745,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2877,Z6766,Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4352,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1488 93),Z5258,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z6036,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,(R (R Z7077 u16 16) u80 80),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,(R (R Z7297 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z941,(R (R Z4418 u63 63) u127 127),Z941,Z941⟩,⟨(R u29 Z1509 29),Z5303,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z6126,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3589,(R (R Z7474 u16 16) u80 80),Z194⟩,⟨(R Z1118 u24 24),(R (R Z4732 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1800,(R (R Z5453 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z488,Z3823,(R Z7722 u64 64),Z488⟩,⟨(R u93 Z1292 93),Z5058,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,(R Z5620 u102 102),Z1950,Z1950⟩,⟨Z2749,Z6572,Z2749,Z2749⟩⟩,⟨⟨Z594,Z4190,Z594,Z594⟩,⟨Z1418,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1418,Z1418⟩,⟨Z2203,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2203,Z2203⟩,⟨(R Z2971 u42 42),Z6813,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R (R Z7403 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z992,Z4529,Z992,Z992⟩,⟨(R u29 Z1564 29),(R (R Z5339 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6208,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3639,Z7496,(R u72 Z275 72)⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨Z1829,Z5495,Z1829,Z1829⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3873,(R Z7758 u64 64),Z512⟩,⟨Z1344,(R Z5079 u102 102),Z1344,Z1344⟩,⟨(R u103 Z2027 103),(R Z5663 u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2786 u102 102),Z6632,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4262,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z5206,Z1440,Z1440⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨(R Z3051 u127 127),Z6858,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R (R Z7435 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),Z4576,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1637 88),Z5378,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2467,Z6284,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z331 72),Z3691,(R Z7538 u64 64),(R u72 Z331 72)⟩,⟨Z1187,Z4974,Z1187,Z1187⟩,⟨Z1850,(R (R Z5531 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z544,Z4084,(R Z7836 u64 64),Z544⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u103 Z2064 103),Z5713,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6690,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4312 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1471 29),Z5237,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2275,Z6002,Z2275,Z2275⟩,⟨Z3105,(R (R Z6940 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R (R Z7453 u16 16) u80 80),Z141⟩,⟨Z1042,(R (R (R Z4620 u63 63) u102 102) u127 127),Z1042,Z1042⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3761,Z7616,(R u72 Z392 72)⟩,⟨(R u88 Z1242 88),Z5008,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1866,(R (R Z5580 u63 63) u127 127),Z1866,Z1866⟩,⟨Z2673,Z6518,Z2673,Z2673⟩⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,⟨Z1395,(R Z5139 u102 102),Z1395,Z1395⟩,⟨(R u106 Z2176 106),(R (R Z5752 u63 63) u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2881 88),(R (R Z6782 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z895,Z4361,Z895,Z895⟩,⟨(R u93 Z1492 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3305,Z7084,Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32568 ok32568)

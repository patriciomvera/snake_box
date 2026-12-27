import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s39999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547829) (lf 6493884492663606050824) (lf 57349)) (node (lf 999903581552459918) (lf 774704902311346204) (lf 9445831935316424818726) (lf 999903581552459918)) (node (lf 12416639129) (lf 6420178592157042720796) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038389123694614) (lf 138005084799003) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 110511187370117) (lf 8658083937) (lf 9003074032256896827400) (lf 110511187370117)) (node (lf 12416508041) (lf 963877534184423468) (lf 1062963868517138502) (lf 12416508041)) (node (lf 12953575599) (lf 7822203200455068467230) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1153006726154289164) (lf 15101321431) (lf 15101321431))) (node (node (lf 10035389090457404407816) (lf 3457327) (lf 9076473702282449567758) (lf 10035389090457404407816)) (node (lf 34637904994343) (lf 1144021520621748288) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 882795697320525860) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171532423) (lf 3309933) (lf 7674674279463350894614) (lf 118208171532423)) (node (lf 93091568025196665124454420) (lf 6715326495137909162008) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707800064226900869260) (lf 1080969475899523126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 1062950677531951160) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1335435) (lf 16577781975) (lf 6124994647185017716744) (lf 1335435)) (node (lf 532505) (lf 963877533110681628) (lf 1098975073886847024) (lf 532505)) (node (lf 516123) (lf 1080958479038251036) (lf 516123) (lf 516123)) (node (lf 6510256153) (lf 828747552714588168) (lf 6510256153) (lf 6510256153))) (node (node (lf 5167620109) (lf 3219847) (lf 8707538819708075819020) (lf 5167620109)) (node (lf 1044936279761125512) (lf 131953072824366) (lf 9076861048134287851600) (lf 1044936279761125512)) (node (lf 96718788228421268288241712) (lf 9371810767442782191646) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345490641) (lf 1153059502846640142) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 83418980840616371656237074) (lf 3506491) (lf 8560172033800502018062) (lf 83418980840616371656237074)) (node (lf 105015105872015) (lf 963882476215304259) (lf 105015105872015) (lf 105015105872015)) (node (lf 7047028745) (lf 7379562416274619760686) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 792724804284579878) (lf 16577798375) (lf 16577798375))) (node (node (lf 1677910025) (lf 3375485) (lf 747687702794911780) (lf 1677910025)) (node (lf 9002857884217955877012) (lf 1080958478769815576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1130538759554515012) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 9463472261) (lf 17248886969) (lf 7231916385199915925512) (lf 9463472261)) (node (lf 12148121765) (lf 819744752982736926) (lf 936849882932101176) (lf 12148121765)) (node (lf 2056363) (lf 7822284264148849655836) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1107970729612066824) (lf 1827027) (lf 1827027))) (node (node (lf 918828892453707908) (lf 3162391) (lf 8560117989505461846028) (lf 918828892453707908)) (node (lf 59926403964965) (lf 864791194952532022) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 7895990184446622285868) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1130533258775068692) (lf 1925349) (lf 1925349))) (node (node (lf 117108525670533) (lf 3375437) (lf 8707655917696434176020) (lf 117108525670533)) (node (lf 132503030849709) (lf 1144030862041055299) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772246155) (lf 1080987067548958766) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 1107976778201088038) (lf 16175145189) (lf 16175145189))) (node (node (lf 828746454143238280) (lf 878287699444989976) (lf 9445615761434799013924) (lf 828746454143238280)) (node (lf 93696104730988573316399126) (lf 7084369463003828371480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430150867) (lf 1080987068756918336) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 1044949473161969744) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2617434119) (lf 70927023792239) (lf 9002893888271801679880) (lf 2617434119)) (node (lf 12282355879) (lf 131954482855966) (lf 1071964470836248644) (lf 12282355879)) (node (lf 12685058221) (lf 8265105201110486532124) (lf 12685058221) (lf 12685058221)) (node (lf 761933) (lf 1130504670935449612) (lf 761933) (lf 761933))) (node (node (lf 122889) (lf 3260709) (lf 9002947933666353479692) (lf 122889)) (node (lf 130304007577765) (lf 954868685058244672) (lf 130304007577765) (lf 130304007577765)) (node (lf 125907571875973) (lf 7527136367765052981292) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 85222218055702) (lf 7852597349) (lf 7852597349))) (node (node (lf 84023517438318590189256710) (lf 3440987) (lf 9445777882225291624468) (lf 84023517438318590189256710)) (node (lf 16308953267) (lf 139654084190334) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114897932) (lf 9371846808334429126708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1062946279485440048) (lf 7315497005) (lf 7315497005))) (node (node (lf 121506572181645) (lf 954846689523949592) (lf 792724798580326438) (lf 121506572181645)) (node (lf 31339772813337) (lf 8265042148516679974936) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 8265105227498765598796) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 1153059508886437992) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 155659) (lf 69826975260727) (lf 7674476113383164837896) (lf 155659)) (node (lf 4362330141) (lf 819744752848519196) (lf 8707691961886615994416) (lf 4362330141)) (node (lf 12416622745) (lf 7822131141761518780444) (lf 12416622745) (lf 12416622745)) (node (lf 122060220809366) (lf 698136016694919176) (lf 122060220809366) (lf 122060220809366))) (node (node (lf 1006739467) (lf 17249067233) (lf 6493893502061884063756) (lf 1006739467)) (node (lf 11879620745) (lf 131952939393068) (lf 1099005860212703302) (lf 11879620745)) (node (lf 12819292319) (lf 7084360459103108497438) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1130493675953225742) (lf 1827031) (lf 1827031))) (node (node (lf 12013707411) (lf 3424565) (lf 738668408912248846) (lf 12013707411)) (node (lf 61026049810471) (lf 954873077803057219) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 936838892849070116) (lf 1892455) (lf 1892455))) (node (node (lf 7896026205551489900690) (lf 3342703) (lf 882787995034877974) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 7822131139562495524888) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730827) (lf 7896107283534492270646) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735787) (lf 1107986673805738040) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 7158066364012550996100) (lf 140204310421687) (lf 9445408580458776805384) (lf 7158066364012550996100)) (node (lf 303139) (lf 131952335355932) (lf 8707800048277673082928) (lf 303139)) (node (lf 1548467) (lf 8264925057125391384604) (lf 1548467) (lf 1548467)) (node (lf 1549285556453179416) (lf 85221278531592) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 95118293049483) (lf 3350935) (lf 6789149493632830849036) (lf 95118293049483)) (node (lf 3154485291) (lf 864790095440904244) (lf 9076861061328427384936) (lf 3154485291)) (node (lf 141300197728433) (lf 8265060166213724373022) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589668572) (lf 1130494775867523092) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 99516071190675) (lf 3408193) (lf 1107963581578133518) (lf 99516071190675)) (node (lf 8781442908838841073806) (lf 131955086876748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 1080969475362652206) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 882796796832153638) (lf 16577781927) (lf 16577781927))) (node (node (lf 204821) (lf 3473789) (lf 7231916400593078714404) (lf 204821)) (node (lf 31339772698647) (lf 7084333434206809341976) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 9371846814931498893376) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 114359611818054) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 10000375941) (lf 135256306679992) (lf 9002803816279254106120) (lf 10000375941)) (node (lf 15369412773) (lf 900806791725080606) (lf 8560226100085774745656) (lf 15369412773)) (node (lf 4362575925) (lf 9371810766343270563868) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1153059502443986952) (lf 1728715) (lf 1728715))) (node (node (lf 96217938911371) (lf 3440925) (lf 882782497476739084) (lf 96217938911371)) (node (lf 59926672416781) (lf 900827140072210486) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412161093) (lf 7379508371979579588652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351))) (node (node (lf 7822122132367603810436) (lf 3375445) (lf 8560117993903508357140) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 1008923977362178134) (lf 12953460909) (lf 12953460909)) (node (lf 59928551710789) (lf 8264961099116549947444) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 828759092217905179) (lf 16175145161) (lf 16175145161))) (node (node (lf 101165338640520) (lf 774708756306296856) (lf 1153011673150832676) (lf 101165338640520)) (node (lf 135801968418983) (lf 1080963976328036376) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 1080976074177347656) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 1130534362313244752) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 10134560903) (lf 14093889002892771967038) (lf 1044909887320539144) (lf 10134560903)) (node (lf 15503646887) (lf 783720904101576748) (lf 8560226106682844512324) (lf 15503646887)) (node (lf 1564735) (lf 1144046257217454108) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 137998105100300) (lf 15101305037) (lf 15101305037))) (node (node (lf 663567) (lf 3211559) (lf 9003074034455920082956) (lf 663567)) (node (lf 103915460010125) (lf 963875884313002048) (lf 103915460010125) (lf 103915460010125)) (node (lf 8412670172896167502018) (lf 1080969475228434476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1062934734277804054) (lf 7315693637) (lf 7315693637))) (node (node (lf 87421443301523) (lf 3514795) (lf 7674584207470803320854) (lf 87421443301523)) (node (lf 31339638579237) (lf 6346382606463792283672) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 8265096207105371308084) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1098975076504469552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 990878240020267148) (lf 1008895936929988632) (lf 882796791127900198) (lf 990878240020267148)) (node (lf 1405154423445291032) (lf 8265060162915189489688) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704470204565) (lf 1144046260438679628) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204357) (lf 13798732086116386390070) (lf 8707502788712033533960) (lf 1204357)) (node (lf 6509813785) (lf 878307490923020316) (lf 882802288686039088) (lf 6509813785)) (node (lf 1581241) (lf 6420241642551826022428) (lf 1581241) (lf 1581241)) (node (lf 1108007568553951382) (lf 698140414741495816) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 11476787339) (lf 141304358772929) (lf 7674485122781442850828) (lf 11476787339)) (node (lf 15637717129) (lf 1144021519279570988) (lf 1153052355081388102) (lf 15637717129)) (node (lf 17114325151) (lf 8264961087021922041886) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 882790748645785614) (lf 1826975) (lf 1826975))) (node (node (lf 7748434236364146507923) (lf 3424567) (lf 7674593210272011567118) (lf 7748434236364146507923)) (node (lf 97318524510351) (lf 1008916274136809539) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416069) (lf 8264952088618760306734) (lf 5436416069) (lf 5436416069)) (node (lf 7047274535) (lf 1062939682415673380) (lf 7047274535) (lf 7047274535))) (node (node (lf 1253401) (lf 3162487) (lf 936831191234428950) (lf 1253401)) (node (lf 134702591025317) (lf 9371657641756916432920) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 1080976072969388086) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 138001863196740) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2483101701) (lf 16577896681) (lf 738665110377365512) (lf 2483101701)) (node (lf 1368227) (lf 1144021518205829148) (lf 9445795912016963928112) (lf 1368227)) (node (lf 1564851) (lf 8264952078723155656732) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1044920334828765192) (lf 761883) (lf 761883))) (node (node (lf 112710479093893) (lf 3211529) (lf 792710504929165324) (lf 112710479093893)) (node (lf 11745468587) (lf 900827139937992756) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151800) (lf 8265105202209998159902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 882786895388696596) (lf 843877) (lf 843877))) (node (node (lf 117110136283283) (lf 3195205) (lf 9445408587055846572052) (lf 117110136283283)) (node (lf 1450033) (lf 963886874261880899) (lf 1450033) (lf 1450033)) (node (lf 127557309112456) (lf 1080973873409228846) (lf 127557309112456) (lf 127557309112456)) (node (lf 1621353597059760200) (lf 936839992360697894) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3825410057) (lf 3383707) (lf 9002803831672416895012) (lf 3825410057)) (node (lf 65424633258023) (lf 6715425574329711493144) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 1080976073640476736) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107185) (lf 129752774836294) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221666949) (lf 2056435) (lf 7674674271766769500168) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 954870333990141982) (lf 9445777902016500924472) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 1080973872201269276) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 698140415009931276) (lf 1663131) (lf 1663131))) (node (node (lf 10671480967) (lf 3359007) (lf 9076680866765797359628) (lf 10671480967)) (node (lf 90673421184014633310388236) (lf 131953610481718) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681079912863791333380) (lf 1080962878158569516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 747682760361295894) (lf 1990891) (lf 1990891))) (node (node (lf 7822230220957885309060) (lf 3408215) (lf 8560172037099036901396) (lf 7822230220957885309060)) (node (lf 1080969475564880044) (lf 1144031961552699459) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535388872717) (lf 7896071253637961613364) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1130511270421233712) (lf 1925227) (lf 1925227))) (node (node (lf 1286299) (lf 878301993096364056) (lf 9002947946860493013028) (lf 1286299)) (node (lf 7010591510958326464662) (lf 7822284261949826400280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933445) (lf 9371900862525073948744) (lf 5704933445) (lf 5704933445)) (node (lf 9445818464107210014928) (lf 1130538760359821392) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11208417415) (lf 141304358887615) (lf 1107960283043250184) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 864785690951942188) (lf 9445669822222513602628) (lf 8486322024707295297670)) (node (lf 8523358271) (lf 7822194193255813709854) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 1130531059214909452) (lf 14832738461) (lf 14832738461))) (node (node (lf 5435924489) (lf 3162411) (lf 6051198666989325418510) (lf 5435924489)) (node (lf 8707709976289488486564) (lf 1008911880586788928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172895966150788) (lf 1080973873275011116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1107970730551590934) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985504407) (lf 3178857) (lf 7231871356900223533078) (lf 100615985504407)) (node (lf 64324987412517) (lf 7526974227183351070744) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960662733) (lf 1080987067951611956) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 1153018270220419099) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 131951596429336) (lf 936839987327451174) (lf 1302559)) (node (lf 12416639157) (lf 1080980469002698776) (lf 12416639157) (lf 12416639157)) (node (lf 1098995421161226388) (lf 1144046260975550548) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679253) (lf 1153059509289091182) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1204359) (lf 16577880247) (lf 666607516339306504) (lf 1204359)) (node (lf 237593) (lf 918820090991370268) (lf 9076680886557006659632) (lf 237593)) (node (lf 499755) (lf 7527046286976412385308) (lf 499755) (lf 499755)) (node (lf 6510272585) (lf 747682759421771784) (lf 6510272585) (lf 6510272585))) (node (node (lf 3020005387) (lf 141303419248833) (lf 8707529812508821061644) (lf 3020005387)) (node (lf 15637880969) (lf 918841538044854318) (lf 9003056057440805912656) (lf 15637880969)) (node (lf 4362543153) (lf 7822284265248361283614) (lf 4362543153) (lf 4362543153)) (node (lf 8657838161) (lf 1062934733740933134) (lf 8657838161) (lf 8657838161))) (node (node (lf 46731190542357) (lf 3277113) (lf 9002803819577788989454) (lf 46731190542357)) (node (lf 131404458762415) (lf 131954818703432) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259970569) (lf 7896026214343152943150) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1130537657895387172) (lf 7986798663) (lf 7986798663))) (node (node (lf 1677910025) (lf 3342711) (lf 9445777883324803252246) (lf 1677910025)) (node (lf 6936804533563976614036) (lf 7527046284777389129752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130855844003982) (lf 1080981570527608886) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175194287) (lf 1130531062973005892) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630618117) (lf 16577798329) (lf 9445471630853560107016) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 783715955963707422) (lf 882806686732550200) (lf 10773132750418740527108)) (node (lf 1466539) (lf 8264961085922410414108) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643))) (node (node (lf 918820095354028164) (lf 3244301) (lf 9445525676248111906828) (lf 918820095354028164)) (node (lf 15772016811) (lf 1008905279020490804) (lf 15772016811) (lf 15772016811)) (node (lf 565315) (lf 1144046257351671838) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1130517865612050452) (lf 942183) (lf 942183))) (node (node (lf 99516071190661) (lf 3211591) (lf 6789194534027151147028) (lf 99516071190661)) (node (lf 4362477613) (lf 1008922877850550356) (lf 4362477613) (lf 4362477613)) (node (lf 15772262603) (lf 1080980470479093806) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 1130533259983028262) (lf 16175145191) (lf 16175145191))) (node (node (lf 84122774184073) (lf 3506559) (lf 9445561718239270469668) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 7896017195049270280216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353741) (lf 1080980471687053376) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363537) (lf 138005219033158) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2617319431) (lf 1711438234930348092) (lf 7674728314962298044424) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1008893184392585246) (lf 9445831945212029468728) (lf 10846928735012479320070)) (node (lf 499741) (lf 8265060165114212745244) (lf 499741) (lf 499741)) (node (lf 794717) (lf 1130494775330652172) (lf 794717) (lf 794717))) (node (node (lf 1006739465) (lf 3490079) (lf 1107962482066505740) (lf 1006739465)) (node (lf 97318390292621) (lf 900827140743299136) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840344261) (lf 7822239236948668891180) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 828747553654112278) (lf 1990819) (lf 1990819))) (node (node (lf 47832447000599) (lf 3277145) (lf 1153002877057810452) (lf 47832447000599)) (node (lf 12282405043) (lf 131956429316192) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 7822320306140008218676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 936845489918836784) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286173) (lf 900803493190197272) (lf 9445795905419894161444) (lf 1286173)) (node (lf 9076653869361651826838) (lf 9371810764144247308312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433429) (lf 9371954905720602493000) (lf 7852433429) (lf 7852433429)) (node (lf 9445818464106941382832) (lf 1130533264412213352) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10268778631) (lf 9445881521099733975230) (lf 9002947931467330224136) (lf 10268778631)) (node (lf 15637733541) (lf 918828892922937388) (lf 9445777908613570691140) (lf 15637733541)) (node (lf 4228243487) (lf 6715398556030482104350) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1098963530625744908) (lf 6510338079) (lf 6510338079))) (node (node (lf 401417) (lf 3506477) (lf 6789077437138304417806) (lf 401417)) (node (lf 8707709976289488437388) (lf 131954280783936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027736550504384708614) (lf 8265060173910305767468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1130494776941264932) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782161559) (lf 3309929) (lf 792716002487304214) (lf 118209782161559)) (node (lf 64325255864341) (lf 1080949682676662296) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 7527136373262611120182) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218401956012) (lf 138001057890360) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 122606218043535) (lf 734173611149213724) (lf 9002947947960004640806) (lf 122606218043535)) (node (lf 106115288719513) (lf 1080987066072563736) (lf 106115288719513) (lf 106115288719513)) (node (lf 7986667591) (lf 1144046261780856928) (lf 7986667591) (lf 7986667591)) (node (lf 13724904574675183108148) (lf 1153056753127964699) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 155653) (lf 16443416757) (lf 6789032397843495747592) (lf 155653)) (node (lf 8191210140077751713934) (lf 878296495806578716) (lf 7231952435987167510576) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 7084261378811794538524) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 138005219033115) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13490004101) (lf 8658083905) (lf 9076861008551869251592) (lf 13490004101)) (node (lf 15637880999) (lf 1008900885470511148) (lf 1098992666072973382) (lf 15637880999)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1153059502712422412) (lf 1843423) (lf 1843423))) (node (node (lf 1204243) (lf 3244337) (lf 6125057700878335901710) (lf 1204243)) (node (lf 26941189316623) (lf 918844286085726280) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1130511269615927332) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782210711) (lf 3162479) (lf 8560117995003019984918) (lf 118209782210711)) (node (lf 101716973740181) (lf 7084261376612771282968) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 9371810780636921724982) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 1130533261190987832) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1597579) (lf 16577781943) (lf 6789077433839769534472) (lf 1597579)) (node (lf 794649) (lf 1008895937198424092) (lf 1107982273275805744) (lf 794649)) (node (lf 417835) (lf 7084333436405832597532) (lf 417835) (lf 417835)) (node (lf 5704851481) (lf 1130504670667014152) (lf 5704851481) (lf 5704851481))) (node (node (lf 5167751181) (lf 3285391) (lf 6493992581253686394892) (lf 5167751181)) (node (lf 1044936280432230536) (lf 131954482987054) (lf 9445795929609149972560) (lf 1044936280432230536)) (node (lf 141300197744825) (lf 7896107270340352737310) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345474257) (lf 1130485979774369812) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 83418980840614172431630340) (lf 3522875) (lf 9445615749340171108366) (lf 83418980840614172431630340)) (node (lf 131403384938639) (lf 1008918477656555596) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 7822284274044454305838) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1130500274633703462) (lf 15638257831) (lf 15638257831))) (node (node (lf 3825410071) (lf 3391869) (lf 7674593222366639472676) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 9371720692151699734552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 7896107289032050409536) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 1153029265336860699) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 10000343173) (lf 140753999134952) (lf 792708305905909768) (lf 10000343173)) (node (lf 11611185285) (lf 864780749256523806) (lf 1044936275599605816) (lf 11611185285)) (node (lf 2056347) (lf 7896071240443822080028) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1130538755527983112) (lf 1827019) (lf 1827019))) (node (node (lf 1171471) (lf 3277079) (lf 8707691942095406694412) (lf 1171471)) (node (lf 33538393350181) (lf 878307492667850806) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1071941933398343700) (lf 1990885) (lf 1990885))) (node (node (lf 117110136348821) (lf 3457357) (lf 9002803822876323872788) (lf 117110136348821)) (node (lf 12953460911) (lf 1144030866671910996) (lf 12953460911) (lf 12953460911)) (node (lf 1679437) (lf 9371954891426951331886) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1130538757541249062) (lf 16175145189) (lf 16175145189))) (node (node (lf 84122707067016) (lf 734173610880778264) (lf 936838887815823396) (lf 84122707067016)) (node (lf 101717107859607) (lf 7379517368183718068248) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 9371954901322555981888) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347153) (lf 1130531063778312272) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4764917767) (lf 14093889002893308969054) (lf 9076680864566774104072) (lf 4764917767)) (node (lf 11745419399) (lf 1144003926154002462) (lf 1098986069003124804) (lf 11745419399)) (node (lf 12685058205) (lf 1080981568782778396) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 882790748511567884) (lf 6241755165) (lf 6241755165))) (node (node (lf 3288457225) (lf 3309861) (lf 9445669791436188024844) (lf 3288457225)) (node (lf 103915728511117) (lf 954868679756505152) (lf 103915728511117) (lf 103915728511117)) (node (lf 125908377247941) (lf 7822284272944942678060) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 137998776188950) (lf 7047258181) (lf 7047258181))) (node (node (lf 84023517546408279848181778) (lf 3473755) (lf 9076861015148939018260) (lf 84023517546408279848181778)) (node (lf 16308920467) (lf 139654083887171) (lf 16308920467) (lf 16308920467)) (node (lf 114912724082885) (lf 7822338320538517733428) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 1130533260654116912) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 9076590809066900946982) (lf 121508719730837)) (node (lf 35737953558553) (lf 1080973871932833816) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 1080981572004003916) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 1071986464089030764) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975162423) (lf 8707493781512778776584) (lf 77978150488493595035746308)) (node (lf 6509813789) (lf 819740898585133084) (lf 9002839867066505691184) (lf 6509813789)) (node (lf 1515701) (lf 7895918118056491204636) (lf 1515701) (lf 1515701)) (node (lf 1108007568553951382) (lf 1130481580922486792) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 9597722763) (lf 17249067201) (lf 6789041407241773760524) (lf 9597722763)) (node (lf 15637815461) (lf 131952938606636) (lf 1153049056546455622) (lf 15637815461)) (node (lf 17114325175) (lf 8264952079822667284510) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 747682759824424974) (lf 17114587351) (lf 17114587351))) (node (node (lf 14161191059) (lf 3522869) (lf 7674584203072756809742) (lf 14161191059)) (node (lf 61026049777679) (lf 954873085252239432) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028807) (lf 1144046258291195948) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 1130517866685792292) (lf 7449944167) (lf 7449944167))) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 8560172038198548529174) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 7895918115857467949080) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027415695) (lf 8265042165009354391606) (lf 14027415695) (lf 14027415695)) (node (lf 16175194347) (lf 1130538758749208632) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1089541) (lf 140204310323415) (lf 6493992579054663139336) (lf 1089541)) (node (lf 319523) (lf 131951864864796) (lf 9002947953457562779696) (lf 319523)) (node (lf 1548459) (lf 1080959578549895196) (lf 1548459) (lf 1548459)) (node (lf 1549291054145536024) (lf 137997836664840) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 112710479093899) (lf 3514795) (lf 7674593209172499939340) (lf 112710479093899)) (node (lf 7181017131) (lf 864790088998453300) (lf 9076870070726705397868) (lf 7181017131)) (node (lf 141300197695665) (lf 1080976071358775326) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 792718756500865044) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108257235091) (lf 3522881) (lf 1152999578522927118) (lf 117108257235091)) (node (lf 8781505959783715651726) (lf 131955086164035) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 127557309112516) (lf 9371810776238875213870) (lf 127557309112516) (lf 127557309112516)) (node (lf 1108016365787996326) (lf 1130511269750145062) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 31337759285257) (lf 3506557) (lf 792723699068698660) (lf 31337759285257)) (node (lf 65424767508519) (lf 7822203197156533583896) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206733) (lf 7822338327135587500096) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107241) (lf 138002668585030) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074117765) (lf 140753999036600) (lf 9445525674049088651272) (lf 11074117765)) (node (lf 15369281669) (lf 918823944785068062) (lf 8707800052675719594040) (lf 15369281669)) (node (lf 4362575917) (lf 7527172387765978988572) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 698136016963354636) (lf 2056403) (lf 2056403))) (node (node (lf 10671480971) (lf 3473693) (lf 7674728317161321299980) (lf 10671480971)) (node (lf 59926403915789) (lf 1008906383028650038) (lf 59926403915789) (lf 59926403915789)) (node (lf 55531042086981) (lf 7527082324569524437036) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1130538756333289492) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957885309074) (lf 3391829) (lf 8707691946493453205524) (lf 7822230220957885309074)) (node (lf 16174686381) (lf 131955757965398) (lf 16174686381) (lf 16174686381)) (node (lf 42336231399437) (lf 7379562419573154644020) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 828759098861748272) (lf 1974505) (lf 1974505))) (node (node (lf 101165338624136) (lf 774702703288090648) (lf 8560226089090658467876) (lf 101165338624136)) (node (lf 135801968418967) (lf 9371765728147973521432) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309182611) (lf 7896161336625625464904) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314353) (lf 1098992668690514000) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 11208302727) (lf 14093884494345342271550) (lf 1062924286098456584) (lf 11208302727)) (node (lf 15503515783) (lf 878297596391964716) (lf 8707800059272789360708) (lf 15503515783)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 936833944040112140) (lf 15101304989) (lf 15101304989))) (node (node (lf 5436219407) (lf 3260711) (lf 9076861010750892507148) (lf 5436219407)) (node (lf 130304812884133) (lf 963875879145463872) (lf 130304812884133) (lf 130304812884133)) (node (lf 7822338331541218279556) (lf 9371810775139363586092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1130533258909286422) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615582834835) (lf 3162467) (lf 9076536757075279380502) (lf 100615582834835)) (node (lf 31339638579221) (lf 6641530511643681980440) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510062301381) (lf 1080980470881746996) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 1130537658700693552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 990895282651873428) (lf 1008889885857701912) (lf 7674728331454972461094) (lf 990895282651873428)) (node (lf 1405158271937331224) (lf 1080976070956122136) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1098999269653364932) (lf 8265105231896812109908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 1108015261108060268) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1335429) (lf 13798700558169410289718) (lf 9445372551661757775880) (lf 1335429)) (node (lf 532511) (lf 900809546141335580) (lf 7674728336952530599984) (lf 532511)) (node (lf 12953526425) (lf 6641602571436743295004) (lf 12953526425) (lf 12953526425)) (node (lf 6510272597) (lf 1130485978969063432) (lf 6510272597) (lf 6510272597))) (node (node (lf 13624270987) (lf 17248952545) (lf 8707502790911056789516) (lf 13624270987)) (node (lf 12416589961) (lf 864786796906020910) (lf 1153055653616320582) (lf 12416589961)) (node (lf 9371810785588483047582) (lf 1080963976730689566) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 1130511268139532302) (lf 17114587295) (lf 17114587295))) (node (node (lf 1220629) (lf 3506487) (lf 6789194530728616263694) (lf 1220629)) (node (lf 97318524477583) (lf 1008916280780783688) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 1080962878292787246) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 1130533259848810532) (lf 7986864231) (lf 7986864231))) (node (node (lf 1677910037) (lf 3252619) (lf 1044917583901933590) (lf 1677910037)) (node (lf 134702591025301) (lf 6641602569237720039448) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040845455) (lf 8265096208204882935862) (lf 16040845455) (lf 16040845455)) (node (lf 132507192058031) (lf 936856485035114564) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630585349) (lf 16577896633) (lf 7674584199774221926408) (lf 4630585349)) (node (lf 1400995) (lf 774708756708950046) (lf 9076897059339120836656) (lf 1400995)) (node (lf 1564843) (lf 1080962877084827676) (lf 1564843) (lf 1564843)) (node (lf 614427) (lf 1130531058946473992) (lf 614427) (lf 614427))) (node (node (lf 112711552835717) (lf 3260681) (lf 7674638245168773726220) (lf 112711552835717)) (node (lf 11611234443) (lf 954870335466537012) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151792) (lf 1080981568916996126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942181) (lf 1130511268542185492) (lf 942181) (lf 942181))) (node (node (lf 86321931657349) (lf 3293509) (lf 6493992585651732906004) (lf 86321931657349)) (node (lf 35737416622125) (lf 963886881576763476) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249731208) (lf 8265060175009817395246) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760200) (lf 1130517866820010022) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 204809) (lf 3408255) (lf 9076590807967389319204) (lf 204809)) (node (lf 65425170161703) (lf 7084360455804573614104) (lf 65425170161703) (lf 65425170161703)) (node (lf 16175079633) (lf 9371864829330008408128) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363561) (lf 138004547862598) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 13221798021) (lf 2056427) (lf 8707691939896383438856) (lf 13221798021)) (node (lf 1368103) (lf 963857187447791646) (lf 9076861034940148318264) (lf 1368103)) (node (lf 499765) (lf 9371846795140289593372) (lf 499765) (lf 499765)) (node (lf 9224371956932425629850) (lf 738675560435449868) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11745222791) (lf 3408159) (lf 936825693676290060) (lf 11745222791)) (node (lf 90673421238059478307651596) (lf 131954483052598) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115941660810297348) (lf 9371756731943835041836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1130494776001740822) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3490135) (lf 9445615752638705991700) (lf 1237015)) (node (lf 1466419) (lf 1144031966183538774) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 8265006135112823734324) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 96767425691696) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302683) (lf 864780748853870616) (lf 9076734923155465437220) (lf 1302683)) (node (lf 9076653869361651925158) (lf 7896071238244798824472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820741) (lf 8265105225299742343240) (lf 6241820741) (lf 6241820741)) (node (lf 9445818464107210014896) (lf 1153035864219058256) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 1152996279988043784) (lf 1122313)) (node (lf 11879637157) (lf 878307491996762156) (lf 8707908145663846449220) (lf 11879637157)) (node (lf 4228309039) (lf 8264916051025648255006) (lf 4228309039) (lf 4228309039)) (node (lf 1008927826794610844) (lf 1062934733606715404) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 401421) (lf 3375405) (lf 6493920524759159963662) (lf 401421)) (node (lf 8707655931444491223180) (lf 1008911876090257472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504451858498) (lf 9371846803936382615596) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171548823) (lf 3211625) (lf 747680006213517334) (lf 118208171548823)) (node (lf 64324987412501) (lf 7822122132363240767512) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510062301325) (lf 9371954894725486215220) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218402152652) (lf 1153018272033013808) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080563215) (lf 131954482806808) (lf 1044926379994955814) (lf 2080563215)) (node (lf 101717107974297) (lf 9371900836136794882072) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 1080987070233313366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679221) (lf 1130538762775740532) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1335431) (lf 17114783975) (lf 8559955857719852957704) (lf 1335431)) (node (lf 532509) (lf 918841536836894748) (lf 9445615768031868780592) (lf 532509)) (node (lf 499739) (lf 7822194192156302082076) (lf 499739) (lf 499739)) (node (lf 6510272537) (lf 1130494775062216712) (lf 6510272537) (lf 6510272537))) (node (node (lf 5167489035) (lf 1157564758318907584) (lf 9002677717688710758412) (lf 5167489035)) (node (lf 828759099600830600) (lf 1008901984982138926) (lf 9445777915210640457808) (lf 828759099600830600)) (node (lf 70922862534705) (lf 7896071241543333707806) (lf 70922862534705) (lf 70922862534705)) (node (lf 794705) (lf 1071941932995690510) (lf 794705) (lf 794705))) (node (node (lf 46732801155093) (lf 3359035) (lf 7674674275065304383502) (lf 46732801155093)) (node (lf 131403519221903) (lf 1144024264971190339) (lf 131403519221903) (lf 131403519221903)) (node (lf 7047094345) (lf 8264961095818015064110) (lf 7047094345) (lf 7047094345)) (node (lf 7986798631) (lf 1130538757407031332) (lf 7986798631) (lf 7986798631))) (node (node (lf 3825410071) (lf 3449251) (lf 9076861016248450646038) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 7822194189957278826520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978771065159822) (lf 1080987068085829686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718443) (lf 1062957274601717828) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 2483200005) (lf 17248985321) (lf 7231871349203642138632) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 878297595452440606) (lf 7674728341350577111096) (lf 10773348927599370608674)) (node (lf 1466523) (lf 1080963976596471836) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635))) (node (node (lf 918828891447050372) (lf 3408145) (lf 7231952416195958210572) (lf 918828891447050372)) (node (lf 8633859947400709554314) (lf 131953476263988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 581699) (lf 6641611587432091074604) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1044920335634071572) (lf 942187) (lf 942187))) (node (node (lf 117108257235077) (lf 3260743) (lf 7231916391796985692180) (lf 117108257235077)) (node (lf 1369129474381430828) (lf 131955623747668) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13758980235) (lf 9371900848231422787630) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1071947981182058534) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 101715094462613) (lf 3539327) (lf 882795691616272420) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 8264952076524132401176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 8265105220901695832128) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 140746078863387) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4764803079) (lf 1711438234393477180) (lf 8560172030501967134728) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 1008913529518686238) (lf 936856480001867844) (lf 10847144912193109418018)) (node (lf 12953559221) (lf 1080976071224557596) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 792718755963994124) (lf 6241820749) (lf 6241820749))) (node (node (lf 122893) (lf 3178789) (lf 1152998479011299340) (lf 122893)) (node (lf 95119232770189) (lf 918839888039215168) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713432342661) (lf 8264961094718503436332) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47830836371475) (lf 3293529) (lf 8560226080294565445652) (lf 47830836371475)) (node (lf 12148170899) (lf 1144037461594194016) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 7896107282434980642868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 1130517867491098672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946329101) (lf 918817891968114712) (lf 9445831934216913190948) (lf 1946329101)) (node (lf 9076653868811560468630) (lf 7527172385566955733016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1144046260170244168) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 1130534363923857512) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 110511187370119) (lf 9445881521099197104318) (lf 9445669789237164769288) (lf 110511187370119)) (node (lf 12416589991) (lf 918841537910636588) (lf 9076861041537218084932) (lf 12416589991)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1130537656284774412) (lf 8523604055) (lf 8523604055))) (node (node (lf 663561) (lf 3522861) (lf 7231799294908138962958) (lf 663561)) (node (lf 1433647) (lf 131954483134528) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 1080976072298299436) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 792723704772952100) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615985488019) (lf 3342697) (lf 9076590800270807924758) (lf 100615985488019)) (node (lf 64324987297813) (lf 9371648634557661675544) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 7822284278442500816950) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 936849887965347896) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 855771350710796430) (lf 711654507528044572) (lf 9445669805729839185958) (lf 855771350710796430)) (node (lf 12953526455) (lf 9371954879332323426328) (lf 12953526455) (lf 12953526455)) (node (lf 5839052823) (lf 138000520839195) (lf 5839052823) (lf 5839052823)) (node (lf 16443662549) (lf 1153059509825962102) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 155655) (lf 1103514964915290292) (lf 7231754255613330292744) (lf 155655)) (node (lf 2080612377) (lf 783712101566103580) (lf 828759093157494832) (lf 2080612377)) (node (lf 106115288703129) (lf 7379409283991684235292) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068439) (lf 698134917183275016) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 13490135177) (lf 8657838145) (lf 9445795890026731372552) (lf 13490135177)) (node (lf 15637733513) (lf 1008900880973979692) (lf 1153035862406725702) (lf 15637733513)) (node (lf 17114341567) (lf 1080959578684112926) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 1130484879860072462) (lf 17114603743) (lf 17114603743))) (node (node (lf 1543675923) (lf 3375413) (lf 6493992582353198022670) (lf 1543675923)) (node (lf 61026184060967) (lf 918844280247222339) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416071) (lf 1080981569856520236) (lf 5436416071) (lf 5436416071)) (node (lf 15369543845) (lf 90170355925028) (lf 15369543845) (lf 15369543845))) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 9076626829067826954262) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 7379409281792660979736) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 7527172402059630149686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318318) (lf 1130534360702631992) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1335443) (lf 16577650871) (lf 7231799291609604079624) (lf 1335443)) (node (lf 6510092313) (lf 1008892084880957468) (lf 1153018270220599344) (lf 6510092313)) (node (lf 11584834534455200006170) (lf 7822203199355556839452) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510157849) (lf 882790748243132424) (lf 6510157849) (lf 6510157849))) (node (node (lf 42334217805837) (lf 3293443) (lf 7674584201973245181964) (lf 42334217805837)) (node (lf 1044936280432214152) (lf 1144021519413788718) (lf 9076897076931306881104) (lf 1044936280432214152)) (node (lf 141300197744817) (lf 8265042151815214858270) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 1130493676355878932) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83418980840616371656237060) (lf 3350935) (lf 936826793187917838) (lf 83418980840616371656237060)) (node (lf 7010555477762724118670) (lf 1008918473160097859) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 7896071250339426730030) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 828753601303609382) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677893641) (lf 3416479) (lf 9445480653445977653284) (lf 1677893641)) (node (lf 1499191) (lf 6641611576436974796824) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 8265042170506912530496) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 1153059506470518852) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074084997) (lf 1153056760913526968) (lf 7674638242969750470664) (lf 11074084997)) (node (lf 15369347237) (lf 864777994370547742) (lf 1107986671322316856) (lf 15369347237)) (node (lf 9224227824150015983770) (lf 8265006121918684200988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1152996279987691528) (lf 2056415) (lf 2056415))) (node (node (lf 3154239499) (lf 3375389) (lf 9002839847275296391180) (lf 3154239499)) (node (lf 26941055082509) (lf 900819991971561526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 1080959579623637036) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130534358286712852) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283269) (lf 3490125) (lf 828743699994705940) (lf 117110136283269)) (node (lf 16174686383) (lf 1008923975214694486) (lf 16174686383) (lf 16174686383)) (node (lf 44535388921925) (lf 7379517383576880857140) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241481) (lf 1153012772662198299) (lf 15638241481) (lf 15638241481))) (node (node (lf 101165338640532) (lf 711652308504789016) (lf 1044925280483328036) (lf 101165338640532)) (node (lf 135802102669479) (lf 7896026202248525037592) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 1144046259633373248) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 1062963871671484496) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4765048839) (lf 14093889002893308969022) (lf 9445615746041636225032) (lf 4765048839)) (node (lf 15503581351) (lf 1144001175226966046) (lf 1107993268392083524) (lf 15503581351)) (node (lf 12684992669) (lf 1080987066340999196) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 1130511268005314572) (lf 761885) (lf 761885))) (node (node (lf 5435940873) (lf 3326245) (lf 8707908114877520871436) (lf 5435940873)) (node (lf 130304812916909) (lf 954870336271843392) (lf 130304812916909) (lf 130304812916909)) (node (lf 117111747289221) (lf 7896071249239915102252) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 936833944711200790) (lf 7047258149) (lf 7047258149))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 9445831925420820168724) (lf 84023517546404981246148614)) (node (lf 8929043885775664726162) (lf 139654084452478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 8265060178308352278580) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 1071953478740197424) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 121508719730829) (lf 963853888912908312) (lf 9445525690541763067942) (lf 121508719730829)) (node (lf 35737953542169) (lf 7822338305145354944536) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 1080987069562224716) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 1130534364192292972) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1106053) (lf 69826975031351) (lf 9445363544462503018504) (lf 1106053)) (node (lf 253977) (lf 864780749122306076) (lf 9076626843361478115376) (lf 253977)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 135254360342678) (lf 698139315229851656) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 11476770955) (lf 141304358904033) (lf 7231763265011608305676) (lf 11476770955)) (node (lf 12416491657) (lf 131954482970668) (lf 1108015258624950342) (lf 12416491657)) (node (lf 12819226783) (lf 1080962877219045406) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1130494775464869902) (lf 14967038111) (lf 14967038111))) (node (node (lf 12013723795) (lf 3359031) (lf 8560027918612425900046) (lf 12013723795)) (node (lf 91276186993368266130636814) (lf 963880284506996808) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4899528713) (lf 7084360467899201519662) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 1044925283906158628) (lf 7986815079) (lf 7986815079))) (node (node (lf 7896026205551489900678) (lf 3195253) (lf 9076680872263355498518) (lf 7896026205551489900678)) (node (lf 134702859493557) (lf 8264852997332330070040) (lf 134702859493557) (lf 134702859493557)) (node (lf 14966988943) (lf 1080973873946099766) (lf 14966988943) (lf 14966988943)) (node (lf 132507192090799) (lf 1153059505665212472) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 872488965) (lf 9372058511608756486326) (lf 6789140484234552836104) (lf 872488965)) (node (lf 352291) (lf 131954482839580) (lf 9445669811227397324848) (lf 352291)) (node (lf 1548443) (lf 7084360458003596869660) (lf 1548443) (lf 1548443)) (node (lf 1549291054011318296) (lf 936833943771676680) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 112711552835723) (lf 3547567) (lf 8707610877302113878028) (lf 112711552835723)) (node (lf 7181033515) (lf 878307492533633076) (lf 9076897092324469669996) (lf 7181033515)) (node (lf 869299194305118384) (lf 8265096195010743402526) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 1130500273425743892) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 99516339626131) (lf 3547567) (lf 9076734911060837531662) (lf 99516339626131)) (node (lf 8781505959783715618958) (lf 131955087138892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114362699776136) (lf 7896107279136445759534) (lf 114362699776136) (lf 114362699776136)) (node (lf 1908841) (lf 91269867552806) (lf 1908841) (lf 1908841))) (node (node (lf 1677893641) (lf 3539325) (lf 7674638258362913259556) (lf 1677893641)) (node (lf 65424767508503) (lf 8264925054926368129048) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948557) (lf 7896125303430559924288) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363565) (lf 127553751547974) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 13221601413) (lf 140753864818872) (lf 7231952413996934955016) (lf 13221601413)) (node (lf 99517413499013) (lf 918821190502998046) (lf 9002947957855609290808) (lf 99517413499013)) (node (lf 532541) (lf 7896107269240841109532) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667))) (node (node (lf 11745222795) (lf 3490077) (lf 8560172032700990390284) (lf 11745222795)) (node (lf 90671650296583557193433100) (lf 1008906378532118582) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943860034904130) (lf 7822230229749414133804) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 1153059503249293332) (lf 1892547) (lf 1892547))) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 9445561709443177447444) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 131955757334595) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551710733) (lf 7527136372163099492404) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145161) (lf 1130504673351368752) (lf 16175145161) (lf 16175145161))) (node (node (lf 237595) (lf 878300893584719896) (lf 8707800041680603316260) (lf 237595)) (node (lf 135802505322663) (lf 7379562404179991855128) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929188018558074372242) (lf 8265096218100487585864) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132506789224625) (lf 1130537660848177232) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10134610055) (lf 141304358953199) (lf 1071931485487415304) (lf 10134610055)) (node (lf 100617059360903) (lf 810742495423397932) (lf 9002947964452679057476) (lf 100617059360903)) (node (lf 4362592303) (lf 7084324430306089467934) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130517865075179532) (lf 14832804045) (lf 14832804045))) (node (node (lf 106505) (lf 3309863) (lf 9445795892225754628108) (lf 106505)) (node (lf 130303739076749) (lf 963877535526600768) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1130534358420930582) (lf 7852564549) (lf 7852564549))) (node (node (lf 118207768879251) (lf 3195235) (lf 9445471638550141501462) (lf 118207768879251)) (node (lf 64325255864371) (lf 7084252369413516525592) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 8265105214304626065460) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 1107982275759226928) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990895282651873420) (lf 1008913529116033048) (lf 8560172046994641551398) (lf 990895282651873420)) (node (lf 1405158271937314840) (lf 7896161310237346398232) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 990909030104334484) (lf 1080987070099095636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 1153059509154873452) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1597573) (lf 17114783987) (lf 6493920521460625080328) (lf 1597573)) (node (lf 794655) (lf 900805692213452828) (lf 8560172052492199690288) (lf 794655)) (node (lf 1515673) (lf 7084324429206577840156) (lf 1515673) (lf 1515673)) (node (lf 5839167561) (lf 738675560167014408) (lf 5839167561) (lf 5839167561))) (node (node (lf 7453250302387237781643) (lf 17248952513) (lf 7231790286609372577804) (lf 7453250302387237781643)) (node (lf 15637881009) (lf 878307492130979886) (lf 1153056753127964742) (lf 15637881009)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 137998239318030) (lf 1843297) (lf 1843297))) (node (node (lf 29139004465171) (lf 3178809) (lf 7674638246268285353998) (lf 29139004465171)) (node (lf 131403519221927) (lf 131954817695779) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028805) (lf 7084369475098456277038) (lf 7047028805) (lf 7047028805)) (node (lf 7449927751) (lf 1071946881670430756) (lf 7449927751) (lf 7449927751))) (node (node (lf 31337759301653) (lf 3277175) (lf 1153003976569438230) (lf 31337759301653)) (node (lf 134702859460757) (lf 7084324427007554584600) (lf 134702859460757) (lf 134702859460757)) (node (lf 130856783577290) (lf 1080980471015964726) (lf 130856783577290) (lf 130856783577290)) (node (lf 17114734831) (lf 1130517868833275972) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1409392645) (lf 17249001705) (lf 8707601867903835865096) (lf 1409392645)) (node (lf 1466531) (lf 774706001822973982) (lf 9445831940813982957616) (lf 1466531)) (node (lf 1564827) (lf 7084369465202851627036) (lf 1564827) (lf 1564827)) (node (lf 12765570287955020955674) (lf 1062934733338279944) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112711552966797) (lf 3293449) (lf 8560081960708442816524) (lf 112711552966797)) (node (lf 15772000427) (lf 963869282075697204) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231119024) (lf 1080987066475216926) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 827459) (lf 85222083837972) (lf 827459) (lf 827459))) (node (node (lf 99516339658901) (lf 3342661) (lf 7674584206371291693076) (lf 99516339658901)) (node (lf 3288719405) (lf 1008922875703066708) (lf 3288719405) (lf 3288719405)) (node (lf 1663051) (lf 1080976072432517166) (lf 1663051) (lf 1663051)) (node (lf 197919140266056) (lf 1130531060959739942) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 466969) (lf 3441023) (lf 9445525689442251440164) (lf 466969)) (node (lf 65424633159703) (lf 7379508360984463310872) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 7896161332227578953792) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 138004682096710) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1105927) (lf 8658002029) (lf 9445561702846107680776) (lf 1105927)) (node (lf 30239724199943) (lf 963877533244899358) (lf 9445795916415010439224) (lf 30239724199943)) (node (lf 4094009373) (lf 7822338307344378200092) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525))) (node (node (lf 11745353871) (lf 3440927) (lf 1044912086343794700) (lf 11745353871)) (node (lf 90673421238059478307602444) (lf 900825489529700416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 7084369473998944649260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 792718756635082774) (lf 1925283) (lf 1925283))) (node (node (lf 47830433718291) (lf 3178841) (lf 936830091722801172) (lf 47830433718291)) (node (lf 3691421747) (lf 131956429054048) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 1080969475765305396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 138000521019440) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 864774695835664408) (lf 9445669804630327558180) (lf 1269907)) (node (lf 9076653869361651925142) (lf 8265006119719660945432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852433477) (lf 1080981571735568456) (lf 7852433477) (lf 7852433477)) (node (lf 8892402629997261095088) (lf 1153059507275825232) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4899151881) (lf 9445881521099734106334) (lf 8560226073697495678984) (lf 4899151881)) (node (lf 12416508069) (lf 900814494413422636) (lf 9003056050843736145988) (lf 12416508069)) (node (lf 4228309023) (lf 1080958479172468766) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135))) (node (node (lf 663565) (lf 3391789) (lf 6789068429939049660430) (lf 663565)) (node (lf 8707709976289488486540) (lf 1008913531800387648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12027736542807803314182) (lf 7822338316140471222316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 1153059503383511062) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615582834823) (lf 3228009) (lf 6789194535126662774806) (lf 100615582834823)) (node (lf 31339638464533) (lf 7895909108658213191704) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 1144046258828066868) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218402152620) (lf 1153059505128341552) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86441664369572064459407374) (lf 1143997876692082712) (lf 1153012772662460454) (lf 86441664369572064459407374)) (node (lf 12416639157) (lf 8265105198911463276568) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653250196) (lf 9371954913417183887446) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852564533) (lf 1153055653616320539) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597575) (lf 17114783959) (lf 8707529810309797806088) (lf 1597575)) (node (lf 794653) (lf 954848888547205148) (lf 936845484885590064) (lf 794653)) (node (lf 516147) (lf 7895981168451274506268) (lf 516147) (lf 516147)) (node (lf 5839069209) (lf 792718755695558664) (lf 5839069209) (lf 5839069209))) (node (node (lf 5167489029) (lf 3187075) (lf 6493929530858903093260) (lf 5167489029)) (node (lf 1044936280432230564) (lf 1008901980485607470) (lf 8781713142954398154832) (lf 1044936280432230564)) (node (lf 8657575993) (lf 8265006123018195828766) (lf 8657575993) (lf 8657575993)) (node (lf 1056865) (lf 1130534357884059662) (lf 1056865) (lf 1056865))) (node (node (lf 29139004465157) (lf 3391803) (lf 9445561706144642564110) (lf 29139004465157)) (node (lf 96218744414351) (lf 1144024269602144328) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416009) (lf 1080963977804431406) (lf 5436416009) (lf 5436416009)) (node (lf 6912794663) (lf 1153011673150554139) (lf 6912794663) (lf 6912794663))) (node (node (lf 204823) (lf 3187075) (lf 9445831926520331796502) (lf 204823)) (node (lf 9002857885867424759956) (lf 7895981166252251250712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130856783577230) (lf 9371954895824997842998) (lf 130856783577230) (lf 130856783577230)) (node (lf 140203773485231) (lf 1130533261996294212) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630683653) (lf 17248985273) (lf 747672309632122888) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 810737553727979550) (lf 8560172056890246201400) (lf 10773348923200854310916)) (node (lf 2056371) (lf 7379562406379015110684) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1098963530357309448) (lf 2056413) (lf 2056413))) (node (node (lf 918828892453707914) (lf 3457297) (lf 828739301948194828) (lf 918828892453707914)) (node (lf 1417261) (lf 131953475477556) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1130531059751780372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136316053) (lf 3293511) (lf 792714902975676436) (lf 117110136316053)) (node (lf 11879702701) (lf 131955623100483) (lf 11879702701) (lf 11879702701)) (node (lf 1925323) (lf 8265105211006091182126) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 1130534359494672422) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462601) (lf 734172511369134104) (lf 7674728330355460833316) (lf 101715094462601)) (node (lf 93696104703966975552176150) (lf 1080962876816392216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898653896) (lf 1080981571198697536) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 140747891277894) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617368583) (lf 1711431637323710524) (lf 8707745983091911983112) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 131952335372318) (lf 1044942872669372484) (lf 10847144907794593103878)) (node (lf 12953559213) (lf 8265096193911231774748) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 1130500272888872972) (lf 761941) (lf 761941))) (node (node (lf 3288457229) (lf 3195173) (lf 8560226075896518934540) (lf 3288457229)) (node (lf 103915728511141) (lf 918839882200670272) (lf 103915728511141) (lf 103915728511141)) (node (lf 125908377215173) (lf 1080963977670213676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 882790749182656534) (lf 1876069) (lf 1876069))) (node (node (lf 47830836371463) (lf 3359067) (lf 9076734914359372414996) (lf 47830836371463)) (node (lf 16308936883) (lf 1144037459110920259) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 8265042163909842763828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1044931880975925296) (lf 1941613) (lf 1941613))) (node (node (lf 85837127663780156267462668) (lf 918841536568459288) (lf 6789194543922755797030) (lf 85837127663780156267462668)) (node (lf 1515577) (lf 7822320290746845429784) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 1080980472492359756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 1130537662458789992) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13490004103) (lf 9408965512754617893054) (lf 8707908112678497615880) (lf 13490004103)) (node (lf 11879637129) (lf 954857684640227372) (lf 9445831951809099235396) (lf 11879637129)) (node (lf 8523341855) (lf 7379481342685233922078) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1107970729880502284) (lf 6376054815) (lf 6376054815))) (node (node (lf 5436219401) (lf 3359023) (lf 675618014128947214) (lf 5436219401)) (node (lf 26941189349415) (lf 1144019869408149568) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120453701) (lf 8265096202707324796972) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1130500274499485732) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171532435) (lf 3178861) (lf 9445525681745670045718) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 6420178589958019465240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 7896071254737473241142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994217999302828) (lf 1130517868027969592) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 999886538786652302) (lf 878288799225069596) (lf 9076861025044543668262) (lf 999886538786652302)) (node (lf 12416639129) (lf 1144046256949018648) (lf 12416639129) (lf 12416639129)) (node (lf 7986667543) (lf 138004279394331) (lf 7986667543) (lf 7986667543)) (node (lf 16443662517) (lf 5460866824533992112136) (lf 16443662517) (lf 16443662517)))))) (node (node (node (node (node (lf 548871) (lf 2023543) (lf 630578719320277000) (lf 548871)) (node (lf 253981) (lf 878297595318222876) (lf 7674674293757002055728) (lf 253981)) (node (lf 12953526453) (lf 7526983236581629083676) (lf 12953526453) (lf 12953526453)) (node (lf 135254830145746) (lf 1130480481410842632) (lf 135254830145746) (lf 135254830145746))) (node (node (lf 900803497552822404) (lf 17249067249) (lf 9445831918823750402056) (lf 900803497552822404)) (node (lf 12416589989) (lf 1008913530458210348) (lf 1062977062656868422) (lf 12416589989)) (node (lf 12819292335) (lf 9371729702649489375262) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 738675560569667598) (lf 15101321375) (lf 15101321375))) (node (node (lf 10134659219) (lf 3391797) (lf 7231862345302922264590) (lf 10134659219)) (node (lf 61026184060943) (lf 918844288233209928) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 1080987067414741036) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 137999715713060) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 9445561710542689075222) (lf 7895918115861830975622)) (node (lf 134702322573477) (lf 7526983234382605828120) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898083468) (lf 7822320307239519846454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538450182190) (lf 1130537659237564472) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1597587) (lf 140204310421719) (lf 675614715594063880) (lf 1597587)) (node (lf 794689) (lf 1008913529384468508) (lf 8560226095687728234544) (lf 794689)) (node (lf 1564861) (lf 7895990175650529263644) (lf 1564861) (lf 1564861)) (node (lf 1549291054145634328) (lf 1130511267736879112) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 81000834017453136196747268) (lf 3326211) (lf 9445471633052583362572) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 819754099167117364) (lf 9445831958406169002064) (lf 1400875)) (node (lf 106115557171377) (lf 1080973872335487006) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095056) (lf 747682760227078164) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321931657363) (lf 3375425) (lf 1044913185855422478) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 1008918479804039244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1130504672680280102) (lf 16040911015) (lf 16040911015))) (node (node (lf 3825410069) (lf 3441021) (lf 6789194542823244169252) (lf 3825410069)) (node (lf 31339772796967) (lf 6715398552731947221016) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223433) (lf 1080973874617188416) (lf 6510223433) (lf 6510223433)) (node (lf 17114718383) (lf 114354578571291) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221568645) (lf 140753999134904) (lf 8707655911099364409352) (lf 13221568645)) (node (lf 12148056197) (lf 878307491057238046) (lf 1153022668267110456) (lf 12148056197)) (node (lf 1548349) (lf 1080969474154692636) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 1153006725885853704) (lf 1826971) (lf 1826971))) (node (node (lf 3154370575) (lf 3391773) (lf 9445561705045130936332) (lf 3154370575)) (node (lf 59926672416805) (lf 900819985864613942) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 7084360466799689891884) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1098963531162615828) (lf 1876131) (lf 1876131))) (node (node (lf 6641530511650192507012) (lf 3539277) (lf 7674674278363839266836) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 1008923970718318659) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928820162635) (lf 7896026217641687826484) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908965) (lf 1153059504457252902) (lf 1908965) (lf 1908965))) (node (node (lf 828746454143238280) (lf 878288798956634136) (lf 1107975676206039076) (lf 828746454143238280)) (node (lf 135802102669463) (lf 8264961083723387158552) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 7822338331533634011208) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 1130533262801600592) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 9597689991) (lf 14093889002893308837950) (lf 936823494653034504) (lf 9597689991)) (node (lf 12282290311) (lf 1144021518340046878) (lf 1153029265336877124) (lf 12282290311)) (node (lf 864795044384964764) (lf 9371954881531346681884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305045) (lf 85221546967052) (lf 15101305045) (lf 15101305045))) (node (node (lf 401423) (lf 3162407) (lf 9445777877827245113356) (lf 401423)) (node (lf 130304007577741) (lf 963875879145439267) (lf 130304007577741) (lf 130304007577741)) (node (lf 125907840311429) (lf 8265006130714777223212) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 6493992586751244533782) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 5829873772398985314328) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 1080976072835170356) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 1130534360165761072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 846763051944411276) (lf 963877532842246168) (lf 9445561719338782097446) (lf 846763051944411276)) (node (lf 1405158271937331252) (lf 7896125281440327368728) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 134705007206549) (lf 9371954907919625748556) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880275) (lf 1099008061853302892) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1138821) (lf 13798732086116386390102) (lf 6493893499862860808200) (lf 1138821)) (node (lf 4362330137) (lf 864776894858919964) (lf 9445561724836340236336) (lf 4362330137)) (node (lf 12953526425) (lf 1080950782456741916) (lf 12953526425) (lf 12953526425)) (node (lf 135254830145686) (lf 1130484879457419272) (lf 135254830145686) (lf 135254830145686))) (node (node (lf 13624254603) (lf 141304358904001) (lf 639588117598289932) (lf 13624254603)) (node (lf 15637880997) (lf 1144008871808360492) (lf 1153051255569743942) (lf 15637880997)) (node (lf 17114325167) (lf 7084369466302363254814) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 792718756098211854) (lf 2089183) (lf 2089183))) (node (node (lf 14161207443) (lf 3408183) (lf 9445471634152094990350) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 1008916278633300040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259986953) (lf 7822230230848925761582) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130531060825522212) (lf 7047274567) (lf 7047274567))) (node (node (lf 7896026205551422750854) (lf 3277173) (lf 9445615753738217619478) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 1080950782188306456) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730767) (lf 8265060179407863906358) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735783) (lf 107762541969476) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1409359877) (lf 17249001717) (lf 7231862342004387381256) (lf 1409359877)) (node (lf 1351843) (lf 1144000075715338268) (lf 9076861030542101807152) (lf 1351843)) (node (lf 2056381) (lf 7527082315773431414812) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130517864806744072) (lf 761931) (lf 761931))) (node (node (lf 95118293049477) (lf 3178761) (lf 6789194529629104635916) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 900818892459933748) (lf 9445831973799331790956) (lf 90068884478223274941366282)) (node (lf 9445602264933595545776) (lf 1080980469405351966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589652176) (lf 1130504671472320532) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 117108525670547) (lf 3178821) (lf 9076861011850404134926) (lf 117108525670547)) (node (lf 8781505959233624260750) (lf 1144026463994478659) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 127556839309448) (lf 8265042160611307880494) (lf 127556839309448) (lf 127556839309448)) (node (lf 197919140266084) (lf 137999849930790) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3825410069) (lf 3359103) (lf 8560081973902582349860) (lf 3825410069)) (node (lf 30239992635415) (lf 1080959578281459736) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206729) (lf 8265060184905422045248) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 138004279394374) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11074183301) (lf 2089211) (lf 828737102924939272) (lf 11074183301)) (node (lf 125906229502117) (lf 954849988058832926) (lf 9445669815625443835960) (lf 125906229502117)) (node (lf 4094074925) (lf 8265042150715703230492) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130484879725854732) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911367) (lf 3522845) (lf 8707745985290935238668) (lf 96217938911367)) (node (lf 90673421238059478307651620) (lf 1008913531129298998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926090784102505085681668) (lf 8264952087519248678956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1130493676490096662) (lf 1892515) (lf 1892515))) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 882786895523250196) (lf 7822230220957683957892)) (node (lf 16174817457) (lf 131955758227542) (lf 16174817457) (lf 16174817457)) (node (lf 59928820162629) (lf 7822284277342989189172) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908937) (lf 882802294390292528) (lf 1908937) (lf 1908937))) (node (node (lf 253979) (lf 819738699561877528) (lf 8781587017975575740452) (lf 253979)) (node (lf 135801968320663) (lf 7527136356769936703512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 1080980472223924296) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 1107999867945271376) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11208351879) (lf 141304358887647) (lf 1098953083654291464) (lf 11208351879)) (node (lf 127005875364007) (lf 864785697394393132) (lf 9076734940747651481668) (lf 127005875364007)) (node (lf 4362592287) (lf 7527046288075924013086) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997))) (node (node (lf 3288440841) (lf 3326247) (lf 9445831921022773657612) (lf 3288440841)) (node (lf 6936768500368374268044) (lf 1008911876090232867) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670170696942895236) (lf 8265042159511796252716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1130537656955863062) (lf 7852564517) (lf 7852564517))) (node (node (lf 87421443301511) (lf 3309923) (lf 6494001593950499291158) (lf 87421443301511)) (node (lf 29140480991253) (lf 7379400274593406222360) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 1080981570393391156) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 1130538758212337712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8117414155484147122316) (lf 131952335323160) (lf 9445615762534310641702) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 8265096191712208519192) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364884) (lf 9371954912317672259668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 1130537662861443182) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138823) (lf 16577880279) (lf 6789068426640514777096) (lf 1138823)) (node (lf 6510092319) (lf 900827138327379996) (lf 9002893910262034235440) (lf 6510092319)) (node (lf 499763) (lf 7379472334386467536924) (lf 499763) (lf 499763)) (node (lf 5839167513) (lf 1130493675550572552) (lf 5839167513) (lf 5839167513))) (node (node (lf 1155085) (lf 17248821441) (lf 7674512144379207122956) (lf 1155085)) (node (lf 15637815433) (lf 900827139535339566) (lf 8707908152260916215888) (lf 15637815433)) (node (lf 35738222010417) (lf 7527136360068471586846) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1130531059349127182) (lf 794719) (lf 794719))) (node (node (lf 29139004497941) (lf 3211577) (lf 8707655914397899292686) (lf 29139004497941)) (node (lf 105015240155279) (lf 131954817695811) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899512329) (lf 7822239238048180518958) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 1130534359360454692) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677910037) (lf 3309943) (lf 9445669796933746163734) (lf 1677910037)) (node (lf 134702322458773) (lf 7379472332187444281368) (lf 134702322458773) (lf 134702322458773)) (node (lf 122059750981774) (lf 8265105215404137693238) (lf 122059750981774) (lf 122059750981774)) (node (lf 140203907735727) (lf 1044942876092203076) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 2483134469) (lf 17249001657) (lf 9002749773083725561864) (lf 2483134469)) (node (lf 1351717) (lf 878296495940796446) (lf 9445840948013237714992) (lf 1351717)) (node (lf 2056383) (lf 7379517370382741323804) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037))) (node (node (lf 774704907278172292) (lf 3326217) (lf 9002803818478277361676) (lf 774704907278172292)) (node (lf 11745452171) (lf 1008905283517022260) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620096901296) (lf 9371954882630858309662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827427) (lf 137998641971220) (lf 827427) (lf 827427))) (node (node (lf 117108525703317) (lf 3162439) (lf 9445471637450629873684) (lf 117108525703317)) (node (lf 4362477615) (lf 1008922871206674499) (lf 4362477615) (lf 4362477615)) (node (lf 1679563) (lf 8265096203806836424750) (lf 1679563) (lf 1679563)) (node (lf 197919140249672) (lf 1062940781927301158) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 3825410057) (lf 3473791) (lf 7674674287159932289060) (lf 3825410057)) (node (lf 93694038668630720082395158) (lf 7822230218754297856024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 8265096213702441074752) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 138005084799046) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543577607) (lf 1711438234930479164) (lf 882780298453483528) (lf 1543577607)) (node (lf 56628540203047) (lf 1008895937332641822) (lf 9445804923614265196600) (lf 56628540203047)) (node (lf 499757) (lf 7896125283639350624284) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741))) (node (node (lf 783713206178758790) (lf 3473695) (lf 1062926485121712140) (lf 783713206178758790)) (node (lf 97318390292645) (lf 900825483422752832) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747322053) (lf 7379517379178834346028) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1130500273559961622) (lf 1990851) (lf 1990851))) (node (node (lf 47830836387863) (lf 3211609) (lf 1044916484390305812) (lf 47830836387863)) (node (lf 3691405331) (lf 131956428505155) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947140) (lf 9371810779537410097204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 936845484885409819) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269899) (lf 878307490654584856) (lf 9076861023945032040484) (lf 1269899)) (node (lf 9076626847213796245654) (lf 1080969473886257176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704818709) (lf 1080987069293789256) (lf 5704818709) (lf 5704818709)) (node (lf 9445818464107209818288) (lf 1062977065811017832) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 9740205143286557491204) (lf 9445881521099734106302) (lf 8707800026287440527368) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 900827139401121836) (lf 9076843027138708570180) (lf 11208532105)) (node (lf 8523341879) (lf 6641611579735509680158) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1071941932861472780) (lf 8523620447) (lf 8523620447))) (node (node (lf 5436219405) (lf 3457325) (lf 6051207674188580175886) (lf 5436219405)) (node (lf 8707709974640019669132) (lf 131954281570368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 747687708499165220) (lf 15638241477) (lf 15638241477))) (node (node (lf 118207768879239) (lf 3260777) (lf 7231916392896497319958) (lf 118207768879239)) (node (lf 64325255864357) (lf 8264843990133075312664) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 7379562420672666271798) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1130511270958104632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 105014031999119) (lf 1144021517937393688) (lf 8707800042780114944038) (lf 105014031999119)) (node (lf 12953526455) (lf 1080981568514342936) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1144046261109768278) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1153059509691744372) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204363) (lf 17114783927) (lf 9445399573259522048008) (lf 1204363)) (node (lf 6510092317) (lf 963856087936163868) (lf 1044931877553094704) (lf 6510092317)) (node (lf 516139) (lf 8264916049926136627228) (lf 516139) (lf 516139)) (node (lf 6510256201) (lf 1130500272620437512) (lf 6510256201) (lf 6510256201))) (node (node (lf 3020136461) (lf 3195139) (lf 7674521151578461880332) (lf 3020136461)) (node (lf 1044931881714614408) (lf 131953073610798) (lf 9003074071839315427408) (lf 1044931881714614408)) (node (lf 8657575985) (lf 1080969474288910366) (lf 8657575985) (lf 8657575985)) (node (lf 8657838161) (lf 1130537656418992142) (lf 8657838161) (lf 8657838161))) (node (node (lf 46732801187861) (lf 3473723) (lf 882783596988366862) (lf 46732801187861)) (node (lf 131403384971407) (lf 954875276826345539) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 9371765740242601426990) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153059504323035172) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759301641) (lf 3219847) (lf 6494001601647080685604) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 8264916047727113371672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130856783528078) (lf 1144046258962284598) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040943791) (lf 1071964473856475204) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630814725) (lf 16443580601) (lf 9445480638052814864392) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 810734798842003486) (lf 9445615772429915291704) (lf 10773348927598900822020)) (node (lf 1400987) (lf 7527136358968959959068) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 1130537656016338952) (lf 1810587) (lf 1810587))) (node (node (lf 7527046286980775231620) (lf 3277077) (lf 7674674273965792755724) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 1144013269854871604) (lf 26941055131685) (lf 26941055131685)) (node (lf 680003) (lf 7822203208151649861676) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1062934734143586324) (lf 1892581) (lf 1892581))) (node (node (lf 99516339626117) (lf 3342663) (lf 7674638249566820237332) (lf 99516339626117)) (node (lf 106114751783085) (lf 131955624009812) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663115) (lf 1080981569990737966) (lf 1663115) (lf 1663115)) (node (lf 1908967) (lf 1130537658029604902) (lf 1908967) (lf 1908967))) (node (node (lf 101715094446217) (lf 702645109250031640) (lf 8560172045895129923620) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 9371756720948718764056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 9371909865326282195008) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 140754333728838) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4764852231) (lf 2089087) (lf 8781532959386884407304) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 131951999082526) (lf 1062957271447289924) (lf 10847144912192639614982)) (node (lf 12953559197) (lf 1080980469271134236) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 828747552983023628) (lf 6241820701) (lf 6241820701))) (node (node (lf 5435940877) (lf 3227941) (lf 8707800028486463782924) (lf 5435940877)) (node (lf 97318390243469) (lf 918841539252813888) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111478853765) (lf 7379562415175108132908) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 47832447049751) (lf 3391835) (lf 9445669795834234535956) (lf 47832447049751)) (node (lf 12282388627) (lf 1144037463741677664) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939107644646129676) (lf 1080973873811882036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1130531061630828592) (lf 7315742765) (lf 7315742765))) (node (node (lf 103914386137229) (lf 954852741401444376) (lf 7231916401692590342182) (lf 103914386137229)) (node (lf 35737953558581) (lf 7896107267041817853976) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 9371900864724097204300) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 1130538761970434152) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10268778629) (lf 2105473) (lf 9445777875628221857800) (lf 10268778629)) (node (lf 15637815463) (lf 963864884029186092) (lf 1044949469739221062) (lf 15637815463)) (node (lf 12953575607) (lf 7527055295275178770462) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 1130538755796418572) (lf 8523603999) (lf 8523603999))) (node (node (lf 663601) (lf 3408175) (lf 7674521152677973508110) (lf 663601)) (node (lf 61026184060971) (lf 1144019866924638272) (lf 61026184060971) (lf 61026184060971)) (node (lf 4899528773) (lf 1080980470344876076) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 1130504672546062372) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985488007) (lf 3244397) (lf 828744799506333718) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 6641539518842936737816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 8265006136212335362102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1130531062167699512) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 774708756574732316) (lf 9445795906519405789222) (lf 999903581552459926)) (node (lf 1515703) (lf 6346391615862070296604) (lf 1515703) (lf 1515703)) (node (lf 65426780905495) (lf 138004682096667) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 6051162634893771505672) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p39999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e40d48bf4a7eb12ec386873312e2267449b84f8a7e74fc49f9822717761fdc5f753f3979e16945ea53f1844608846db87f71aa54fbe14e8271079e21229f6c33d06960a4c3d4886d10914fae31f863705ee10cc9f0938b03fe041c0f353e984324f961108c4690e34ae433484b68aef19bc33384b687b7149404286fd0f5a0f6c1a482e705ca21c42bb877290e34f44251c1d103d90f6e3d686fd0a4a02149f283db0ee6135c95c857727a2117420884ad0866128c97a86cb10090f6e04280830a4a1eb437e84c127d213c49ab92b927a211741ed84a30acf104425644a390e212043d443db810a149404184c127d24d5c37e84f125724f442b3852727ca1eb439283db094621221edc45d07b612b29e8cb6721fe12de25b93c9844e088c10e8b6ca1ff1a1c3534b67a1fe0884109821b16cd43fe87f8b6d040e2e0a87fc20d0432300a1edc28d27a21c9439386cf0a4a130403e8083010a0bbc21c844105664f8415883db10de4e5c208889a87b74f2432980d7021e17241ed90fea7d31eb437e84d70ee543fe84490ff27cf039c06d90b2a7cb1eb437e912d8af61dca892c08b017144460eb81d1017143fe888912d224a43fc2fc819d076a2f124c6c99f1319422607480f501fe42229f1c0a9256e042401453e184660acc01453df8756097a9eec48109594f6e457889d913a4f6649b84f4a7af1c7427ac4bb09e90c6618c88710f514f5625d806509ed4f4e470898f930a263a9e8c42d087e0bba9e7c2310e4e1b6a9e6d2d9115d4f2e033938aa793194c9c1810f00d200a4159828d05dd4f1e44e893709e9264e46e899f1161240e4c98902a78b1cc412e93c3a5b225c29e0c937133a22ba9dfc51f0a0e38aa9decf8706ea3b229ddc9a7129b266c4a653b998be081c65753b798ca081c65a53b5884a249c9d9c9b112354ec623684a089a312e42685095806e00fc84a53af897613ca9d6c8db2757267449b53a9845208f29d3c21b04322f5a9d2c0f301fe43729d1c069010d4e8607680fb01f242ca9cfc0670b2d1f8e42887e2a73b12e4371851309a14e6e0d485d717dd4e6629b857ea72f1a0c35347e38fc6194a9cac3750dca00ec11f53938dc614543995391845601841d4825d271f0fa49c6c8e7133a24529c5c2b10122035a9c4c10702910306349849110f502f605e800f01814b7e24492dea70f19b426b857ea70b115c3b0885aa707074c0ff462f8d0a4e0a2b0c2b1067e0caa2adc55b0c5e15829c1c84f1122121443d538196f20834607537f843a2de29bec223043a08545b3537b9b82220c6fc44b7896e2ddc10d8bd4896f08641108c4482a314f4429868f0f3621ec219875a8297052c0088150896b12dc21384b4a693014427548a18b92182244fc00b1142227a2b2c08f0aca02ea980c33f2601001e003800126914de6247887ca6ef1bdc27453758dca08f29b9c48b10ed178e2ef85e30ca526463858734863b024418e80d69147245448c889d114626444bb88130d661cca9b8c36108894dbe4018848a6db0d641e9536b80a205329b4d34f122d4d9e4ce8970a6cb228c4ac8628a6c70af41a8534383a24d0a9b0c107031521f6427887ca6bf261448c535d898208bc0298028a6b7170432953598d9a1afc27885a909dd4d5e37e857709e14d5633686529d3b4d4c3994983933a260a74dce9d1d36194a9a9d34f12e54d46382805309d924ce4b38932a69f267c46e534d820e013c1cb814c91cb25ec11e88a9915223929a5c1d701294d26314931709a54d1e05080a318414d164c28958a687194c21781eea683090c014533f909e09c4393872910f94cf61188270a677041c0c253398b6a1a9a466c66b11994cde06a832aa66b11940f5533382824cc60978028a65f04ac09d8028a65b0ac419541eb8cde07aa995c66d0bd94ca60868444a64f103c22e834909594c9634881d301aa0802990c1d126414c8e427868f0f4e21ea45cc99311714c7e33781370be925fe0e8931e917f261445f490b932625fa456c8ad1215254e4cf893091eb269447a491392a625a448953218ce24c7e22f81eca63b0d0c257531b9266259c47153198e9e14ca98bc931133e255a95cc67125714c5620a81caa62710443a7884a90ef213c43b53118e664c3e498899f12e54c363aa8774a6170d0c97f53099212266c4d3530785620c9a982c8ab13554c0e4d789a0a603117425652ff881e12b295fc405257d0cbe21c832ea5fb02c40f652fb846608d422252f985620bd297bc33919e14b8623592e0918f269446348f1a5da1282157c89d11e20aba97ac24108c20bba979c10f03fd241e4d28906a5e3130c2628652a5df0ac42308444a5db268c49452eb88c64ba609a92b6a5cf084c65352e58442086c5b752e383da07a4231814ca5c30d541dd52df83a605c40ff52dd8e0213ba96dc8db25b3267447352d793761284495c8ad125525ae44e896b0d794b569678868a5a701e4968c17503914b3e4db89019316240247ec9b111f94b360838028a597074c10052c98b8217ba963c2470541268e4d289a291a326c446852c5937223664b488d8935f26c44d752c388520f4a960c403257f116c25652bd88c20bc295dc6bd12e226744b552b983a202d4466c46503d922ae45588cc83d7074409b81eaa56f07440f552b5810a072a959c75b087e194a958c53d0b29) (ReplayFast.packedGroup 6 0x4fb427886dd211203d485590ad217a4a6485450ad81ea427c85690d725331c4403290e58e66434e44e8970a1574304872909f836a1a6c5cf876117d1422684f929921ba472c9249297047a4da4844509fa1221ccc4b8899d11ce24dc46e90a521a642fc85582290976019412f84f7074a0ea42fb9361213d23764bb89851232237494f908924954246387871123e123764b98977133e261446e8919047a46dc84491d0847b08a401b82cb047942260da909101462fa48448be4a1232e7c5cd9089844e1fdc1f648e58a4e1494260807d0106021427d93d12122074c84493eb03ce07b4337867126ae13c436e870511ca4e9607993a5214a434c86f870f045212ec163873112e625c44cf899d11ba24dc11e823b00020d9c27b814d0bf6041c84f5089a1124f9c9f5d3eb096d4f9e0e981ed0ce203d407f81d30982079c0f693ed0c6e19bc85b84f10d8e1c140ff93f3081604b41cd884900520d6442680c9281d07fe0e98483258207fc88ac1070299424626093f103a207b43379357212123968599229244e48748d6870f0e6608a4165803711c942465c18577112a1f6a844d08927ce42440799114a7a30c64292807d010602149e894110822120c25a88950aed5046a0886370c7615e405d808b0b2d50465c184b7086e10d421892b72826007c055808f27da50542f09410a82b1304278814d0e0a102c1cd54139706500c21b8435098202ec0148569021650463488652a81f4fdc41b829ca81b022c06b540b8d12194a9e8c3190a4e01f404180850ace12dca018b8303a64f4431b85790402502604580baa7a313044399407011602ec014856927a1501e0e981fb04021a3497d84c1256e041c014818b015602341ff93ed088a0f2c424487383a218f432292b703fe0804083808b00510c66439834908ba0c649f5c4830acd4f46348886ea76710949d989a0a5e74bcc9bf8bf8a5e708641118c6490df074c97986528ac304bc4374319a7a221cc22e8349010602149f883190ac115de2bb8bf9042a2e3a2bbc20d044632d22b0d2b903a213040f381ed0bca4d5c278870505f10c66041887308ba02149e893f125724fb418c852700fa15dc0548561069201f49c593eb01ad158622e83490ac2104442484ad053a11fca02c23127ef1ca413853d190e60d24292808327a219a49cb53eb89024c041408326a7034e0410c8b79040e2e3a9e8c45d27a24e5a2b0c4810ac14f46260866b0cce21c49ab870526494c4e31b931290e71494439831926631a0c98986a690e7020c042807d0a4a149c439863706324c4e31d859490e712dc23292b927da0744a018b83098207b495b8577015200a49fb812f020e042c27886bf0dfa4f1c0ff86090866122424882f1069620b444d884286331494260807d0106021418c86d50d8221cc98984b703a24ae423284f10cde07b495b80a926614c4e26088710d4e4f4432392b908ca233405492b7266213c2438c4c110e121ce18c87550eb21b0429284c100fa020c042834908ba0bc417a828d095a120c2bb93f1272e21c6333866909e115de05488708633149c292807d0106021418c93130aee0d24357c411096915de1ed84c1096e2e0ca0181d108ca21cc21982b30d5e21c431b857704024d5c9f582d90fb64ca49f1cdc104422fe2994c22704462f5a439c4652572074439284c127c618dc31e857726ae13c438282f705e202a419e834b00521ea4439932903fd4f8e23292b927da074439284c103da4adc9f180a9091221cc014810702164fdc348860910594c4e18c9312a807500c113822313a5500e578822113d11abe219842b087e4f8435784b717064adc08394018d2207fa989c52507b6149c0418085262612dc95c846527da210a9f1c1d108ca07b405492b700524f8c08384450c8a07fa9f8d37d27e11abe21584330d5b0d2425943db8d5e18dc356431986320d2422e83db0866159a9ffc66b272d4ff64dd8923884a24b449153fb87764fe64da8911933624429fbc4c10d86172c278866f025e17ba9f6c4c10e0213c433785e9256d0f6e18c845d06920f6c292807d0106021417882f5051a0904256848327da02a4045808f26fa165c34193f1a7e22ddc1038b8ca7e3083410c8c0ca7db1174256848309024d7406b88710172135c2b4814b0b2e120c23f843508621904344818d022121c638284c1257213c49f6886f8cde4ada18cc3db0a4a130403e8083010a21c49e881d12572119495b81ed015221bc9f682f1067a0d2c9f793e3005204bc27886bf06321ea44278444a7df1b3c18c87a9109e4bea9f6c4c10e0a4d7409784f090df4f4423281d1256e4ae4260843327c20ac4097810709e21afc43786a703fe2e0a437c86f0f52224c9e3c6911707450c9e38227042a2e0a9e3d143171a084c5ea5143841a088c1108c9c90e30f6c29384c1010602142bb887109e21afc38093ed22862d9c8fc84b6a64b0bc417c82b3017147e644988890f5245762469324a287020c26080850aee21c427887050d8e1c0435f86dd0c7e18dc31c85270a4a01f427d866b08ca0bc417c843927c20ac40f083a102224fbc14088370c0e450c8fc93f1278e4fe42fc91d327ee45729fcd1c322aa4fde1bd93f58bb22eda9e3cbd3044e2fd2952d3c712e147e68fc9299254a4a0c03292338bf24fd28a1c0ff27e648848a1869b2466)) (q (ReplayFast.packedGroup 6 0x1b7435a86b10bf6507427b91d3126e20c44ce91d112aa1b9c3768629239a46f42e784c1009a15ec278548781de51eea4391aca8c71304026947aa83b1ad435986b10bfe50741d6838b927a518c409438387160e0c2225487a8ea521aa42d44728824f7aa3ac05b2897512c03b496da88e17e449b899d12aa51ba407c5370b351edea3a9489290a46dc4208839107e47548e991d10fbe470c25d94470bf21c6449c893d133e259c4b688ed132e203c42f8861239e1c7c13f87b7234608ac12e86bd05f61d443d4548980b2521e13f91a2a7bf08ac9ef5485a38651d413f91a300b2512c9eb893d12ce23b4a2883a922d206dc18b8076a90724c42eb899f12ae18b2a40c7530ec55006a00940ca8ff12ec1da941d28fb5144a20d441127951ee2bd84eca8f31c543c254778e2a13d2a3ac0f9235951ce02480b8a8e306cca37c69d0c5551b60bc81c8a8d7016c27a5469902a1b6a1e6c05b288d0f261e483cd0889519e4928998a8cb267c4b686bca8c7259c4cb546192724f5aa2fc22b00b24f7e38d93dea8bb1d543bb545b897200cc269536183764d82a2cc49907d5515e15c8444a8ab077c0a754538066183aa28c22b0e3a097aa27c30304b9513649e944104b9512e45b9449924a24fc9eb544789761c642fc84f6838f01440e35091a122142c8e1509180aa511c819806b2121511e02a80e1221601bc848d09121ca470aa22c4910d264e0aa11d42311dd505e9c7941685b30b8c16c8444a887254c49c544192ce23b2a1fc6d10f5150f600680170dbe473437182e7237a15ec05d543b8dbe1ccaa1cc069206650de036943581c2442aa19c73328634eac4b84317805e44d40838033237a1304a10802b1e163c2407c80e1235a442c0458029046a08cca18844503ee0c5ca06543185c6077ca03542f860a0972307c4b90dda1754269460d8c1a1904307542d8b82182aa15c7e10e021b6aa14c5d709a54b7626092dca84f015c0b2800300ed50961da9416a84724944bd872ea84300c401690a482c312ec27b8161074624eaa0fc1a10bf62f7aa0ec7190bfe13daa0dc56900b625e445ac07707b3259c45a43d787ae10c41ec5419808250229cac2292729505e11592f2a7e7062c0088086a79b08ac1d5825f27861cd29e3c011001a06129b9c00d030d4c8e115825d279a01da979c71100c2097a0cac22b020a06541d4825f02ca492647583a3930a230a1cfc3a308520e7a8adc6890c0d43a633390c58d021a9a85bc1730d1a182a855c1370cde17ba854c5b3213f1a0c3554b938d1e1e5443a418d891e4c8a0c4c18d0032062247dc81f26e523de29b859691bb041c0a345bb8b7621c644983da8efb199c3534779803e02ac97146c18efa1b043bc43198cc2028c9c2876105a608064d481ed931623da0f2c59d0b2a024c06b409580fa020c04285250a4e0c640f690b705260a2413e809507b612a44384095812a0d3c22f92f283c724b447d4095885a109c5c19401096e118ca018b83085a10ac21384c109f6079446e81070052078c04a86430401078e0fc81e291bb12dc26081e90cde19c49ab84f10dba1c0446e80f527e6431484f90e891bb42a485588dd172642443994b93a396492494b915b06ea0b2c5c945698e1e1cca0f2c4b728062e0c217842d084e13040f293c70ad20802a08c82f23a94fbe154830ea16f07b418c85270a4a01f4041808509f64fbca088b830d2242da915c70504a143861e783c7053942de25b846328062e0c217842d084e13049c1820103c642dc0f28569811600a405d856910dd42de25b84c103d219bc338935709e21b74380870521c248ac07a93f3216d48ae859913f245648a48d685d906f650561658ccc83c7130408381e3012600a2870c0f321c1078e231842f085a078c0a694138bc2194aa08c6af08be2254979540f8eaa1ea2a03c08b016d4fbe29283db112e4fba438d407084e10a487f86870cd6199c438938308ce1c043829389073d4fbe2928083010a4fbca03d3ff16cd4e9621684270d0e08020f6c525010a07b418893a4a7df0f6c87f86870c7621c435f86c123f216529f6c0cb00514e969ff83db11264e9c9f48b78a1c303fc9d290a521be425c87082c7035217645cd53e78146437a138c489091a09c29e8d2d517ae084c5c7539189821c14128812d028600a405584f093874e444e9821313854e46106822114854b561068221193d42b61bb939091cb121c1e84873820e061a2bcc6bf0d821ea2188c89707b507b618c85270a4a01f4041808511ca0a4c144827d03da0c4405b84b727e2075c04593d0862307b426081d125aa42b41a1848d280621cc9f381d10982022c18880bb005211142bc8109256d42b60e881ed09824fb404580bb09b215a42bc86910b2a4adc856834f0f161e44a0186db005221442e58652a15b07441a88483096242b442993ef10e54fb60e884c127da15e405592b7280e0d4424181fb0402041c32292fb0051501e0e8834f280600a4083869103f94fb605d808f27d71a442cb53e7840221cc31b9406a7a3120c3488200a5ab2e0c1a78576a15b4bec8568028a28f4b5418750ad821211143ac82ba83db13ec85693f103a207b2856c4fb03a607b425b834f25e542ae0da81a9228d42a685290dd217e425c11486e521223a749ca5089924a25ea0f6c4c103ce07b4337867126ae) (q (ReplayFast.packedGroup 6 0x17a43aa936b0ffa4f3a4acd03300d60e2c285870f097613dca2385f723a60f3c0c548c3a386230c89a946f23a620dc41991d523a217641c5850b0e1e1cd44bb898512b21a74316546f8716142c2fc9447126e26744aa86290bb2474441e946f23a9504629b8582a78b08ac18293c4a7ef0a0481953d98d164de2952c49507d9434e38790d29187470c1c5870f226a142c8db88c3234652dc8de948523a64a944ce895512e21ccca5086dd23a24f642e7862d0d3a50429ecd4ab20654a961c5870f27b1230e1c5850b226a1c3c25d9033046201aca5a91d30e524a948b485fb09ee24f449b893b12ce26744c2897912aa230c31494990bae0e948de93f7098252b2952d135296a474c39482310716142c38784bb287a52dc8de84c1254a52b2a5bc03d27264c3c4cc54b58716142c81985f9288e24dc4ce89550c52173c2ec85d723a246f438094ab8982011c2778095206550e637190e4a7874f7c451d3c30e6517fe38783ad0bfe228c1f554298dc61c3c87250a5846209a413090a4a83f1a44844c5370b291de63388778a06740cc1c58521062d252e4d2894a933312e43719428862f0c5c2fb903307161cb48e1853109761c3c02d84f7127a24dc4b3899d12f222bca5094b123a244d42b493930dba46f42608051133125ee11882a0862f25ec1c5908923a61c34a0f831720661cb48e1853100b6511c2fc893d161a259c1ff897926c24e4c39994a1001a46f436e899923a125ee18b94ab235a40cc13d91a300b20e2c81991352112474c386897b29614226a0f8317078e422489a943926c1422618b94ab235a40cc1c5883304f647448d186e10e22016439990892961507e8b4831720660e2c39691c30a621054a0f54a98dc2474c41991d0a90f12eca5454378e6a0e2a4bdc8b7124a25eaa09c7e30ca6043c2e650a5a81a09c4a0050918216194a2f2c5e5282534b61c5873328761b848e691d128561d544c891ce862f40cc8db81b72386016c6969169296a01dca1b83169a5b40cc8e1805b07161cb429881b7295646b485285fb234642446968313296d134e25c84d2a84308ac12f496d84561c444b6509185f60e2c38784bb2066016c27b8937133a22bc03b80032842058484881f1018e521aa26c22b28ee0c2ca2654b7862a16629edc70f27b550f60388231079e4fda848d4ab235a0e2ca1e9090a96b22dc492893f071652ce38784f492f725ec39a54ad87164e4ca5691bca96300bc0d68076a95f033401454ad8716264439991cf0dc21e7ca1591d0a95703e481954a98bf613daa17c22b285d529e3889448a94b023c32954a38dc61c2c39854a18dc215a2a4fd30f0ad152763aa8772a113422445b549b8f4e4de2a4cc105032e0592a4bc1b9010d51660da91b6832b01840ca54358cda17ba8e5d38d07d526662f484ee8e37014427784ed0bca52622cec0590e350e2e8e591c30976266402a838b206601a4035916923461c742ce91b7107220fc8e991d10bf60ed4a2c459d871640cc8e594350b3951663ef881328b226521c5d1c30a1a0e2aa1ac99900d6468c0349169286a470aa40c1ab06f251c24ccd1c30716472c4cc850d053240ca4ccd1c30716472c2869033052e46b41c584ff237a13048e586f709f61434819804709de46dc14291a300ca1c74a4091d30bf20eac9ef88ef11ce24944ce8999122a204c3ef91d1107617a48ea9135093606bc1f55481a36e472c1c584ff237a1bdc27d84c10a1a40cc02384ed09de46b414291a3286a45a43368835106252042f0850d206606e408391ad23aa126c7858f09292e0e940c58605293314dc329549780ca5144473899d122a52560da83eaa90346b48db91d50936474489a85ef073e0de432086a5096a1a746a9459d852e46b22ccc5990c861672a38c3ab271e4f7aa2cc985127613e2a27c2c90dd21554a40543580ca0ea40d1899711ce267448a945893131e1447789251311246e4d8891b08491ad63a386da87171ad402a91cb238650d4a27806900d645a48d1871d107220fc8e991d10bf6511c3ef83b50715519e242888f0965513e8e586b5286a470c8198841107247548e983cd0bf224dc4ce895528e15126115944ea883056427b5435a38612ec02a91b7286a01a4035806722d2468c88583a90e3a068c2fd84f71276261446181f302cd50d68db91c300aa50d48d190a5287245a2852c5fb214950d6819806f2869429625d871d2882265e1d49450926312e40d7893092b7010c04346b58d6a40cc8e5829912b60a5c8d68997133f1d3c0434997808203cc852495ba3860214a4a9169037246dc14291a3290a525c8e9495780ca5124a28471b8e364f7c3ef881328ce23ba2fac82507ad17c62f886390be924c62eb803d0c52255c4ad899f12ce24c44cb84d30d66204aa42c06529095126a2488eea92f44d48db8835106247541ed91d1073e1a741bc8d5ca92b0a148d191b728fb0ea438e8063097617eca3e84f6a92720d425a5491904a1832a47c1a92269523626084eea883510427b548b8cde07a2a44c6490c86181aa30c931133e0194a305487a81a442aa3dc42b064923064ce88c08d6b1ad48e546b78d6e1ac44b6c3a904bd1ad60d986b48f6f192430346b5a386016c35a8841107247544b691d28d6b470c35a90a52842521a35ad1b72386016c3db86b522d203e418b947a8d6b) (ReplayFast.packedGroup 6 0x1ac439a54a78d0e07f2a4dc6fd28214b762f492dca9171414884453b8a764d2a782cf051e0e194aa40c5e9109151fe34881fca2d70ea41d5916a923301a448c801100fe441aa3bd30f28a151c602e94a6a8b31c4412e54518dc61cc2a26c1bd010d4b0e96184aea86715449ce47e1909a1f84425542ba6ea4682a0ec6fd09d913be38784eea837041c88354138c8219242cb5349a6922f8a9f9c89709694f5e44c84b4a79b1a1c96553c591120f6a9e1c66b03d14e4632085eea6ef468438e830326eb24fc461825ca6af144428291ba923301a448c8086a6a3017c387850709df13bc27a5349979a4cfe44a84b4a6471b7c39753018d0623da971c69109224b2a883c18703161224882c691259543c641d84b492330e2c48c8bdf81d203fc882491983720e2c14b827d12322f7c07490f097bf0e2c5ef80e922064434883871d291d2f7e5ef91c4923309f414b819107164c0448c85050d364b8c38784f512764eac9a289710c5a15a42e786dd29194c061c580e922114bf69cb868328394b8e074910ca5c34bc4a09471b89821c6a0b0c06302c14ace38893cca457016499151d38a1e506a8e8c22f2721473e0e892e2a3871c449e249b18e221cd24d2c7112785266e38a944c93330164a38431988ae0c624cbc231267d265642992b28bff13042ff498b8a1652822cec3ab0b39261602c94808d6f018435b496f898250aa4b4c06528fd259e032899692cb08a49ba49638ce24bf211dc229047508e61148238847f08a411f41dd839a0772266c4b90999133e25c84ce89ab12e426a494587be4b820fac1cf03e90966115825889ef12ec27b425d8456097212dc22b04b513e625d84f8925b14544cc48cf925a233a490c969124124964b48944914f249445348b7924a22da005c967001524f64b3893c9287262c4a148bd931622f2484c99b1211247e4d2891e914b2694452495d93622572486c9b1121925864c289948d7b25bc35e463592c218d24afc9630c6925764ae86349243259431a491f92be18d2212c9210849247648f8424914b2474212400b914a002a453c8a7001546f60e8948aa36f017ca3b50ff8cd643fa8d6c06528a10f3628683cc84e308c413851a3845e48aa11ec6eb04792e4e4278b92a34301949eb5095807642528b4c4c1269144d62409300a21713049ab503389824dda18ec06f063923360e888cc8223075408847ed90a21fb215dc233057521d6427887490f3213c43c487b909e21ea0f3c1d103cd07a60e881e883df07440f74251845e0942275c4c109d513c626084f08eb7214c3ad4365846a0d922e6c4c50b9907f60e981fc8407074c10141fb83a607ea276c4c109d913a626084e89e171a3ca4d40c1909e0302784c4c126a12f7e8d091bb0e22523a48cc05f00ca440a2ffc56f09d913be49e896712f21cd21c5c4ef20660e2c39680950a5513be48c868909dd13ce38784bb286613ca277c5f7206645a48e185ff00be442c03291a307161c3c25d850b09e624f44b389790ad24e4c4c886dd237a473c2608047064613bca1e899d8b82181a48cc919206645a403493f322d2470c2ff806523460f3c8e983c3236e24641c5850b0bf206d45ef493782d200a248cd033010a40cc1c591c30bfe01948d19169037a46dc0dc91350e1e142ca5b91bd008e13040c88f091e1609f48d68499133a261448c83ed06f2474438084ed09de14dc33685df0ca61a2449b499da38617fc03291a322d20e2c285805f22161c3c25d893b12ee13cc4c885f9239e474c191943c926f40cc8b481bd236e12648e185ff00ca468c1c5850b037244d40c8805f22161c3c25d868f0b26473c4c8897112ee26744c28937123213cc1f583ed0bf20e941bc91d323a21ca4a2c549986ce2372a47c515296d518e0de8848a8b31f84416425f8e2208ac451825e87130e242225169a2d217fc03191c285f314fc32942f385e610ac17c54418c76166a9fbc7990fa94bce08981c4a4930184115949924924bca4ccc03d1331256600f80b68bff17fc4ac948ea39b011c2954959a0664fdc8b4838b0bfe06447848043020e256436e86e10dbe1b8c8e891cd237a17a4260814909e24d5c2bd92e292b34fdc8b48107206601a41c591c30a1625642ff819126cd50de31b941d8c76165a9b3c70f283a4d9c2b453f78716470c28589590bfe068c473947f295246da8eac6fd28c5239e115870f097615a44b8899d11ce24dca20825e92b3468c9fb94590bfd23be1b3814c9187249447745ff91860e2c8e1870f097640cc2858959037e06e48db91690bf613dc49e896711da17fc4b691a28bff40cc4618959238606e48b485fb0716142c38784bb09ee24dc4ce89550c561a748ea893d12ce25e40df91b7286e17fc8d6543784fa40ca2ffc38b0a161264a5085ff23a220bc8e949598716470c285870f097625648b485fb09ee24f44b38979286d52b6205814ca95718e43034959a3860e2c28589592066230c3878069020e50744ce89710e69507611584bb11ce24dca0e825ea8df0cc414e541d89ee34b61d285f70315256681991a30502470c46191b712b245a41c5870f0976142c2fd84f7127a259c4bc823128de26449c98569004e473c8de941d0e4e34b48e94959a386041c4ac893d12ce25e4a37c38b0a161c3c9c98569294250ec4c891bd0dba47448e691cf0982)))) (q (q (ReplayFast.packedGroup 6 0x140c026927aaa5303ec9505527820606c484141618206420c27d85090a060582a92c5070e61510e2a184f528861342988d31109a1548e01b82c52751548601e8375047d54762fb84f8aa3701841d49420aa33019438886e30a024392a88d3530d61466e01f8501233608faa84c6370c15541e0b68110a3374d3c4b985689a5b1704a054ca38c821a9a0f9c03f0de2547c1ba8935115208fa081c1f3245e4a34a8391d7020600ac0238043008249ec8b190eb09fe175c16295148207040c94695072a224aa40f9922f194613ec28284ff254249ec37b85ff01e643aa651c103251a541ca8892a923ae07cc9178ca30dba1bc4377927b255a149ca8d92dd050a458c8fe803b1a5a546411c4d2d858a43ac2ff919a9947544495491d72a3a328c696927b020e00fc8b1951f126a22a411f83752a115476a8892a923ae07cc91783672a3a06440dc81bd22c6494c01d8499178a08faa8fc5d709a554760348087050a149c8fe927b007e08fca8cd4d711b534b6034951f11d224e4651927b007e547449a88a9047e546414291fd00ca1c748d68d2d09ed54660dc81bd2a31328e0f9922f0a4e1bdc07f80f319464a82a8fc06912a64d3ca8e927b0a4e546c043823f037200ec8b1551d807e134c2e785d722c606e40a6551b80d2149c043829903725466929837522c554468eb870f0a161b94a8c951124a61ccc4b9897112a64d3c9d5939522c606e408388ef24f6546c1b38377029a17a4956551b847e000427a551983e648bc01580470086010493d916321d6175c16294ccaa230a0439a91fcaa0f4a3414892a90e6a09dc8fe47358a161cd2a66c5152a29466e07f92a0a14b0dd49ca8bc5a6d20fb20b2d35f07d9040e081912f03e6039c9174161a54249ec37b85fe82075444875919b0206475c0b084fb02ca47f414292a90dca4a3403185fb0e1e533427b4165810a13ec94682530206475c38e8bc529ae0a644b89501255105868cd951121d6019c02080870322059492982810532103c0df91fd2552458c3888105251a183428585fb1b46084c0b0496d8bf6141427b416580ce0104043919b0206475c0b2891526be4b644bb950712da4aa414291fd235a4a324b6c3dd23ae019c0f98feb0e5a1b9414e90a529f625b4955550780ce0e941d491fd050a53ec95492ab0dca25b6385872e82cb05941d2896d07524aa414291fc92db0f740c891d700ce01040f9922f0e5a1b9414e94fb25561c2c3978973269e4e548b1849907da0ddc95692dd2a0e49ea0b2c1f32a2e48ba081c08b00ce0a3413b829124a647f495481a300c21c444b683a911d64b641d18971272649ec9ae810302ca17ec946551789322f7aa8ac6f127524c6c269551183e603cc917550f9d3a2592a84c29924a5541621982f4a7fb4ff443241f383e65412a81d4870bf64d969b2893a994717fc87541f383e6458c14b829305124aa492991d70e221b949ca82e3a69e25cc39741f380860b8c89781f3233601a40dc8107251a017c04384fb052e09f414492a923fa475c3729366978b054c30685fb23fa494c1eb81a307522f120f9d511251a17ec0a9860d05c644bc0f9819d0a16328ca3f80851715328ea3f8ca2a99f1a449c142e3852e4aa4171927b2a120b8ca67927a85c70a5c954950f04fa47f417184fb251a5364a8142e3808e0a248eb829725520b8c87580370dca0a4c929827d23fa019c043951522c64b740dc92ad23360ddc030823f25b625b2a8ac29324a60a5c954828923ae543c9ca934f12e6540c285928caa2722fc47054cfa99e544614b92a8aa1f1c44a8254cf84fa47f4a67928caa1b0ea4a6342e385c64a8413e828923fa475c28d86e50e221cc44b894d72519542e09a8463299719c495b42e38116019c2c792ab0e160104a65828923ae541c93d84c10bfe15bc3639419224a13ac01482e30ac1541ea8395098a024a32a83c03f0dca1cc44b98953269e13449d48543057a5062a65c4fb0a4a4a3493d94cb29ae541613e91fca9971b8ca6555038512475ca80c6e50e6523be01f84d3047e173c477458780b252c22c0c5810c76161a498c5fb0e320eb449854ff8e3a0194182942a899f00f426754fda73214dc31b8594a9f70c8ca7cc727267953de014817b01ad51dea3b943297bf068c1f5491992322f7c1c554bfa97e4eba5efc27d17bd521e0319486a9eb0fe425654f388fe12baa78c1ed123953be1ac8398a9db0ae436d54eb822200a2a74c6470ca2165aa73c6f3293953962f484f0a9c71b243b954e1890612caa6fd15d175944162419104a9bb153c9ce44cf8bae133aa6dc48b088952fe9a2893aa977511c2fc94bea13f50dc84f548380c225b2924c3930bd54436a41892ca2070ed42fe9248923324643a79102a213199c2f65103923252ec881910d221213ec39a54d992e2535e9d591a0a9ab13ec35854d38d264b2a39ad1a127561cd2a68c95312e61ac2a67d1a10dc653369d594cb92e215a2a64c9790d61531e371825ea98b1b843995433807250caa61c6ed09a5530602394a98dee13b2a45c45f256d43de24181fa923352ec884891921ee17eca4594a8a97f24ec9a2862aa97b0d6c088548b8716522ca5dc0e9071552e61af8110a96f19c40f454b58bda19242bf51c78bf617f48e354a987161a6c97e8dd28e6f13b427587010bdd1cd64b886b18e6e) (q (ReplayFast.packedGroup 6 0xcb640e868b10f10ca619684330651585e09b91bca87f118ca1f5615910e20745c95613903a3c2a973c2a905a5325648e8b85192a4b9cae156118b66369ab07c26107ad583644696078f2e581a973cb85123a32549ff85b325cd582e09b85ecac1305dc0e45607891e21eaae3c66b25d54d2644195b4992b081c1098c3c980b2264ae3491da6922e1464a840f123a57f4678491d881e2474afe8c04abff0aa419a8318980b301410a8dd6a5d304d40e54c05881e30146af845b040e4ba4628491dabfe225caff844f081e073c25a8331069e0d0c6988207018e11e41548c5108be07ac33595f32042373c95b8ddb1b1a044c33f83551236109448e890511b224040fa830d07521fdc1bf55ff842a57fab02c40f2bf9580e09396018b920442affc40f1bae57f61a7933ea617120498555fb912e557aafcc48108be57de20995f6abbf104caef55f7912e12c2afac33127e556fe33f847d101a56faaf9c66b112257b2af8c45b080a12c2af7c47d0cfe21a2af6c6850d51557629f934aa87f04d40f3445588aa55743fb88cf135a5762365c6cb287d57ae222835305525152af4c3c300e24ceaadfc15f10d64b140fa4c95970a083464a53d78902329e20384b0992b2f8c5c28215112a2e14106820717c257a45b74c05869e4f5a5c2cca72b7e325444a95bf192a30145c28ca72bbb104caee4c05994e56fc64a8223194a226410c8c052bd319ac85455e78cce42a2af2c6672abd578e08981e6abc3098419355df88be12c2aeec34f0969576e2408347096556fe10d82272b7d57663b0866110b9575e34288890d514e163309384abab19acad255d38a6e15f2ae8c3550fee56aaae7c74b05491af613688e48017002c35e55cd8eda1d9c36d55bf994a301433595a5194d4d26adf93492b9a089c65255cda692329cae4c8932b8f16cc1ed55bfa692571c60295bf043a3292a7ac47f29e956fe9a495c7180a325410c8b852b7e4fce20993f2ab7f4d24adf8c94ab8f4d2464a95c7170a57243358223194955ee44a957aab97114c3fb8858ab934d24ae38b850446329444b90a9194d571e2098349096a225465355c584820d6c1cc55bf869a329aa33c34d28cd4d269a482132b5e56fcae1c66b2b0257064498da6ab7f081c61e55bd84820e62addc6fd2919253e4788858915b22b44a755b984ce0f42adbc41517c14ba633592e8ab6b1284976885a9227244c1dd55b3aaaa155aad8c3bb27f34fe443355af842a3692ad6c66b119a4adc02480a9024e00a2ad5c45326122162ad4c70109d9569e33592b6ab4b1a0cad1c5b30d4d56864d78868ab3f1714088559d8cd65602acdc40f2b3301e40e45597826a0e72acac2410735559e22e833f2acd56362e08608a69356349a482151bae564e1a69591912a563e20984b4ab1b4d2444b958b88260d2425a5589827a0e72ac3c06f0051561603c82a4a9f71734a7d554d8d865532ac1c66b112e560634186a8a69308349a48be2aaef19acabb5349841a4d22abfc89509654d261a6849508224d22abec41127ad55ee20384b4aaf3121444584b2aaef226485455758d0e4b7aab9c47f07f612c2984d30906fd55c61d0956f88720bc2ab6c4ad08660bc2ab5c143256d55a69818858937324844dc5567890212caab2c80d10cd558e44b9558aac30d5448d555f8d021aa2aaec44f0cb60294aadc11f03b9556633386a8aaaf07744a188caaaab24944d555539352250c2ae5551856a1dcaaa7c051283955363688772aa97098419255498cd625faaa3c66b0945408623f83f90961018eaa3954900ca018c8105549aa8e40f40309026aa8f015c02c805b22e54f0602c850d0e3a01dc9e084f6aa8b1bc4a914873837221ca9b4d52d06ee4da2a94c03f2a5a4c6c30754fb8092053c0e881e10ca54b3603692cca25f1c7412e410982120d92841c06f29f5058622782a92a81040e0819083225e05842c79528aa871a349c155418e220164a2c94212a7f0d54239953d861e240448e553b8e225402a9cc68510f154de0d5944aa987176ca6155358066474aa64c7110e65515648d88f305a550e601785172a3d4ab61ba823882ab1c140aa48ef8de223ba955c68d25951f963f28364a5530124a2a52a1809a13aa946c6e52a4549ee382805309e11d663ac82baa25f49ec8975163806601da875c3d929913a76372870b1d3a548a44fc107071e05320b0c16121d6040c076908282ab014ca464099897608a402b802d12e625c44bc934f27560f644b284f700ee055404c889e82c305849548103210614848b15253a4a608fa8b1d163251949ee08180e1210548be1859458a3a3474405b51638206420c02d92ab02c24aa43859163009a50e493d5163a556040c841805b02c24aa438584f5245e4a84081908300b624fc49e88b712f2458c8ebc1b300ed458e0b092a90206420c0188033005e475c93d91630e0a15bc27885e913164ab2917c10301f6420a872c70b21c90586081908302c203e491755338dee148c2ff52dd80a24b722ffc04d0bfd54c64a1895ea85f1c5ca17552d86ee54b20b0c1032106058407690eaaa5f1bc4268552d8dde08fa29cc5390eb5549e1ac83d4aa2708fc9b4d36907d1494ea898122a3fb175ca8a4161852a494ca93827f23fa040c84180590516475c018928d02c2512aa95d4d7115d0586081908302c2) (ReplayFast.packedGroup 6 0x1f7436d86f50e8639e41cd837719a120a638a8e668f07038c72547139cbe394c1148013002a10b421d80510dee39341cc86db06ea1f745368cbb12d61c4c3c18e7d1052334a534c70b0a421cc2183c42d087e0bd4052889d14363a2c53481d103a629ec72583071822081c6354a698c7e194405280470b0a10b421f82f5113a286c74581d703a629a411e88df1216513c06e80d71d2129a602381d703a63c042aa8cbd060e035c7434a1b9d163c543758e77047a238c4998a1b008e03bc71c498983a2262250dce77005619440e8863f0b0a3e7c2aa8c1909aa03bc71c804313ff01fc761811917312276052842d087e0bd432881d503a218fc0eb935d009e161444e8f9f1cee3b0c2aa82c91313076c60c489d8c7e19440eb81d526ba1614052842d087e0bd4027804503ae07549ae802b048e22744c480ef1c49262616481d10aaa1ba4a278cbd1832332c4c083051266134426a811f1d4e383413c85191d7522763a9804503ae07549ae8e631c0a1ba444e8e5704f239bc3859632913b0c1438b805913120972052c42d087e0bd432881d5086a18fc0eb889d143608bc11b935d13fe00a42c28a69014a0b24a358e771cc6399c72b8a6b064e0c147378aa305221d347028503152d029631f86510b0a10fc0e884351ce63f8cb2083271e6e0c1454c80a5140d29a6216843f05ea286c0eb81d5045e00a4362825103a210d40e98a3714064b041048a7294372274216843f05ea0754323843503ae286c5348e8b2c863cec1938231005213049bb963f2c5e39dc54691c31cde1f24740887b1522218442a8e7d106239e2b17c1d12c5d4dde74581d1140602847394f3b94f63a6e32886470b3d3a2e74d96351ce529a650d889d085a10fc17a865103aa10d431f81d70b0a13040148231064e29ec7458a691d3659147394e9b858a0b247884e8b9d160c1c1818f3a9d171944323863f0c9a3a2c1828e9a94f7075c0e980d694372274216843f05ea19440ea84350c7e075c0e98f611cb63d9477d8a1b05961614260802904620c9c7908a690616035c747489d885a10fc17a865103aa18fc0eb889d1ec2396c4ff8efb0596286c2c18585098200a41188f21047a3d4c46d871d00ca4b6412e81d31466163c0638e8e94373bec16581d503ae590c2a985551eb23d3c260802904621b1c27685250a460a7a4ffce5b1ec210b421f82f50ca207540e8863f03ae08bc9ae80290b0a3d3c2aa8a7b013e286a44ec42d087e0bd432881d5086a18fc0eb963b2c7a227419289ff26ba1614b238e571c96398c733805d26ee14042818e6f05223812b23c2c92c8e29a24ffc435085a10fc17a963b113a0c94b1e865103aa18fc0eb9645059227fc534802909821614b23d6430aaa3ca41818e90ac8b395c7258e5306060b1c53449ff885a10fc17a963d059259144ff85ad151127fe0e882c913fe0284b215645a9d22276b1e842d087e0bd4b1d86510c7e163c2c1858f03aa075cb2282c92c8658fc2a984c126ba3cc47d4802907161c7403286c7047a13b446d84fb113959162c781d503ae074cb238e53058e590cb1f84c10052591454456478b1e07540eb81d3045e4d74014963f165a59163cc80d6ac8707540eb8a7914f600a2b1fd63f0aa6153c731563f9cd615547c9563d885a10fc17a81d503ae58f40148e73045e3c4416281d113fe58fc0508a78ac7f39cc328863f0b06163c06e8e98ac7b10b421f82f52c763cdc73986510c7e13042c28f9b1f6200e438e80652c7a3c4416286f114f64ea42a888db1f8a4b64a24858f1d3158f6b1e8fd7052258fab1ecf371f62019438e84c11f361404b1e893d09e958f6032871d03ae074c476947104ba3a6417d80d6ac7719440ea863f03ae08c401484c10b0a58ec739963d1e22590613b963f81de38d2b1ec1d1058a58dab1dc63f0ca213042c2946b058e1bac53d963b1cc6399c01f963d1cde1c3c280950eac7b18fc32884c10b0a0b1c53d963b1cc6153cb1e8e6aac770b1c26080370aaa154c7c9963b1f2e58f63da8a8cac770b1c2608f8f0dd61c3cb1cc2e312c951ae26081d128d60b24b1bca7b2c5f0284501546b83aa07447318e671ca61ba413a827704f2397c7028e6f0066146402d870f0e6225cc4bc895307b2134c03b85cf032206ac0a48e4ca38710b421f82f51ce61cb472d8e770faa51ac535ce771ce61b7c216843f05ea396c0ea843503ae395c193830514d20b1c729935d1cc6399c0328501238529a60ea81d714d629a4014546b8e161b7c0ea81d7046200a42608e631cce14043988971275651acb179635858e394aa35c1d703aa4d74731870b1cce140413b946b1c0958ce0eb81d526ba398c0158045009e381472685190e6225e41ec9631035609d472f563180ee016c733562f9cce14042d88a76a6cb17e49b29446aaa7089caa947658eca1dac36d562d898a1822b15c6fd0df617aa049c66f0126022c329842f094558a60be81810051589e1cb961aac4b0adc195418389121a340c193828ceb19d433b8dbeac4712240b881faac431a340b981fcac3f1a340b99382883302ac01442d5816207ba168c2d508320b42ad7c5ad101d554e10e82151805517610e8a0ca5771ebca2e4c95a5761cc25c2c6612aa6576248ec91d170a325410995aea5cf112c19992e6ac3b1b44402561b8e060942b0cc6890b3d))) (q (ReplayFast.packedGroup 6 0x148473e83071c0a38e470a870b0dca0b8c9464e7d91ce07540eb935d1cf3148471285011c5133d637e8cf49ca30c8c77b4cd38ca2191c2ca48e7860e07540eb88e71ca23814712935d19a63852728c3071ca203bc7314e51860e07540e881d726ba03bc72986e500621ac44b98979269e0f6411f963106ce06440d081ad1ca2393473bc05111b933d62b692ba99a75444946497d81da25f2473c8e7060d277e02d84f691cf43ac4ef88e729a200cc371892d09a6183c2e78cd301da397a669c0ef03a2393473c8393029606440dd807700ae3942665c1d503a2013c0a449df91ce381471089df0e161c343888e391c8238641e290831329277e01c86e303aa0744399948f12e638344a9934f09a6183caa285cf1c7a38541c9804f029d239e37181d503a2277c399948f12e625e44a9934f07b2239c7028e0d00725514269860f1c2a173c71e804f197b0e5c0a749df8e1e1ac44bc83d91c52239e01981b701da58c23c2c755279d0c1e72d8785060e239c4ef8c19845e08c414e49df91ce30647a5842d086a12b44ef4c19860e3d7405289890a2a32f466549df836a07540eb808513be020c01449df83a2074c4e089c70412275a4e4c4c10a5d239e20a81d503a6239c0c38185078e19348ad48e783aa075c76a8c1913921304473802904623c824e4c1d50c7e19340eb8f4f13923aac2f685d7032e278c4ef8028939307540e8863f0c9a0524924814691cf3b5403083071eba029460c8ccb1cb610fc0ea842d03a2075c260935d00520bbc77d86e51392239c7a949c99392027c4de4ccb89f6145428d8cbf9e9e3d6465dc6fd14d530661838f5d1cb632ec7908c190a42145470e8cbd808e3d3a60cc711164e396c399897312a630643c24cbb85021e1260cc04700863d3c4968eaa964f1b8c3728f4f00a63bea54bc70d0e6529ae2b684ec8aa3144ca3b43079cb6029432881d50c7e075c1838a97005213047a78a6b1eb215fc2a886d30de62c9c3df8772964f3d64323863f1ee61a9434c8b2694d7396c0eb81d5060e2a5c01484c11e9e00e47a986d3014a1bcc21f842d0f8213fc53582ef1df61ddc378854309a224bc49a93ab116e306470e83cd17323db441c8f4a9833074c294891c9733016c54c4a6b9ea613047a7803909fe09e414782911e423d2c70e806514d62a660db8076952f0294117842d087e0bbc36a86f30e961dd2535c517116222bc4a993ab28a60f347b488311ed929a6364877a860f0c1c7a7802b014a1bcc21f842d14d21eac3aa8a6b1c3a011402182ef1df63aac3bb86f10bae150c26a893511520a64a908f4a94d329a470e8a6b81da396a534c3071e9e396c21f842d0c7e1934022804305de3aac2f685d7050a3d9421f81d1086a3c841938a7b1d1e0c2c65f809f18490c1e0528e5b087e10b402982ef060d2606476893d09f10c1e4c0830693ff17e49e04981808e387429180f11eb10c1e0238e1d060e1e0e3e0856d0d810c1e7ac851d1311029605283071cb61e0c7a780470f091e0e1838e5b1ec202943c182cb1df601143c2c0ed1c391e0e31f8651098e16141838e5b1ec21554052842d087e0bd43c1804f0f0a091c66547859d56074460c84c70f091e0e31f8651098e16141838e5b1ec21554052802b085a10fc17a87831c3a3bec2aa86e9047a238c499851709a11e0e0e88c190086076c7554307814a00ac216843f05ea194431f83071ce61e0c2c28f9b130238d402280431d163c4475f89ff01ee3f142948fd70bae53324ffcfb101ba3a644ff8fc50aa213f467649ff887e074421a8a7b0b1e0c9c4ff8a1b982e028467649ff8a020a147eb498983a624724c0c30701de39ca3c1ce73008e03b471a4307814a10b421f82f5060e1e0c4ff80830c7e011c02186510b0a26041648a690aaa262450d8eb494d3011c53480f71f2529a62c780dd1d21286e328863f098e13fc2c28cec93ff02941838783085a10fc17a8981130e163c4cac0dd1c11261e07b8e2c930300ac328863f1c0a011c02280430b0a398c7458e53130239bc4c3963f1c9a398c31f864d0bda175c67a49879c9a398c31f864d0a521ed473385ed09fe175c6e749818dd225949a789731cce14042b4497d81fa39aa3c1c0ef060e1e0c07e858f1cd52276286851d1f5120a624d8ce88f0b18fc326811f0bda33d23a1c7f7023e3b1a389c98112661342183c307014a00ac38988290e860b1c37593a911b6260c3c28e39008e3e7a3c2c2fb0ea61e1438a8e29008e3e3a414c42d087e0bd417d86510c7e131c2c28829113a1d4c4c38e05289e25f44c194791c51261e02280f31ca5227671c80451e2920a6374802b03a20b1c9d488db11be238c4c1890b126620a473b8e390aaa010c60c89ff09a920a63a98785289e20a23a1c74300a6011c70a47439c4a01147804713860e029401587431d161c4c37593a911b6260c17d80ef1cee1d4c41487848e870c1c17d81d503ae4d740778e770e861d4c733871500b61e1427a893d130d1d0e73185031ccd1c4e0778e52860f1c4c18381d703a603743a180d71c111d0e0778713860e10b421f82f5014a227450d8e8b0c7e191c328864d132a00ac7298e050dd64ea446d92d90e26395c02c942e8e271d4c72986eb00564ea49a7897311b608a40098015085a10ec5348e6f0e460a0c99e8e5f0e26398c25c882912d6) (q (ReplayFast.packedGroup 6 0x1e0e0528073013214bc0708e9900da1e0c7d8805b014a13ec13f8f370e3a394a3c1c313014a037c7e2843f085a074417880830b5202f2189c313008a38d402580ed1ce50c4e04c8f9b014a13ec06f8fc506263f5c2948e351f6200cc02d828f1f0209e40db80772a563cda189c22f01323e6c05281d50c8e18fc32681d7062638d47d88a131fce17ac2ea8cbd199601ec0dc80291dd258b43c14cbd81323e6c7d8870f1979284e05283131c6a3ec438780991f36284c65ed48f1d7d284e0ea81d1072e02140a3431381da029406f8fc503a2075c73985a90171026606f8fc50132392c739409981be3f1405285251c6a0c4c75f81ad01323c440eb81d526ba00b47d8805b0a463f5c38784fb03a601dc45792d92756277ca4385f71dd201b40388e991e6e51c48d68f61074a0a1c0e5818886270264788805301be3f1405285251c6a00b47d8805b0a463f5c27d81d503a20c4c03b83d912f2262c7f385e919790c4e02980df1f8a02942928e3503aa07440c881b7028e0e3c7c0409981be3f1405285251c6a00b41898ebf00a2037c7e280a50a4a38d401683131d7e148c7eb86e51f621c3c27d81d114263f9c4c589730132474c9a78ee90322526411f4a1386263afc06f8fc5014a149471a85231fae1b947d881d503a217a40a4819123a50c4e06f8fc5014a149471a85231fae1b947d881ad23a50296052898906263a640338a1294d71bbc1bd925286270c4c7cd80df1f8a392c06d8e72942738147d8431383a6247427f8fb0814b29ac7eb8e4d1ce602945098f9b0626036c74c431383ae074c06b8fb106261c3c2808f3700ca394a509ce4d1ce629ac7eb843f03aa10b40e881d709824d7417b8e5700523ec42858a13013e29d2729c1d703a6394a72bc1d714d63f5c0238e351c9a029473981d31f621c3c287805b01b23a64729c0d705f60c4c27a93751e6d39367d88a6b1fae074c726891c9c9701347254e4d81be3f1428785011c6a3e6c0208e4b8ade4442535cfb103a624745358e058a1a38d2687d4612a5d29ae21f842d03a2075c148829701060bc402080b681bf194432385a101be165a4cacfe710623faa06fc5a101be3d844ca806701f638d24cac6510c8e075c0e98a6b01ad037e4ca80df1ce6168421f842d06620bc453dc65103a218fc0eb80bd016e01342be499581be39cc2d0865103aa18fc0eb804b132a168432886470b2e037c739804b03a2075c53d8f6105be02da53dc06701fa38d24cad35d0afa444206fc0df01e238d206fc0df1d32168432880970c8e019c4ca80a514d70c6c2ca47178e2e15424cac1d703a6019c06b49878cca116442d497d903a181a183c1a10bf64f02114c0830452396c07680db1c3a019c747422981f203cc0738e0500ce392a041c2290106021421681d1086a074c18384ad16cd0c1e1148083010a07440e9841116cd020e18380f3060e074c48e808314f6261a041c0a50452020c3f8843f086a26544be8326932b029411480830fe210fc21a858f064a25f6142897c930f039c725497d9cc639bc2808e6692d725f428a896a92fb3e3c2858f9692d713fc7d6482989362b623f8c6fd008e149453547838bf62cca041c2290f06020c3f882851f811fc61148783046220a40418f930dc639ac18382770716548c9a789731f5203de280870f28a1020e18380f704521e0c11888291cc6074c142828104ee39bc72f8e530a261fc4041891c8fe300fc371851303aa0744733870f2a4a25cc4a9934f09a608fc9ca85cf06ce053c72647838f061fc418380f71ccd20a60ea81d70982011c0144783885a10fc41482ef0fe20c1c05280f70ca2191c72b8e5312d639bc3c1859492d7141ca6c953a91cf1b543bd48298ca2191c2cb81d703aa4d74328863f0afe08a405281d703aa08bc02280290da61bfc328864703a6035c2ca87990ee51fc673580f3060d1e0e37987550f561dd23a8c2ef0d811d0e0d58375176908a61148307130e0c1c4be822991ce39e411487431d3508a6216843f04520bbc3a1843504f21c561938a7a8bb700b40198e6284530294183878301f21d0c7028307087e10d4114832714f62652114c3070e86029437987c11c0a1b043ba875103ae075436a86d3005208a41418e05060e09e470a82c5107620a2114ce251c72176c2a18e290e2a09e471e86ed007212e470a82292a46236c471896b12661fc426a45db9c4a38f43768e39087e10b421a863f0876193470c8327060a29ec704805d1a1e013c1478e0d0be60e742ed8e209a1f386470a952325b650ba2edc5db06f2343a73ec3f5073920a6710842d086a391c25788288e8702943aa87af0e8639f437987749cfb239c73cc3071cde03bc7184ab1809e589a3a1c43f085a0bbc3a18e7903ae07549ae81d30a5e24723a1c71f014a1d543d7842d087e0bbc73c8647086a2ac43a1887904f239f23a1c64d0e3e075c0ea842d087e0bbc9ae80a50dfe08bc3aa863f087620ec2f587ed0db6005441d843f0e8539f621f84350f52163c1924ab1885a10fc1778e7903ae07549ae822f0c7e193441885eb048600a43a1d2f503aa07440a7874f16162ac43a18a169cf3075c0ea935d19ea38a427f8e2499eb145c2868f8e91cf029421f81d5085a075c4738e7d1d0239e49ae82ef19e93a2e2a1877a9d03239c1838521130f261c7024e7d91ce) (ReplayFast.packedGroup 6 0x526c2bf4e6388ca56b272fc48906b205c41f9881f07a9395e3cb88870181394633485ab0d49393634388990d55392e243954a9c831a4c24888789c7b05c424483d09c731e540604e35a5962472716c439085209041784e21864e0cac045958690eb118443a4e1d88c2102c1208875aade565240dc7a1103621d270cc81d108d385640e88749c2301bca024e0d80a21794add4e098f361b6a687c5ad2821334e3a587d2964f206ca34498989221a4c06088790f1e51a21dfc0330dc6474c38786e30ad200cc4b9897112a64eac269861713bd0ef61df841d077925b6138938292d3106c4af493180621b948e941238bb20dec09148ef80b25162451c953269e23ba44ec05129c91e0e33685371a591a6603481070372062a323c1d503ae399a2edc37b047d0c5e03290e48627228c12e42298b5223da075c3a904bd037e2b68772814b01b40c7409989fe51f203ec31700fa02947168e1d013203ac70440998452026406f800d06260c5c03e80df1c5201b470885fb00de386438e86470c9a182402a8e1d013218fc716850529fe25b44b48e39127e24f472088c312f21c94897896705f6388472688330d4a391c71e86991316374c3a78e3081bf0c5c03e822903a6503417d80a51c5a037c70c8e290a0a396a06fc0a51c6a334a052c31700fa08a404c81d10aea0c4c72580bd005601240258e291c4a0af47068e1509fe47f203ece6f013201f40418313222215ec05282850bb5029673781d703a201f404180b7057a0264888857b0a8639ac05284fb03a6037ca0682fb1cbe10b473140df80fa020c73780991cd6029427d91110af6343c0eb81d1016e0af42a18313164e10b444e407d80fa029611480991cde475418980df014a176e888809903ae074405b82bd0a8639ac4b58d0f1ca23c347cb842d8de2395a052ce6f01320c4c05240df9cde026418980df1312334a06fc0991cde0c4c73591d503ae074414c828503aa10b432384350c7e10ec32681d3010e064406f80290bb620ec41a85eb0736181c1e9814f0e33063c0e245db885a10d42578a1281bf10b432384350c7e176c35284af01bd176e04c81d10bb6475473581d5085a191c21a863f087619340e9883b106a17ac1cd860707a6053c0c794e9281a0bec38c8ad10f063b8476e8ed11de23b6427f94848f071e0c1d483b51f111e0e7968f291e4a3d0475385051261037e3c180de9cdf003402080829cd707440eb82ed016d39460e881d70172150c05b82bd0ca2191c31f864d03a639ac3718e571e0a0e2c387952512e22274a0694d71ca21652735c6510c8e074c7c78f010e1e1b943988971164e535ca068f2906461652731cf8f1cb63ca272fc6510c8e18fc3268f051dee396e0328e6e9caf00fc7354d0f9df63d3c01f8e72933701944cd47199e620e2c7e78f7b1dca3ea47e5871921592c9e7c980eb1d2122761c580eb1d0d1c5601f86f12751176e0e881d7016e1dbc05c431781322c9c38a831719ea32ec44e43178e2a0c5c72d8228862f19443238595062e026459382290de61d543d585db00e6074c2638d0e8bb744b47c745098de61dca18bc22901322c9c38a83170bb600c42848e5701fa0e2a72bc099164e1c5418b85db00e607440eb81d305da02fc2bd8d0f8a5a24722edc031006607440eb8cbb0bb63c042ba8e56862f1c5404c82290626334c114850901322c9c37986470eaa1eac3b987750a8615d4176831711ee38d407e8f311a1e397a71ac1d703a60c8c03780d6862f01cc07e83169313006c00e86f3087e10d43aa87ab0e3e1b6c73187a91312163c71a4e638c8e10d421d864d102a21e441d87ec931319443238e630f51142604c89890a1139ce04c81d103ae02e405b8543057a0bb477d86f11cd7134498d93a8997f230c8d64989931201cc2968cbf0451398e0698596997f026438a8e629313026438a83130451142638a8f530a12262265dc5231975142627d85030a1232fa38ac00d0106013407c8f4f0a2e03e47a9800d0106012407c8eab00963bec0268f4f00560264593805b116a3d2c1418e6b1e423d9438a899b1d1d22d670281ab116a238a737c71d28551c5621f84350e2939ae37987550f561dcc05987749c0b1bc4a904b27964e14845938229013213ec8ea8e049ccf08bc0258028964f2c9c07c8f5c9cc715ec8884e5b86260262593c22901f23d4c02d809903a2075c72d809903a2075c59380b9062602dc2a1857b1eb20af41768f4f273a3bec49a88a912c92c9e38781d100963bec731804d1e9e2c9c38794429cc702f415e8965275a13d272fc5750af63e4a72dc02b006600c47a78efb0af6395e17680be9ca71b8c2684e4d8eaa21b43d687a89c6b098c1924e058a2e3e5a665c56d1e11082e0bc81c48413082c1048217144d082e508820b15e9284e0e881d3142532f652389fd043e296a509c995148e086c4fe4995840e084c508478383a2074caa943138aea444206fc1d103a6288c1038a56814b1944323939e8133029406f8fc50f0638d47d885291fae02647cd83131e221bc427d949f014a037c7e287831c6a3ec42948fd701323e6c1898f110de200fc27d81d503a2134ca8f85cf1d7e010c0a7836723351e0e7d8805b01323e6c1898f11007e029427d87831dd2068403b80a500e602642978fb11f3613ec45888af12a64eaca2983cd1329))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8416856c99e0210c4af856c7853a0a94035933cad8b0aa4b5a455d85a6515447c8633124a1572b61c337066a339aaecc25307a5095e3a382a084ab04e4aec400b84ae0954005418580da0612432c473135e2434432891a826304c41ce488f890a223aa29c2a9059921ee347887b0f361e84a2956c1911657c2b5fc74910995af63bf951ead77120c96556b98cda15f2b5bc8010ffa3d82b5ac4571d8e08047b456b38d2256bab58c47308f63672b57c69125bd5ab624294e8ad570cd468356a98e961f6a95fc483257d5a9e2d89632911f223ca7454cd81520b9ca668028a1cb43949c156a585620cf417856a3a81a003489256a182de51fa35ec1750d795a7e278927b009a0bbab4ec48309615a6e39387a8ad33190cb4bc0a926955a569f6947ead2716b43eb56918b8e205c3fe87ecad1f5734a1586daad1b1ca4425568b818220dc7eb4197832e407ab44c6912d0f4e0c03692caad0b118409f80af03cd5a0e4d089af1ce55a06088967f8c824e0ab3ed3ed03f559ee31b863b0b3d59e629b859eacef01a40c256758d121652b39c43905dd59c6020808694f71a2453d566f801e035ab36c5cd0ca53826347881b1c1221ea1c2c385088959ae2d18da4ac631a449c19631259559a6230824d027e0e62b33c74f05415996034818a877b24441de5663890a12c2b30c24f10e9597e008818aacbb09bc193565b854a0a740359404a9f301aca7c565980860e7aadcc17f2b714eb624793acacaf207c72056558baa48fa99bc3410562123499b5653815e0bba64ac7952a3d202e404880b19295946a098608ac9f470c5fd564d910e53a2b24d6490315592e9e987f8932f1a4c2488996ac930d6c0838398ac8f10e41d05645889a2162b21c79510f95906061825306514cde3cc9336aa5723e42d1952aac7f10c41ad94d9a7da4b2a432d4d910c958f62d88532ac7705cc0e2413d900604f41cf56358e4a20b2b19c7490a614eb63d1879d275958c60b493ecac5f2004124839e931303043c48988ac4f0ae4a154a7b94f61822af4c24707315766123839eab9710cc17b54e98f2a53a2addc139073156b63b782f0ab2f019c03681c2ab2b1ff4780412582ee1832090c5a30992156a001c12500060482ac3c7990b5a1f62ab7c6910f320354ad7556b846a50a2ab2c1731d69552e3b79124aa8b04d4ade553b90a60ad4222552f88c2093c400839aaa571324492855a926f05bc49b4f898eba3e22a92ccb5018e3502996c0b5265954861278801073d547e44388faaa2b1d2c3e8551182d2567a9f6c0d127d953b63a5834b04820a72a74c68f10f553962e090aaa9b3108c18483b8a95f034ca5752ef83aa0d6c97754d3861a108c1e05469819e51a2a68c24d02720e7a16ac13f05a9533614e806b0549531ea06800d2811530e904920f10aa482aa60c69325bd527e096813f0051526e33690aca93311b42378c82a8f358a49c14997932e01bca695477866e3502a35c2a708894aee120839e887f10e4215843f257551a60648028a8c3130c2cf5459a70621bc0c547ed86ba1fb2a29ca83150e1b6aa24cb5516b21b6aa21c6610cca31629ecc81d27b150ae29e875aa8530d6c01453ad88c24bbc97d835d0db54e767618db6a6ef19b426b8f9b0bd54dd63a487d0a65b19c40f7531b84c6033c19452db825a00a253dc6490b29194631f865114f6160a917d2b7245e128a95dd2fb29da1112956c46f08d63242929c3370672330a924c04b280d468e23691a2a45f012405d51fd88c6474625192b7009250228e1c8871c71468e2358d1aa337123c996512f898214aa7b9cf73074144b62618594a2230134278510d803e062a3f3c7e70db543960a983baa15b135c2be4feb81220aea7f3c3391a0d3f8e26b85f09faf1a4c248887c9f9f1e8c36d4e878cde3a1a7b4c7611ed13f2e443818c8a730ad429c4f0b903e3c2a7e2c465016a0bd27e0c79706821f4a7d8c48908893ea60f692e69f3f0d2c1208e2d07313b0e2318ec29f3719242be4f97827a17c27c9c24905493e261a58e1c9f030d143c687d29ef71b6c40c826f07a53dce21c82f69edb1d3c42648199032208c36d4f6981460b4a7b2c11306a60e727b0c78b0f221b6a7a9c40d0e920d2c7a94f5d88c64ada7acc5b10fb13d4e0428f4f84820a923c6c78d0f261b6a7a5c05323a10efe28083be824700ec09143178a0e0c5a7a0c7112875024e0e880929e77016454c4b998a1a2e6279bc50721c93cc6378919a9e5b1c3ca924f298a2a4432792c515298d3c8628094288ef3003c3bc4e7d900639f2733c5371ccd3c56385943a9e231b8454b45db8dde176a786c5c12c153c0623195969def1184aca45878a42161a778c03b25593ba602c922e9dcb00fca8a42af80ba5122116c22d055d3a6619e8e989cf319fc73c4e7388ee39ca728c6831ca1206e347881a9dc300fca974edd80ca44ba76cc65d2b953b5628b9452807b00f4a614ed1837657a2439c06910e53b1e22b95d89d8719bcab54ebf89064f324b1c1d112c53aee22f81ea9d6b1a44735489d8e022272755c52729813a9e02991a29d37120cb0f4e99891e1e8c13293069d231a1c3544e8f9e1247541774e87a56e128c04593329d0305040f74e7d86b2050c73e4e7988fa219a472c26111c939ce33d95649cdf1a1424588789cd7123406a82029ccf) (q (ReplayFast.packedGroup 6 0x101c822ce4108be5a74248869327060f1cb4392e3018207444279721088a1d6416c81e7065a4d8243dd7532f2e5e5460684b7059a095c43d5009a7424024079904484af1244b18824304ad414682880f501f6400a828d0bf01da414212bce41102a105434992df01824b8c84184912c62095c70457979446086c578425780fe095abcaca2704362bd2ba9c87b2ea60b32bc9c1bd27055e4600f801901ad1f9e97887e70ca55e2e2c7852aaee31054a78884caec730c410d8d5286370c6c1a85721821a1fa243dc87b2a7d5b26204824700fe0a6aa9fcdc1043631923f4c7e906c921eeb9082cd090a57c46b882cd2a7e5b247209721081e12d41a1869325be4b8c70884851c8220545418a872ec621eaaecc81f2bb20f540a981f4aa7f54fcb905763ac625c963a3807f04960a82a9fc40f096a0d0c1988453059a31949db8d41039a030434992e305521dfc96f80c32a7e366ab90cc6504322fe2166c2cd1bf15bb60698328aab7114432f955aad93307c1038c72a6f718e48ad42cd859a4dec6e08221082a2fe2b58c6fb100956f609a92b50b79562633881332f1551de0b59724981b51dc10d8213181951de622820719394b5e96b8e72a6f70b346e0821b0442084c6328bf9196a56246cd96b122ba4cd46f6846516b22d546e0937b28ee35049768d71026a5a14b1f95bca5db11341ef8ed925da4ec2b58d15d1a0e3f9c6e0937b06a23504b7682a92eba0c64a858de4ab130b346e08213196a0884b578bf8aa4b200cac454799906081c61450e582be5c72482c17700ce07221b5c68d28f10b36166845d069212d4259840f090615da166cd07059a117c872840f1d764c2c810969d1bda3504a92836b1b365ac465a865d055219fc4828d71287e5b24a8580970fde5bfc1004905839e0aa422b87f706aa5ad448d97791bca241446988ff0ce207d418692b707525dc2872c2cd08be5d8c2bb42cd88ae4edc6328483039a086404f866517f2103c74d95f1096a37cc6b883310686350423d82a921ca0734b9082cd03b9439623d84832d5e366c1aa880d2ef2243c34890e4a65b11949964e818cde11940578e80af1f120ca67578d88ba55caba3c1172e8d0dfe224837eaf1702c40f448e586be2392bc4cd1107be346abc3c44d10b55e160269408a6134c24bb95783902e171c3035781902e2084ae6577f8cde34b2b50d3ed2d4200a2bbec5c9022210f4329577b88ea11f46ce57798552113c45254e188be53827e2c76f1f895dde1a786aeaeeb1fdc656577388a62172472c3ff11c95dc6089837eaedf003c00f814caedb02bc0f7576b850a212a167c8f5114a0dc416757698c62216aaecc8d311ae229448083532bb20c32bb3c7e310095d9622f976389065d8620884b0adff5bfc683575f8d22074497d867112c614dc43794d8aebb366c1ef8d708167090c059575b84c20ff471e54118b1e5042bacc3ff07a55d5e122829caeab10543a582a2ad970bbc3aa86ff0ee5108e21183532d960c32a16c81d28595d4e242845d0d595d461f083baae9f11741a49578aac311ccab040b381660bba3f5c7eb0b920d92ba6c36107a50df61aa837cae971e643e954418c6e51029fdc33d04c2121c983416388ee058c406815927f55d2614e899f933e0a6a1b1c85106c61112b6ec01f002202e20b3c7f70cba046cad541638cf65b72002c167000a058a3edc7db0b1e1f4aba3c11b18b95d169828ed8ae87090c03f82a4ae830914402573f904a212ab9ed4771b815cee12180b305e55ce602080b8ae6f1afc3d452ff89064bfa2b3c349090611742b3571f82b25c72b55c80d128953c614e971f05450c6e060831b25c54aa623f83f7095d0daeb558d40859b0dd41b594f105992566024895925515c862279720ae6b013c15056b1ad62346c23b8d4286df0dbc1665733869e21fc35757318916207cb97c88b10f15cb61a7972b912a1abab94c34f07ee4cfab93c07f2c355c961af88e48eb30c7c3ac572387ee12d2b90c8c51196246c0f68368ae3f0114b0d436988460da4166571d88ee20349fd8e72ae371be417957198ffe2132b8bc72110595c56240833f095d5c4e3ff86daae23131426085eaae1f012c02483989f9f1e747e7565fae0e597c05d42d388960b4ab86c7570b3d5c2e0068148ae130e74027839aae0f005c00680baae0b008c00a80b6ab77091cadd55559ce62fd22adc55b2aaa4e12b81c68925e15c063cc95aeadff1d846f256fd856e02ac29d56fb8c3a36ea42bc2c110ad5be6263855eadef1be437a839eadeb15d436056518d1259427f3cfe71b815bce4418d08ade31704b77c4d726555bb69bd889b241d5bae37d8774add301c419456e7856e5572b72c23304620c9ab6ad4af2da95b8e29e8d2cadc31bfc3ba56df84ca0ca2b6ec80d10d55b6e1ac88010ffa3deaa2bc85328ad5b663cf87a50db55b5e0bf817b00515b56194962504da00a2b69c04900960e7a9adc66d26b55b4631d853f245d1d6604887589eb3220c65b42d58ce2118c16a474d8e9a3d62b67c5c90ca557a6231813f2bd1536634892f129b15b3618681532d97094c1e852db9d86118c0e886712a16258c3bc92db1eb95b0e2d688f6ac7f1a44b1f55b988c604fc1cf804b03cd080622b82d304022172929c4892b713ec61ac8fb091b3494cb618d26884b236421242d18146) (ReplayFast.packedGroup 6 0x23dca1b94131f2547f613588032d4e1a440a295af0816167c324863b1f275ecc8fe426b828a09ac1c3c7ad0f861662135c14504d61eec3e7859884d74b1c205874b054a091c7c982a32f5a2254348814526361ee4a30915d0b3e192429e853f25d21ff41cb83870db609ac014811102d24f22974c69125d14c6e205874b2f5a0a8c34881450faa4fdc2cb84c32d6e4ba69748848a58f1d2c20582a52f8a055496385370b5a5eea963c4630d22051496387b92da2165a963c40b0e960a940a287d5258e0e5c3489798a58f1a44a3082a5048e0a8c42492c725d350f40fe52c7a6361234b1297bca49314fc2cb51fda5963876218842707351ede3db859e92f7007c00880ba8b2750a42c945f3900617ca1e4c10b029105160a287bb07921eccbe34233845e08ca328c2272e25164e2309324879305143dd87b90f5a0f24761897b017a40221e4c40b028a1eec2c887990f721ecc3d688950b261944aa994c70eb2074423191fd03ce18f415182a521060e5c1e488488b27102c0a287bb0b221ee43d987ad0b26194670e8651054938763dc87b30a61164e44a840b028a164c3dd87b31c3a0a8c84192df2791387620581450eb21eec3d9846323fa18f47d89083054525ee2c8866d2d721394a03941092db17e4279431d8c8a193c2ca4145863a051444a8ec32aa5093622d93dc828b102c18e8691100625b4098912d0f9e1f0c70e413188c204c41cd839f046a0514b1f413188c20344065822f049a4fb4ab5813092db0c7406880d50d22102c4b687cf0f920a8cbdb936e92db1a448448691225a0c742058ec3112a034406580d512da1f2c4bd9653279125b6348874b0faa4dbc534896d05453faea0385829f63074c7d8431d863a0d2c18e840b0e963d3a1c2d49f256d08ce11982f0863b225418e83850f961f3c7f5840d0d2244b44bd97c2870b0c7444a83850b1a1f249248feb9fd6554a924c40d01aa032c06892df2f5a0a8c1528247267a492436697d0a4935eb415189370d9a4cf27f5c40d25d10e1618e8895070a507c473d50b2aa50e1618e83850f7e239c20681c903960a8c1528249072e1dec42486d32c8e50f21c2c74b0fa90c76b538feb0a6e16b418e87c50f96102ca0f8345070919460aa97bb249216021c2c6512f225ec41c2806f281a035c2c08779291a0524b17438585425f3c96382a1280e05542c0431dad4e3fac2d685372faa102c3a587d50eba01f415182a500de0c74123815526261654a7e8645281a501c1908463070a3d72beacfeb2fa716b4a0f4feb912a1d2c205897b2fa61f3c15182a5048e5cf403794090106035406593c908c647f40f3863d293e0e5c36686d310924cf47f583c8afa71d2c44a973d081625ec34880cb01a244b4be993c908c6527c0f357d3817a118cb688594ada75b4ca0457d1af460702a83c5c92a0d3046be88c15066e3042be8c339066a308abe7c1552f755f3678484e922d21c041cf57cb8dea1be41cd53a1a74213aabe4c6f729195f1e120840b05495f162d88530a7f311dc9fc83c0af875e8c0e557c1af822f4430d8db4af8318843098bd29ee7014c7b953a188c604fc02681e6a01340249d080f501fe4002bdfc35b087a0d74b3657bd88c655ac1ce839b045e527abddc6710af95ee6a1e860692f708bc4bd57b78e5225b6a1e896caf5b08bcbd64bff81422ffa473c6c711cd541e1ad950694d31afc53457b5808e13b2bd9cf092f6550a61c79428af6717b41cb85eaaf63003c00680d6af5f089c10e8c3caf5b08c414d557188c255c2bd5c7b70b295ea637e84e8a2231bf488854eb837e06f4a7557a78146027c60354db909e0d64a6d57a5843a30d2bd1c13902524fb27b9c461009a01447b95647825204e4a575325a64a0bcc17880492c8d5e861ad812902215e7e0b98608af3b028460a579b866a3492a14cf09072217c297dd2fb28521112bccc463054a091c2cf863b0aca07babb8c339066e31aabaed5ff18d95cf634a8b82ae4319242cf510d802e44325c2c76108ae2e122aec2a90ab95c4e11189d6acdf0064006814eacc719f40af81f48ff71fecb895657884e21e2b29d32f0395411682294e0ac3b4c0c42d54c38df658743b94fe786aa5de2645c21319153c363378f0c916b00cc45a4e2d8cde128a43dc45f2cc50c7e033966f010d095e37f8250821b095c0868dc105b3084c65a42cd87961112052d79101490616bc8818484af21ec166845f090a5d82086c2cd09221a4c9c192e310f60b64a7080c11c82074442782572e7a3f9c3ce831f08ca4ae497d844507960434b428e2d27da4f8e362877296b3102cb174257859a213c43d869301820b645ac92e32ca6420c248938303a24f8c12b943f08c65b2404592fb126d095e9f1841510f60b6416696530d2603045ac92e3210612449c18e4103a20f2c12b84652ee21d1c418930d29865d74166887b1c82205416c94e116b212445788e08a9870b64a614257a5c61244060884f25f6111412b8758a7c721ec16c94e127c5594eb2b82cca6c3090cb29431b8cde17b216cd361059a1244349887b03a2213cb90831b25c64e0c23282d925f62d649f69795815e04cc0f35721859a1244349887b109e5c84b43938305b25d4e2489657065a062a16cc46503a2043408382d903cd5c869b0831b05990f2e1e59720a6c30b3443d845f2d3a))) (q (ReplayFast.packedGroup 6 0x48a35bc23b2a460b1c86d91d5251d059646d88e125b2263c3fc86b92a360abc8ca912b03f221ca091c4fb249e011ca4685e10e36029e7e985051f7902261d483e9122a022496c86b68113245c48a898d25b25f5a01ac009106a3f542828fbe801354cc27d90550e8e20c441a8089008e0a4414b87f11d5652342a185cf001243bc85390b921da0ddc37782c7024608ea004c74709f60224023948d0b9e3aac2a187f105220a5c41a883120aa002401a920123ca46948ff83770dde059201ad055036a1d1c27d8089008e52342e795330fe20a4414b82f320aa20e441a80a7006e00d48e491d9236a44dc164876322da06e425a84991729029e3a384fb0112011ca4695330fe20a4414b88351062415405388df01e648d246fc2f306ee54b49b488e107524d7c1f688b9246245f41658069010e04f4b0b821b182522e61bb952d0b1b23841abd35f0459029e3a384fb008e52342e78eab0ad654cc3f88291052e0bcc82a8831106a47248ed91d9236a0b2406e8763221e45b40338087027a06e489b81e906f2076c6094089811220d4a9980ed014d08b624c83ec814f143486d4089845a20d441892550e8e4154a9984fb201a0d5c14591d706ee1bbc01b823f11be238445c88bf26be0fb4044903309da173c0288bdf203d022601b85430ada4214165858d0112086c053458d8ac6391c72490131976407c028948d0b1a179265dc5d917bf076c001490ba71e46b23b1c5fb12ce0ea447583a326be4d140028bdf042e189a1abd00d01e6412a116c1b520a90026a9984fb050a09e413f91d724aa0024028948d09da32ec2e78543045a143492b422d86ee1bbc825900d210a059611e82c50247237c470890b131e1fe435d87628013479c8b28123203e403401a85db26d223840048164824700c4a27952c801311ac470898f117e236c3778253100e513c722904b203e403424b85d902460b143fc8009020a0d5c35d9029078250f448782fb045a2292a27c8e307b22e6492bd22501de436a92ad0870a1a4a4a927d24f0a1a1474942524fa0f6141483951e7836e06bc80f51d7a07214348e450c7a18e4a142889266a2cb0dd41bb9164a373489427f921aa30f145c933511d89fe143483250c78a0a5f6282ad18723ae20e441a90c720aa143492350c785220a5c14292472372483c8f3850500ca1c7492787f12a664954863823d11b64b64157942f223a163c92b525980ce021a8c3c8351072475ca279055248e1d1c41892590a4e5f74023828523ce019438e9655230e521ca81893f0322230c043829700ce09749078303223959563a391d7106a20e4a279055008e149ca46883124b201a404382910e9606e48dc813d229a0dec6af544f906a20e4a2788351072475ca999654afbb173c2ec948d00a24532b2ac0fb249d513e07690c6a3af20e441a944f20aa475c07c920ea3af20d441c923f10624964a2790551daa24d445b80332fba09fc8f3805923ad513e41a8839289e0a5c90753d58e3a4f52a27c83510725f74418923f2caa1d1ca279255052246e43a582851dca479c15e930d24ae53fc923544f906a20e4a278835106220e4b2a923f2fba3b94163944f852246e2389c55500721c4ca2757dd907220d4bedd24709fe48fa91dd24109fe48eabecd27109fe4a12bebc7f90d72546a9e9d3d3047d408e0ce9022afab48e428b904eacab595492c51efa3ea13fc8f757d1a08213fc82157cfa09a13fc827503da07a13fc81d5031a0c20ddc826502fa05e13fc81857c78c9218ec2f557c599fe1d846ee57c3843a303abd9c4b12ae6121441657ab8c821a9294fd29f0baa49aa6e4c5a70b4a3722bccd69d12395c861c592a706ee493ab85c0192e155c7eb8f81b70a2e48fab8fd06509fe41cab89c45b1c3a12c2b73c6670bd6190435456d1a39213fc8e0436b89060daab5bc66b03dd5a3e33392c8acc7104c44a96beacc3003c00680812ca5591e1aa971eac5f16bc9cb562786921174a7a5625a2ba554ab05c3df094156be23e81f4a9db102ca7655718cde582a5ccc03117311de60e88778a8ef11d4b3143fd87fa51da12ac40904a9544622f969caa0f04aca8854438cb2510a73ec4631cf953de3338e908bb700ec2ed5461819a5b9aa14c79f2c4d4d9e03293669c435b94710541180da53da9eec463293e55ac1d0536fa6de36843108bcca6df189430f8bd09a2b11dc68a436383aa0d8a992c6f52cc14c6e34497aa9a3f11c4236846b1a3d4ba636286d30ef54b1e96e8398a3fb115c42c421f8d2a087a585cb33161a184c585413d881a04f2599c6190c3e2cca888c1292a0d087e1048a47043e27f27b9c70109e11fb6322864f0b35164e3448608828b164c20581cb026a051444a95528f7f1904b904593828a2254b9e426b809a13b2127c57b222105163df87bb04d61eb43dc8691028a5a9c12788030b2621d447b943728265eca2c9c8030f761eb43dc869111ee164ca1491fc849f09ac3df87bb0f663d3c0a2826b0f7e5a9c3dd84610f5a08cc3c587910f721ecc348883d106e23dca0985971ee61fb4261824f0db51efe135834b081609ac0a286910f7e3d3a127c801049d1efea3084610f921ce43a0883510761efc2cd82330c921fb47c951fd828655c27b9cf7309d5093e12787069f271b6c15a968e84d75a9c1358691028a200c8fe87b90816) (q (ReplayFast.packedGroup 6 0xea477948139026389c2868f90902713fc28b8e2a8677214c4288645109e1c84416962d0db50c0613b8289051a0c0419d881312ae10f421b83d109f6011422088510c8a213c3258609104620b438284ed0e4a0c9c4ba850b1eaa3cbc7718fb507520c1428d8d1d1a323eac2dc86191a3525d62858f7892af204c19d8301051a09dc14887dd09f6208c28581551ef23cbc7718fb90bfa0654a408eb6925f128c496d5531819204e1448277051a0c0419d881310461b9c322864b11bf208430348139026237a481c9030a0e144c7c849039f5614047ca48df887a10dc1e984fb088210bc41187050a163de47aa8f2f1f720eac28d8fab0fe217fc2568fb305ea39a424c82c919a9204e41188130dcd208e28585151f21204e27d8045088210bc31e864b0d7e142c28a851b10463e447d5869902aa1fc42ff85ef05ea200c128433b86020a34144827705223dfc79a8f5f1f5e019438e833b10260e941d58fdf11be1afc3928fdb285e23b449e951d0d3213ec220842f0c7a192c27f85051f323f0c0aa87f10bfe17bc17a88031d4d204e4098f7e91bf1b9c27f8f9890273cd47d791ad11d64d7c7af84978932525219dc29104ee3cd47d78289051a3dfc7738967075223ac9af8f5f2a2e3dfa180c29106763ebc19d8291060209dca6b8f3486770c049d592d9051a0a2413b8437087a125c19d83d110261c4446f951b290e3de246fc8510c8a213c3258edb11be3bcc771860900ca20b4a1787251dd9237ea428ee2902709dc19d830127563b4c3ee94871e5d1fe62fe8812867709dc3ee827705120a3418084970d6225dc9a2833b0ff2237c9d592d9285e50841d2890328e22144427892d105a1c948d08fb4925b17dc27b8e951f6a06d42c7862b0d363eaa481c851109e3e14392882d0bee13dc7bc48df86020a3446f94d71ef1237e18092d927564f7c45cd1a11f711fe619d827706024eac27a8f2e867722e4000827705120a3418084970d6225cc4a992d9067601944ab88df12060c147da87250dce3e442c78e530ff2150ca6e94331f6639a41769418920721cc2178437095a12640da898291bf110421b83270e4a1b9c7c886e309a6173c496860f1d6e3edc0dc934c867709dc1468873117200041448301092e1ac44ba890312e6254c9d58045088210dc1178f2f00be3a3446f82fb064e1c943738f2b1ca6150c24c833b01e60af4a0c8e5891bf24bc7978873085e10dc2568499131a017c7468069131e5e4446f8186931f126402f8e8d02f64fb40da89d6925f3cbc439842f086e12b424c892f131a2f3407f8f330b622f5a4c6c437010a247456c9630930734840428ba8917309dc144828d0602125c358897726be4eac45c4957a8e2019474a48b990e610f421b83d3085e1914427864b095a126445c8f2f1e8652544978957010a2f64406860717a5255e48e8da9179a20340b98da2925f069c754869911bf17dc9d748b980ca3ee41d5949490e73de40328f268ff33ccc0328faa892f3c8c1d3d3ab23423d52180c289052225c418086b11ebd0c064b8828d04ee0a443588f7f1e6a3ebca42829104ee25c4358892f1f5e0c0472d8f3486030a447ef8faf04ee3cd46fe828d1efe0a244298851085e10dc427822f05f60c14181830105fa3f6c74b87250f52163c4ab8fc3074e55fc3738f990a56125c36d86ff0e063f642668fdc892f213c56c8b1d0936125c9fe46e790a6214411784c10e0a1b6a266c6e70baa153c26647dd8e1e1c4479747879f661fc47d547639f061fc47be471b9f5e3e642818e328ddb017418183128d771c04b474149829257c40a746b988be079a35bc71f0e4e0a7a313c5d50dda1fe2302c4fd0a9e1ba427a800109a10c4e38883128b1b11741a684b286af213c9d6425ba7062472116c4912d810596242972e82471a1c2419382814f14dc9aa403580661ba42694009906a002401a80a7050a47ba053c009107220d4b8f88350012447401a9267014e09fc28b903e81c744748c39072814f20d44189055001200d488e92670a2e0594843904b207200fc45c4035906a20c441c9055001200d40538297223a499a053d21b014e448c181812301c64192091c1b524fa0a448e0837724ce3b741ab88ea814f49f427d9267223a0a4403396d106ee029c0918087045a242c1d4918e845b486c93e84b5037212642f8839f22a617646a74123a4fa010c03f85f1073e4fd48a940a7832206bc043804322a500d641a883120aa1d2c00484fb0e42145c27f90c720e64a4c14882970dda1754b6891b9007e0ddca9688db11c2238c96c8983268a263c49987f909aa1aec35c87dd0a860abc89585bd0b1e1a5494883050f0e096c42f83a5105a17dc0da8626801320d40048035014e14140914165852209e481f4123a49e0a148fa40a7a3f60a149274035806a002427d90550e8e20e44188835249e011c14882971d5652342e780a702464a9c1c59721250a48b40b2858d232e1e0c116458d83460222116c699074a06d44854165a54e457c0d7858d0bb5048e0048835249e3aac3a384fb008e523433685cf052e0a4401a905510621414949922523920ddc37786b711b6238496c898f0ff21ae4a8d919502ca181409192c882cb141427d91c925260ddc37786b711c24d7c0b29159035e08b20b2c4fb23920ddc37786b7249e011ca4685cf02ca) (ReplayFast.packedGroup 6 0x1b9c3928fdb1f5e01642678ebd005e54da267c99b1d2e01b4083935d0116092e0768e70806b00d418084c700661c6c1258f3b1162254c2678fd90dd21344a1c8ab11d79133e42982e10ef62ac42a184cf1d79092e18084c70e363f740198ed500b2092a268c03300b20b7c738855509a2092e49a88b7153100d602c830110a2213c35f86ff0e06092c38282491fb23f747cc80331f5e1c6c38e803528420e9441685f7036e4f0201ac03311d223b44a983d9007a00d403b8ebd0b9e064488a419f8e7e08bc37c828b09de018c180885310a21b9c36d819f1f2200cc409857b1eaa10bc21b88350e9e12bc4148fbe8af73cbc7dc945f11da0f6479d419f833e140c3a5874f1631067e0cf8fa11ea210bc21b88350e9e12bc7d288131051067e0cf8f2a89df03640318301045e38cc14586f90e7e1b9c42988510db613bc72188131c3e10bc21b88350e9e12bc4148e4889df386c0cfc437087a201c1d583d30e962b4a06cc301033e036470d8e272a3238aa1cbc04b05be502219dc6e30e221cba06cc0d9062f143c358850f00b6434a06cc19f1f22018c28c86e300663cbca64897907b203620cfc06306021cb4151819f06760e5c18b850f09de15ec01690eb1e751ace0db91d2872f0c5c2f483968af70c0439682a30d661b9c36f86e11cf63fa416f857b14d11ace03183010e5a0a8c0cf833b062e13bc287929889df143c02d86e709de00b472c82df1d4e2ac479f86e1131625c49d583cd1e861c9479e91b71e6e3a34799856f2da513be0db873123a60b843708ab11e7d0c5e287805b062e3aa487594b0862f06dc287805b0dce1cb418086b30a62512c287802f09de3ae48ea94851d823b2c36f8725062e3b12359c1b70a1e1b9c02986b3005e13bc16f856f290a50247658e850e4a266c76243978a1e016c37387090e0a014c396830110a213c40aa88050a6216dc1b38241072e15bc2b684ef0e6206dc03b922b11660bec9af92a506a11cc679c81b70dbe474a359c50f28e913be016802f1c9d0cee0cf83010e6a386a0cfc3011c561b9c180872d0546067c7d982e1130629a43e3857b1f5603c4734430781f63cca0cfc6df00c60c0439682a30dce1c240158f2f033e3ee43928fb5060e25c44bc92d907b23ba474a806d0b0e03b475b8e6905be022c7a543078dce1c24991419fa846517a06cc5211e75018e7bc80631eee1b9c06c873f1efd03661808e231e4e016428784ee80c73c9c7bc80631efe0c0471180591e41018e1808e231ef2140c793828b1e9a018c38f80d880c73d34793806301b353fc7c240638e96214c42787a905f6396a015c33b00563c9c76d83011c460a2c7bf806300b23de486983011c460a2c7bf80630e22067c7c380d905c250ec7c1419f8e22531206ccf7915623abc017830680c7143c7bc40578aaa1342015c33b05160c0403187f900563cd4773805928be067c47683d900ae3e64019871b00ed015e1458f35033e201c37380571d4e0d9c4cc405785160b7c73880d901e23a5c7e1858f0e5500ae19d80630ff200ac02b89830d663ce436f88c08d67015c4c1870d0ff20164a2f88ed25b20f644b893231dd6067c4cc83670d66255c7ce46b393063a9c16f80ed1ce9015e38687f90696015c358872f0a3e146428786b31e5e0eaca2f88eb12c2204443087311f2a1f3c7d247319d4e0d9c0db899880af25c44bb897925b24d7c1ec945f1da6015c1d6819f07d2255c1b38ea71e5500ae031870d06761fe4403828b00560d2c4c78ed31e7a015c0cf87bd0f761ec47998f390a3e1b7c398884512f22ac41ec8ea9005e01da4c7c0590a424aca015c98311821b7c775802b1e712306386872f12e24b64460945f131d2306386872f118201644d248c192f20f644b888c11da60eb40cf85fd284d263e2878f2e9307214c4c1402b80b24f7c96c897111da0f64386819f13320d9c29089a500ee03b4a1d86dd0056094417082df1ce91fe614583011c66386c709942525b225c4475896107561c4439786b30ff1260e17096e092af14648b1406386760a2c21e843707a20c044ab86e71026018a07bc50f0a323e42031c06301ee260c7198e1b2a1a389a4c1c0f7131e260a07bc851109e3b9c7798ee31dbe1f7441685f709ee50c407b498f8752067c4c7896729063eba4c7c851109e23ac47683a307b2509c03b85f7006620b47d049839e6a3b4c7978f2b033e1b8ca9a49578602018c19d828b0e12255c79a8e1b1da63cbc287898f130622ba4c7c19f0a1e03b403b8e59005e0b7c7548ab11e7e53144b88983a756521a4abc7090602018c19d828b12ae1c947ef8e431de63ee42879483033e23b496c83d912e203b403b94c51cfe00bc7f982df15623b2a4abc30100c60cec145843d086e0f444ab83a91c263b9c771850f21a6260a4c6d3ab2965255e322864b0c121c24a1092d912e20a2c4ab83011f5e3ed44c885211c55255e384942125b225c447683d911d64d7c35f828b0602260c4ab834b131a263c564c50b1c65263e180819f0a1e0fa438d83671d4d263618086b11c66067c1f4807706ce00ac12849839c263b9c776850f1321255e2fd8d9886770c04151873f067518467d285031c910cee117843d086e0f4418082a30df20cec42988510dce1b6c409874f0c8a192c308843d086e0f444278ac9161a2c744068f8b1e86)))) (q (q (ReplayFast.packedGroup 6 0x130426284f90b0e17ac31b86070ee6002442a906a89f3126c2ea8b3e89371b7c260881309f6389482b850b09a6416c24d8411209a1814820827f051640ec81785bd00ca1c743fc8587102217dc34484f925e224e42b88573269e417411e900490232ccc5a4861516711fe626090570e3a0194285905b107620c408690630c3226049ef46058982415c285905b0c0a20c483185f9169e1c4e262915a8c0b0cc426090570a16416c24d84110dbe181430a861f16921a2426294930c0d181619884c120ae142c82d849b0822131425a883520c618142f586370c0e17e45a746058dbe131459c915b1665126e26090570a16416c36f849b0012418c2fc87f90c4a087c26087132082126c07190570a16416c42084990c091fe6262915b1691126e36286cd0dbe1b4c36b944909821c4c820862515f6126c4f984152f9d17a634585e88e6b2d3c3c18b3e8e27130482b850b20b60a2c817827f20760a5482686df036a087c24e80e3001220ec83190310756242a10fc4c1098a2bd44eb86190c3e1a745768ae5001242dc786821e8dbf1c4c39a84c10dbe143427f881309a6389431380e30ff2410424f8afa8ff31c4c36f84ff0a1a1304285905b0e6a204c2698e250c4e038c14a904d093a2bea3a9c0150046560433580b88e271b7c27f850d0982142c82d87351026134c7128627002a008c20884b505160d24817871320ba16acac080bb0cd6401416596368e6b16cc26946f9a0ae1b9e28a90688dbf134c2d984d30982204c36f8e290c4e038c37386f90d5e2bea398c6d327c51be626984c120ae145483486e704fe0a2c81e902f052a413c0da86f920d61c4c1a48afa8e271b4c36285ab0eed1be62609057002a008c42a906f106241c41d583eb122e4d3c11e8715200e0af42d580ba8dcf130482b851520d2127424f97cf052a410a36fc4d30982204c67a85210a2e189c933925d0dbe127424f97d5052a484236fcafb0982005420884b506920384076911f219216aca0446b38d0644b2313c4c3098a1a84351865289a31f7c26844d389a6130431390570a0a4162313c51109fe419a269c51709a5181626097ce8bd313144be45878cda5c422bdc4c10aa31d3c042852e8a1f1d3c29544ef8da61b3436286d72891134e260851d0a1a496a268c6ef007e4f4c31344cf88be576a266c45f1d0d0e9e1ba803b047e3814375925d0fe24a1a1c8c575250d0e3e0d783e880731ba401c433b8bda56a42f74209841232f218bc7552e6e1dca18ac03f09a50c06a438eda85c31a9c44d42df9eaa17e47b7428f8c9e19149cf4287899a254c4b9943a80af183c9879392807300e402b424b8e9244ba003c5f9000e4d920d5c7bd033f214c42783152d3500ce01986b283330664715851d1f55066628685051c5d03de07b8e2b0a02389a06fd3bf1c5e143c7d5402f8a3614147d7402b805e00ac1398f5501f200bc1808e2a805f00ac13c8301005e38cc38780df0d6225c49d581991c4e1b9c3948e430bf24eba0ccc02b060200bc06f82791c661c3c13982751c461ac44b893ab290e384c038863d0c9608bc2638199291e14bc707804f033e1bfc3818e371c7e17ac2ea8dcf049621320cfc301005e00ac13c8e330e1e09d4711948f1c1e013c0cc8e2f098e14bc37180df04e61ac44b893ab290e384c038897312a612ec4298851109e08bc0d5819f1c6e092c58c8ddb162a4f3c36d8e3b04d21ca43a98d8d1016390a125ce330e1e387c35889712756521c709948f1c1e041c71784c70a5e1b8c21784370f7238ec8db87131c16381c04580292afe126456c419f8f86067a0d5ce231c3e214c428842f086e12bc724849b15b25a3436d419f90a65b843b982ed0a86381c01c8e52833300ac13c8301005e38cc37180df0e1e3cb42a8897312e2381c4a993ab0c0a066437f8e3683331c3c42994b30c0a000471b8e5305da3a2a06fc02b04f20c04564802f862e00ac1398279005d00f6428884f0e520f3c4164035809e227a015c03500560a1c791830101f2386a01ac035060200f4715850b007a0c0401a80df12e238ac032898c81bf00d4358803d0602037c71380350e2213ec39786df1c6e332c28d8e2e81bf0cec01a403d807a4b644b880350a4226c2031c5210d6100f601a852100560a1c01a806301f21c4402c8f5100661b8c06f8f6b0e661b8c4b9897912a60f64a2d803d12ae173c7568191009e0e3c0a6810703323b5a06fc6e310a20e4438188050b9e134c98794c880c700d4015828700c6036402c8f5529423dac9ed870510a20e4440285e90b0e3ab206cc3a712e1018e01a86b1006a016403190d301fa3eaa031c059285e00d4a38806312e2036406f858f1d29037e01a805921a6018a06cd4d71f69018e02c942f0dce00d4015828f00c61c947da898b10663fba031cf4128e21c1442980d900c6040c3d780de81b31cac37340639e221b9c02980590e564d642c785cf1d3e17a47428e95035a4d9201ac02b051e0c041438e33005f03e47af402b860210dc21e802b00c60364277819f05463cd401783d31fbe06ac029824b099e00d475e424b85be092a0d5c02f1fbe0eac327863d1f3206ac1a582e105be3f642c28e710aaa36420d5c0331fbe517c47683d900b2133c75e81ab0a2e01da267cab1109100d60d5898513323f741b3961a805f3ebc28680351f32) (q (ReplayFast.packedGroup 6 0x20a626080dd01c60f9c4b5828d0aaa13047c8860509f612d43a986190c3e22542608f91113d1d4e36986cd0d8a1b5c398c8952891181631384b48aab127c1f384d515ea16cc57d44d5893e005427d801d01c6021c26086190c3e2bb45728f0d09a7087450840dd81c613ec00e801501ba021a1c8c4ad08660bba06ec5150722471428a83e7093e038c362801504ee0a24269825101ba29cc26a950b2e0a284404f90d489ab29cc00a802315be02ec05190d481bb487c8f9845b25fe4c2c00e80150046035c893830301ba2a8c3a990d489a7145490f91f307ce134c22e92ff09aa039c89344d5803a008c06b858f09024c1a269c51509a603cc86a44d3893e145420a924301c6130426283a7016a134c8ab932b0bae2b92269ca110372464c4ca821d0752291c57a957515850e9e24f8015098213140118adf01721324ab88ae48723145420a92431f5e13044b583e7093e038c00a80230de200fc1d391f304fa487c2aa84d321aa0e4415e871511c624cc26a8adf0172132499a8ae489ab150c05a857309aa2654978861f148e1a1c57a4391802a008c1c88a728aab1454071841524860e9c8f9801507ce09f490f84c112d6008c2aa8605057a0e4616383910175181600a827d007e1bc428a8faf00461c544718933096a189c2c38a870176187c2a184d48b0f1b3400e91352c4e4cf22aac0e321aa134e13e80f3243d0e9e129803f0de208dc24f80e307ba0e9c47088e326be24cc26984d5053a150c28a8faf098225ac1f384fb002a008c2c392870aaa435405d834b0c09161e1f387c70e61134e0c885150bae0fac8ab83a90372464a1d3c3dd04a600fc378851507ce038c3698715074e54b411f82bd22ae4a241b384d3243e161c86a823d250e1f1cb7545878d8a005436b8023105202da269c23728dd0f9e1f388b309fe1454288927e87cf127c07184fb003a005426083e709fe14441488299052e134c91d803f010e06444be952d250620ec2c3497d802a13ec00e80e3093e0f9c27f85110522134c04384c1053248ec14291f111c24d7c0c883eb07da0ea41ba9191037245521f3c3e701c60a5c260921101fe496a1f3c3e701c60a6414b849f09f6007400a80870322161e1ed84b5043d0f9e260850501c6210491d849f10760a44142883524da134c8f5926f06ee01941f3449f893e260c282897d0b0e22cc26080e3108248ec14b84992425161e4c1850b12fa127c2608587131e22dc4c287cf1321261624f84c10b0e25ac4be89830a163e64313849509f613144c24587802a13ec00e80e3010e06444c1897d093e125426082970f9223ec1488285107620d4509899b1eee189c2c3499b8932477c8d4921724320eac1bb890a9323126490a4983898225f44c19239131f038c27d801d002a16724c1c4c112fa263c24f89830f9e1264908498389f6127c4be84c11f1e3e444c786270b7a12542628982931f13044be80e3093e22cc14b92111082126491c497d92fa144428a84ff093e125407184fb0982131414b896b1f5e49fc31387cf130b16f44c1c89b0d1e17a4053881093035c0c408497d89fe1454288849501c6284c4be898124fe0a649204981802a13ec00e80e3010e13fc24f8981082a22da4c0c4fb01c60a643e48f791301161e2c385bc92fb125424f84ff0a2a144450984fb12fa126490f8f550f92260631385bd107620d42c3c7130b0e20424bec499243923ee14c80e291831274460449f81c623ec149829912fa260427f8515093e487a4c0c4c11302142c24f92109303127c90a497d8982260247dc0e3098223ec4be849923720a5c4c0c98109fe142c93c49818982499c28a928a92fb1304bed49618d0e255e33586a892731304262910891f7038c24e88b7052e23ec24f920491f722dc14b84c109fe230624f9202916f130445b84ff0a1648f245bc4c12486145491c48b3898222cc92e851b24b522ce285850524d10f9e9ef83ab271a0f9a422c74b15f520a609b88048ea716b405d42e38dca0b8c11e46f98c6e4ada36fc7c10e6118162de86270ea5167620a808689a713049ab838a89371174a334279804e005426084c50c0a0532071c4c1093615c436f850d0a2e1be441497d509a6038c004883b24ca498c27787df0a2e143426086190c3e16748f48279237600c4377952d06ee592a269c49b098213ec37c8cf509a61b7c40988450c32187c44fc7350b79211643f810c90531be436f84150da61b3436286d7289218944f946f98982126c3a585718a1a148428b925c8937134c24d85710f92130437c87f989fe142c82d457189361b7c2b887f916be17a43ca8b49004e007426080c111f6296c567818f02be409c27f90248ff31304071849b09a61fe427f850b20b61f043da905d20be215443090611062418a3fcc4c120ae145483487c10f6a41ac836885510c241bc41890708c0b17ac33781468ae31304071849b0c32187c312874b0ae22134425874b0d9a1b1400e8015110a2204302834f054a0a8c3fc8b5316865cfc401933d2ace09423fcc6c5002a5d3cabc845b04a11816580881d15d915c620a8411110a275a0b2c68f02c913e636986cd0d8a1b5c2b894488937130427c849b09fe1454834883b01c61b7c34e84ee89f31b7c36986cd0d8a1b5c27c8619289115c64408b6489f32d3c362849b09fe1454834906f0da6) (ReplayFast.packedGroup 6 0x27dc32b867708e209e443449398d5e245c3de87b9122a1dfc32c822313ae27dc33b827910d211dcb9189d084f3273422984c11366268c76c885913c61fbc13c85f08d5f245c48a89e7122e1ef43dc86ae8f6341dc42a90788d3f245c48a869f2e66279a38dc88116391a7e34f8543122e130c26087b1127226c4bdd87ad0e351ec610e87b08e3749c4942929b0e361b8c3879451262225c4000898c93db1b8c01f93108f63245c34f84c113621ec43d687ab0e3614ac50b49b18b5a245a3d8c91709821604b8289830446270411387b114211a7e26184c10b421a7cbdd89b0938f5d14aad49b18b42245c2d3821d0496285a3d8c34d08ba4bfa34fc69f0f62245c3b7875d122a26c410a8a66936326c44d989a30cb2216c22b8215146d26c633b89170efe57bc434847b0f3228ea3d8c21d122e1ec43d6876f0eba24544d894e1138e279e44088851601271e48b875d0ede08744d887ad0f6253844f38659138e216a4f3c5a10982130c48b875d0ede08744d886710afe025c3d687b129c224544d089a9135e07b44f38a9116024b9cab78aa493cf245c3bf867710d211c423d87991529271e226845714e526c648b89150efe28c450186771102196422b879910b6281c4d0847b2b41266e44486aa932b266c4ca499180560bc238dc4c124e24a14280929a81ef03dc38d49178d9a1b4c48b87a9060613bc8ae8991129e25f44d2c45f261525f6113897c93371dd4bdd49958da61b1426097050eea16024c8c917060613bc36986cd0f52263e8ae8982930b16945964983843a08544fe498188be12b248bc30309de0826013801d0412260434984911306222c48b4983841224544f9822515f52606104894f842a088c4e34209929e089c10486b312fb0854523496b94aa184c528494f892203742bd8227043a2b644a78a168d6712144a7420990be1a54104888b0826085410e86b2929f222caef4915910e245249cc4c309821ed43d597ba922b1a3c48a4917aea64e0a48ad607003a130c01187950b3e38e406b45f3828617ca47dc491065918160e8867125e113be30284ef15e905c624481712a4d23c64018f968c0b181411089ec863704dc18d48b79c720432459c4c50ea5227e13083ff053916163ae858489df104444f933f09dd227e36986cd0d8a1b5c1a794488be71304262866f0be50c6e26084c506350fbe1f794f2908b1244b0f4829889a253a408c45311e23b623a9c68d2f3d1c4e3a9871313811d4e10e821913d91cd62418ca68e27088c51346df88164aea359c9fd10f6299a313c9a31db1181606e857b162517a606e824b15b1161e181821d15e90c0eae480dd06062c622bac6690b564e5a181d62f0cd60c0c36985af07b61acc36691f88ae73a4448e455581b6038480544d5a02203b4849449f8b1e0f6a1f3d2b90ee90e9e0158f131fb23f9473a8e9d1ec50e46402884c860729841038a2c843f2cb43b08a8c81c71a0430440dd803a005427d80e3010e087c2aa80e301ba0a5c9f940dd843e13044b583e701ba13fc2858f990c4e155400e8023081e562c302834306061a0474d92f101ae19ac890970501b64332181c0dd09fe130428580e307ce087c2aa8f9912d6103c3028289237e189c45b958b0d9a1b5c18186150bf217ec93b918b037224e48a883752f66116c5594303843e13044b583e701ba13fc2858f990c4e155436686d71502212cbd9845f2e0a288404f90cc843f0e4430c821f10220c0c2aa8ebb043a28821c8c21f10220c0c2aa841307ce038c27d86cd003a1304262839114b6120c8ae869127064b7c0dc933d265617c42de8803112a0d3c3a5858d29e10e4610f88110aaa0c0c75d8207144d0c0e18189ed0c3a2d22181c6190c4a279a10fc55501c613ec10f88952bba007400a8086843f131410f859284b3120c955421f87ce005407184fb0bd2155436986cd003a008c3898689010e16f474d81b9043e0d0c3d480d72cf1087e2aa801509f600740718087082a087c06e850b09fe130425a882f106a49d48a885d9167d087e07184fb003a00540438555082657f41f380e309f6130426285bd265606e42c940dd87ce127c06e830304b216ac57a8625043d0c0e181825981ba0f9c36f825886070c0c22e80dd07ce0964071829111f60a5c2ba839086071b1406e83e704b21f04369877484b30e9c12c830301ba038c1f3829709f6007400a80870e96007404184fb0da61b3436284c30dae13049f985bd2892161430c861f0c7a1cd21d3c0dd093e2112181c3e701ba23ec0718297093e13ec00e8015004602ec05b80870ae613540e8845f1d7612d425684370c4e260212cc0dd11f6038c14b830304b21174ab64259802a038c06e84fb07ce0a5c18182f3003a021c12c849f074e135626a85ab15e90c0e06e829101c509661f380dd11f6130491c80e3052e484424f84fb003a00540438285052206448dd8259231206e48a7837507da245c9a78ef1058e0b1492f90c90aea1b7a12cc4c123d20ea403083eb122a4b64a17825924c20c0c2c7911e81bb127c07184fb003a005426080dd24ba021c0c8858705260a2413e88b7237647a4852914f03724624a4183a92395161e2aa80dd098220a400a84fb003a038c1f3896b010e3e442078605053a12d42c387530c3e13049088015004603cc10a90c9016e117c75d92ff14a1))) (q (ReplayFast.packedGroup 6 0x3efc01584d31e3d125e2f48847000e17a47fd82af1c923e340db802b1e3e00c442988510dea125c36d87231f7e27fc7a344978bd23fec1578e491f1a06dc24b802b1e3e08c47a383ab13322b141ba85171d9a4b747d245e9800e3e340158f1f10a62144217843d0e421d1c41880090db63fdc1cd8377155d125e7df8007092e08c41578f8d00563c7c429844110a210bc21e85e91fc21c8c36d86f50dee1bccbe5827f1fee18447f68f7505e20ddc1638cc88bd300ac78f82af1c923e34269c1b11261125e1d28f8d00563c7c1578e491e8e3efc8d6849711d912be3de8596892f0f645cc42af855e3d1c003823100563c7c7c684d31eea10bc21b84af10a6110442886450c963efc24b85d10bd2181c39483cf0db60a1442686fb0e023f847f682f11f4a0b1c7988cd707be337a2f4cfbf092e174401e976a8ba3191421b825a892f001c118885310a2142c27f8fe11f4a1c8c37b86da855f3e341578ef51f7e259ca3e88e9269e17421c7c02b05390abe7c684d31eea0abc476893d11d64d7c474934f04a610bc21b84af08823efc1c784971fe20c9c18285d1093234822e8c02b1e3e141428584ff1faa3f847d295330fe23a0c11e8fec871f094c7c6802b1e3e191421b843d0c963fec1e9860707561a647668375071d125e032871d1eea161c1d284968b0f1c94428884f105a17dc27b850b00123f82157cfbf0e3a0194157942f1d423fc42c780ff1fa9134e14b8fe109a6142c7df44d389a6161c14b8fe08b0f3e340158f1f0dca1c44399897312e24d3c96c939529063b3477a857b8086140e034949689df25cca6444d384fa3d1a262c10b10de109c95b44c38b8217aa260c5831c1a4e621d3c00705ea0bc40459340870710e42158398868f1b0437e857e83ff5f040ff4083800e191c041430380224dca0ffcdb71b76185c5ea4007860613bc11381ff000e0d1c26084c5060613bcab8897d15ca22cc3098aec83ff001c508821d03fd0d1e0ff80070ca102fe22c81dc800f001c18184ef044602fc4f94007800e0c0c27780bf042a2982003c007057711741a492fe84a31174985424b8906163210fc34d2b1d02fe0038027869a5caa00ec5b12ce9001e003801d06061c4a011c881270900561a18980800f0054003821e802b087c44a830309de02fc00e8015004602ec4a7845f004e005439a814d0d71087e00e830309de088c4f940dd869e1044ae740078b5a001a05fc01d0cde07441d392f1060613bc348894e803b02fc00e800706061b3436280150046087c05d943f04a203742bd85bc843f02fc75d83a7060613bc30286910d1208544b540dd881e0d3c07784b50f925b1a05fc30309de15ec06e8382803b103c240834313020c0c4c784ee800f087c00e84c1000e02fcb8294fc817f02fc12580070d8a1b5c26084c50ce255c497582ba8497001c18184ef003a507c4a7421f800e1b4c36284c30982265205fc0dd017d08262408347095902fe05f800681df117ca7a40bf803a507c48e4007860613bc00384d30822130410f92e924d64a042c38007002a008c104828504fe41dc914850301de437c05f845f095a120c48e4209843e4ba4260926b0ba20e2c378801d253a4a042c391f700ca092c14b9229285e23a49a795230412437a125c4c1043e4ba49359281000e092a2e8c21f25d24a04260926b0b0e001c148824ba0ee140c12545878da61b143bd821f000e1304940926b252e1404125cb0714ee005401180bb27cd087e3ae801d0496087c44a87d684970d3c10f4209a8321662003c4c10a561b4c36285870eee092c27d8303098214b4148838b043e0824940926b108220ec41a86f124964a7c08181b5000d13e6240931c84131b4c362877709de087c951820909f1161e00e86d30d8a1dec44a937484970c0c277824b13090e9e00e831d0ba203741d385a916310e9e18185d10da61b143ba85e901ba00742608587043e0e9c7d98f9d1fb216f44e4827d1e42019479c45d18b6216b406e8a770bd21b4c362877b0b0e2c1c3b085d08bd31d3c06e802b109e0c0c2778a770e362c643e487cd0f823c7c7f682c71ee917462608f9d1f66213c18184ef003a3f6428083a70f9e3fb42d8871a8b0f005401180ba896700ac1c582c71eb50f9e220899084f30f9c3b9401d803a07fe18184ee803b089c13c801d0bd2245a00ec9170f3200744c1869101ba07fc1c1c21d142d07fe24181ff04f2245c260852b0b0e14b43d99793096900760ff845f1d7600742418e9b04f2245c2608b0b0a56161c3d984b2803b245c0ff8ebb04f21b1400e86d70046035ca1b92eb0ba20aee402966283ff1a7c48b80150046253c24181ff0b4e02ea0ffc7af0da6245c357894f0906074c013801500461ae44bf863d0cde05340ff858d2a220aec1c141ff8d221eec0ff47af844608744e046af8f32245a2f9c895099d174606e891c8b4f22542c64587869e245a269c5a50b4e2c1a18dc761254509e618d827912fa22cc3284279863609e41138aed0b0e184c50885f315c90c6e13c845b122e1ef43dc831b080a12d21f7c45b07dd0c6e48b87bd0f7212cc241894e84f31abc48b87bd0f5e1ee434f8279044e563c48a8b010cee2ab456f86c50dae130432c84d3063620145728ed90fee26ac957927d1fea15242e8892084f31abc48b869f122a1dfc49c822513ba) (q (ReplayFast.packedGroup 6 0x1dc1aa9779121e06841dd405781e2067c06f8037060e13bc0b0805701e2067c01b83070e2208ac9a780e528c9058612e819f078a037c170802b053e12ac56b84150442276202bc25d00ae067c1e2816101be03c401b805d060e0ec41d9871107ba213c3ef88090e6625c441e841125b238047f78da911de0c2422693b50941039612e8057033e0f140b080df01e200dc02e830707620ecc17083dd0056213c072829f095636a422684a1124e24a44d1825f19e60d2c6ed425f85561d7cbb4891a81cb1c44015873312e24b644778781055a3f2478b8dff006208fc4b280e50639017601b80f101be09741e28057033e0584015805d1e2e3cf4372805904bd017601b80f101be0974015831300b20c2c02e88371e350c4e0cf8f3301f600da185c70b00560164a1092d912e23c4402e883d1e310176372825e806f0b8407880df04ba0f1402b819f02c200ac70f8e1b1c76385c372805d1c16001c0158e170e2254044b9934f006e022c4b892d91c5e191431e88371c865094709883d1c7e1a9c2ed869b1c1e2c3c28940378056385c429864f0c7a381c01b823d12ca38dc15e87c5068e1dd2170c0f101be09741e28057033e0584327864505c2166a02ec30b00ba0c4a170c4370c8a096c03381bd0526021c7918f5b1ece011c0208f510e2e3972078c057078a3d7c07883c501be3f0c322863d0d4e1a6c0d995b681bf0f1402b80df1ebe3f0c28e80f1852638ca06fc05701e20a4c06f416185c23d7c7ad851b05c23d6c7af802b1dfa1b9479187110efe20f441b87331ed63dbc4b98971269e4b642ed94251d5a3b5c08381bb02c201a49b38f5482c325c496c8973269e3d7c0158efd0dca3c8c6fd8e1f006223bc072896502c208fa18ec4572a810b86322863d109e12ac3dd82e0862f00ac37286e11e310afea6487330e1a3d0a0cfc057078a097418e82bf0f76067a15fc645086e3d7c7ad82bf062e38d215fc645086e420c15f83c304b50c5e28f82c38502387a15fcf5f01e33d6c2838f5480af03c43278645273e015c07880470b390abe31e864b0e6d03f628d8f3281e3015c1e2802b01e20abc1c580fd1c2d0abe15780df0d6225cc4b8934f275625940008031296638aa078c02b057e4754161838b1c2e03c472a42c3858a39b407e8e06857f0cc415f80fd0056385c1638e36857f12cc7e342af857e3f0a147c02b051e0abc789428f858e0b1473a42878056110421782ef23aa0f9a02bc3c500ae3f0c7cc8287051e0afe07e8e32851f00ac15e8f0f0de200fc1408f352752236c7d784fd29ad0a1e1e280571f323f0c28883c500ae3e640158f0f050e0974429863d0c960a3c15f877b0a8610b441e8fdd0bd6175444a83391b410afe1e2802b1e1e1bc401f8dfd0c7a213c32586fb0ed658ac7ee860f0baa24d47728dc71ba222a415f82c3270a08fc4d08371123611dc1ff8d86851f214c31e864b0eea5bacb158fdd0baa373a02bc28706620974015885301fe0e2c7ca803f051e3f243858317120627b42a1877b0df6015c7e6431780560e2c7ca803f057a25949a789731206528a147cf9500560e2c42987ad051e38bc28c8317057a1b04b7585431f9a3b844a989731e2220dc7e843178a321eb4015838b007e214c21689650a86238c3b989330df63b547e6428f862e214c14786c7261a1dcc15e8543120610b218bc02b0882193c217863d0afe1d42147c28f088210dc18b83c7000e010421e864b011653ac043451380924b32269c33100560a7a18bc0410c8a10dc427831711ee019c043979328190f1e1408324850f0f1412e802b050e0f1c41e8706878f3e6448180071f3200ac7818f9d058e1bac7ca863d0c9e15f42208331085e0bc4429885119da33c453a85530faa1b6c35b8e65279e506479586ed1d250a1e31e864f0afa0cc41e2825d00560f1c37484d30e0e161c2e98287071612cc01f9638850f174c0158513092e0a1c78c45d380561104198842f05e23c3c7e182c70a9e33b427e8fae8b0f001c31e864f0afa00ac2208331085e0bc442988510e121b6c2c38f0f1f860b1c2a78a788b0f08c438889031e66153c58144d3907a097224bc6e9007e0b1ca8743c79f8e3f64289883d000e3f64015885310a21c1c7f483c70e121c4436d82311e710f1e0158f13007e015a1e2c84104b90abe1648e54852b06cc70d425d878a3f847df82af04ba143424b425d878a3f847df82af04ba20e42fc8ffa84bb0f147f08fbf055e09747f883c7127e230c1418f4700ca50bc14a8f74878f4f541418f4684bb0f147f08fbf055e1c7c429884f05060a6414a8f471c923dd438e806527aa24fc461825d05f603f43d487b51fa90f167df802b1e3e1b9428583c512da3fea1e2c3c51fe23efc157850b0e1e00ac78f86e510661ccc7fb897312e24d3c9d585db290e46dc7668ef51d4206ec08383c700da4d9c0c58f470bee0a044ef8e48878b3efc285870f055e214442784d31e8e1c9c2c383c5050220cc4168e491fee17dc4ef94311315161e003885110a63efc2698f47279e1c9c118850b0e5a0abc1ee86450c963fec30385f9108620043f787fb0e02356c6e58fa50ba6175cad5835507fe3622269c50b00563c7c372806509a648cc7fd44d380ca00ac78f850b0e1e1b94a64825f12e20e949d58586892f0a6472442af9f1a0abc72484971fc2) (ReplayFast.packedGroup 6 0x1c40383ab07a62a9c06c4031805e03c412e803704fe00c40cc802b0a1a3c1a0ccc02b1df23bfc32786450c7a192c7829485106a3c6a018c02f01e2097401b827f0332067c018825f1ef23c9c43981b32895097e018825f1f6e3cbca9689931e75097e018805b173222c4457934f275654b4a2388351fe5067e017883b04b906660178813033254cc28680ed1cd1058610d83ec81e300bc0788851006e214c00397ad01b103c6017803704ba00ac217843d01e220ec1cd40f184ba00dc01780f100d220ec31e864b02c21bdc023948d292e17ba0b0c8351076067c325863d0bd6058412f8295051e12647c3429589323dda147c5d51ab213fc24c8f7884bf00ac77e8f6b1ede13447a841618c9618f42f58437085e12b46a78437085e12b46a586450c96181c30a8d5081e3097441d8037033e10dc21784ad0c8a18f4427864b106a0584305889b0d4e03c42f5825f1a96354430a8d4e84bf35bc325883b0c7a17ac0158441085e0b7c2d5825f05e20ce466486151999097e429850881e354cc14387f101e233420cfc83b01ee010c41a850310760584142864b0c8a182c21e843707aa067c21784ad00560a3c12f8ecf1df2471c24c916b1af90a3e32586450c1610f421b83d51db63c9c7c583b50bfa366212fc64b0c8a182c1bb8eef1e7e3fcc24c83a90bfa35f20cfc02b1e9a3bf41bb8f6a82c3191432787b30f92165207bc02b01ee3bfc78c83791d4903de9de837706f63aba078c02b051e3bf472e82cb1ec5037e1d68f4281b31cfc35a406b80563c6c1ba8eca805f00dc12e802f01b2037c03580071d7a00ac21e842f073230647af8f7f0c8a10dc31e84ad256e12640d38c2d1766076c03f8e7101ce081c74b8c89011624dc9c1406b81be0364015829d1e1e3dfc7af842f0c8a10dc02184ad00d606e412d80f702c20af41638fd923aa3e6428880f11f8505867af849901ee06440158f0f02c20a1c7cc8bc50e29058631e8cc701ce4baca038e9681ef3d7c0798e7080d7010c035808681bf00ac7878f7f01b20a7403583751d7a037c7cc80f709fe3eba07bc0430c8a10dca4b825a81bf00ac787837706ea3f7496e8ebc81b300ac152402f805600dc12e802f0542191421b80d901ee096a06cc071046200ac7878e3300623dfc7d7805b01ee03640c88077116222bc9a793ab2a5a3f7441794471fbd03667bf80f71c66037c06c40f79f5e143471940df80563c3c7bf842f087a037c96e839b1fba0ddc0db8bb481bf00ac7878f7f085e10f41cc87431d7903660038e331f5e016c0158f0f0c8a10dc7cc80f7116a3af408380ed1ce2012404cc02900af022c71a402f806e00bc02b827d00563c3c7bf8f352746004402180471d7a3e6470288db25b24eac04c96650bee3ebc27f93d481333cd41d291ad1f5d015e0158f0f006e3dfc12e842f087a3b9c02b836707360e6496e8f9904fa1bc401f8f3500c208fc46d92d927be20bc7ef40579dce00ac78780371efe015c1bb83751fba3af496e8f9904fa3cd404c8fae80af00bc01b827d1dce3dfc21b843d07a23cd41d4819b176100be01b80571f8600ac7878f7f085e191431e843d01b206e41cc8ebd0d4e0dd434d802f1ab9036612e803700ae191421b938301b21eec3f68fc300ce0d14a0680f51ce1036621b864504b600dc02b8fc300563c3c7bf842f0c7a10f406c8f990d4e071434d92dd07363f741bb8d7081b314447e140579f5e00ac7878f7f085e18f421e864b00ae06e41cc8ebd256e0dd406c8f990bda13fc2eb8d5881b33af40158f0f088210bc02387f1055e3f642b78e7105ee076c1658c1280af3ebc0158f0f1efe10bc3228437087a192c7738609038a096c2fd84ff04fa3e641e88f3525ba0ea41cd8fdd06ee351a01bc25d078a00dc02b80d91c660a4c7d780d91c663d7c06f841500ce00ac7879671010e0a0473880471e6a0b147cc80650e2a236c96c942f0b1e3f6a06fcf5f01ce3a5a06cc84f01f23d7c25587cf113620dc34a8fdf03663ebc02ec05b0a1a52ea02bc05d00ae0cc401583c501b201cc14f40d980ae0174198803704ba036406f883d062e039441187dd0056011c2858f071e5e1cbc4b98971269e4b6494694711cd23a542b7940881e31f0cb7a40df850e208a06cc05700ba0f1412e883d106e0c5c15f89712756036445c8f4281b3134c01582bf12e625c49a792d901b23c1c797928d28e250947348e951dc60104033944c81b34eac01585f9288e4f5402a84151df259c49468e5880bb097401588370502017470b8e431c561b9438680e50ad225c42fc93ab275d017607c805680b3191421b8e3480af097402c805d1e460b0c41b80571ede148454b897127560f347aa405d80ae1c4402e80d90e6501762858f5480b3097401b805900ae12ac3e7883d00ba037c290829301cb142c71540df8e22191421b873312e625c49a792d901be38d412d806d052638fc2ed8e0f020e06ec9b38e2a81bf00c4477896505f64d8a02ec25d006e016413d82931c360a544988f2e80b300ac4278efd09561f3c44d88370d2a017413d80591df1017601585210526385a02cc02b1e360a4c70b81b300b252ec783403784ba03c401b8057907a0c5a01bc03704ba067c06f80f100ba0c1c02c83dd0056015ca64897312e225e49a792d907b223bc23988371e36380c018823f12ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c1401e8037005e00cc018872d085e10f402b88070c0e356c963884880af001c00280010c96193c01586450c7a3c1401e802f006208c442988511e361ca436d86dd09e500f601585f70bf217ec78d803d1d9d00060038037005e00140198031046200ac4298851085e1914427843d0c961b94000870125ba1b6c1cc87090e521ccc3038973269e015c6b08d5b047e09a401d8d45101a3b2a02bc007005e1b9401b80050062214442982310066000438086db25ba1ca402b896d1ef20dd475b405780d63e2a000c007005e00dc002803304621cb4429885100021bf436d87291091000601b802f0dca0014018872d00ae3e0c7d98fe90e1e15a41bb897312e24d3c9d58849047e521c0008eeb09ee17dc01e4057800e00dc01786e5000a00cc01882310c8a10dc02b819901ee1c3c2b4805112e625c44bc934f27560f6411e948700b2398476d8071020e026202cc37717323bbc71f8071292d015e015843d085e00dc1cd803104ba357c44988951aba089c6a54033800e00c40028231005e00dc12e8645086e00cc37280591eee3e44387856912e625c44bc934f27560f649ca948717323acc76f8e27008601c4083827d00523d4494680571cc9016602c8f790e1e1b941df8569291e388c4b989711d5e01849d5830080b31b94a94805901120efc7db80df007e1b944288953269e0c547708715047e173c1b388050df61d847d940898dca21447158e3f1e6215a41b3897312a64d3c18a8ee10e2a173c40286fb0ec238da02cd5290dca01647db808901bf25cc54b882f1f7102260f980891d6d01660f995290dca2144798856906ce25cc4a983150b9e0224764882f100a09f437d80588113191421b825b00c3041c0dc8043114500ce015864f0c8a18f43258f031e0a1b8c0158eff00c23bf4019827d1c2d018638786e300563bfc2178437066215a41df948f12e2385c75293ab290e12b476781b5093206e45e640599d823ab4765870d092d00c6017882304ba00dc017800500b21fbc015843d085e0e6c37085210a16146c78380311c563eac3f88fb300c23ed4385932312e64d3c11d82c704fa3d52030c02b1e0e06ac3dc8f55050e0b1c668405992ea1484072850b0a36018402c878710450186285800710a621444118fb71f6a1c049e740598a1600ac38588231f6e3c1c96e8eb726464d4c9ca4005805e1cb401b802b054200bc01b825d0056001403087cf0696022402c80df01e2097c31e864f04ba001403087cf0f8a0d141a58059006e00bc044806701be03c42c1864b0c8a4d0c3dd80eb0e220d3c198843d0dca54044b9934f0d4e03f404382af0bda425448e97af047e38f46d28d2f1b164bb46e640fd80fe12da078c42f0c7a010495b940681d700ac7938ef91e723cf478a8973269e4e5475480df8af6174202cc25d006e00bc002806100b20226003834f06960d143e787c5085e191421b863d1206011c35380df259624b425192b70af64b74044808703d6049ca4691690d8e106206fc63d0c8a1a9c0238443085e10dc03380df0af64e0ca00892e81bf193c217863d256e3fac15740898056191432580670c12022448c4061805e1cb401b838e800b00bc01b825d109e03c40ca86e5000a15ec41780611e863c9c754870d272a06bca47934f214a3cac4b98495008e0abc399889b0b5603f2030c0050af620bc0ca871100c23e2c0cf8047055e1c049d1948d0322037c28d8f7d0ec615bc1718e6081bf173c37294c912ee4d1431485f91ef1018621e8437000a15ec015842f105e0f4c0ca844100c2037c0758047055e4e8c147851b1d721fc42b78ec105ee393c1658cdc851f001c21b8ac52c622472075ceb30a2a363206fc3ab105e3b2a030c7110dca4e540d78375291e23849a7935f12e60fa4a6483ab0a3620bc7e88fa10fe24c8c0814005886e065432280051e4e3b4c0d180611d524b740758f2a80c34e541ba88e126be0fa441780de800b06540028edb00c23abc41791031f15067e757948f1eed0186322843725ba03ac7bb40058c8a10dc00280611d464b7476f80eb8a2a096a030d395035e0dd4470935f07d220bc1d58ef2800b1b9442781a307520184a418f2501d623a4475851b269e0e8c9af939507d6125444d882f000a011c96e82af0b563ae2002cfa10bfa084c002419580563be43888eff109e0654767857b1d4a06bca478f03008e0abc4178f1b0756067c4bb93231e2647543f8825f9caa03d41c5419fa6be067c1f541958e2200ac1d480611e4a3c0c96e8ea5032a20bc2fe8f1a81e300bc01b802b062e03c477f8ef90e22097c07b857b1d9e508ca41425f80563bfc77c825f1d9e068c1d4941684bf00ac78c843d085e0e6c32786450c7a192c2bd85ef1d4a17646ac850b1e0903c601b80f10af603dc017803701e200ac21e842f0736357c015843d085e0e6c220863d0c96208c28d850b008e3eac7db93a30fe206e47d985ef055e3adc2b785d91cd20bdca0a419f892a15d444d40f1806e00bc322843704b60226322864b0c1210dc21e83d1005610bc1cd89750062142c0da8fb71e5e3b8c04483a90c2a351a018c50b033100be01780f1052e00c20cccfb706ee3de206cccd10ec2359a018c02f04ba03c401b803104fe036441d8e3e81b3386c0158e171c46214c428842f086e10f43f783770736036441a8e4281b3) (ReplayFast.packedGroup 6 0x2d8454f8025039e2a2455d835508a61b5436786c70db20aa449189ad0dc65122372c4110d3d1b8e32c888123f910d60a78483082230643a58a5c860b0c1410a86e2860b10d43718659029e120423f8485090611a4118822f146628f45318a411472115c33b888106aa0aa452e83051342008c42d8a4b0eba1b9443489b32ef23c741638f708dcb1dfcb494305935e246c4348f71060a3d1221ac14f0906225452e88951512225455d8895029e12143fb8b61086a2cea357c2a9276510d644a814f08fe2b440e7814f112a21fc2408a9f06aa115c2348437086a0aa4bbc891b1366268473986af0f062d2a371c025029e120c36a86cf0d8e1b6452b8ab70fee2cd439886e314463aec10689e88dc70814ac789e88d5716dc8564403880630620a7c411095a117c06ec4b50daa1b3c36386d90d3e225ca24821d1451009636386d9045e053c1d886ab100a1b8c06e814f004a27ba371c8970026006c2088f6d010d00960a783b10d8e1b643558805002600940a68897082212d442682970dad1b762d783108daf06a40d981b5202d1aae1d884978d06558a20fc20d14b90b4e4d489ad03da24ac169841f09410ec60a786ab1126270c343849707611b4e335962e8d57053c4f7822115ed125e335955f03a2053c00980250db25564355814d239e173495b842f08ca159432943b1892e0ec44e944978442086450643b1843626f20a7c14f0da61b5c10d8496829f1b5c0a786d30db9053e36b821b0dae1b4c0a7915d2aea0ec41988a29266a2b4455d8a9f25da2cea1d8c6d3029e28a4119c6d50d8e4ae423287730465053e36986d7082a053c60c86e104361b74aba8ad1092e1b543638775089a0ec41ef8aba876311ac118822f20aa48248d391dd09423d2490689270762246c1608a888dc30ce4544414f8da61b5c0a7835122ba1b761098a5c8db71a0caac46d38dae105436386d911261d2c369884d100a53dc109821b13f11b5e0a784150dae224c3a583db183221342dc833106960d143f78adb14de5b1454946d795ee053e20a86c70db2225c9f9814f052e213434185d0829f105444b81cb029e56022aaca5d040e28a226ac55509a9053e00980250cce19ac0a746d38d8e004c36c802111261d2c1ed8c19109a16e41a588050176585a366c3df15a11abe54493851651125e43f86af092e28a2362c2310026006c117899f18311ad644488fa8d63203430246af91062d82353c07520291a7e3a58c188beb05e42fa46518d0616bc35246478c0e182440381532b6118a6345942c8c23004c01080b7299602ea307c0852ccd18161aa97508bd701fc121829a8bd31e5c43e40f1865603c419245e38ff2415a132c02b10a6214414e8c1904ca00da2edc017001a02e2114c6890451174e4788f0902790fce1ac83f307391746ab188048b3b197448f4587891a4f3228cc685103a52acaeb44cd899a366c28c82271b0113be349849125c608ec29b886e899b14646c084cd04422f22269c48d09a1133628c8d81099a084c64944cd8b06367c28c8d8121fe1334213848d2a8e13bc68e44cd8cd61a1c354887f21fe2b44b4380eb19ba134c26645838cd6575a2b4c685133514662b48519112e366a28cc519042a324a2bec48106864b0200ac481002915a628c8c93042a56746cd451995a2142428c8d9a8a13117c33595470a124ada2a9c6910a3f4b2cb4381948a33117c1118bc903d63a6c6ca86131b31005620880148a2717240be860a8a13048c1e68ebe859f0b3cbb94507856202a4066955c8a0710340e244fd8d0a2244242887889e71e9c8cd44ef8426324c4418ad1044e086c6cd8c3b09a6337407580af0152006417144d3abfe16ac6c844d18d0e4f340039382899b457468e44b38b5e0f6a24bc66b2bd910fe3d0879b006d0eb61d683a923c510b68bd83ab22dd01ee040807b00511066a09915a87d720940bc860c879b022c0248006878f4b2c21384a2878b207c73743bf8fc6178c40243bb89b602c42bf43b38d0226721d1d3912ab1001e00392cc871f001c266436b800e0daa1c2c0072cc10dde003838486e3001cbde4357800e4f721a3c0071f250c76003956a8263001c0984317800e5e8a18ac0072ca50c4e00392fa8617001ca4f4307800e1fea180c0072dad0b8e00396a085c3001c49b42df800e5e02162c0072d290b0e00396d4857f001cb6d42af800e5b62155c0071f9d0a5600392da851f001c7b04287800e3822134c0072cf9097e00394cc84bb001cb18425b800e58fa11ec007295d08ee00393ec83e7001ca3441ab800e0d5a0cfc007087d06660038988832b001c74340fd800e388207bc007164d03c6003878481d7001c73140e5800e573206fc0071ef50266003878c8113001c7c0406b800e2062030c0072c51017e003932e80b3001c3b24057800e4cca02ac007282100f600393e0806f001c36d4029800e00a2019c68b1c2900c61fa936c805f4b945e682191879001602384ea8003001c0198031000a08c4017872d006e00ac429864f10a2191431e864b00023c14387803d00ae0d9c02c87290db625bc36e80f70ad201444b893ab290e277c27b8ecf1c2e015402f943d079e041c0dc8e8928d24cea02cc64b0c9e00ac322863d1e0a00f477f885110921c0496e88051d4a173c0d794bf0c51015e00280010c96193c01586450c7a)) (q (ReplayFast.packedGroup 6 0x97211ec0130e2908ee009823c8467004c11d41f3802607ca0ccc01303310656009819481ef004c07b40e58026039206fc01301bd026600980988113004c044406b802601aa030c01300c1017e009805e80b3004c02c40578026015a075c01301d501560098054806f004c01b4029802600a2117c7492919076e35586492ddd04160f381e9084e037631b9382807f076c85740258bb200ec0824021903a3f5a009c22f0042009406e8695007e004a117c021004a037434a8af7007f00fca01414f88f6451a012c021029e08bc012841f2b8e1b120a7c0dd15e2004c01f80dd2805004e06e822f04660c1400940dd845e053c3728232807f08bc01f402180420ea42088021075208bc06e43a987522bdc117869e8753517421a43058daa1b3c36386d9060a51221b8d2e311350c164428af684631054425422f875a0d3c1d882270aaa0dc4a0183d10f5e0eb436382310db2457471c96af15261eb457e8ac1060a587c0b9842703d62b841178aa9100a114c1aa87f71db248047fa919d13420ea41da8864845f08bc30843058762089c2aa837122ba2a4c1d687af1c722bf423d83d128065abc56087ad0d9e1b64574882d060a20344d98ff9069629bc308845705522aa41aa88a487630eb41a285550d9a0f44a018611156e0dc457887af075a0cc454d83b10f7a38e45ad47bd889a220cb578acb25da0f7c59a84a103d6249c21389af2c3e39cc5a247af875a0d2c2aa87af15e20eb43e787bb10fe2a0c3de8a9b042657fc52b941f16451ef61a283ac8f5f15541138371075a1f3c3dd887f22ba0d2c5498a6f2bfe507c56d46cd86960eb22aad5c9075b0eb457b8227043608845aa8a290d9a27ba1d6c7bd16aa0eb43d78554875b1ef45aa86cd07591ef610e8223042a28a44f78a5d1d363aec5a58613167508be09a840d045d0eb61d687af912e1ccc012461188c604d4308943e8f5b22144408afc8f4f0914b524705860e1e9a1e5c5c10d12237a190c6672b4903c63cc834501e2098cb7640f18f4203c4419882522ba1eb41a2874b0f321e84078883708220f2c3ec40f18f320d14190832904c61d2c60c87a1104a20848ae80f128520c1c38287ad8b821a2433790ab25924cecac64705868a1d2c3cc80f10fa622549fb83cb8b6609968ae892c81e31e641a283210d121d2c60c87a11042205c8ae85c10eba01f42cc85b30f8621343b2830704ca067c078853d0ca61204337892c86430d143a58c190f42208440b87990b821a2438287db109a1d943ec875d01ca0c1c40182650b1601f4a7886532b1a0c8433783cb28ae12d42334705868a1d2c60c87a11042205c41787050b1614f4be393f70dfa00da3d3c66f00ae4b22382c7a1105e034c06683450e9630644128821102e457434487a727ee50a42d880372b1a1c149e3807f06291c1606980cd183208f4003816d0be2021c38282a48f4f1e6434487c30b291e86344899c8f1b224caaf4787819e0324014830111c91e163a583450eef0a8c022829c8df31be49c14105820a29aa3bac5c3014d1d963a397188ab71d842ad476386824be23afc011001a062a3a8c11303b91d0e40196bf0ba51cde443951f0802207c3c4878f060e211a39ac1df12b10b0e24382c2857f0fd415f46ab8cda1aaa1ddc67107751cce22d87348e6314343fc472f87c2591a372c34f0dc917d620085f48a271a34289472388ba5c522f4c48f0bd1130e33384c2806b06ec01a471b8cfe56ba0cfc433033d1c5e2668c3a878b22241e243e7885e0f9a29cc7690a7108ae0158efc801708ac005425f815e097a211d68728b1107620e84228e2b074ca6c471388e6534a06fc48701bd0b0eb7282c288774434b2f42bf890e0afa1bbc46306ed0d1e1478346882f10ecbdf4369882e0da2388c4571ed11c3676193a08e171bcc9924709881a5492378c34f2afd1106200973e84b71024add4235846a096a0cfc441033d066644381988ddb17042c946eb8d125c02374c48511160cb2370c2b11f891b36ae380248807123c201443595e2107e205802486ff0f7c1aa837e88071e9c19343d1af2e089ca2e43b1846a11ac2368acb2eb62a6a1d6c41f13dd0dc61b88a43044e295a1b8c21504262bc2182c8811ce508be11a822f08c20e62010c21b004104f6342960c807f105434f4021844e288cae48a28803710344234013829e1b1c1188013003608d411780210dc2064420a8c192f5a1d2c3a78403060a0d9c09e948d007e0dc470e839f03720f4437483ad106a415400491b5246a54a490d403f846208bc41d883123ca46d4907923724360eac378803f2a250c160a786e1082a30643a583b10d9a0c1441d84348d9b20d421ac22702190c160a783b10dc2105460c874b08065eb4118830503720f5c1d6822715950c160a783b10dc2105460c874b08061d3c182889b086a1bac3668227156d1bae117920b2272469c1bd8aba8dd3086c5044305860a211a370c6e108161b12370c14f07620884370416786aa059a370c22713d110d6118823509165d62216c52d053214aa201c6e115ed0c160a7822f20aa00245578ad522ca4bdc8da414f846a08bc0a78427060a101c1cd90f108050eb621a83ad085a45d21d6c3b5075a477221ad20d075a45ea17fc9af12360bfc4344305829e11fc18286e515a10c1621a8305029e120424284690dca) (q (ReplayFast.packedGroup 6 0x4b2c1e38061086e529226cd7830a561364147496b8552053a439c76110e5008e4b5868d044e1a6c4ea848304b2208c9c189e10c3e276401189db0ce24c841e6948a804725ac33b8659097e12ec25e802312ba25b47d340239342008c4e5893313e125b62d889f0898b032c262496b842a27124b3c22515c525961138aea92bf05e4412960e92b311fc4a9c45f0de1253e1e6938292735a141194937812622ca499c895069a5382498c173026a140a497c22715fd24862e4817d025a52f23c7c78f0065247e43f8321144a22144408a0f145e5ab45154917897212f43e29786922b089c57148a986421964454491385c207ea3e6c4b9097a291451a8a4d110a1f323c3c2e10f0d240e1138a4491d304dc0f5958911d123c6241825c91df3aec475c21315e523a6b0b84290156541c1708029084e2396acb81fa91c712340f981fa91b70b84a22470589221c144f848b9842e2712053c8b9014d230e34988229173171411948b58642470c5ab48b380ae46f2458c89b021922be1068a589153198459248a38cf611dc40681590c020f841aa8912911b117c241843e9047117c24183ac8f832254399478789060374a4547158e66411232fc45f09061bc2190c71510460c8432f88ae8e2b1e1c0f887c10e2a21d630a891c8f0f197c45883210e2a223458d8a490c5e127c75f465f8f821e1c43a81cd0cbe228c30a867b0d8e254419087c10e2a292409181530c02185c563957513b1228e38a81f1123a1e1c446c6150f8121d64588e510f0e1f0438a88750c2a2c1243ac78706421f0438a8875039e22341d48615149122363e087150c2a285243ac88d0f0e22c44548321097212f443a89410aae15643ae8761012e55245158a0108ba0d34a82858c911b22c432a95808f0f22c419087c110461e1c50f88a31166196c44648b390460c841d48a53039e552404b88b1115212e425f84bd12be250c2ac888d9ca22c823c3c88d0f82197c45888a9104639443c38b20911b208c22c87c10cbe22c445483210cfe294c3998e51156a2c84050811f2aae2232458c897064122a61908897115122be5a8888f16990c863e0882306421c5456b861515d522a62d083da90eb12fc25e867b12b91f06190887515c61a0c19087c12ab1228e411867b0cfe287c1d48a5290eb0c4424b8874911b12e425e80a10cc6156243ec89712ad1e1e25c84bf097a0734050878690eb16cc59e4865963e3aec4ed48238d02208c33586a9112e2192439c4b9097a1984ad9938490cb0c84340882315f219acad148238642208cae48af890472194602882290df293474d89da90cb301451548238432081c4f88e9b14bd206629b8d2d0b82075c0ea881902ee563240cc05f005213942f64321ab920c82409c061294d202600086528ff7124412e4321864215d459543218642160cae488128faf13b426146a5911a1a143ca85b326261a92190c7d710321fec1908a5f041e27c23fdc8190fae199c3fd86671012585c99a80970972220c4328a351046156a432c661097212fc25e81cf0cfe257c4a18559104716849cb48198fae20645b18883043628ac8ae8aa12bfe2a2c99a822113e1206634387d70b661df21dac465119a02a495b80af0769204e10d8a2a8faf204c3eb85431032188c30a882313e22d3410d96212c3e28ac213866b23a203440754823903218543118687112625843548639043626fcbcf8a1e90331c5458b88930e2a258410d8a148faf204c59e81f1043616cc3eb48139026572459e48139012084c335871514be292430a88932abe294a404c213043627ea3fdd5a516c51fe633f895c8fdb049c17147e7897e12f433d89b91ce51ebe3358465119a0f3495b47158e2a086c3d747e3866e4ec23d9c59314f659442e385c90f665e2c14784e104651f7631c85928faf287487f8a4e8f9b4e143b087c59352250c2af47c191262be23dec7ef10b61d749bb47af8b5e0c442dd8af88f5b14fc2958531008e01823c3d5310ab1180625f84bb101a180239dc81d22b51cde33493388e2b58bc33585bb14551c2e346958c8e0b1a3cb2146e585b602ea36cc35907e257a492980288dab0ac4214835f05e21d8c02580288d9f158c848936a8d9b0d2c120965a8d8f12f425f891e8d8b16ac98041db89ae19b409b957103b652d42e285c300b202ac03d873b0a651aae64782151afd1a7e19e8e4a8c231a1c2b6c30127050ad639f8241257a1c2c43a82b50ffa00da2aac56d2f51131634885370ce208cc2628437085e4e0c00392b6898b074426286528aa717f42fc917e828f00a40a3814d015238b228fc46509450cbe218832e8a131a0c2d5908889df45fc2fc918489a71d54b86437b8082019c89280eb2ce108fe1bd964b047d004e009870489a3004c3c3443f8026154a21ac0130e6d0f3600983cc80f7004c03d441f802610fa1e8c01309dd0ed600984d28763004c26843ad8026147a1d4c0130a110e9e00983a6800f004c003438f80260e3a1b5c01306d50e16009838486ef004c1bb435780260d5a1a3c013068d0c5e00987e6862b004c18b430b80260c52183c01306150c1600983068603004c18042e380260b8a170c01305c10b7e00982de858b004c16242bf80260afa157c013055d0aae00982aa852b004c14a428f80260a3a143c013050d09a6009826884bf004c12f425d8026) (ReplayFast.packedGroup 6 0x19e45428697164a22a44814697ab1202ac10882e111c919e6190862590fe220c08694e916b9106e097802306422894337841b041e0c840118a2511de27aa2abc1750421106ea458af2828705044b683cd0e1504be1908023144a106c0ef8143157204dc4f58141025e189452c8233087e4b8c4b6848916ba155c5a346258642008c5128137041a27aa310c88b111e043230dc89516ad15663cc88b088370c840118a250cde106c4bf8af28aaf228c56644bb8bfa4992101c68d00c2080a210cb572c2a2d7220dc3210046289409b83d1844227aa011c659004508962d4949a80470894011891e865b120c209838504b908960118a2b00460cb450a8619143e5854517861f143a03c450286770b82089420d86c7039e27ec74d83d0883711ec33b8225004626cc4338215100e42dc4fd432d80460cb450f8613143a1d242d884bb0a56135c50c85a5250a22541e8c227141d0cb601185b1044a12ecb0a83eb145e282c33b847712e208544d989fb0d8e05cc3d98fba8453170411485372dde0f349c342258046088c4df421f8c3e2472108c0ab016200a2011c023043e0844112832d0c42186c5a086e916610cb64fa89e10dd2184c4f24225842208944fa89d513c2184c4f288b9103a1c12112c62112cd084634e822508be3b0c25d821113ea1ba444589e5208a55cc4e289cf0312057c8ca42118c4a186c108832d14a61ba4532432d91860cb2112c3d10c4a186c112821115ae2bac4b78a4487a3089c4ea432d963625bc5a8421f844e196425e84bf0d2e008c20d89a112ba073c196821f0cde3aec0f5892f15ba2914217958907a1106e196869d0cb2106c75d81eb026e111c42c87ef29ca089c56e8aeb1fc6186456b441b865a089c10f432d8d361a7434b8659097212fc25e854310e6155c3ae89730842106c4ae89410ab2025cb0b943f24f625244b289150c263b6455a8a6d065a1194ae5441b88421a5c34e869b12e619642ab875d10e6150c0e7896912ea25f40e7896924f61a7448b804d015213c437b841b11b6293a20dc6590d3a106c42c87ef0c263b6433c8135111925d653e8a8f146a184c4228a7e92d34cd475d822714e1108634b869d0d3625cc32c84b9097e12f44ba80970ab225044a1895d12d221643f7931f039e10844becb4114ca184c76c8b5112622afa210c4b91f46259409a8eb10bb210824b2c4211db225924bac6970d3a1a6c4b9865910e6585ca1f8949122a184c76c8ab5108a25d248ad61714fa2cf424d891492e719642ab875d10e6150c25c84bf097a26844d4895d1286156404b9617287e252448b8fa3084212e47d1865912ca219408981e7110e11945454965910e2af248bd61724f6245a4a4cb41157e25945474917a87e073c32c8917129228d451f896588ca578c43249498c261244b0f8ab5169a221c0cc87f70e023fd248bd61714fa293c23282f7288a079c159813305c1240e3b08916911b10341cf4865897212fc3fb8ed90f9b4eec2ee4679956a2af440e8887108510864438b3c843f087c21088450f9a19e43748a448f9b21143458659097212fc25e86e915c62b7452286712572542c0e78a711556257440e84570fee25244d085dd10b2044c43f9657256d108610f8b2f15fe2d0433895892642187ca4580ab1636049c03d84132c1200a210fc4210d662d443098b408047008c48187cd111a184c30d88810d36087c1138864843f3aec10f8b3c90cb2b8c56e933510e629c210fcebb10ca21cc44a821f14f9223630d888113b61a6c43989cb13e2089c10a89d5126627120edc5b703b51f3648186130c36089c10a8965111a29143e68ebb1389259699094b715c604dc4ea488d9206186c30c8613044e25944f0888d13a9259605580b10ce20b844b28b090842522c209812700f607224b2cebb03d604dc56b84272cfe5bba481c8810cee240c59089650446089c4f28aeb1d76542c5988ed91569259632c84b9097e12f44d089a712ba25340e78a5312ca02c40558223044e27945758ebb2a161e1c5988ab502261fdc2ee4965a6422592481c69b110219dc32c84bf097a21cc53f8b4d12e6240c4d0497391021a6c4398a7f08ca196425c84bd12e6156404b851f03ce19bc59886211db2279409a8ab492e7196433b88810d362d344398a7f097e12f44a0890392ba073c529893312c9155e25c84bf097a155c4a189a912d2216a3e6ca530c26293a210caeb0c262b8a011c023110219dc32c81d1097e12f42108ebb03d64cd4b0b94e5084e111c21780970fde587c42c89a112ba073c3c187cc8843008c4b984211d3605ccb0f84691262220433b860d100e219c4d989a31db2089c555486f8116070cacb80410051108630f81911102108409a91112a1650fc04b8903080a07140e58177008200a40548215097221bc51a85a50ab5240e8888215149250fc04b950b026a19643e6840d015201ec0e54421910219dc32c84bf097a10844ba8ed9134225740e789028843220433b8659097212fc25e89751db21fdc4d089a7135e25744a684210bba219c089880726f6522a4bac215147d25ce01189151d36085452740238446008a4b8c86710d2201c3bf931a92df1a3476185c10cde074404992c9256e17b40f487ff084e10bc26f83bf2706023c03040938d1a17040a0896d01260184385496d8d1a170433781d103fa)))) (q (q (ReplayFast.packedGroup 6 0x32c24a0c4cb092a253c10a821d1152457460548a9899612544a789a50035132e4548941099625924a0c2271151132e8ae84ca91532504265c4cb12de22a44b2c213196122a64b784cb003637cc454821b18c234f44b293351bd60374b578d6d25da365a4b2cd032bfe25924b7c227099525a62329794928336ec10a8940929f006c265894f2c0a37ca4b3d5931be5259630d8de0929f006c4a7821d2c0a318a26dc25d0b52136c0408532929f08544a7495184224c824a7c01b129e5814659494f8036202e209848304ba04cc3c3c07f03951e061a489808d5b564c6594675a6063b62265c01b1b76349410a821d1936310c2658ce50d5a253a265cdbb043a310c10a8c9b00364ae46d685a51a4a36f43c38951266a36d495c8dad08ca2b9cb5791c31afa36fc33a847301ba35442298ed906aa268430f89af1b46219c43485b10e921dfc3c08f570faa489c48d876d10160a9cb4f84cb2425254e054863905c60b840884951869636f24a7c61b1b59252622f8209882608224a0d15d193524be1a582a28c371a44ac48671098a51fc30d83c6923f104c24194c11116265c16ec6792e4a097216bc2d705ba111248bc8350e8e107c7eb49158c6e4742481c9030146028460e490399ee027c62b46ad8f0e57fa32fc133015e1ae200dc65f00361ab410d8b752baa2fda477c85126e123ae1228706876b19ac1da46978d2e5232457c8831bed006e11086ac8017006c005480b8036202a453c01b114d22363f78f888d5b22345e9865f11d61ab43108b8b115e081c5ba46ad913222bc5ba820717162f9c4578b750d0e1ccc356956317722e7422a8bec91d722345fb46ad88ba120c44b86ac915f55dc5fb488d911a23ac45744bd88ba12f2475c2190cbe23966028c62918719743fb9772915f223445748b9866a0aa438848b58ffa200414748af8432310a446c65f111a22bcabb88b484f31bcc13c43f786920fda45ac20d196522be446820d193522b695091692785223632f95d50cbe0ea46de465f911a2fd432f82211b7522a643f88831c7237d2451c465087d223632f8223044e2f4a370c3410dc11e1e43f87871c721c5243cc1f32df921ce29f969690cb20bc7eb4715910a36f232fc8651be61c54432865f17ea086463048658e2a088c5fb8483043a254c5ba48198906169a3fcc47b1fcd0a56b4482948fcf53c4394826110591ef63de88588f8b0ce4bcd4787910222146df47158e2a2fd41068cb08e2b08541118b8a8e1712144458ca684b7096c12e470591161c52366c48d0b0e4e0c0b481f28c2319acaa392b700921224308808b27991b1e07286d481bb5a14975943f026a18e405482e101ba10c408882e287ef11fc1fb89808d371d2c366884a8cf31a3c33c46978022173233cc879102a0a1a314c40d2a4118964498e908c4319a42dc8e4c8c3702ac170432b81320caa300c889031912fe44b9572897b0d3444a92a886431c04274401b8036087419044218e9621321bfc821102e00da190c32106fe2bcc10d801a86ff006c33283210036073425e86c712a210844f584bf168e081c52c832106fe2d74241869127064b7c0a98601159912fe190801b084227ac74d820714b112f6190837f16ba19fc52c867b168e3a6c4f584218432006a20dc1730c510f4643f94e902190dfe45a832114b20c8447583210c410dae3368818825f14dc2d496748047049c162401b8642008c51284bf097a04bc59b836b14b2073c32e837f168e185430b867d162227ac4ae89a107a22d7400d887f0fce3b645668ab9080204d495a43d18642008c1b58a59025e2cdc1bf8b470c2e27ac51286b311d50dfe1bf832100460dac52c82130c362bca1bfc32100460f444f5842100370c84011812f166e19741b58a59039e12fc25e867f06fe16744d089b308362bcc22688831db2216473c8ab90fde201c00d441b8642008cac7834f16ad0f46011832106d622ba1bfc1cf097e12f43fc436b8642008c0978b37144a0dac1bf94b703ce2c942328a8501461a6a1bfc32100460dfc5798a2506d604bc59b811307a2109c219849109462d7431d841b157204d4096813f13d60b1430b81f7168e4d2c03043d182260c84011837f15e604bc59b8a250cba18944328ab9026a0f42312c32100460dfc3128af286ff008c1908a2506d604bc59b84830d7225fc31b92cb2d0e0dfc43f976486ff044c32e8321004628944328ab901960c1a1b5c321004604bc59b8a2506d6044c0f0837f15e6120c32e84b9168e185c4f592eb2bbe2ae443f88648973120c346894f04b10dfe190802307a20c840118a2506d60784089812f166e12e425f92eb15721a4496f8acd0cba1fdc2ee88ad06fd106e32e888310c90dae1908023025e2cdc512865d06d62c9433880b10156522c95b8f5d15e610a42138ab90cf2219408d89eb05c25a0434b436b80460c845128097025e2cdc20d86390c6e1a6c54280af01520dac579822113d60b8406e81fd08620444437436b8642008c51280a9015e0dac3c38b470c2e27aa34dc65d064212e425e87610abe251c4a181e313524e14763887f0fee2ae43998af325ce220c54e8b5d1cae2d5a20dc0230642289432e84b9097a4adc7ae846515722a143fb87610f8a3b1a097c32100462894337812f08362964a458af3044207a495b89eb012e10a421384652a0e) (q (ReplayFast.packedGroup 6 0x1f9e23d89648f0318ec9a5460b85620cf423293608bd31efc2c9416d82ee05b21f8c0a907e116363cc93fa893705dc30443eb866e4bb21eac2b1067a0bba104c1772b35042634a8109041224b49f88251843a0854ac98c0e8413042410483eb002a5cf2104c20907d621fcab38109044e085464f846507aa082e4408ca084130fac1288109044e085464f846507d6082410543d58d1617a4413882b01ca1e9c1a3420b82120854113846503d632641f583410b1a32241058ca10f2e4f62105c67712d20fac15881090d2a1fdc76c84531342269c4d789090c161aac4128179090e100410583d5024a0d4c24d460b92d2119423b835510ce201c092849b256e079c31c86370152182c0b6c16d0051126e2328113024e0e04014823701520bba1f5c1090f020fac3f3849b11431a542bb449b8936088c10a888117211f9e084878107d6564c10a86e90c8f220465c456782da049c0e243eb8f0204241f5858d0d2a15dc1a6957a897b00f422243eb842a088c3c0810907d62df45bf8223042a1ba45c8868908f619dc34a8577069a12f444a8567170212d45c4835507ba170432343eb8f02564c75d8215021232bc08487810dd208544508c77190e3b6433b89a1135e0fac63c847710ce21a4403877f024a456c31c87e70f7d22863c095930dd208540848cb90d120854084867708f6323476c89a1135e219c43488070efe522430381252c3218e43f3d40d0a3d1e063c08109042a089c64f88812c2a32823c0c215044e0424b9e87811942585464f4781842a089c23281eb193231ec2c68c89042a089c23d8567193d16364b492eb222250fc31c80a9005205dc2c945678cee3b644d0861f135e228448e410983a61a340c1856708ca4ae42c6848d05624b2c9c180c900c202bcb4281e70a3e013c31e82ef05ee11141a0954d02111ab617782f30de655422c6c6ad09063a6c2b382230f0221fc2c68933208a1f164408bfc8f03088c2b386ad0cb21f9c3468483270605f412c88231d36060c3748bcb17e61f141198bbf015e0d543fb86b9022656ac1ee87808fcf088c35687e70acd24ce3e282588fcf096449987c51d362ef433b868d09064e0c0be825910463a6c0c18939174e2eac23b87e692731a344118e9b17e211ec33b868d09064e0c0be82590fcf3b644d089af10ce201c11980af26f625fa0a1c4650cde147c0a192b682cf0f840b346ad8d5a089c11187e710fe220447d8bd88fcf1ab411182271752060c5e084730ace1a343f38bd912de4b2c0fe843302fa25b45eb874b069624e45d9840b04824bd412f92bc92db3a044b6496f83062f04239846501a206543e28965976624e65e88bd70cee3b644d0936f135e22862d8897090ef2484b4282c504660604030803d10e51f9e47d888717ad1f1649089388d5b1ab42b347b382e61832356c969004705cc20a80232c751a6e23295448acf159c9e485b982e610540e4807f2c4205cc34680cb11420b8a265c5b10f650dbe1b7977887e302bc01442b987e209041ac8fb10706494cb3482b3025a00a209ece990f2e123c3a588871f8221dc40a80e48037132c198801b0d5a1a6c9f983310f8a259409e88930e9610543f387e1109a212c400808901321f642dc877b14d20ae441684872bc11f9e3a584150fc221343f3884a92cf1ca4416496592e634123e2c7c513091a6e35684cb0662006c9f9869a84c7098c03c975492071d2c20a97428d371ab434d8903129f16cc3cc93132b49240e34d915d129e36f234dc4cb12061ab4198801b2baa259434d82070436326a34dc8932aea53dc20a874b10961a6c42687e12e82596a4b2cc43066e309a356c6ad09960cc400d89652b2237ca356c01b099625944c189650036132c356896706621204207898112dd259e4b38983866256424b3cd3f066a3412356c9650996006c356896718c2117419892ff040e32c24b3c6ad12ca132c00d8967042a0874605496f843a318a4b3c45d06624bfa356c01b12ca259c00d89650cbe23c410a86ac92cb25bc4ba8965044e25d24bec74b110e25f24bac96f12e925f640d8b930f2a205407287d292eb36ec10a8c9a92df132c4b7897513064cdc4be8339183a0874681498599820cdc672498392fa0cdc613821d1a7925f66dd821d188525d68ae897483e71234158846512d21be447181f305c25a6496546f982d2049c37c4975899625d419b82271a7925d626587c5003625bc6dd8ce5266a36d43a5861f1b4616c4042853092e70ce46de496f89964574481cd3f066e36f2465c483112a577a454c4832bed0ef61de89b4850f1ffc1438865883e2192265c8a9119625bc26548e580d2063a465c8cb0aea132a465c4cb1152301445484cb11ca232c1038cb29197225c00d841308b219940ec84832d3a11744818de31196077408981cb00fe0972465c8cb03da34fc45c8d0481c30384824496f80360d0c9f948e5899622a4ac188e492833afc2c783109153132c4548941043645744a795a50cd6084c605494f842632ca4a0d15d193625041038c42928319acad28dbc915f19ac4b4846501d64adc00b87ec915322a4ae484ca915322a46de821b18c522a64548941115e36f24a0c4cb003625042ba8d051a7e57fc6f149418cd625a423280eb256e005c6de82130fda32ca454c5830997132c24a894f128222a4630820722ba) (ReplayFast.packedGroup 6 0x222406086b50cd6108a0c2d15d030916465fe888317ad108e3498491109e4b8c2c884228ddf1a4c24894452d0e592211fc6ef047d23ee47d8c2f0236315247dc1170232358a451c45f2ec1221622d957285871e6416140838682122423281d30562020a15cc84f05711d8e9c28ce886d30da4bbc4083810623bc3b680e50132597236ac74b125d020e1a082b1091211940e8876305e20f9c0548083088a0c9406786d48fdb122445147e789060d243f347eba2ba308a2f9c34519a50f2e1138b948027004c8ae85f2860b0f2c18247e7882226023e5c881110a33aa3c9c3450f265b7a3ddc76118e917ce450801326fa17ccb9e47b78056020a105c88504151bc64408c488027004c37487b700261eec2418223043a2dc422f86f117d51eee10a8223170d1ede3dd87b70f93088c5d747c5842a088c5be47bb8f6e088c3e281090f7357fc5d0473b8a6a1cea3dbd72d00250dfe2d8837e8f5b028c5ff478fa70a31d23c0c45913d91dd601e89de8573119415c41d583aa5df21bdc37b28310ad609987ec828b102c15a406f80de051239dc1d12efd1c2e23095c48d37102434d46b1882a4ad2131c34504c51a7e1a589028c9b0d2c4be460990a21dd21e3c477078d1386443878e8997116c385441985621a7a1dfc701077d0b4e22582d284bf0bb412f43c782b21ac21d1c66707450dfe3a496a706fe0f1c26589f10a560a4c4ff86fd0fb50f1e34687490b2e1eb4b28437f8b821a242d8874922b65e0c29584dd06fe0a3c9584371904a2772009c227002509265f88bbd25da1c5a0f2c0612705004eb9e822300262f640848b9511020612009c183002623ea0c2cbcf2bfe2ea20a2cd29066a33a206bd2cb08661e041e34091ad22200401b406f866e0ce4662401383ca004c03780d70e9216c4295809114121bb449c927b2d8d024626585b10e925a440c280910b32092414740d7ae7a004c34480d7028a28243069383105e10c4213970912dd051634a801300de035cb48817d11362074270406fae7a004c0f2814501960344994806f267a237c1bb93c8828b004c0f2868901ae051430494130f721efa0a2c1450d120604037943d29f21eda06bc69506e101be3a5840b0b35004e0f28109002601bc3a496a70b62132c2958ea7008e02440c28067141227a4ba440918d12165c20c8a052cb501be34480132f061a5444d881d0e7618342e484e125c65cf2009c87f0002079434481090f764ca4b0a8013298e5e44bd881850926182450486390c9219342e087eb239e119c22287590122165406b87c900dd004e3dd93292c2a21fc0e980130b1600049e4977f0fcd004e3dd932901a21f2c3c580cb2c2a21fc00993c88f971a242ca8a050c920794994961514061f2a3ddd73d0d12042434a92e32596226c21387bb0f72167cb3d853f140d1eeea3f81810d124b2c34a92e3113607942cb8599140a1e4413887ba89971d2426596a6941320dc3064a05906e52223e5c69511361eee3a5859b853a0a8c022808683cb166c08483510f961f3c3dd8689140a5a440a2827d00ce4ac42ca872b03ca00dc324853f16b218240218060940b4f2408483512c2a166c3e787bb0d1221fc95885950c9214fc304806d00271f9c1e580128fcf088c1138bd90fce2ea22cdca0502120d4421386890f761f3c2cd853f2882281e91793c8940b4aacb9e40838562020a501c68914035ee42c949ff808e13c225ec7e909791ea642996e28e57208439547559e123a3c17846c78eaa1c7c3d587a886c3120c4fa408384da0d84041844486c30d8413786c693fb17042f7915a93f71bccb8d44398872044401e438384820e0c97a49f78b8227e44fb808693f3011c02185ec93ef01a4ac6436b8d120daa35bc29f0d6e4cf22f7c82f0bdd27d6344938302fa08ca4f8c9f1109927ce91385152425237e31c863711bd27c6295853113df011c7b949ed88a630ca037c06f00ce0a8a4f5c6bf29c5278e32689e293d3501430649e79102321a1c8c7e1072127962c486528dff5034036860c85eb0bd437f82ee93c7192c3f5844493c3193cb3a49df80520fc49a54873856621ca4eec37f0fd254ea4edc8811b6527664408d5693af148428a905893ab22144408dc493a7085464f47399af635e42648d768a731dbc29c87d30e7200da4e8c73d0475273e31c8f9a938b1dbc4e249cd8d12272e14784d8939320043a0884c938b0d2cb5449c382e6588418a8502899716c48e684ca938311847cf49bf8e4214c24dec337185526e63a3975688831d2c22049b1866e34e226cc5370b5a1652097c5ad0d121d2426c812e899716c434484cb00c2032c92440ad830202b24d5c4df0a5d267e023941c9267017c2f7479b808a1c1a056c23301591cf60ea96ce815b24cc056802889c306147eb82330b1e1e6c20f84e10e7a14aa4cdc5310a5a1bdc278499985ea0bcc027803c932b20ac0f3499388ca4ada4c8d1692542079a4c7c337175d2636150927b0a5d2626120834b25791dc63b88f0c930b18e4a844771ab5253923b4c7710ed200da499c93300510e861d088330731260e4178837073925fea9d87728a8315041bf497388e211ec68a482b815220aa3e3c7c70b7925be119896d8b92164a4b2d36b008614ba39ec73d0e8a00da49cc8210c190bde01582f6926700f429d482b815e0182413ced91b71))) (q (ReplayFast.packedGroup 6 0xc66116831902621bbc40586d88ddf08b4b0283198262089c663833505521bbc18c8d4c8ddf04c4113822d0c360ae236cc21d18650d5e4408d74845b04c4116835687431a4422f8963098a5aea1abc22317790c4e2418980845b089c098822d0822089c09895fd0459095e14e877704ad0ae610e8c2c845b088c5d94131845a04c431482b8845b04c415c822d057204c418983511cbe265c24896c904b90c4e8e1813085b7200420f42b98262132c09886930922213c0e993c925c65114b4384632ebe032c009830703ce1b6415c9685046a0c4c16d86ef06ae0e8441e8e408db310ec4bd86d8852b20346c04131844e0a5410e81310dc7101447881390f0d0e5e20292eb2a1604d4a1f80dd0c6e165cb5d413182621bc4206950b01ba276c3e5830d85520cd4b5a81718fde1fea098c397189210340b881091886184c3488c41100604c418692ca82e319dc2068c1518220aa40b88c351386310c73989b313461b8c3f7830d04aa0972186c9c3188610c421387090c2631020b8c47b06b2588c0b88e3d0186201c1298867259e0c321cbc13508c607ac498801b0d62184c30c8da0852b089c10e829504462db45eb8695072e3b0c0ff43978026248416a82cc852b116c203822310ba215c14a84831302116c34896bb27065a1c06583070d720e5ca77964890bb1f045bc429589060a5242bc013097319c4a4584b9094508a63c180010b5208a4376481f8b5a1e0c4f084e38f2214dc304828f00b2138cb5c433388960ccca2948198e2e39cc631414f8efe053a3f9c041280d18a69718491081a1fcc12e831529a218a43fe88648feb1fbca6887f48ff73c04adc82348feb08d477b47f3892219e431481390ff5165ea0c81ca859b16b434685370466165a060c1d3109e12440608e4125c60b34a2247818cfe057c40693f886fb0d5422789290f02241c1be4797910e1e5c3ec478d83962ac4426403f807e44e23c0c9271252246c4d18856859f114c4d182ce8b0b14d426385848adb12242b647598852044238dd053034a452a35ac0c1106a3f5a166c75905991a1634289d7125d1a16288851b0a3a416a32dd0750a16419a317c05109d90d7eb7d8da482570d7c095959e8aff1004a36449f93ba00da24bc4e50afd080e29f820288472494b7c43b78c2a36921b2c47125ad0ab63a382450549050e8ae8cb6822b04a409c8028801711641aa81150fe60de43fa88a5076e0ab40054027804e050c6028beb0846125c24f812302fa060c24183a903a61a0444b95e52abe1ccc31e978306ca1c6c5bc8bc917e22ef40e680a108ee1154aad83551742231448d845d28d5127e75f849f17f916ee2d787b8893f18bc448849e892f301424b938089fb19acafd44978cd657ec211c4971132579c24b842317ce2f942dd861517b5108e24b957709fa196c4f8878d0d6a02f433088990b6645742118bab16e62e6c23d81cd0ec222e419a82a92d6a23e4a2a88ab0e6607741b98bb6884727c40918899092a16ec39988190296168c2648423212e432c93d97a909d613a4819838b21be1d7c38090dd214a21541fd924c8cb7125c44c85b32152196c3cc93128cb7125c44c90a92aee196c1a6957c8cb716cc44680bd0d6a16ec48e85a30992432c27597b1286d13f6abb84fd13e2223c3e089de89fb223c40f449797d6125c00d889717e2196c2df84fd17fa19ec34283a90e662de45de8781039a02843fb811f2ab6231446488cf12ba25344d685dd0a922172342d583270113f65f88897090a1a1427e95f32e62132c5bc9381177a052c0508ebf02461fdc22a811f0ebe2e84892845d213620cc25848f3a60a556a446cb89040e2dca40fcb7b040e2e4240ccb9716de2f7422a8bb48f734c4c862478d88b2115c5b4471b88a611645b546119ce64b14a3b45918cd61e32211d0e3254249c20a1c1432b92009a1d8c4c90146156a124c76104924e12180d683270909267d489a882872fac5eb802706024f4410d8b790cd60ed44668465256e2ebc4c780a9015e184423683b108462f24330843117fa164438d8e7317ee050c43b82488e3711344d989bb134624ac42c84a10fde0f741ef8ef717790ebe5ac82ae8603009c9e88beb17ae086c5bc830110fe16442489539103e108a180c7b922ba2eba041c8890181009e5fc8083004e2064041802717f22fa45cf8a0310fe223c5fd87331776537c05184570ec2198419a82a9117211ecb5a88f90fee22ac3488bef10462ddc0e681dd06e65152013c08317f22fa45c693f108be0c040138b9e8603073c3b080a308ae2254ab995db178e2eb423a82a9018e0cd445c945511e6234447e888f061a2fec1d7871a81072fe45f48bd5096e2e0c041893923862fec180833729bd0c065018b9f17aa2f1c330830117762234739887717e90c06235844d07be20442508bef124e050c4d7955481072f5424491c317f6220c5018b9f08ca020c5d686910fda4b2c9c1968717de032c0bd830107e25a140f38bbb0086013c19b8bd5110611c440883dd0696573a501d5ff29bd22364d989a32f0e2234b2241e58d1a07924ffd15d170527c644c824a93db1a1cab149df97462efc5bd845517e52776243826107fe01acba6497d9ce6006a15bc42b056e48ba49cc8832c9d24be934851720e9178e2b885e292071cfc140968c8d6b028c0508b688847) (q (ReplayFast.packedGroup 6 0x132c3ac861f00660ebc10a8c8907ea31ec3fb80a30b4a2e1429a801c8f1f089c4e9461f923a1abc30f87528eb3020411384db00360b743a981370c321e3a3a9c2151931132e11381db0102132a37cc08118e91abe09b85c1047a46f2235c46b2c15189e3138db88d27085463641db842a076a1abce730fde55a20edc4db075e089c040869319320d5c0ed8c9b0c322472349c081075e087c304c0850b6e58ca1d7c215044e0eba26dc0812aa5113e23e84791a55106e028852e825705ac095422d810208b21d7c081193d0a1e03981c8845b00cc64640818102457448f822c810308b48e18287075e02046e4822d25c60344065805f0d61020634a83af045a0a1c8ae806f06a212443498081026e1eb497196872c2e097491680cb28320e1602685f1107a0c2a040c3af045a0a1c8ae83510836006c05e84910d2a09741c286192f5e020480443858922097497185bd0b1e5a2c1c24287875e08b40e986930c12124414384910eb20972196c199110e1d92116c3af045a006c18dc5c10ea509ae1aa83df2e3908f609b866f215617b43ff826a845b08b41d7831b2c2e5c1c0f584292a0e10bc213866f047a003c02086f88637186c116c21d045a0c6c1d7832d09b50c6e1138c14845b087411696050636089c61f95ff0fd50c6e10e831b045a089c60a844f09b7186460b431b86365814116444f8906136a18dc0330636113c10e83af045a089cb5786590e3218644d997af134616dc3de431b843a1aba116c3af0d2a1e8c1168ebb11361eb418d822719d10c6e36087c50b4a0c6a3e2c2271b611eb60f58427026e16f412e84df010217c40e5883f13551e8e30d822d843a0ebc348822d0906104c4789687001e01fc18547898c824b2a3acc13b09ca17c237cc415061515f6224857c875f0ebc3ac861b0df2457438291c30f463774aff822719c51d661d7880b075e1d64082801a8eb31be43c4915d0eb21e8c09896af0f5a338c66c844d066e15f23d6c2272bfe36aa3d1c2271a451d666808ddf2bfe34ea37cc61300360ebc082d62102e6008c008813310de0412170d5890df205a443c82e08df312344719383024e1be432087588f13186c1d746758cea39ca38ccc491ce630d21d7c3af0e321e8c10e8c5522ba57fc6124719843a0ebc113915d0e323a6c16e4719987e3054aff8c228afb0f7c1b243af843a0eba26dc74909b50ebe1d7857d111e00cc23380c1910e03022bec22d22ba247a1d7c3af0f96581462f43af875e5814b5783af1d36457409887ad0f123b621d7c3af003608b430f812f2f5d0ebe2be96af075d1abe1138c2c875f1f1473989b31346457476c8130845b089c623420b9db211cc1aa86ae80670d9c10580330c8e4574b9e4033845a00ca15fd50b287e5c1c4bd8135081a0afc0488718845b0d9c3c940338f92542c761820b042a0d9c1d7822d00661fec30995ff18e11fee1138c96875f1f2415f840d026a07141ca943f2a16072ca0c92eb0c765a4409a83af2c311f2e10e8227188104e609c808103951f2610583670f26554a3e2c2272f4915f610e822718910ef61de8e7284170d9c105857d0c8d082e1b3879304151eb610e8c688f47087460d420b842a0d9c105950b2c0a1e8c11686e58dca32aa3d1c0150417082c3cec2152f851e4e8ae81308f1f1ac448e4789934226bc40c4787a85200da1ccc78f19550cae4439606833f0d145ac8793033e02641958329086209dc1cc42bf826a118c0e88359090e0afc1f942ab8e962122048c40d2d2220749ec87a30f3a0aac04896f710911cc63d697a718dd00763cc801c8e2b01b4b744395a87e542c4bd9707031d0e261ca838886570d1419542258a6e0892373c6710ef20dda2f1c6890a6e27422b8c5e30ae21cc437346f1a32e17ec94242bfa8ae0afa377c9671095091e12396588dc7116c9eb464782625cf410a822304162e3a152c6c30d7e20b210bc74f054900ce00d8033063204c410b86e3042a5f0c08485430026191c37246e38a865814009464790fe101443d8646842f085410b44e18d12136210bc0330262085c37184052a161384be146e3ac0a32aa270c89513925a444e64217806604c4b9688a084170d3cabd403380361b8c10b83190262089c01984e1042a082a270c4e1042a0fd2270c2270997085464b43f582125d721b5c3f52e7d0d5e344881f08860daa019d691110e207427080330f12024401b874110850b6e4438356842f04c410b871510fe5a442658013081a275401982db1c31085e09886ef1b7a085c65946ef82620c6437189d3042e32ac08486e5abfe31d2371c13109951b663a388488997239cb9e4319826208b410a8c76845b08b409882150db2132c4f383190dc6564c64246e3aa1631fc2d281350d72025c75d8c8118d6156c30f84c70aa231f236cc215044e31ea1abc40d09c23864019878901210c6610a821d18010ae6b87808d0dc908b63e28131844e04c411682b91a1a581468942b98dc60ae423181eb1262348c16ec61300350ae610e8c22845b08b409887c8845b04c411687c104462e92116c131044e088c5d44131845a0b74113813105720aec6aa42b985ba04241168131044e564c6a882b9266a184c6a742dd845a04c4113831910fe1b641ab8d550d264b7c4cb849105b91b661168319044e04c4b02887f1c72276216ec41305b9) (ReplayFast.packedGroup 6 0x73c2298daf298e1d84b5a94550fee0db41b98db7026e43d201cc013042a370c6938479018e19f40e7846503d64ae44b48db71b5e00e419884150e9601ec469947703ea35fc0a9809d0136147c0f38127007a266417782f50ece442c035861507ae369413b963c8137026c09383f0813b01e4113409b88ca4adc0e0863900f252e41f8407b802616fc0ba81130d620eda01cc01308ca07ac6db865d0fee16fc95c8daf08f2031c33e81cf15de05ac6bf807b03ce044c0ba88bb11a607d40a9815b02ba088c128809d0136229c49a821d0c6a25744a689a10c2a177401c88c2843b19743fb854b0a9a0872128c401050e0402111c65d0fee088c31a895d129a26842ee854f1185088e32e87f70a8e151410ec7cd118505d632e87f71296268c2ce85dd0a92230a0b5c479039e114c0af8355101a51dcadf88d311ae2354452890112220c24389407b80f605ac0ba83f080f7004c20080a9012e4ae46d7846503d636dc4b4821d1176071409381c900f601cc111422784ce5d52111d66b0201087632e87f71296268c2ce88c30a924bcc2ee42158026349c23c80c70cfa073c229864d19ce0cd41548215114a0d4c1aa8d7f0802122caec4215802611e446988ff28ee0c3cb5e8d7e830b0aa422988f506dd042699a8db6803b0614ac18d29030a560c64f81852b06031c0c2821500de0d4410e961719d20424360801d1b6108760378ce91b72042415487f72d6a36c210ad3351b721b4c30a8da6830b004c65a80131a82004c0c28ebb1b81061600980c70cfa043443f8453030a033c20981471db2268446894771b3611fc0778331002611e40e789a1135a234447e81f502a6107449182a91a0d061600980c7021a21fc06781471db22684468947707ee366a0a3c0131bd904c647a8368821315d4067c0131b8100ce009810c803b1d84a6391168027089c0094015881a090434d834b0e96561418e4013843a0074009801504465cb45bc4015802600749e4401380260054009915d0065004e009801d2e5a088c45083ad0036184c241845f087e2fc2009c01d006604c41d780cf0026088c00e81850d3a04241e58bd0821300742e7861300360dfc9b74013803a004c34e810908ca006c111861317a219bc7408561256e051c16287ed02a659940388bc106aa5c741ee86d48027004c1118bd8819f088c00e8bd680675cf400ec0cf042a00cc34e82510039085633b80cf042a1a7400e933504e2564c65742718d3a007408482dc819f1394b128270819312340fd93830192033c3208637126509c626d84e50d3a1a54496813108a6004c00e81090036196434892df0e3226cc4d188590fde18641a5874b082a1a7cbd7884904ba16c404289bf03925d540b7827089cb19dc34e801d02121b0c00d44db988e19dc4e944d79ce6133225cc537281509be23281d109710266158848711de026413744b98a0e1e64137c3410562121c477856b04de1edc07282f0892f0f7c26d42258cda138c40795d3044a139400080a6879714dc338869103a62f5c2d684e309ae5acc00080a70162125a1d6ce9b097100ce34e82bb0039004e34e8013075a00cc09e80130d3a0eb444383af00660ad6b2684311726103440d88152a5e0d1a009c013056a1e3a1d6c3ad0027004c3c943ad80260ad411382151911004e1d691c3044e087415a8013188d0eb600982b52aa5008619c8c748027089c15a869d075a1a2c0848013003a19c4b9e8491288a4b8cb43802102fa0844a5b83cb0b8224da1e5c69d003a0d9c9b5858f27310eb615a801b0d1e1b3c248867725c65a1c06586e7075a22cc2328185016213120c2c69d044606141e546e7856a006c36786772f811b3e15a869d2e7a0074361d3350c261d4a349c42b0a7519de34e80170039023e2d68887011d195e19c8cfe890b0ce45d040138d3a004c084801c856b088c15a400b88e6002a15ad74f056a1c1434e801d111e4dfa15ac88b090a228c34e801d26f9023e3ca8b931036545440a80588047049c0e98691058a0ad4011808f25c1157619a855c802f195c09382b50c8e005c1f8465792d20974218846503ce254c95b46478d2204cc09382b50466035a30fc41503d604dc4749617084e072c95a94190f1208f22dbc28f0fa516a6bce8ce08a570d143a5958689af1d242db84d70a55169615495608ad70d04983455f82da580c01444f1881a1d0a11ec23d2c2d0ab63ad80f6842f0ab410b9319048613c229ac9731a5611cc6c14115803e102408a870a85ff11ec17f43bd901a0ef2271c5ad09c5136e32e95d086ff04bc1bf40a78d22029a235c79d276d1126224846a89973b0c37344b988be215a16bc02b05ad11be36189dc889f11bc22743f588be12e218cc3191a210ebe1b38646847f15ac367422d92ca0532053c1d3014d020601d823e803b0074b02801d01023aec1d7421f9d4e072cb9385f080f701ec9688028810308541fa86f9042a0074b02821f010232ba10fc22d043e007401984132cc622543a483910e021542116c215003a0ebc10f8081045a3b644d089af0d6632e433b8015190a57fc23d8cab0b5225c416e421f8102087a1fad60500390ebe040879c83b7104c0e4401d844e020434984cb0cae089c26d8081270a1d844d489430eb200743a981371e1a07ac8de84c7085e025c39d855e803b020426d81db044e))))) (q (q (q (ReplayFast.packedGroup 6 0x3274067813d0dc2370c6d7866101ba35fc3cc81310fee0422098c80d08fa0d0422981f510fe1d2c095c15f06aa1f4c3ae97731342234448694772c820f0206ec01d04de033a047c401068a0ff41308785058500760479583011e571c00e80dd0cd634341098c770c4a344a06ec08f2b06023c33595c7003a03747488625115e21fc30d8cd12bfe359a06ec08f0cd6571c00e80dd2b4a323206ec2132b4a3552047c013003a023c18c950b25d634cc31b86550256320c96f839701ba04c468d8d271986350c40691a3089a1d8433d88832c3a219a095c0130426349cb028d40811f004c00e812b011e05741cb88cb1ae1057635981d92c0a0384009810d10fe32d438b80c70c2103860098df8811f04ac070808f081a542c06e92eb0caa04c40c28171089a0cdc0b5888302ba07d6b418858830b004ca858daf061a339a098c40d01ba50fca8581350b2e4b8a047c01301c200746a981311ae6220c00b808f199d04c600984910c36005c6b28ccf07a257fa070c013025600740708463026a10340c288b1256e07aca1f950b0c6e18ec04b8131042632dc6548883049231cc3a5870b04be2702098c0130d5632746e18db7018e56fc3bf8130830b004c00e812b01c2103409a84630bee07aca1f950b012e06141ca94c703820214386891d03ea0cdc1098cad18e632a415487110ec254aa0fac0130d5632746d78db702be031c26490fa830b007407081f50426061404e41f5802637040c2c887056904ae00e84010256117cab9847f01de22540ba813506b253bc4c182732eb105d60098d7082575abc009801d01c20d64095950b02ea084c6548cb7110657fc34d8c7282eb004c00e80e11cfa118c09a83f302564bac31d8637116236dc45a81318b2a16c443a412b88c604d4200835929de0744a6d943f2a160ae2070c0130046354a047d5ff0c36359203bc0132739008e0098c8a803b007403b83a9115e19ac312806f1d2221fc2c18023026255d430d8d29011e07ac09b9617084e4e94b83808b28320e1412e408f9a7615f468b402380ee19ac00e8e9110fe0ea4047862500de0d443fb85cf0da604ac00081330c8e049c11982c5004644640dc80e0826301dc335801d0752160c047813102ea1894037866b1d2221fc31295750c36187c0c2857d1b2906166ef95ff1a0105d6098808f003a01dc33583a92aea3a44312887f00de4bb42664131811e007403b81310cd618941d4861f1b7104c603b866b003a3a4443f8ed9134e25344d089af0cba1fdc2df85cf0b060ea4aba861b0da604ac08985dd0c2a1ce47398da8825719ac369861b27864adc9d2837b2629026e21391d080ef004c03b809b1a4e04c468d812b1a86220c2be8e73067226cc66189a3266a3b6469b412b802601dc04d8d270262468c1b3978908a6007400b8cc30672186c69986610ec256d443f88b68137004c03b801d1d76120c69b86b31a8604c468d95df10fe19d203bc013003a01dc19b812b0262023c0c2809b11d237bc6c988830af9026e19b846d02ea004c2298d9d1bce37bc6848355026e026a0c2c08f026204ac03b801d0fee186c19b816b02eb220c2be815c82d7004c6f396c51a1104ae09591c3003905760098d8f2bfe336a03bc01302560074465801719ce0cd4154861f1b6e1fdcb5a807682635abc00e412b8026007409884951162004c236861b2982511497181530186043419b812b10fe4bb4224892711fa24344a288071fae1dfc9f78ded266a341a098c013003a076409888b1021a3aec43f96af0e2e057473989b313463b640a3415d8026043443f80171a1257fc30d8de68263004c30d86b31b5e00cc43f95ff002e339a095c013021a21fc6c795ff002e336a047c017003901de30d8dae80d713ec03b401d82625754009813100d60074229949919060cdc0ae8137011e220c65b843519220d5499a8c7302ea026e15486610ec2028cb5a88b928aa1fbc47c8633084617c2047c01302ba04dc0358c83003a0cdc098933518e657fc654808f196e15f464884010256026cb0b415d802601ac641801d066e04c465687f702ba220c65b816b18e60aa4b5a8175811e32a20b5c01300d60074098815d1106193465b415d802632b46418337293220441ee815d18e657fc65486150c1232920aec013195a0d2c95c8615194a16c40428216826301ac00e8131013a4cd4bb88c850b06056c99a8cb918ea15f4aff8c9300f632aa098c06b003a02742c1815b026232120adc883197104c600e833700d6027422981310fc611241ee815b0aea1b920adc0eb25a6324a098c92913463b64657409d802632d203dc13700f64f0a04dc1cb038a01a4108407b8802026a035c213003901560098d408073073c2298355084a51da00ec0392baa007201cc01d2e5a004c00e8c9d1a4e073c33e80c708f208546e1803919ce0cd4154816b1afe100402a96171b6e16fc3fb96b51b5e19c4a5b84a3022610a4213807b0cba1fdc4a582cf0b3a16142ee40558026007464e8d27018e08546e1803919ce0cd40b58d7f08020154035409b8256155c0e24055802602acac48671012e349c06382151b8600e4673833502d635fc200867d00aa049c969821080ab0aa423c81cf256e10a4213805500f7234c47f96cd03e901560c2813121ea01540e2406b8026025c6938ce705520cd464e8479018e) (q (ReplayFast.packedGroup 6 0x6c0828c9d039e033cb0a81bb1b8603ac693844f0cfe031c154814310fe11046bf8355021254f43bf81308287053c27041098026354c1aa8ce708ae56244d0891b0552349c1318345082a1d2c0ae85670fc25ac4a788143064617ca04dc01d00360764340866b272e026c08486ae8137005c00e801b0046076433593970b22026c369891d1b621a0433586a910fe33a42d080a30ab613246dc41d98026008c00b801d003607446738d531b5e076c0ec8db683b7004c3b080a3118626a40f68943117204846938da5010a584cb5388b083b319bc0d594e48137007400d96210136587a011c01d0036005c01186810cd64e5c35485a110fe224c2ba86d3020a1abc109891d18ea32ac1d88cae8213005c00e801b03a253940f596171e1a137c2178565077d008e00e801b020a008cb0a816a8047042401141c380263d620ddc6710dd6034c06685e3087a157a011c013004619c429b88b10b5a007400d812f0d120744270800109721cf42e3828f1cce0844a0984151209008e01181098026084c7ac40238026005c00e801b0426008c6398ca9021257fc641801307ba0f7c4af8c9083571ea4182418580265bca0b8d589038652dc055816c828719c410880290d26128a09ec01319ce36bcaff8d26826719bc09b85c12c2e27e43b88567038a05dc10841278ade4a82075c01311b1005e00e801b002e104c2b395930cbe4ae475d958b0692082444b802107e249ec35c85510b7a03ac0dc900881d716f474d81db052203ac07f891d01e6432c28a90dc81d7004c48e89f30b463792010c465007a0fc41774017803a006c4b48017024e1a0433580eb0d5205dc01088372b3103a688980e9240d049e0098017003a006c093881d11620d0416f89690a0e04cc41b88392e9504ce009801d003605b42b3823b0ab217a2093c01d0036005c4b480218a0e050a00bc017004103f644192ec8043007400d80fd104a2074249817105be205c4108969257211940f581d1068e0084bc887e9027a05dc482812709d604ca09ed791271604f2010c41512d2007400d887302da03f441281c5039201e40104171803a006c07e881d08ca0744092866b01d600641b8857902ee1a243548593106e1924482859e824b004c45840fd803a006c23281d10f6605c4bc886ff024a147c0f3938b0c7a26140bc81bb030a585424980fc830b007400d87b302e21bfc466816b019d05c600e801b12d221cc0a1c16d0c1904f6a0682f7097904ce3a3883710661f6c16b8706824f164cb5393cb13c503f622287e50555008623281d10266049c010864f0979008609981270ee9007600e8021002a118c9854015803a457400980150042571ca1f950b011e103400e813508c60afc0e588b101bb50640cf408f881a0d74aca401580260084206801d2b8e04d40e89521287e4bacb4280a90c6e18ec31e808f002a22c2047c2b1091e06ac97780fd26f20b9c1564021803a023cafc808f0cd6569406e8021003a457406fc21319190376047866b2b4a3554010c08f003a57e4047866b2b4a008203dc345082a1d2c0ae94f10fc21bba010c08f2b3a023c2ba8415011e21fc03d801d0bee037c8ae813d01ba050c2668213004215f20a1c827134226bc26b413d826e585cb83814281bb023c06e85830279050e9e181c512f6063a09ecdf10c2a376a095c6870d99037e04780eb00f2023c07581c900e201b40a993350cd6119495b8113003a0ac443f807b0b060cf4192871508d21dfc06f81d9025619ec43489b512225aac266412b8e2e125c6f840df811e4cd443f85831b8a19ec434862713650376369808e80f7023cace8401003a121c047957510fe037433d80df026e01ec99a81eb2c2e072c21494190da608f43df82610efe0f4c40388631366268c0958213073104ae3b18db081bf023c43f86d3000204aa06ec08f10fe100400e85830cd61b4c9cb85750002168406e8097025604dc99a81eb047a1b0421485c32852037c10f87470ffe1c1c2638d0b0ab637a2095c01d011e100406e85750cd64e5c34185f702561b04a14813c81bb4f0caa394610266049c06e413d811e19ac00e82b70802121c2fb81d112f604f40e5813303be159447794fa827b01042b2846f2cd904ae34184870cd6074423282b101d623bc222801904da034c2e689e5065d037601484290d79023e009801d011e03744a48d53011e00748ae802281bb004c6b8808f803a2694009801d01ba023c43f88830426050c0098fcb0219023e009808f01ba114c00e8171027a0b8437092ad030a324463983df067220440958365195a1fbc65b8137286a190419541858426037209ec13d04263f2c8ae8013192231cc6548301196d04f6009845303e604f41098cb7192232a433081f5266a5dd20b8c01d22ba05ae00982d8811f00740478013003a3c2c458412b88a61284414863106f9042619c876101460b4c9c240dd8026042400e80dd19ce033c0958daf05c232740098d7f06aa1e647e585ad1b8605ac43f852a82d743943c083dd04a60d143a582570fa904ae0098d7f02561fbc3fb8db7215619041958dc3060221fc0aec415084104ae00986611afe3b1c4d089af068a1d2c8ae87991f9632746e1977b101a39cc43f812a8263004c2d686711b6e230c3ae8d0f2ba61f440588741045d042600e808f019d0376009801d03e6) (ReplayFast.packedGroup 6 0x5ee208831281eb001c1d4976508be0fd412c91d10c72120c4fa82fb1d36009c346882309560d3c19186c1034e012407a874f1402263207ac5bd01ea01d40f640f5a01603d483b4007803600740bd978f221a1f9c0bf845f07421a4421d800703cd05fe0bd801b003a120c22f875f12c643dc48a938282f7120ca67801b003a05ec0bf9107003600740bd817f12a2009c1d4822d0d720fc4a0c83fb12b20c8c36081a78e3606c40d3901c845b120c22f83fb096222541fb822d079a05fc00d801d02f62544013834100e606c482843418752006c0bd817f12a20f3411686c106460074013834101ea08cc021900a868306d4925422d82fe0e3c00d801d02f625441d489590b7a032c183874f0459001e24196bb000e4e0a197c45d069a56b218ec87f006507062149672832b08f4441823082eb149c023948c826706bc18e40df82ea04cc646819518660ea46aa80df04422ef20cac0df04322ef206fc175026632340dd8c3301be086c6aa40df832a037c6b58133191a0cbc6aa8e9b1ade05d41ed861503810cbe0ba8133191a06ec10d8c3283770ea406840df826632340ba80df29ed04ce09981ba8027004cba3432b80260d7a013c013004d0176009805c864b004cbbd432380265bfa18ec0131e510c6e009939a861f004c5c6430d80262e7a182c01319050c060098bac85ef004c31542f5802618b2177c0131a350bb60098c3885d3004c6a442e18026362a16fc0131afd0b760098dcc85b3004c65642d780262fba169c0131b6d0b3e0098d368587004c6e942bf802632c215dc01318c10ae60098df2856f004c65442b580263272159c01317a90abe0098dae855b004c6d242ab80262eea151c0131ad10a1e0098d5284ef004c5e3427380262fea138c01317f109be0098b7684db004c5f0426b802631ca133c01319f1098e0098ce684af004c6834251802633f2121c013183d08f60098c448463004c633422f8026313a113c01318b1088e0098c30843f004c62e421d802630a210bc0131a4d08560098de4841f004c63242098026366a0fdc0131b8507ce0098d4283db004c6eb41eb802637620efc0131a5d076e0098cee83b306ac96441c18b5e357a099c0131ae219ac0e08d6f0d021aa444b81328383083400e8bbc82673554099820f1779065600988971ae1037e0ca8c8d01be355475d81bb840e30ca06fc0df032b0c6c0098d7100360074619821b112e3552099c01301a235c205cc379035e2eda04cc8831b71012e02593fb067a163404c871f13f6539c05c409980964fec19e858d01f2026417582450852098409983ff054504ce1308487051a0f4c39280b9a852127a04cc33d113d012e025808b890e119415881d111de0cf49fd826107fe26e4157404b84c2012c174833d083201f41ff829a80fb022cb9c404b8832022c19e82b1026601f4178804b017101f63ae876d00fa0262099c33d27f6106413082b10116176cb6e91252e720e9c121949d0de60a7a07cc2b12d964be2068c66b25d6008a053c0d1019608cc0ca88b308ca25ea01fc85110a600da01ec14f026200f43b680f9033205c201ec03f0d3e08cc0098131029e00fc34f834b0e9600f403c801f11b605c40538c450026097411987db086203fca83887f012e271c6db40a78026086c1a580f907ce1a7c098814f007a01e401f8883026609748ae80a7091203a462e83eb01b504ce07c869f007e0d2c098912504ba03fe213950481f3004c34f874b0262053c01e8079007e0d2c3ae876f08a603e407f821b07be30e4244825c81ff004c6228daf0142097411984312a0e36dc47988c281f3004ca2191250eba105407c821b01fe11c40998c3909a230a207fc0131106216c4d089af08ee04cc614956512f903e60098c451b5e028485790c101fe03e485f90030fe2021485d8da50a0242f2099c337269103a60098d27043630a206dc0131872086c6bf407980265d8a02fc34b0ede5cea01fc69f002604cc0a7962100364b8cb11834b007a04c40b8867b082a1d2c0dd8d7f188a354c23b880d08a2070443f88671366199446389a303ea3b643f78db710920a940ec803f03ba025c07680db0142403c8798daf00f214ec02f403f8fde105408983790be21ac401f85ff01d107663f78451082a03fc07980e703ba044c1bc85f10d62446c2ff908a8383053c3a58415038203cc073884b00261d2c20a834b0fc258d44b387d90fa65d5414e87f1010a0bb48468da509fe423a0e0c013029e04c4622834b0e96105411882a50fc258d44b387d30a725d5414e8daf010a0bb40508da5216a142c85841bb8026086c61c8c311106004c135857d02a60cdc0fd848d185104ce21982b3122500f60a78131125a18a401e410d802654fa01ec013029e00f41a588b0807b004c0a78131125a090420481bb021a53b47a9874b0d3e3d3cac28115007a4af409981c10ffa240c07241c19c3a0e7c2bd81fa8377004c098814f04821024458874b0d3e561408a803d257a04cc1c341718026319c10d8dc2829f564c15d8143826211aa09bc01328f104ce1a589892a964bd2098c017003a102434d813500360d6ca1f896901520fc40b680790381042641c91b2820b220c6344023803a006c04d81050aea008a082c13729ca5bc40b88133037a20cc30640238026005c011809b19ce115c6a99589003a))) (q (ReplayFast.packedGroup 6 0x1a340be800703fa05ec4b184c482fb109cbb7800700c2258c0bdc127004d059e078849100be001c1bf812481e3017c003868d01e2010c028816706fe14bcbc180330e8a226c20f86b482cf059c2dc805f000e03d4136416781e20144021857102ce00cc02f80070d1a5e0c48b812482cf03c402880430e9615c2097c21705a60abc1be8262824f03d4110862305a503d611082ac81e316e41a080932ede0792059c001109e02b61c282ac8127024c02fc183065e120c1b1845300be510c05680b306aa03d410f8227024e21fc0198e39046211dc1bf80f1045e08742d185a703be090c3b0855c824f03d4093832f025e03d402f8227090657fc2d38242825f03d41074127a2ba087207ac5b900be0d7a059c5b9024d02b62dc832f06c6017c01380ad10fe046ca218453024e086407a817b04861d8411340ad82ce049a02fc36308a60cbc24183410b72074c02f803310fe08a48ae80ad025e3b644d0812704b20d54239816713ea09bc0e683872ac20c34153845d069202ca097c03310fe08a40a340ad860208b4167405f8b7255bc056805f03c102b619784830d1a0d343b7973b0545017e19784830d1a4e0c02f80ad0b5a0cbcab78363068216e4346817d0632025c47b8233009a0104097814b08a60d3c16e8345045e073408f955b227e4054462851d03b50b7616b82dd00261a9a18cc5ad063216040be832f0d1a23dc1198047069e402218cc68d2f0609163b589ca815b1a340e984e309b1017e2dc8331066a017c18c830c80bf0cbc24183410b72074c02f876f015a09a41f380190b9209143c1814b08710d8e1a082230b720864155432f8b7212da151c0ad2705091622e8363065e09144e640ad82fa02b208cc11905450e06ab080de83bf0284051824283b7077c0ed85a505c10d061c086e9070212442dc868d06e6088425b8341004d0e062dc80d70906001c960834f070208641384381a5820d3c10741e1843a0864180412785da086413b40d78b721a340e984b7072e24841c0813f058a08cc0c080612596132c29f80d7086e009c0f082210ca6504c3df80cf0b62049cb3887b50ae20ab21c0c5b9096e3d740928671004e08841c043979d8612da1cac4e7139d06160c28262838f011c0e3438f807a098a1c3c451039a0aa404f891b118a556a1c2c88303d50e061bf82ad096e457443b846300ee248410b826306fa0abc4b182cc86fb028c3b0952b11710dce8e180ce86e306cc82340b9817240da1aec46106ba1ff41cd40b98fde044c1cf902d0bb202e21b6c36d0a3a146c282906886df222433c436d8cb61484286927e86d318e465143678aa649121b2c4272b950d8641a915a85cb0b944bf4353841a009c20283532b8e56f21a9c20706a6225c1074353841a009c0f880332b8e0d4c20284b5040e0d8463195e50b5e4ee410a891d2f9a13241a486c1017a4d1c0d290ce86c307c42d7891d0c2a1b6c9dc4353841a009c01995c70426081c623421586a632ac10a820d004d0d4e1a98db1000e316c10a835f8432009a1a9c21505830884013421586a6085416080df2b8e0d7c62d4353842a0b0406f95c718b6086c6d842c1842a0b0424a80d10436316a160c2151b620b0474d8cab0d0221f41b042c1842a36c41608d912aea32ac1a983608583378c1b28cab000e316c3328451039a120c1aa821527e627b4afb8ddd08ba047c3fb8cfb013e077446288c9119e24244d683812ee60b04ab0812086cb00741b0c20718b50d7e10a845b040e22a4655435b81be046c62f435388be12fa1a3c5c10b9205321a2d7d10a2e14349084341ad0e132a0acc34118ea056412b957517420d141108ce8868b001c18c415984ae0d0463a86871a0a05644b086a92ab2090c32a866919fe33ec2df834519d21ccc06f82190142047c3fb8ba12ab623244a685dd0c2a131c2a88cf0868b095c1a08c7502b2258419f415999ba341412b889719d2056419fc21b0485056643f82571112342c73989b51222225c6748471067e20340ac86050c2e037c7618cfe86830d04103824286833414106833f803a2e8218cc2190487090cae48c208627225c39943078bea09f42bf40c9806621fc0fa971d0fde054c06442fb8cca39cc0fa89b30fde231c3a8839e85df087c10382d885a309ac103824282db0adc1038226815302a40b6850284970d0c1a7812100a9078e84c81af218504861a4834f06860cc41778897198a3944125812100361a0cab18d390c2a1b7469841219ca234d405195e50b7634e46988121128e250c0f189a905a23b1c46182370fde037c208971285df0d0c1a795831856081c4a08c84849733143b08d348363342c3b08de8834f1eec65541a598421d8462d417f82ae0564649417b87c20d543fb930881eb092c0194035866a095a010d141034a411a003c00704b200840bf8360804303d40038e9b07ea009c34684832d0e09640c183a908be00840bd81b1096221fc01a834f06461b040d380cb060e0354116c2ef02ce0c620d8c4ab069e00ca01ac0070d1a208c1d4915d059d008600384830d1a4e0c0be88232d0e0fd41d4845f1056079c0d8831329c240244cc80350f8616f401086ad083506c607a80071d360fd4013868d1046060c1d4833f069a0bbc167803310fe059c43b831881eb1f9c003848304b227d407a817f8086010435c40f581ea) (q (ReplayFast.packedGroup 6 0x16e404e413d824a00cc026809d0d121dfc09e846b25d6542c31d83530b2904f643f804d013a073c23580df08a603bc1048ebb002e051c1058256825f037c3fc825681df03bc093c271043208842bb820f000e033a077c12701de033c08680d902d5049e07280efad5e11ac00e80ef060e006a072c0230219023639782de80f72e0c169808d056500a6067807b0052049a06ec07129d90236026861712e900a633882af0c6e18e401180b3002a04d4231808f01b2103404b897505b604bc888849b03960fc40208263283200a43b08457011a067c13182b5064a073c31f863d042e124c07595ea80f718dc03d82df017712dc96f892c80f708f406e887f019e24b425b80bb0cda13c41438355055e0e9422c81cd082a00f40ae832d04c61fbc2f381fb1d8e071423b89a102e6246c03d82a9042d02ee25b80cf01ba21fc496823d0c6e19cc16991c322ba16b405d821701ca136445a815c81cb0a1c1aa8387138a098a06ec0dd125a12dc09e823d019e03941698179013e0e3a0bcc9750c6e4b7c16f84590caa470c0fd8e7303ea26cc46385d903b9039606e892d096e033c336803d01c904f606e832f125903760938023016600544ba911108c604d433880cf0a065a44206817703960fc406e813c825f04d40bc8502824f0acc093804d2285049e33781fe823703c401340f5aab2052a078c14b0dad03968ae813c81b30074498801a816750fc01140a38146027c11340ab857a077c04f8c4a804304bc3eb4009809a00242cc85b32cf602ac00780210906109c2dc850928fe05f4aa3882b245d01260c9914c80130024026802103ee120c21385b90a1229ec2c985b30c724adc0be4009809a00842dd81f70156120c213804300a20124aa38a7b0c1a164c31c958110fe02cc0048570816701342d98126815702ac026868d0b3e14fc40940ab804207dc4b74021804227d4010868d0406167a01bc1df0b52027c61f4021809a1ee40c1800d22ba02ac99e804d01e21a349c193cd0b6616ec0c085b90a12009c01b80b301ca118c3d7896100de0d4436080d9004220ec41e895b2e69039602685b30b76049a059c027000e08646284037830600348ae80ab267a0134078868d0b6616ec0c0842b0b72142401380e5000e116c22e814b0d8250ac01b8f092066011c36b84a7053d00de2d986c10296009c0599783006e1d1c3cd857081675e0c44b85d101261bd441980b281cb1a349c180e50b72013428485bb0b6615ec0069671278605f2072c04d0b6616e428480e512c205f2072c04d0b72142401380e5107a20ec36b80510ae103960c1800d22ba02ac99e81d3009a03c4217868d27064f342c585b30b76060421584290a1216e435186532f06180c072803709d21d6c2b886c105ca0bac420829a81cb009c36c88410ae201440bd40ab83a60134078842f0d1a4e0c9e6858b0b6616ec0c1915d030200342dc850901ca237c32980f50c06225c4f580d9009a142439f872b0156212206cc027024e118c3d7806f06a200844ad837101b25f143fb81b3209100869e1837b004203640ea811b2f8907560d9901481cb237c0c0804d0b76142435f81d301e210bc34693cd0b1616cc006800f085616e401380f52ece0ddc1898389071a0394093418181e210bc02681d302ce4f342c590e8825f130c028968e81e3013407893cc822f037c08b835a81e3013409785b32a8614242dc80cb01e20604bb0817c8303013428480cb01e216e444b85b30a1205f69f4802682f701d40bd81a9203105ee36b88410352142c80d41678cce34b2097c7b90099049e628821b1b4d03d6026868d0d5103c633587af245d039636b8247107602ce0d481b5228a142c8a440ab809a384499e828305020ecc35f84e90ae1024ea5586a880bf168c10a404da2ba013202cc3e307ca0ba2026c12f0b720dfc02f800700b2009c026866f01ea03c402f84650c72024c4ca8592809b04bc02687910b720164013837f0126017c003868d03a6076407a80f108ca02ac0f784eb105602cc09381670ca6171c14780e50e8223aa093c05f012611940f7882b024e059e3248592824f02cc02f809308ca07bc05581d303b204bc1a0868d0e7a059cbb3823308661db438184af05e102ce02f809308ca07bc21b864f02cd01362dc8059004e04bc1bf809300be001c34681d3024e013432584370c9e02cc9a1816703b203c20b3c09300be1a34055882b03aa09a2093c5b900b2009c097837f00be001c3378126817702ec10b847b03f502ee238846d03e50136049805f02ce05ec0f4805903a61a34329853f017601342dc812f06fe017c0498027000e17b409340bb8126017c05d806103de10a4213960104d105ee049899300bd059e049805f0c9217240b380ab046658620b3c5b900b2009c02f8007025e0dfc2e080f101e902ae232976c80b304bc02f868d03a614dc33885ad02ce21fc055865300b2171c12295148157017c3388537025e024c346864b268602ac058806103aa0b3202cc12f0f221e2c2d6805f0ce214dc34681d30e7a01643294167825e16b402f86710a6e0dfc34681d300025f4c39e86530f161e4402cc5c700b200dc1ca82cc825f017c0038125103a18340c0851301261a343038639025e08440f4412f80be001c09283730b720b02078c221025d024e2dc83410126059c078842700be) (ReplayFast.packedGroup 6 0x46bc38781fd127a25e4a6a91ae8403064412c8073098e14bc0c888312362175476a93170401099e3a488350065096602e91b284af46b48cf41f7a75607da129c4ef0bf60d9a128c6810cce1aa42e0968f105e181a126c66b003a557c00d424b995e092cb968c988497125416c821b044230240688b88849324f40fe424788ba4082122cc030142325a056c047015908461038210826b086c09a422f826a084c603422d9882084c6044229808e13ac333833a844f47140e191be821b18ec086421fa13a17ec858421184363262107d2150386487a105c1db242108268f081c323bd027e2be809e840713ec17b420189f60bd20ffc4fb09ed07f627d84f483ef13ec9d740158a2e00520f9c515002907be2d1801483db147400a41eb8c3a00520f2c61500290786286801483b7142c00a41d58a0a00520e7c5010029070e27f8014833f148400a41818a36005201cc4750071029e26280a682f7105430741798f56539a08ac019022905d668f853482e71b44237416d8dee05d201fc03f062d05ae37b862e829f0c0c46e40e58a22005206ec51901b9016602c80e4828f1974332821e828727a414d413d8c46005209ccc47040e327a09acc97040e30fa064c21b0426303a055c5fb0bf245ea049d1790bfa488a047c9bd188d01d6340809280bf01d400a402f806a5814017805f026a3d740148213011d017e00e8341003500be01780c9005e24b4055802f01461d84a21805f013a0cd415495ff040221fc18e87ef081a5afa017c05f080a04f409c816d005e0cd415495ff2d6a21fc3f796bf006504e6202848300be04e412e413d88b60b4474d969d112a056202fc5d3081a04f400a805f028624b405180c706fa02aa0a1d2bf02da050c017405faf9a04f404e80bd00be005405180c70b4613243b090cb0f8e433a02fc13d00be005412587c102da050e1be82ee80bf005404e80bd0d820c8c2de805f21bd04f600a809d017a090c1688267027a086c2d18263080a116c95f969d2f9a432c3e785bc827b099c2648250826f12145eb412f8b825224329412383961b5c01341218d0a14cc00a402b80563c240aa856326b5047e3af93a281cb09dc1ef82aa81af14c41b68014811b0a1c4ba808d03f502ce2b88014815f085c11083008157457407440a989920052048d1c30069023e05482bd2a1650fc09a840d003a0afc0e59419056e025c0478463056a02ac12483050122067c09240a984d6053c06b8135003a0afc05980af0151035e135814f056a125449640ab83860b6c01a402f8496093409b4015802a00bc15680ab2c220f6a055c12f005f04f40558897025a035c10c802e8157038418885b3123a3a6c07080552b1e006c06b84132f3211742b9866901563afc061812302a655d40728655088e1ccc198802f039a457448f88f1023e01fc090847b101a19ec0e5811303ba23144d788fd121a21ac3898309070104fe144878c827b0154bbb81ec80ab225c02a412f802a570415640d7802a035c48e80072b85035e01a80152e5a0ab200ac91d002a16e406b401581ae125400d8015043600ba096ce51004d035e06b822117c5035eae48495123a086c096802f003a008c161884501ad04b6110826c824f0a2cb89411f83d657246ed41198c725eaa086c6430d51004e009826f0556047c16b40138026046411140ab8156286a077d0f922fe460c9a89180805f31440178c3d180a08ba017c49501de24742dc802e81df313411780ef110631443528c5281df043462980ef045d043624a802f045e247434392df01ca11346288625112619541ab815c81df1a9462840e59b1a03946bb82e1123a001c61b82191786120c44c89f10c4257c4a7b8cd71b0a351422a8d8681cb1254110821b178630dc06882e080e30a04141853105020a0c1b68070815b13b435d84ea80e3247403880ad0786457499e40ad815a1ca4393931a815b0a0405680e5278a00d2072c283078601c4443827504f61f643cb86b6815b0a0c140853101ca0f0c129815307ba03bc16182e103d60ef420880ac81df0a0c140853101ca0f0c129815307ba04341ed887f01dd04364388dd481df224c6c683bd1bb50396141828106d90386b96803481bb585401a40cf896e118c0678027044200a45c18f5d027e04b407084b7044200a47ae812d08c6128c1f8813f1706037416240e18052128c8e89707058a0134a0d40cf896e2e0c16a85ad0a6e13149f540c9867e098a063c21f04360b4a051c2af0436089a04fc04d003502760ef80a304cd015644a8035824e105401a80331116033c04e80e501b2043201ac03505720074063810d0496038401a82b9003a11ac0638055091a03bc104803310fe39cc4d989a3118e083c1269135095a037c12b844706aa027caad866510b2051c0ee83790191031e07080350572007423580ef041200cc43f8e731366083c0e68125018e03bc10492ff257e117409740c7806621fc01a82b9003a083c332845901de08240708e731366268c42c87ef024a129425480c7264e095a063c8c7039a11dc154809f0ff222940ee8f6501bd00d601a804d018d033e10980ce818f027402a8213019e092c240898108d500d601a80c702d500d609e8337006a033c74d8142827b038409e81251d36027433f803310fe25ac2358257002e4baca1f85670c7218dc24d83f082d7)))) (q (q (ReplayFast.packedGroup 6 0x8c006821b00f200f4131800f01b611dc1aa915d070e085a00fc06b009a019425b821d028a003410d802900d6074c34885370b5a105c1118653045608b400f810b0b9602dc3588b590d2e4e62116c69104665b0a115c01104aa1ff42e64223886e10bc12d421d80ca12dc01e806a80cb0194067401d81ba006c8e1888f125a00745c140aba40a1274912406b80d62e0a049c0ab012508462b180510bca5f22095c07f025507de85081a32185025e0fb809703b6497a0f7c1ef0429083e0d28207034d05b62158427064e163c0b6420ba436070c9124203a442070c90b42018402078400a9266840341cc0e1906483ff07fc83081c320dd07fe0f0801524c507f690181c3240907e60fc905903c2496a0fcc0150386419a0cac2cb2001051e43f86a3101104a693081e120bd030606081db033e41aa060d07d03c24a1a05dc0bb20d6070c82e40bb802a078492f409783ee49ca009c0970322004c4498116812f025c2748701000a5ea447d805f03de1ec483d40978322004c2d9811680632094018402f992a00d2006c0e1096e24b40068243007a00d2006c0e1001a0bb4496800f8d2202ea006c00d01c20992006c21d01c224b401a82bd001a088c23380c101c208f419c8195046215f40fc400d81c212dc20a892d006a0af411e802f03fa0654118804d057639cc4d989a3012e003c006807f04aa0c2c3f781472c89025e73989b311ea112c11a825d084e10cc384814703ea1fbc70e839d046e04a418a833305c6025c29d41fd910e27240cc41f9809a0aea0fbc1f303864a1a0eed72d033906ee3348e90833b00d42ba80268067217c01940918ac61792019c19d006622240964033812206745c1830f111e00cc109888b05650246048819c8353263c5eb409181224b8c01386690ad2163c0414173867a05ca0cecbfd033a224c139419d804e3944139418b804e4ae45b3417387fe10640b9826109a25cec3bb873f0ed105be10781f3041505b6213947a828b00bc25b405980b20b7c1f082868273133c4ff412f825e17f42fc90fc825f44a42fd9100822b2134964816b0985043e0f090c8821b40140e190068213042488f81f3224d04260e181db224103ee83f81db20e503ae07190d503864332071c1db03e64322064c06100d5025600e801a811f032409c4071936236e2035c92d00cb04c4011950b005d018e108822c80c30184ae4806280c3018c032833122ba01bc2dc801b00c251140b49575132e4b8c11984150bd501868ae806500c606ec038915d00ca0184204806b10fe018caba81bb188e03cc04a406180c601948ae81bb00e2018c035887f2aea01948ae81750376311c0e68d291b02037c6e283551ce6199422c867b101a0bfc4d989b503ea2314452891105fa0ee41bc806080e3086c047406b8bee4574032806f00c606ec19895750d0e10540388e91021a0904230835d022a19a4071884b0e7e051435686c70bb601ac99e96c90589038eb8b965a812b01bc1208d811b8a116417d40719d2219a408694f72aea1a1c20a8071054a0e443a7873f105a1b44365877300d6529c9c181c906f603fa038c4151d2219a408694f72aea1a1c42588470e7e1d1c40286d10d961dcc03594a727060714065947301fd01ae0b78169267a167c2f5823280cb57d4031c035066256448ae803d01d5018607981dc80bb43440e190d880b71054013402d80c240ac01681b700b6469a016c061205646ac0fe806323520054296802d235e017401391b30b6a099a02dc061205646ac02d80632352005401691af0506467c38e806503fe24ec04a810e80cb46ac01691af0bf20422031c0612056018c0f091aa80c70184815802d235e148c07d402d80e201940318979005a01aa031c06100c640aa016c061205600b4851856f01f501ae1ec80612056067c04a806b00b646aa04ac061036640aa038c72d00c240ac297819e80cb46ac030902b03fa06cc013406182da01841d281f701c6062c8d58527235e1c3c04a825900e209a2030c19d035206740c8818b008e038c1158efb00ca05b403486992676237488a868d00c219bc26e85e50a8204ba0b6c16d033901960ce816d03ee0e4c8d880e3031646ac29391af0e1e025412c8071233e019410041f7833a06d48d3419d81c6062c8d58527235e1c3c04a820303ee25520c5c2590a1e038a087d345040502560718095021e469c12c842d01c5043e8d580e30bf217ec8d99167021e0f3c12b919f11da019438e8248821f038c04285fb22ce09642fb891900ce06740c581892266043c0fc81af004e1cdcb77831b012a46a212cc0e30a5214948d791ab235209648d38133226609ac2fc85fb033a46cc870916684d7038c29491af0a4a46a48d5870f2726038c12c91a712ee4d140da8202833b17dc2fd819c835306a48994269a33e01940ff8cbf127d09660718529235e14948d491ab050254648cf419d8d32459a0b6c19d22cd038e8d581db235e070c8d48eab03aa0e2c2d680352356076c8d781c323523aac0b681d50716158c1158efb04b2038c00d42598d024d6a071c0e32356076c8d781c3235205b42fc91b3106a20c41d140e3a356076c8d781c3235205b42f0857b01c6459c2fd801a83fb07f40f04201931650c40ff41fd81f608048d4852303f9095e1d283cf04ad03ee07d838a8233046407141fd80b6) (q (ReplayFast.packedGroup 6 0x3244f5954d2a9e028c007810703a64574a07802300121bcc00d87730eae134c0a382330b9a04ec02dc1eb004d003e0e4800e804321040118841024220f42aa86fd0042006c0f5805a8243048413897a8849303940bc824883f3049407789f6816f02dc0fc427181de04d203dc265011601ec0d3426f82520054836426d8436317a135c0f902b5099e13381c32479080e10185d90081099e0e7826684c7098c921422b8262023a0ebc1d705f1025e092822b00aa05040b1809d012d099610381a4812f0214b028e9b06921b041078096818f031c0314075906220ec03a426383e648e20c0c05510950396072818104c5039613281d501ca4972132c26524d109a613481c303e6455a134d15103b6453a133c1db247109960e1927e84c7076c0f9925a84bb175c03140af8b82096a006c0af001900be017800c828f051c006412b82560032128c251001902b6056800c849b0934006411982320032114c2290019045608a800c84b744240064259a13e003212bc4b3001906ee0dd800c825b04b4006425589fa0032127c6dd001901d603a800c84934cc40064241a7fe0032010c021001903d607a800c82cf059c006423da78a003211bc9ed001908d6189800c8107020c006423186de0032117c36900190346068800c845b22b4006422b90fa0032112c9570019088e300800c843b0dec00642178f5e00320fdc6c5001907c61e2800c83d30e8c00641b38b0e00320d1c96100190666ab1800c832f5b9c0064185862200320c1ce51001905feae3800c82f757dc0064171aa8e00320b1d55f00190576af2800c82b75564006414dabae00320a2d581001905069f9800c827f4f0c0064139a1d2003209ad397001904be3be800c824b1a0400640f98d060032077c667001903a6449800c81c31a1c00640d98b5e0032067c5ab00190326444800c816b0f6c00640b38d520032058c6a30019028e350800c813f19ac006409d8cd20032046c575001901ae006864b0c7a1914221864f00d5022e10c81a4811316cc0064077841a00ca035c6a92c5e051a02cc6f30df62122007c00f004d00fe01f8197205100fe0d681a12261005e006801708ca0744341803f07ba182c19e894f00ee4964043832900321e9436280f90112097c02c806b029a1f8497e85c30b12051a044c29102f25a9203bc6d3001900fe006808b002e11941da866b0c1600fc03b967700d2041c04396b7265a19442d781250a1e093c93d96a480ef003401f860b002e164c1a3805880d71e9c3c3403f801a0ed404580170312006c158833d0806182c232866b007e0a3414c894f07aa5a9405a806b293a0a9437e81052f164962035c00d065258bc92c403f801a182c00b808b067a00fc3699258807f003400d83b5002e0624129868308ca19ac0e884f306521b14152879f0f4a1e64013949d007e5a942c4829102fe03ba02cc00d08ca569a026c60d006b07ac00d403382b6327a011c52f0165003e0da800e803f2334006401dac5e0032007c1b320450036070800f003a088410d80330046003200ec09d043601ac06c800c801f00d402c888710fe00742e781fb003e01dc04e800f00d5007e035803500b2221c0fd887f0112008c007c00d001e0b7c01a801d009a006c73989b31346261c3ae801f055e4e141c74089801e00d4443887f0066013404640598112027402c822100650276067803480b302240198035013a013400d800f05be470c0fd8059050e0d540b1877f013e098c1a5874d0655027e01a809d009a006c8e181fb001e0b7c0448033050e0f1c48788f500b20d540b1877f0d2212dc09c821711721364157409d970602260358089006a00743a584150fc2212c3b280c9001e06640268691051e20b436484d90ef60d2c34f874d09da05ba044c0350e96105400e884b0fc21d94044809f02ba200c011806b001e596c1a581990fde0324026828f12ce1f440bd82a10b5a01fc04e80bd09da02c405180e92d8a061204fc0350e9610543f085b7082a1d2c1a5813e80670774097830f006a003c019827304ee0acc4418135061a0ce4067809f055504d601a812f061e00cc13982b311060074013876f003d04be0ee81f11705049633789fc820b024c073812e81fb36e4ae482d281c736e45e880e304323102071d5d505a5036e0828c46818f02a409a822e816f07b40ea80e520ad02c607190e6815f0fec44b845b10060d641f7884d05160e6a053c58f001101ee2dc802680f346542fe929480cb0b247ff403da4a248fc0e79246805f19acb17802f1d5600f4013829903fa06bc0d180410af645dc0e19178808344f40e1913a805f00bc01ec66b0d061aa444b80d0805f19ac341802703d6006c4fb800502dd00a601480e503e6489a014d2130302485200bd5c7002d003e017800e803f074c34885ad0449003eb57801f001a003c10c81dc801f003c00fc01f03a6001c0928029004e14dc34885ad09c61652014c01f091210fc00f83ff091210a492986912596029c06581411166010436b401f806a5ca400ec01f003a00a41558221050d0076014803d05660b4c035801d0306185c00d403d80d6007401481d3096e088401387790ce214dc34885ad0ada258c05883bb085e13040f4401d803a01ac014803d22ba02bc110833704e60b5c07e8276807b01ec014c01f004601ac00e80c702e2) (ReplayFast.packedGroup 6 0x256c03381eb00c9000e063802302de000c14482268007031c134803b06ea03940b780af016e006c0f280e1038617ec8c58023011209f48f6890b074a047c04a800304720af400f812b11ca018c2e2825a800702dc134801b03ca0dd400140e1a4ba038411383751c0a000e47088bf26be058400140e18512008a063c0b7004605bc13481f303b6031c14491ba818f006c0f2939506ea429447088bf0436000a05bc02302de0a4c0da8010815f05bc011805d052600440da81dc815b454c0e7916080cb07ec013402d805a0b1c0ca402d80ca00b2055c09d02c5026e07781d881275c2c4ad4085810a00ba018c3ef08fe0dac13f8030810b022410a407590fe010607c8224805f21fc05a4029810a01042d0802f021616840144041810a01040678415005e0204085809a8083105404980750102011c11484eb0b86192431c8f0901f2010401780ab0b3e003c0a2829d21c221b44b340ab81023c2402384eb0452171411d829d287a003a049c0750102011c11484eb0bbe010400d802f28c6024a03ac02f02dd01060178081015a05ba017c08100ba1054020801b011a58ec75580af015602dc294802f00c601d410140b780ba0904909825d227d02ae2d080b5045e0d82020c0b7010a1054040805d03ca010490885f9243220d4418820b03d2230407e4041810a070c0408041082a07f40c8828504120a4401683751c0a23849af83e907da0eac05588352445026e9099227240e04cc89f40818372003e046800f00d70174074808f02fe026a007c08d28fe03849c18427001e027c09891d0801f51fc03e8085008a03a402e80e11cd64e0c00785b9003601ac1a8828906c901ae022800f28fe019c0708e6b2706017407480ff00de01acbdb809280d703a402e806f00d620d4049406b882a0174074829d1e12007a022c0451d6a01aa03fc05d00f703a4047406b81d20174126808e808b0514035807f010a017400d824d0c7203bc022807b2d5e511416282a52f4210541c88721052e0a440404045810a027407780050c6e18e4035807f00ba006c1268045018e4e0c1628431022206fc129810701260a5c425410780ba03bc24c810583ca03f2065d6af011d020604e805d00360934074882d0d965534b3d807d011e0854179806103be087a03dc1e500c501ae3ee816280bb061406c805d011a01aa02ec141052e0172035c0e900d6025403d8081012f077c10a40818692050203dc05d00d602540a0807b01f203ac0cc800480f70d2405e405d811a017402a8413109a072c44e802280bb01ec0b2806b01d2015420981850282211c0e58095049e4b741008349011a02f43608081036209940d391050b1e021c430805d042901ee0a0806b012a01ec04b847f2d5e0fe40e581c9020e0154418817b110a091c0cb873502920d0cbd8808d00d6025407486c1041e135204bc07b00d602540748055082620c40cb81cb0392041c1278097040207fcac5966f031e06ec360810480f706142918413011a032a035c06b028201540b18297013a03a412782552b161b0403d8080812f0154093406b80d601540468135081e21344f78096826b049407785c102ba267437681b90bdd01ae20981cb011a01ac1279169004501ae0e4817700d6049407785c103ae0c2a035c63d00d604d20a3c0890169022e360808b03c5050e23f92c28277150c05e81df200604340d7862f1ff904a604e80b281d30224074405d83be0172074c0e90169048614a8dc4821702341388004820b21540404103a4b207ea05dd01b03b64062040c0bb03c202ec04081ed250102ee040906b03aa41da040c0c1010202ea076c0cf004d020604081e12a6603b486b4081a0d602ec0608105107e20e4840810302161f7c0aa97c9206a0144040410b82061e842fc801a820b030405d80cf019705ac09140c9842205aa040d01d0bb2020205bc08d1d5502c6058907303aa41ea058c1ed03c24a12051c1b703c206b40d0819f2486455c768919280d3049407785c100d1013e2c994912b1a0f24b85804f0285021e13781c3025101a60a380b28097069c10281a4801f03a4007402186064e8a00fc06f06a205ba008c26704c5003e00780210146004400f804b03a651fc2c5814728fe032c20a807f038a042c17140598d820a4414b86ac809702dc00f4045808a17e42fd918c808b12ec8c4401f8022008405880a3001e1b0402a8027003e016402283ff00960c7c26987730de62d9c28f96710032097a02cc0550c1a28244b6883516ce097c28f404581921b044f5954d001e00840088027003e02c402a801b105a2d9c28f821d05ce041200fd47f014e00d2008c00f13d60324034801f037a021c1ff80110ebe59dc8ae940f0011007e00780690d82015402280272ce2007c9d393e4808b01140078021014655344f580c9016e05a496f882d00b21dcc269807f046502de02a822b0d8101160078055008a15ec36081312c76023a022c00f0af6094403489eb0d8201540649671010e007c02280b707060484a61828510924384b2d915d16cd048600780692ce2021c02286c1019201544f5801f016e0704008859b0d5a20d40bc842700120f4cb3b40b7867a503c0048b668043003c4cf8248801f008400781232a9e02da007c0a30042048caa786c100aa003c090822b0d822d9c10b84d304f2008a090c0210246))) (q (ReplayFast.packedGroup 6 0x14f40a88427001e5a8c01d4023800200143b297b4802b21fc0c1801504d6001200ac075000221fc0c1800d00461d1c4188085006603740f88223102a03dc118841f003614f42188087001e3bdc06180a52d46384400a82450142308c61a8c2d0072057c1849173038645c2019c075003f003400f8207006500560868015021d00b6003887f005a010403f800d16cd00b6003802d008900be06c802e808b003443f81a30436007a005c0170ec2002a00cc3390031010e06e81f1031100f6074803c807f03a403b403b81d20162019c0e9006500a607481ee803f03a406d401d81d21b02007c0f90b3d002e0748ce8801303a41a84007801a03a4003809f011e002c00480e9013e02740be400b81d203bc04f826d1b7100262dc801b03ca036400486b101024c62004c0ef013a1ac404080511335001e0748007001a023c0748029001a001c62380e922ba00ec0148009011a00740f78001029a003433180a10432009c00785b92d5e054c00d817508b2371469481211b0207d433d95ff10ce1fbc67489b3136a26dc4638911117a007c089812300e6040406286df0016037a01dc0e900520234006800700f601841af8c46805303a404680070436084c110802700520184607402981d200740468213043600240a68007005200ec8ae8c0e807703a4109821b181e03a410d8c2b01d2088401385b900365abc10d80010e2e198422695ff0afa07d412187f501bd00a6074821b18d10026074808d0429001e07c8007003a0024067812e8013001c0048011007d00260748011004e074409c80290b12002400692d4800f023401d8011004e083412580070442038a01dc01d00220234018c13d004d00b697180830b1e08f2005c1cd001500ae0778114805301a409c402581de06aa010c0e90339007e33280be803303a40ac401180ba0342005c11d00150036006824f0001003607c805502b6093c07c809100aa089402e8011003e024c0a5970b08b608d402a84f9006a1d1c07c8055001a017499d8019044a013c1a4818301f2015411280210109007e02a801101221b5c14b84b4802303a402a8011000a000c00f9105014e061200fc0f900aa089402e9380802303e402a8128801b015402e812d001a20943d0801100aa00344128181052e0a140a1401181f2017402a8225001a00c4078400d80aa060c02a8011028e0032008c0f900aa0894bc680bc801b0154bc680f9003e00340488055044a1b04008804b03ed0046398801b0022077c042401f81f2024423f8055044a01748828045046e08d425880e9023603d422e87f3012e022a006c01f0019008602f813a803f015406c825900aa017403681872f221c8c00683430dc61d3c13094f11ed9003602e802101221b5c07c805d06060154112814f001a4e22007c00f0391005e074821480270174074818d06a201bc12680bd0052400406c81e1216100460ab803a800b0004819832110990006012800101ae042c0724001804a0224000841505261044205828100ca07ac09e801b03f200140b7801100e10016000841500ca07ac00d81f9019e0012008c08902de07ac00d81f9027a36e432b80170126045c1344001819e004c00080250112105401381eb003603740088023003e026c3d08051106e00aa00fc02309d215e4004822d16cd004e20a802703d603e401280110046015420382250036017c00f9169002602ea00fc09b1cee1bb2000c00100aa022407c822500ba45749c04001819e00b401280f90446010c01381eb027a006c00087a1106e056a000c023011200f400081b3003e2d9a021c02d036601aa016c025019e010c02984150046011c013802d056211943aa402d827a022406680d301aa162c0118f0900225e14024842f02da059c36080a3018200b467f40538086033c06680d30b1600940088023082a0cf40239785009210bc0b3822c8093079c02b8990808f03545b3404580aa06ea021c4150036033c02d403f80b6006a01ec0991be1009620a8841004a006c0c1805a804b04943a5841110820094059809f27d1009642080ab004d0066022803f004a00ec0c8803d0032064c05691588033010c4ad8019000607e4a56403d808a00fc01d819b00790116012803b008a011c14c819b0091011e05a8025001e03b2022c02501020a6414b8043016a4964044947f096a4f4201fc025008a00fc08c801b01d21bc40f78025008e040a01fc025008e033c015c26b09d50096058802501f6067c0f0928a804b0804012803f00a25f243768034804b014c1008001007607842fd8e470036049430686ed107220c4be481c7210e032480f802b004a02e2029c03b00c641cc10081a100a2014c8ac91c900fa006c0338078812301740ee4067a0e60684033407d80761834033c831004a4a4a032c41501d9018e10080cf295100ee01d9197019e00ec8cb80d900c646640ed919480c700ec8cb80630a523aac8c781c32329018e01d919701b240a40f091948077168405a401f845a07442b78171027e118c048823e8023007c0ed8010803f38c40f08fac8023067c7144003803607ac00180e50112004400f81dd026e009c0d481730315007e072808900ba0254065401183d6008c00180e50112004404a802301ce03cc08480eb019e01f2008c1dd026e047c0d48eb50315000e0b7802300360a4c00880030102) (q (ReplayFast.packedGroup 3 0x88c0098019001242ca005c87f03060212002c0050042003401e802f02790016010887f04ae037401a400390fe095c0068003020a006a001c87f04ae003407e81830062003406e887f04ae060c0028011006e02f400b801d007a02a400590ce8003001c43f8183001a00b400781d3003e000c2dc80010062038a000c00103060094015400390fe09ac43f800d0036000c0f2803c800700040c180dd0106390440a841f0e8e1d940028002803f00bc003400f800e21fc12b8007005a003c00ac01100fd003e43f8183004e003c006804d008600fa007c87f030601d400a8023003e0374111881500061d1c07b8231083e) (ReplayFast.packedGroup 1 0xe21fc135800710fe095c000800710fe060c0028011000600a400581df0012011400a40098306004405e800d01ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39999 : (runProg 6 (evenMask 217) (s39999,get4 s39999 0) p39999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h80 h84 h99 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2987 124),Z6719,(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4131,Z7631,(R Z774 u80 80)⟩,⟨(R u124 Z1449 124),Z5059,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2215,Z5942,Z2215,Z2215⟩⟩,⟨⟨Z182,(R u62 Z3267 62),Z6875,Z182⟩,⟨(R u84 Z1023 84),Z4348,(R Z7771 u99 99),(R u84 Z1023 84)⟩,⟨(R u93 Z1581 93),Z5228,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6098,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z376 8),Z3540,Z7066,(R u8 Z376 8)⟩,⟨Z1153,Z4552,Z1153,Z1153⟩,⟨Z1821,Z5493,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6362,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z556,Z3816,Z7345,Z556⟩,⟨Z1332,Z4925,Z1332,Z1332⟩,⟨Z1973,(R Z5659 u56 56),Z1973,Z1973⟩,⟨Z2802,Z6514,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3033 124),Z6766,(R u65 Z29 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4168,(R Z7657 u99 99),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1475 29),(R Z5098 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2255 44),Z5986,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u8 Z262 8),Z3320,Z6927,(R u8 Z262 8)⟩,⟨(R u84 Z1039 84),(R Z4407 u56 56),Z7810,(R u84 Z1039 84)⟩,⟨Z1628,Z5267,Z1628,Z1628⟩,⟨Z2469,Z6168,Z2469,Z2469⟩⟩,⟨⟨Z482,Z3595,Z7131,Z482⟩,⟨Z1191,Z4599,Z1191,Z1191⟩,⟨(R u44 Z1838 44),Z5532,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2603 113),Z6402,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u44 Z574 44),Z3873,(R Z7492 u99 99),(R u44 Z574 44)⟩,⟨Z1358,(R Z4962 u56 56),Z1358,Z1358⟩,⟨Z2030,Z5710,Z2030,Z2030⟩,⟨(R u103 Z2830 103),Z6564,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3096 124),Z6819,(R u65 Z62 65)⟩,⟨(R u84 Z920 84),Z4206,(R Z7697 u99 99),(R u84 Z920 84)⟩,⟨(R u93 Z1497 93),Z5141,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6022,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3422,Z6986,(R Z299 u72 72)⟩,⟨Z1102,Z4470,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5425,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z503,Z3671,Z7233,Z503⟩,⟨Z1231,Z4671,Z1231,Z1231⟩,⟨(R u109 Z1917 109),(R Z5577 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2665 124),Z6442,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4052,Z7530,(R Z612 u80 80)⟩,⟨Z1386,Z4991,Z1386,Z1386⟩,⟨(R u109 Z2110 109),(R Z5743 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,Z6606,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3216,Z6845,(R u1 Z102 1)⟩,⟨(R u84 Z967 84),(R Z4240 u56 56),(R Z7737 u99 99),(R u84 Z967 84)⟩,⟨(R u93 Z1531 93),Z5178,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6060,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3493,Z7013,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1134,Z4526,Z1134,Z1134⟩,⟨Z1754,Z5455,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6258 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z534,Z3737,Z7282,Z534⟩,⟨(R u93 Z1293 93),(R Z4718 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1950,Z5616,Z1950,Z1950⟩,⟨(R u62 Z2754 62),Z6474,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z715,Z4095,(R Z7569 u99 99),Z715⟩,⟨Z1416,Z5016,Z1416,Z1416⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6672,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3012,Z6723,(R u1 Z12 1)⟩,⟨(R u16 Z780 16),Z4142,Z7638,(R u16 Z780 16)⟩,⟨(R u84 Z1453 84),Z5066,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5958,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3296 124),Z6889,(R u1 Z195 1)⟩,⟨(R u84 Z1027 84),(R Z4354 u56 56),(R Z7784 u99 99),(R u84 Z1027 84)⟩,⟨(R u93 Z1591 93),Z5236,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6116,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3566,(R Z7086 u99 99),(R u65 Z440 65)⟩,⟨Z1161,Z4563,Z1161,Z1161⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨Z2575,Z6370,Z2575,Z2575⟩⟩,⟨⟨Z561,Z3825,(R Z7353 u99 99),Z561⟩,⟨Z1343,Z4930,Z1343,Z1343⟩,⟨(R u103 Z2006 103),Z5666,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2815,Z6526,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3038,Z6778,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4174 u56 56),Z7662,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5110,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z5994 u99 99),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨Z281,Z3328,Z6960,Z281⟩,⟨(R u29 Z1044 29),Z4426,Z7835,(R u29 Z1044 29)⟩,⟨Z1647,Z5280,Z1647,Z1647⟩,⟨(R (R Z2484 u80 80) u108 108),Z6184,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z488,Z3615,(R Z7143 u99 99),Z488⟩,⟨Z1197,(R Z4606 u56 56),Z1197,Z1197⟩,⟨Z1863,(R Z5538 u56 56),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6410,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3877,Z7502,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1368,Z4968,Z1368,Z1368⟩,⟨(R u103 Z2057 103),Z5716,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2835,(R Z6570 u99 99),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R Z3102 u108 108) 124),Z6826,(R u65 Z66 65)⟩,⟨(R u84 Z924 84),Z4215,Z7706,(R u84 Z924 84)⟩,⟨(R u29 Z1501 29),Z5147,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6028,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z340,Z3454,(R Z6992 u99 99),Z340⟩,⟨Z1111,Z4476,Z1111,Z1111⟩,⟨Z1723,Z5433,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z507,Z3707,Z7242,Z507⟩,⟨(R u84 Z1238 84),Z4676,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1930,Z5593,Z1930,Z1930⟩,⟨(R u124 Z2671 124),Z6449,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4062,(R Z7538 u99 99),(R (R Z616 u80 80) u108 108)⟩,⟨Z1401,(R Z4998 u56 56),Z1401,Z1401⟩,⟨(R u109 Z2122 109),(R Z5757 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,Z6616,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3235 u61 61),(R Z6850 u99 99),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),Z4314,Z7742,(R u84 Z971 84)⟩,⟨Z1553,(R Z5189 u56 56),Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R Z6068 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3500,Z7028,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1138,Z4530,Z1138,Z1138⟩,⟨Z1759,(R Z5460 u56 56),Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6274,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z539,Z3763,Z7312,Z539⟩,⟨Z1309,Z4906,Z1309,Z1309⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨Z2770,Z6482,Z2770,Z2770⟩⟩,⟨⟨(R Z719 u80 80),Z4102,(R Z7588 u99 99),(R Z719 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5024,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2182,(R Z5813 u56 56),Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3021 u60 60),Z6743,(R u65 Z21 65)⟩,⟨(R u16 Z784 16),Z4148,(R Z7643 u99 99),(R u16 Z784 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5088,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2241 u99 99),Z5966,(R Z2241 u99 99),(R Z2241 u99 99)⟩⟩,⟨⟨(R u65 Z232 65),Z3300,Z6893,(R u65 Z232 65)⟩,⟨(R u84 Z1031 84),Z4368,(R Z7793 u99 99),(R u84 Z1031 84)⟩,⟨(R u93 Z1595 93),Z5253,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6130,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z455,Z3575,Z7099,Z455⟩,⟨Z1177,Z4571,Z1177,Z1177⟩,⟨(R u44 Z1829 44),Z5516,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2579 49),Z6382,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z565,Z3850,(R Z7362 u99 99),Z565⟩,⟨Z1348,Z4936,Z1348,Z1348⟩,⟨(R u103 Z2019 103),(R Z5676 u56 56),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),(R Z6536 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3080 124),(R Z6797 u99 99),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4188,Z7681,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z5122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6006,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z291,Z3352,(R Z6973 u99 99),Z291⟩,⟨(R u93 Z1070 93),Z4432,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1655 u80 80),Z5298,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6193,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z495,Z3633,Z7187,Z495⟩,⟨Z1201,Z4651,Z1201,Z1201⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5547 u56 56),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6418,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z3881,Z7509,(R u16 Z582 16)⟩,⟨Z1375,Z4979,Z1375,Z1375⟩,⟨(R u103 Z2062 103),(R Z5721 u56 56),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2870,(R Z6582 u99 99),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3150 93) 109),Z6831,(R u65 Z70 65)⟩,⟨Z934,Z4228,Z7722,Z934⟩,⟨(R u29 Z1506 29),(R Z5153 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6038,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3460,Z6999,(R u103 Z344 103)⟩,⟨Z1118,(R Z4498 u56 56),Z1118,Z1118⟩,⟨Z1735,(R Z5439 u56 56),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6242,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z511,Z3718,Z7251,Z511⟩,⟨(R Z1251 u72 72),Z4691,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1937,Z5602,Z1937,Z1937⟩,⟨Z2681,Z6456,Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4076,Z7543,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,Z5005,Z1407,Z1407⟩,⟨(R u44 Z2138 44),Z5773,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2887,Z6624,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3246,(R Z6854 u99 99),(R u65 Z128 65)⟩,⟨Z988,Z4327,Z7747,Z988⟩,⟨(R u29 Z1557 29),Z5215,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),Z6080,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3517,Z7039,(R u8 Z366 8)⟩,⟨Z1143,Z4534,Z1143,Z1143⟩,⟨Z1763,(R Z5469 u56 56),Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6286,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z544,Z3793,Z7322,Z544⟩,⟨Z1316,Z4912,Z1316,Z1316⟩,⟨Z1964,(R Z5643 u56 56),Z1964,Z1964⟩,⟨Z2779,Z6489,Z2779,Z2779⟩⟩,⟨⟨Z724,(R Z4107 u56 56),(R Z7597 u99 99),Z724⟩,⟨(R u84 Z1441 84),(R Z5038 u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2186 u108 108),(R Z5849 u56 56),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z2952 62),Z6700,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3029 124),(R Z6755 u99 99),(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4155,Z7650,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1470 29),Z5093,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2247 44),Z5978,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R u8 Z250 8),Z3310,Z6912,(R u8 Z250 8)⟩,⟨(R u84 Z1035 84),Z4388,Z7805,(R u84 Z1035 84)⟩,⟨(R u16 Z1623 16),Z5261,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u44 Z2452 44),Z6150,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z472,Z3585,Z7115,Z472⟩,⟨Z1183,(R Z4576 u56 56),Z1183,Z1183⟩,⟨Z1834,Z5526,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6392,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3857,Z7387,(R u16 Z570 16)⟩,⟨Z1354,Z4957,Z1354,Z1354⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5694 u56 56),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u103 Z2823 103),Z6548,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3087 124),Z6805,(R u1 Z42 1)⟩,⟨(R Z904 u20 20),Z4198,(R Z7688 u99 99),(R Z904 u20 20)⟩,⟨(R u93 Z1493 93),Z5133,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3375,Z6981,(R Z295 u72 72)⟩,⟨(R u93 Z1083 93),Z4451,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6204,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z499,Z3644,Z7227,Z499⟩,⟨(R u8 Z1215 8),Z4656,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1905 109),(R Z5568 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2659 124),Z6432,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z593,Z3885,Z7521,Z593⟩,⟨Z1382,Z4985,Z1382,Z1382⟩,⟨Z2070,(R Z5734 u56 56),Z2070,Z2070⟩,⟨Z2874,(R Z6596 u99 99),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 (R Z3181 u61 61) 62),Z6840,(R u1 Z91 1)⟩,⟨(R Z957 u20 20),Z4235,Z7731,(R Z957 u20 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5160,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6052,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u8 Z354 8),Z3465,(R Z7007 u99 99),(R u8 Z354 8)⟩,⟨Z1124,Z4516,Z1124,Z1124⟩,⟨Z1750,Z5447,Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6250,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z522,Z3729,(R Z7264 u99 99),Z522⟩,⟨(R u93 Z1281 93),(R Z4696 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z5610,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6462,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z671,Z4083,Z7560,Z671⟩,⟨Z1411,Z5011,Z1411,Z1411⟩,⟨(R u44 Z2152 44),Z5782,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2891,Z6656,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3260,Z6860,(R u84 Z175 84)⟩,⟨(R u84 Z1019 84),Z4334,Z7758,(R u84 Z1019 84)⟩,⟨(R u29 Z1567 29),Z5223,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6090,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3533,Z7057,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1147,(R Z4539 u56 56),Z1147,Z1147⟩,⟨(R Z1791 u39 39),Z5476,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6352,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z548,Z3799,(R Z7334 u99 99),Z548⟩,⟨Z1323,(R Z4917 u56 56),Z1323,Z1323⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨(R Z2784 u126 126),(R Z6500 u99 99),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z768,Z4122,Z7609,Z768⟩,⟨Z1445,(R Z5047 u56 56),Z1445,Z1445⟩,⟨(R u44 Z2197 44),(R Z5865 u56 56),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2970 u60 60),Z6709,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2988 124),Z6720,(R u1 Z5 1)⟩,⟨Z776,Z4132,Z7633,Z776⟩,⟨(R u84 Z1450 84),Z5062,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2231,Z5946,Z2231,Z2231⟩⟩,⟨⟨(R u84 Z183 84),(R u62 Z3268 62),Z6876,(R u84 Z183 84)⟩,⟨(R u84 Z1024 84),Z4350,(R Z7773 u99 99),(R u84 Z1024 84)⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6100,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z406,Z3547,Z7082,Z406⟩,⟨Z1154,Z4554,Z1154,Z1154⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6364,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z557,Z3818,Z7347,Z557⟩,⟨Z1336,Z4926,Z1336,Z1336⟩,⟨Z1974,Z5662,Z1974,Z1974⟩,⟨Z2805,Z6516,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3034 124),Z6768,(R u65 Z30 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4170,(R Z7658 u99 99),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1477 29),Z5104,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2257 44),Z5988,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u8 Z263 8),Z3324,Z6947,(R u8 Z263 8)⟩,⟨(R u84 Z1040 84),(R Z4408 u56 56),Z7811,(R u84 Z1040 84)⟩,⟨Z1639,Z5271,Z1639,Z1639⟩,⟨Z2475,Z6172,Z2475,Z2475⟩⟩,⟨⟨Z483,Z3596,Z7136,Z483⟩,⟨Z1193,Z4602,Z1193,Z1193⟩,⟨Z1856,Z5535,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6404,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u44 Z575 44),Z3874,Z7493,(R u44 Z575 44)⟩,⟨Z1359,Z4965,Z1359,Z1359⟩,⟨(R u8 Z2043 8),Z5711,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2831,Z6565,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R Z3099 u108 108) 124),(R Z6820 u99 99),(R u65 Z63 65)⟩,⟨(R u84 Z921 84),Z4210,(R Z7699 u99 99),(R u84 Z921 84)⟩,⟨(R u93 Z1498 93),Z5142,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6024,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z300,Z3427,Z6987,Z300⟩,⟨Z1106,Z4472,Z1106,Z1106⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6218,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z504,Z3675,Z7235,Z504⟩,⟨(R u84 Z1232 84),Z4672,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R u84 Z2667 84),Z6444,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4054,(R Z7531 u99 99),(R (R Z613 u80 80) u108 108)⟩,⟨Z1394,Z4992,Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z5746,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2880,Z6608,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3232 u61 61),Z6846,(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z4250,(R Z7738 u99 99),(R u84 Z968 84)⟩,⟨(R u93 Z1532 93),(R Z5179 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),Z6062,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3495,Z7015,(R u8 Z359 8)⟩,⟨Z1135,Z4527,Z1135,Z1135⟩,⟨Z1755,Z5457,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6260 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z535,Z3738,Z7285,Z535⟩,⟨(R u93 Z1299 93),(R Z4719 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨(R Z2757 u56 56),Z6476,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z716,Z4096,Z7576,Z716⟩,⟨Z1419,(R Z5017 u56 56),Z1419,Z1419⟩,⟨Z2179,(R Z5803 u56 56),Z2179,Z2179⟩,⟨(R u113 Z2927 113),Z6674,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3017,Z6726,(R u1 Z18 1)⟩,⟨(R u16 Z781 16),Z4143,Z7640,(R u16 Z781 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5067,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2238 u108 108),Z5960,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3297 124),Z6890,(R u65 Z221 65)⟩,⟨(R u84 Z1028 84),(R Z4355 u56 56),(R Z7786 u99 99),(R u84 Z1028 84)⟩,⟨(R u93 Z1592 93),Z5242,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6118,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3570,Z7087,(R u65 Z441 65)⟩,⟨Z1167,Z4564,Z1167,Z1167⟩,⟨(R u44 Z1826 44),(R Z5505 u56 56),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2576 49),Z6372,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z562,Z3830,Z7356,Z562⟩,⟨Z1345,Z4931,Z1345,Z1345⟩,⟨(R u103 Z2007 103),Z5667,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2816 103),Z6528,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨Z35,Z3042,Z6794,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4175 u56 56),Z7664,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5111 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z5996 u99 99),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z282,Z3337,Z6963,Z282⟩,⟨(R u29 Z1051 29),Z4427,Z7844,(R u29 Z1051 29)⟩,⟨Z1650,(R Z5281 u56 56),Z1650,Z1650⟩,⟨(R Z2485 u80 80),Z6186,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z489,Z3619,(R Z7144 u99 99),Z489⟩,⟨Z1198,(R Z4607 u56 56),Z1198,Z1198⟩,⟨(R (R Z1865 u99 99) u108 108),Z5541,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2626 u99 99),Z6412,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z579,Z3878,(R Z7503 u99 99),Z579⟩,⟨Z1369,Z4972,Z1369,Z1369⟩,⟨(R u103 Z2058 103),Z5718,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2867,(R Z6572 u99 99),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R Z3103 u108 108) 124),Z6828,(R u65 Z67 65)⟩,⟨(R u84 Z925 84),Z4218,Z7707,(R u84 Z925 84)⟩,⟨(R u29 Z1502 29),Z5148,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6030,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3455,Z6993,(R u103 Z341 103)⟩,⟨Z1114,Z4494,Z1114,Z1114⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6228,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z508,Z3708,Z7243,Z508⟩,⟨(R u84 Z1240 84),(R Z4678 u56 56),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1931,Z5598,Z1931,Z1931⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6450,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4063,Z7540,(R (R Z617 u80 80) u108 108)⟩,⟨Z1402,Z5001,Z1402,Z1402⟩,⟨(R u109 Z2128 109),Z5768,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2884,Z6618,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3237 u61 61),(R Z6851 u99 99),(R u65 Z117 65)⟩,⟨(R u84 Z972 84),Z4316,Z7743,(R u84 Z972 84)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6070,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3503,Z7029,(R u8 Z363 8)⟩,⟨Z1139,Z4531,Z1139,Z1139⟩,⟨Z1760,Z5463,Z1760,Z1760⟩,⟨(R u49 Z2529 49),Z6276,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z541,Z3765,Z7318,Z541⟩,⟨Z1310,Z4908,Z1310,Z1310⟩,⟨Z1961,(R Z5634 u56 56),Z1961,Z1961⟩,⟨Z2772,Z6484,Z2772,Z2772⟩⟩,⟨⟨(R Z720 u80 80),Z4103,Z7589,(R Z720 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5025 u56 56),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2183 u108 108),Z5838,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2939 113),Z6682,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3023 u60 60),Z6747,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4150,Z7644,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u124 Z1458 124),Z5089,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2243 44),Z5968,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R u65 Z233 65),(R u124 Z3307 124),Z6896,(R u65 Z233 65)⟩,⟨(R u84 Z1032 84),Z4378,(R Z7795 u99 99),(R u84 Z1032 84)⟩,⟨Z1604,(R Z5254 u56 56),Z1604,Z1604⟩,⟨(R u109 Z2424 109),Z6132,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z459,Z3578,Z7107,Z459⟩,⟨Z1180,Z4572,Z1180,Z1180⟩,⟨Z1830,(R Z5517 u56 56),Z1830,Z1830⟩,⟨(R u49 Z2586 49),Z6384,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3854,(R Z7364 u99 99),(R u16 Z566 16)⟩,⟨Z1349,Z4953,Z1349,Z1349⟩,⟨(R u103 Z2023 103),Z5688,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2820,Z6538,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3082 124),Z6798,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4194,Z7685,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5123 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2310 45),Z6008,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z292,Z3355,Z6974,Z292⟩,⟨(R u93 Z1076 93),Z4444,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1656 u80 80),(R Z5299 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2492 49),Z6196,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z496,Z3639,Z7203,Z496⟩,⟨Z1203,Z4652,Z1203,Z1203⟩,⟨(R Z1870 u108 108),Z5554,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6420,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3882,Z7510,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1378,Z4980,Z1378,Z1378⟩,⟨(R u103 Z2064 103),Z5724,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2871,(R Z6584 u99 99),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3151 93) 109),Z6834,(R u65 Z71 65)⟩,⟨Z936,Z4231,Z7725,Z936⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5156,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2328 109),Z6046,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3462,(R Z7001 u99 99),(R u103 Z345 103)⟩,⟨Z1119,(R Z4500 u56 56),Z1119,Z1119⟩,⟨Z1736,Z5442,Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6244,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3722,Z7256,Z512⟩,⟨Z1254,Z4692,Z1254,Z1254⟩,⟨Z1940,Z5603,Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R Z6458 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4078,Z7544,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1408,Z5006,Z1408,Z1408⟩,⟨(R u44 Z2147 44),Z5774,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2888,Z6626,Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z141,Z3255,(R Z6855 u99 99),Z141⟩,⟨(R u84 Z1016 84),Z4328,Z7754,(R u84 Z1016 84)⟩,⟨(R u29 Z1564 29),Z5217,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2381 u126 126),Z6082,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3527,Z7041,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1144,Z4535,Z1144,Z1144⟩,⟨(R Z1786 u39 39),Z5472,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z545,Z3794,(R Z7323 u99 99),Z545⟩,⟨Z1317,Z4914,Z1317,Z1317⟩,⟨Z1965,Z5646,Z1965,Z1965⟩,⟨(R Z2781 u126 126),Z6490,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4108 u56 56),(R Z7599 u99 99),(R u16 Z729 16)⟩,⟨Z1442,Z5041,Z1442,Z1442⟩,⟨Z2187,(R Z5853 u56 56),Z2187,Z2187⟩,⟨(R u62 Z2953 62),Z6704,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3030 124),Z6758,(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4156,Z7651,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1471 29),Z5095,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2249 44),Z5980,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u8 Z251 8),(R Z3314 u126 126),Z6914,(R u8 Z251 8)⟩,⟨(R u84 Z1036 84),Z4402,Z7807,(R u84 Z1036 84)⟩,⟨Z1624,Z5262,Z1624,Z1624⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6154,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z475,Z3589,Z7120,Z475⟩,⟨Z1184,Z4587,Z1184,Z1184⟩,⟨(R u44 Z1835 44),Z5527,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2590 49),Z6396,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3861,Z7390,(R u16 Z571 16)⟩,⟨Z1355,Z4959,Z1355,Z1355⟩,⟨(R u103 Z2027 103),(R Z5698 u56 56),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2827 103),Z6550,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3089 124),Z6808,(R u1 Z43 1)⟩,⟨(R Z905 u20 20),Z4200,Z7689,(R Z905 u20 20)⟩,⟨(R u93 Z1494 93),(R Z5134 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3393,Z6982,(R Z296 u72 72)⟩,⟨Z1091,(R Z4454 u56 56),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5418,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z6210,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z500,Z3647,Z7228,Z500⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4658 u56 56),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z1906 109),Z5571,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,Z6434,Z2660,Z2660⟩⟩,⟨⟨Z594,Z3886,(R Z7522 u99 99),Z594⟩,⟨Z1383,Z4986,Z1383,Z1383⟩,⟨Z2073,Z5738,Z2073,Z2073⟩,⟨Z2875,(R Z6597 u99 99),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u62 (R Z3182 u61 61) 62),Z6842,(R u1 Z92 1)⟩,⟨(R Z958 u20 20),Z4236,(R Z7733 u99 99),(R Z958 u20 20)⟩,⟨(R u93 Z1527 93),(R Z5161 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6054,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3488,(R Z7008 u99 99),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1127,Z4518,Z1127,Z1127⟩,⟨Z1751,Z5449,Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z525,Z3730,Z7266,Z525⟩,⟨(R u93 Z1286 93),Z4706,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5611,Z1947,Z1947⟩,⟨Z2731,Z6464,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z682 16),Z4087,Z7565,(R u16 Z682 16)⟩,⟨Z1412,Z5012,Z1412,Z1412⟩,⟨Z2156,(R Z5785 u56 56),Z2156,Z2156⟩,⟨Z2892,Z6660,Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z176,Z3261,Z6862,Z176⟩,⟨(R u84 Z1020 84),Z4336,Z7761,(R u84 Z1020 84)⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6092,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3534,Z7058,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1148,(R Z4540 u56 56),Z1148,Z1148⟩,⟨Z1818,(R Z5477 u56 56),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6354,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z550,Z3800,Z7341,Z550⟩,⟨Z1327,Z4920,Z1327,Z1327⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨(R Z2785 u126 126),Z6502,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z771 u80 80),Z4123,Z7611,(R Z771 u80 80)⟩,⟨(R u124 Z1446 124),Z5050,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2198 44),Z5906,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2975 124),Z6712,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2997 u126 126),Z6721,(R u1 Z9 1)⟩,⟨(R u16 Z778 16),Z4135,(R Z7634 u99 99),(R u16 Z778 16)⟩,⟨Z1451,Z5063,Z1451,Z1451⟩,⟨Z2234,Z5954,Z2234,Z2234⟩⟩,⟨⟨(R u84 Z187 84),(R u62 Z3280 62),Z6877,(R u84 Z187 84)⟩,⟨(R u84 Z1025 84),Z4351,(R Z7775 u99 99),(R u84 Z1025 84)⟩,⟨(R u93 Z1583 93),(R Z5231 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z6104,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3563,Z7083,(R u1 Z408 1)⟩,⟨Z1155,Z4555,Z1155,Z1155⟩,⟨(R u44 Z1823 44),(R Z5495 u56 56),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2558 113),(R Z6366 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z559,Z3823,Z7351,Z559⟩,⟨Z1341,Z4927,Z1341,Z1341⟩,⟨Z1975,Z5663,Z1975,Z1975⟩,⟨(R (R Z2810 u39 39) u56 56),Z6520,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3035 124),Z6769,(R u65 Z31 65)⟩,⟨(R u16 Z796 16),Z4171,(R Z7659 u99 99),(R u16 Z796 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5108,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2260 44),Z5990,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z267,Z3325,Z6951,Z267⟩,⟨(R u84 Z1041 84),Z4420,Z7815,(R u84 Z1041 84)⟩,⟨Z1641,Z5272,Z1641,Z1641⟩,⟨(R Z2482 u108 108),Z6180,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z485,Z3613,(R Z7137 u99 99),Z485⟩,⟨Z1195,Z4603,Z1195,Z1195⟩,⟨Z1857,Z5536,Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z6406,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3875,Z7500,(R u16 Z576 16)⟩,⟨Z1360,Z4966,Z1360,Z1360⟩,⟨(R u8 Z2045 8),Z5712,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2832 103),Z6568,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3100 124),Z6821,(R u65 Z64 65)⟩,⟨(R u84 Z922 84),Z4211,(R Z7703 u99 99),(R u84 Z922 84)⟩,⟨(R u93 Z1499 93),Z5143,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6025,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3451,Z6989,(R u8 Z303 8)⟩,⟨Z1107,Z4474,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5427 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6220,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z505,Z3677,(R Z7239 u99 99),Z505⟩,⟨(R u84 Z1234 84),Z4674,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1925,Z5588,Z1925,Z1925⟩,⟨(R u124 Z2668 124),Z6445,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4055,(R Z7533 u99 99),(R (R Z614 u80 80) u108 108)⟩,⟨Z1395,Z4996,Z1395,Z1395⟩,⟨(R u109 Z2116 109),(R Z5749 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2881,Z6610,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3233 u61 61),Z6847,(R u1 Z104 1)⟩,⟨(R u84 Z969 84),Z4251,(R Z7739 u99 99),(R u84 Z969 84)⟩,⟨(R u93 Z1534 93),(R Z5183 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6064,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u8 Z360 8),Z3496,Z7022,(R u8 Z360 8)⟩,⟨Z1136,Z4528,Z1136,Z1136⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6262,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z536,Z3739,Z7291,Z536⟩,⟨Z1304,(R Z4720 u56 56),Z1304,Z1304⟩,⟨Z1954,Z5620,Z1954,Z1954⟩,⟨Z2763,Z6478,Z2763,Z2763⟩⟩,⟨⟨Z717,Z4099,Z7577,Z717⟩,⟨Z1425,Z5022,Z1425,Z1425⟩,⟨Z2180,(R Z5807 u56 56),Z2180,Z2180⟩,⟨(R u113 Z2928 113),Z6676,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3018,Z6730,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4146,Z7641,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u124 Z1455 124),Z5068,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5962,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3298,Z6891,(R u65 Z226 65)⟩,⟨(R u84 Z1029 84),(R Z4356 u56 56),(R Z7789 u99 99),(R u84 Z1029 84)⟩,⟨(R u93 Z1593 93),(R Z5243 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6120,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3572,Z7089,(R u65 Z446 65)⟩,⟨Z1169,Z4568,Z1169,Z1169⟩,⟨(R u44 Z1827 44),Z5510,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2577 49),Z6378,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z563,Z3843,Z7360,Z563⟩,⟨Z1346,Z4932,Z1346,Z1346⟩,⟨(R u103 Z2012 103),(R Z5668 u56 56),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2817,Z6532,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3051,Z6795,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4176 u56 56),Z7666,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),Z5116,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5998,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨Z283,Z3339,Z6966,Z283⟩,⟨(R u29 Z1057 29),Z4428,Z7846,(R u29 Z1057 29)⟩,⟨(R Z1653 u80 80),Z5293,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6188,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z491,Z3620,Z7150,Z491⟩,⟨Z1199,(R Z4608 u56 56),Z1199,Z1199⟩,⟨(R (R Z1866 u99 99) u108 108),Z5545,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2628,(R Z6414 u99 99),Z2628,Z2628⟩⟩,⟨⟨(R u44 Z580 44),Z3879,Z7504,(R u44 Z580 44)⟩,⟨Z1370,Z4974,Z1370,Z1370⟩,⟨(R u103 Z2059 103),Z5719,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2868,(R Z6578 u99 99),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R Z3104 u108 108) 124),Z6829,(R u65 Z68 65)⟩,⟨Z926,Z4219,Z7709,Z926⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5151,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3456,Z6995,(R u103 Z342 103)⟩,⟨Z1116,Z4495,Z1116,Z1116⟩,⟨Z1733,Z5436,Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6232,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z509,Z3710,Z7247,Z509⟩,⟨Z1242,(R Z4679 u56 56),Z1242,Z1242⟩,⟨Z1934,Z5599,Z1934,Z1934⟩,⟨(R u84 Z2673 84),Z6452,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4072,Z7541,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1404,Z5002,Z1404,Z1404⟩,⟨Z2133,Z5769,Z2133,Z2133⟩,⟨Z2885,Z6620,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3242,(R Z6852 u99 99),(R u65 Z125 65)⟩,⟨Z979,Z4319,Z7745,Z979⟩,⟨(R u29 Z1555 29),Z5211,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6072,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3505,Z7030,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1140,Z4532,Z1140,Z1140⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6280,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z542,Z3767,Z7319,Z542⟩,⟨Z1311,Z4910,Z1311,Z1311⟩,⟨Z1962,Z5638,Z1962,Z1962⟩,⟨Z2773,Z6486,Z2773,Z2773⟩⟩,⟨⟨(R Z721 u80 80),Z4104,Z7591,(R Z721 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5036,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2184 u108 108),(R Z5843 u56 56),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,Z6688,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3026 124),Z6752,(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4151,Z7646,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5091,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u44 Z2244 44),Z5974,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z244,(R u124 Z3308 124),Z6907,Z244⟩,⟨(R u84 Z1033 84),Z4380,(R Z7796 u99 99),(R u84 Z1033 84)⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨Z2435,(R Z6136 u99 99),Z2435,Z2435⟩⟩,⟨⟨Z465,Z3581,Z7110,Z465⟩,⟨Z1181,(R Z4573 u56 56),Z1181,Z1181⟩,⟨(R u44 Z1832 44),Z5521,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2587 49),Z6386,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z568,Z3855,(R Z7369 u99 99),Z568⟩,⟨Z1352,Z4955,Z1352,Z1352⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5689 u56 56),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u103 Z2821 103),Z6540,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3083 124),Z6801,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4195,Z7686,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z5127,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6010,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z293,Z3357,Z6976,Z293⟩,⟨(R u93 Z1077 93),Z4447,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1657 u80 80),(R Z5303 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2493 49),(R Z6198 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z497,Z3641,Z7207,Z497⟩,⟨(R u8 Z1204 8),Z4654,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1871,(R Z5555 u56 56),Z1871,Z1871⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6428,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3883,Z7511,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1380,Z4981,Z1380,Z1380⟩,⟨Z2067,Z5732,Z2067,Z2067⟩,⟨Z2872,(R Z6588 u99 99),Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z88,(R u62 Z3169 62),Z6838,Z88⟩,⟨Z953,Z4232,Z7726,Z953⟩,⟨(R u29 Z1508 29),Z5158,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6048,Z2329,Z2329⟩⟩,⟨⟨(R u103 Z346 103),Z3463,(R Z7003 u99 99),(R u103 Z346 103)⟩,⟨Z1121,Z4514,Z1121,Z1121⟩,⟨Z1737,Z5443,Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6246,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z516,Z3725,(R Z7257 u99 99),Z516⟩,⟨(R u29 Z1255 29),(R Z4694 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R Z5604 u56 56),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6460 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4079,Z7545,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,Z5007,Z1409,Z1409⟩,⟨(R u44 Z2150 44),(R Z5775 u56 56),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2889,Z6628,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3258,Z6857,(R u8 Z159 8)⟩,⟨(R u84 Z1017 84),Z4330,Z7756,(R u84 Z1017 84)⟩,⟨(R u29 Z1565 29),(R Z5218 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3528,Z7042,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1145,Z4536,Z1145,Z1145⟩,⟨(R Z1788 u39 39),Z5474,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),Z6292,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z546,Z3795,Z7332,Z546⟩,⟨Z1321,Z4915,Z1321,Z1321⟩,⟨Z1966,(R Z5649 u56 56),Z1966,Z1966⟩,⟨(R Z2782 u126 126),Z6492,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z750,Z4119,(R Z7604 u99 99),Z750⟩,⟨(R u124 Z1443 124),Z5042,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2188 u108 108),Z5856,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z2964 62),Z6705,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3031 124),Z6759,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4163,(R Z7652 u99 99),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1473 29),Z5096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2251 44),Z5982,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R u8 Z260 8),Z3318,Z6920,(R u8 Z260 8)⟩,⟨(R u84 Z1037 84),Z4403,Z7808,(R u84 Z1037 84)⟩,⟨(R u16 Z1625 16),Z5263,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6156,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z476,Z3591,Z7127,Z476⟩,⟨Z1186,Z4588,Z1186,Z1186⟩,⟨(R u44 Z1836 44),(R Z5528 u56 56),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2591 49),Z6397,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3866,Z7396,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1356,Z4960,Z1356,Z1356⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5701,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2828,Z6552,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3091 124),(R Z6809 u99 99),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4202,Z7691,(R Z906 u20 20)⟩,⟨(R u93 Z1495 93),Z5138,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6018,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3395,(R Z6983 u99 99),(R Z297 u72 72)⟩,⟨Z1095,(R Z4455 u56 56),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z501,Z3649,(R Z7229 u99 99),Z501⟩,⟨(R u84 Z1228 84),(R Z4659 u56 56),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5572,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2662 124),Z6436,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z599,Z4050,Z7523,Z599⟩,⟨Z1384,(R Z4987 u56 56),Z1384,Z1384⟩,⟨(R Z2082 u72 72),(R Z5739 u56 56),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2876,(R Z6598 u99 99),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R Z3183 u61 61) 62),Z6843,(R u1 Z100 1)⟩,⟨(R Z959 u20 20),(R Z4238 u56 56),(R Z7735 u99 99),(R Z959 u20 20)⟩,⟨(R u93 Z1528 93),Z5173,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6056,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u8 Z356 8),Z3489,Z7010,(R u8 Z356 8)⟩,⟨Z1132,Z4519,Z1132,Z1132⟩,⟨Z1752,(R Z5450 u56 56),Z1752,Z1752⟩,⟨Z2522,Z6254,Z2522,Z2522⟩⟩,⟨⟨Z530,Z3733,Z7270,Z530⟩,⟨(R u93 Z1287 93),Z4707,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,Z5612,Z1948,Z1948⟩,⟨Z2734,Z6470,Z2734,Z2734⟩⟩,⟨⟨Z696,Z4088,Z7567,Z696⟩,⟨Z1413,Z5014,Z1413,Z1413⟩,⟨Z2161,(R Z5798 u56 56),Z2161,Z2161⟩,⟨Z2893,Z6664,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3263,Z6869,(R u84 Z177 84)⟩,⟨(R u84 Z1021 84),Z4343,Z7767,(R u84 Z1021 84)⟩,⟨(R u29 Z1569 29),Z5225,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6094,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z372 8),Z3536,(R Z7059 u99 99),(R u8 Z372 8)⟩,⟨Z1149,Z4550,Z1149,Z1149⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6356,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z551,Z3810,Z7342,Z551⟩,⟨Z1329,Z4923,Z1329,Z1329⟩,⟨Z1971,Z5657,Z1971,Z1971⟩,⟨(R Z2786 u126 126),Z6504,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4124,Z7625,(R Z772 u80 80)⟩,⟨(R u84 Z1447 84),(R Z5053 u56 56),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2199 44),Z5930,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2976 124),Z6714,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2999,(R Z6722 u99 99),(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4136,Z7635,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u124 Z1452 124),Z5064,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5956,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),(R u124 Z3295 124),Z6882,(R Z189 u72 72)⟩,⟨(R u84 Z1026 84),Z4352,(R Z7782 u99 99),(R u84 Z1026 84)⟩,⟨(R u93 Z1590 93),Z5234,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6114,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3564,Z7085,(R u65 Z434 65)⟩,⟨Z1158,Z4556,Z1158,Z1158⟩,⟨Z1824,(R Z5499 u56 56),Z1824,Z1824⟩,⟨Z2574,(R Z6368 u99 99),Z2574,Z2574⟩⟩,⟨⟨Z560,Z3824,Z7352,Z560⟩,⟨Z1342,Z4928,Z1342,Z1342⟩,⟨Z1976,Z5665,Z1976,Z1976⟩,⟨(R Z2813 u39 39),Z6524,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3037,(R Z6770 u99 99),(R u65 Z32 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4172,Z7661,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1484 93),Z5109,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5992,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩⟩,⟨⟨Z272,Z3327,Z6958,Z272⟩,⟨Z1042,Z4422,Z7816,Z1042⟩,⟨Z1643,(R Z5273 u56 56),Z1643,Z1643⟩,⟨(R (R Z2483 u80 80) u108 108),Z6182,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z486,Z3614,(R Z7139 u99 99),Z486⟩,⟨Z1196,Z4604,Z1196,Z1196⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3876,Z7501,(R u16 Z577 16)⟩,⟨Z1362,Z4967,Z1362,Z1362⟩,⟨(R u8 Z2048 8),(R Z5713 u56 56),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2833 103),(R Z6569 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R Z3101 u108 108) 124),Z6824,(R u65 Z65 65)⟩,⟨(R u84 Z923 84),Z4212,(R Z7704 u99 99),(R u84 Z923 84)⟩,⟨Z1500,(R Z5144 u56 56),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6026,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3452,Z6991,(R u8 Z308 8)⟩,⟨Z1108,Z4475,Z1108,Z1108⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6222,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z506,Z3679,Z7240,Z506⟩,⟨Z1236,Z4675,Z1236,Z1236⟩,⟨Z1927,Z5592,Z1927,Z1927⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6448,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4056,(R Z7537 u99 99),(R Z615 u108 108)⟩,⟨Z1396,Z4997,Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z5754,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,Z6612,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3234 u61 61),(R Z6848 u99 99),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),Z4252,(R Z7740 u99 99),(R u84 Z970 84)⟩,⟨(R Z1552 u126 126),Z5186,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2356 109),(R Z6066 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3498,Z7026,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1137,Z4529,Z1137,Z1137⟩,⟨Z1757,Z5459,Z1757,Z1757⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z537,Z3756,Z7308,Z537⟩,⟨Z1307,Z4904,Z1307,Z1307⟩,⟨Z1956,(R Z5621 u56 56),Z1956,Z1956⟩,⟨Z2764,Z6480,Z2764,Z2764⟩⟩,⟨⟨(R Z718 u80 80),Z4100,Z7587,(R Z718 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5023,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2181,Z5810,Z2181,Z2181⟩,⟨(R u113 Z2933 113),Z6678,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3020 u60 60),Z6736,(R u65 Z20 65)⟩,⟨(R u16 Z783 16),Z4147,Z7642,(R u16 Z783 16)⟩,⟨(R u84 Z1456 84),(R Z5069 u56 56),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5964,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3299,(R Z6892 u99 99),(R u65 Z227 65)⟩,⟨(R u84 Z1030 84),Z4367,(R Z7790 u99 99),(R u84 Z1030 84)⟩,⟨(R u93 Z1594 93),Z5247,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6122,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3574,Z7094,(R u65 Z447 65)⟩,⟨Z1172,Z4570,Z1172,Z1172⟩,⟨Z1828,Z5514,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6380,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z564,Z3847,Z7361,Z564⟩,⟨Z1347,(R Z4933 u56 56),Z1347,Z1347⟩,⟨(R u103 Z2013 103),Z5675,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2818,(R Z6534 u99 99),Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3079 124),Z6796,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4187,Z7680,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),Z5118,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6000,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z290,Z3351,Z6971,Z290⟩,⟨Z1065,Z4430,Z7847,Z1065⟩,⟨Z1654,(R Z5294 u56 56),Z1654,Z1654⟩,⟨(R (R Z2487 u80 80) u108 108),Z6192,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z492,Z3632,Z7165,Z492⟩,⟨Z1200,Z4619,Z1200,Z1200⟩,⟨(R (R Z1868 u99 99) u108 108),Z5546,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6416 u99 99),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u44 Z581 44),Z3880,Z7506,(R u44 Z581 44)⟩,⟨Z1374,(R Z4975 u56 56),Z1374,Z1374⟩,⟨(R u103 Z2061 103),Z5720,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2869,(R Z6580 u99 99),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3147 93) 109),(R Z6830 u99 99),(R u65 Z69 65)⟩,⟨Z927,Z4227,Z7711,Z927⟩,⟨(R u29 Z1505 29),Z5152,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6036,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z343,Z3458,Z6996,Z343⟩,⟨Z1117,Z4496,Z1117,Z1117⟩,⟨Z1734,Z5438,Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6240,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z510,Z3715,(R Z7248 u99 99),Z510⟩,⟨(R u84 Z1245 84),(R Z4680 u56 56),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1936,Z5601,Z1936,Z1936⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6454,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4075,Z7542,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,Z5003,Z1406,Z1406⟩,⟨Z2136,(R Z5770 u56 56),Z2136,Z2136⟩,⟨Z2886,Z6622,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3245,(R Z6853 u99 99),(R u65 Z126 65)⟩,⟨Z980,Z4326,Z7746,Z980⟩,⟨(R u29 Z1556 29),Z5213,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3506,Z7035,(R u8 Z365 8)⟩,⟨Z1142,Z4533,Z1142,Z1142⟩,⟨Z1762,Z5468,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z6284,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z543,Z3773,Z7320,Z543⟩,⟨Z1315,Z4911,Z1315,Z1315⟩,⟨Z1963,(R Z5639 u56 56),Z1963,Z1963⟩,⟨Z2776,Z6488,Z2776,Z2776⟩⟩,⟨⟨Z722,(R Z4106 u56 56),Z7596,Z722⟩,⟨Z1440,Z5037,Z1440,Z1440⟩,⟨(R Z2185 u108 108),Z5846,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3028 124),Z6753,(R u65 Z24 65)⟩,⟨(R u16 Z787 16),Z4152,Z7649,(R u16 Z787 16)⟩,⟨(R u29 Z1469 29),Z5092,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2246 44),Z5976,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z247,(R u124 Z3309 124),Z6909,Z247⟩,⟨(R u84 Z1034 84),Z4384,Z7803,(R u84 Z1034 84)⟩,⟨Z1617,Z5259,Z1617,Z1617⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6148,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z471,Z3582,Z7113,Z471⟩,⟨Z1182,(R Z4575 u56 56),Z1182,Z1182⟩,⟨(R u44 Z1833 44),Z5525,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2588 49),Z6388,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u44 Z569 44),Z3856,Z7376,(R u44 Z569 44)⟩,⟨Z1353,Z4956,Z1353,Z1353⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5693,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2822,Z6546,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3085 124),Z6803,(R u1 Z41 1)⟩,⟨Z883,Z4196,Z7687,Z883⟩,⟨(R u93 Z1492 93),Z5128,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3359,Z6979,(R Z294 u72 72)⟩,⟨(R u93 Z1082 93),Z4450,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1658 u80 80),Z5306,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2494 49),(R Z6200 u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z498,Z3642,Z7214,Z498⟩,⟨(R u8 Z1209 8),Z4655,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5567,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6430,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u44 Z585 44),Z3884,Z7514,(R u44 Z585 44)⟩,⟨Z1381,Z4984,Z1381,Z1381⟩,⟨Z2068,Z5733,Z2068,Z2068⟩,⟨Z2873,(R Z6592 u99 99),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 (R Z3180 u61 61) 62),(R Z6839 u99 99),(R u1 Z90 1)⟩,⟨Z954,Z4234,Z7729,Z954⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5159,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3464,(R Z7004 u99 99),(R Z347 u72 72)⟩,⟨Z1122,Z4515,Z1122,Z1122⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6248,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z519,Z3726,(R Z7259 u99 99),Z519⟩,⟨(R u29 Z1266 29),(R Z4695 u56 56),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1945,Z5607,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6461,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4080,Z7559,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,(R Z5008 u56 56),Z1410,Z1410⟩,⟨(R u44 Z2151 44),(R Z5779 u56 56),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2890,Z6654,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3259,Z6858,(R Z165 u20 20)⟩,⟨(R u84 Z1018 84),Z4332,Z7757,(R u84 Z1018 84)⟩,⟨(R u29 Z1566 29),Z5222,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z6086,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3531,Z7054,(R u8 Z369 8)⟩,⟨Z1146,(R Z4538 u56 56),Z1146,Z1146⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6350,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z547,Z3797,Z7333,Z547⟩,⟨Z1322,Z4916,Z1322,Z1322⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨Z2783,Z6496,Z2783,Z2783⟩⟩,⟨⟨Z767,Z4120,Z7607,Z767⟩,⟨(R u84 Z1444 84),(R Z5043 u56 56),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,(R Z5859 u56 56),Z2189,Z2189⟩,⟨(R u62 Z2965 62),Z6708,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3032 124),Z6763,(R u65 Z28 65)⟩,⟨(R u16 Z793 16),Z4167,(R Z7654 u99 99),(R u16 Z793 16)⟩,⟨(R u29 Z1474 29),Z5097,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2253 44),Z5984,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u8 Z261 8),Z3319,Z6924,(R u8 Z261 8)⟩,⟨(R u84 Z1038 84),(R Z4406 u56 56),Z7809,(R u84 Z1038 84)⟩,⟨(R u16 Z1626 16),(R Z5264 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2455 16),Z6160,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z478,Z3594,(R Z7128 u99 99),Z478⟩,⟨Z1190,Z4595,Z1190,Z1190⟩,⟨Z1837,Z5531,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6400,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z573,Z3868,Z7489,Z573⟩,⟨Z1357,Z4961,Z1357,Z1357⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5704 u56 56),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2829 103),Z6554,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3093 124),Z6817,(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z4203,Z7696,(R Z907 u20 20)⟩,⟨(R u93 Z1496 93),Z5139,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6020,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z298,Z3417,Z6984,Z298⟩,⟨Z1096,Z4467,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5424,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6214,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z502,Z3651,Z7230,Z502⟩,⟨Z1229,(R Z4660 u56 56),Z1229,Z1229⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5573 u56 56),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6440,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z605,Z4051,Z7525,Z605⟩,⟨Z1385,Z4990,Z1385,Z1385⟩,⟨(R u45 Z2084 45),Z5742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z6600 u99 99),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,Z6844,(R u1 Z101 1)⟩,⟨(R Z960 u20 20),(R Z4239 u56 56),(R Z7736 u99 99),(R Z960 u20 20)⟩,⟨(R u93 Z1529 93),(R Z5174 u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z6058,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3491,Z7011,(R u8 Z357 8)⟩,⟨Z1133,Z4520,Z1133,Z1133⟩,⟨Z1753,Z5454,Z1753,Z1753⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z531,Z3735,Z7271,Z531⟩,⟨(R u93 Z1292 93),Z4708,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1949,(R Z5613 u56 56),Z1949,Z1949⟩,⟨(R u62 Z2743 62),Z6472,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z714,Z4094,Z7568,Z714⟩,⟨Z1414,Z5015,Z1414,Z1414⟩,⟨Z2170,Z5801,Z2170,Z2170⟩,⟨(R u49 Z2895 49),Z6668,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3264,Z6873,(R u84 Z181 84)⟩,⟨(R u84 Z1022 84),Z4347,(R Z7770 u99 99),(R u84 Z1022 84)⟩,⟨(R u93 Z1580 93),Z5226,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z6096,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3538,Z7060,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1152,Z4551,Z1152,Z1152⟩,⟨(R u44 Z1820 44),(R Z5490 u56 56),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2555 113),Z6360,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z555,Z3813,(R Z7344 u99 99),Z555⟩,⟨Z1330,Z4924,Z1330,Z1330⟩,⟨Z1972,Z5658,Z1972,Z1972⟩,⟨Z2787,Z6512,Z2787,Z2787⟩⟩,⟨⟨(R Z773 u80 80),Z4130,Z7626,(R Z773 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5058,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2209,Z5938,Z2209,Z2209⟩,⟨(R u124 Z2986 124),Z6717,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39999 ok39999)

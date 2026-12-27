import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s34533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939913260) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 1144052854756982908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 7527136368864564609070) (lf 16443482325) (lf 16443482325)) (node (lf 139104664330421) (lf 936856485035114564) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3020005387) (lf 1008913529518686238) (lf 3020005387) (lf 3020005387)) (node (lf 1548443) (lf 1144019868133081152) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 9298122889031309770816) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131196) (lf 140753864188020) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 864786790262095907) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 7379562407478526738462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 738675560435449868) (lf 15906676901) (lf 15906676901)) (node (lf 3277079) (lf 1108015258624950292) (lf 3277079) (lf 3277079))) (node (node (lf 57728185999399) (lf 1008913531800387648) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 8265042157312772997160) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 138004279394326) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391829) (lf 9002947964452679057476) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 112159850332227) (lf 1597587) (lf 1597587)) (node (lf 16308920467) (lf 783718703803252776) (lf 16308920467) (lf 16308920467)) (node (lf 15101255893) (lf 9150539919346505515054) (lf 15101255893) (lf 15101255893)) (node (lf 8523800663) (lf 1130517868967493702) (lf 8523800663) (lf 8523800663))) (node (node (lf 918828891447050372) (lf 900812295390167080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094074925) (lf 1135023663994601556) (lf 4094074925) (lf 4094074925)) (node (lf 23623114832) (lf 9298167931624653324364) (lf 23623114832) (lf 23623114832)) (node (lf 9445881521099197104318) (lf 1062940778772611080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 9371864810638310735902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 140747891376140) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 8707610890496253411364) (lf 3260709) (lf 3260709))) (node (node (lf 15570641062) (lf 1008916280780783688) (lf 15570641062) (lf 15570641062)) (node (lf 8707854107422429315212) (lf 9298167911833444024360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1130531060825522212) (lf 17114718439) (lf 17114718439)) (node (lf 3490145) (lf 9076861042636729712710) (lf 3490145) (lf 3490145)))) (node (node (node (lf 107763146522757) (lf 136352529252472) (lf 107763146522757) (lf 107763146522757)) (node (lf 1098981675319574692) (lf 954857688666898476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040033) (lf 9298023803242437673012) (lf 2040033) (lf 2040033)) (node (lf 66528440295481) (lf 1130533262801600592) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222795) (lf 783720897659125804) (lf 11745222795) (lf 11745222795)) (node (lf 8523358271) (lf 8264898036627138740254) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 10402037768) (lf 1925349) (lf 1925349)) (node (lf 1157563659344150720) (lf 140750776483848) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 95119098552453) (lf 918841538447507508) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 6641602578033813061672) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 1130534357884059662) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 24741897609229) (lf 963886881576763476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770662473870) (lf 7527136367765052981292) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1990771) (lf 1130517866820010022) (lf 1990771) (lf 1990771)) (node (lf 3277173) (lf 1153056760375722092) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1188972292462395396) (lf 810734797835231262) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543145) (lf 864790094165835828) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 9150485886046581620800) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1130538761970434152) (lf 1024123) (lf 1024123))) (node (node (lf 5704425477) (lf 963864884029186092) (lf 5704425477) (lf 5704425477)) (node (lf 17248559293) (lf 7084333437505344225310) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 138004279394312) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 1153049057351761932) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 1144021519816441908) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044949476249747652) (lf 7084360464600666636328) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 129752774836244) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 1044942872669356088) (lf 3342661) (lf 3342661))) (node (node (lf 1433647) (lf 1144031961552699459) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 9150539918246993887276) (lf 5704933395) (lf 5704933395)) (node (lf 68727329169461) (lf 108862053597240) (lf 68727329169461) (lf 68727329169461)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 95668451541038) (lf 1106053) (lf 1106053)) (node (lf 385069) (lf 783713206245113886) (lf 385069) (lf 385069)) (node (lf 1761367) (lf 9150449847353957941294) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 1062957274601717828) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5167751181) (lf 1134996726899245086) (lf 5167751181) (lf 5167751181)) (node (lf 1564827) (lf 1008916277358231624) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 9371954901322555981888) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 3758276616) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 900815593925050414) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 8265006123018195828766) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 882790748511567884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473693) (lf 108856349229078) (lf 3473693) (lf 3473693))) (node (node (lf 7046766629) (lf 1135012667535654947) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531337228) (lf 7896125290236420390952) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1135037413930598572) (lf 138005219033110) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424599) (lf 1153049061109858372) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 116557896908867) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412501) (lf 918826692624613416) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843415) (lf 9298122879135705120814) (lf 1843415) (lf 1843415)) (node (lf 140204444672215) (lf 1130533262130511942) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25840603750407) (lf 1008898686447255592) (lf 25840603750407) (lf 25840603750407)) (node (lf 8389107757) (lf 1135024763506229334) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 9371954912317672259668) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 114354578456584) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 417827) (lf 1116999921649516590) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 9371900839435329765406) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 1062939679261130788) (lf 3211559) (lf 3211559))) (node (node (lf 3154468875) (lf 1144024264971190339) (lf 3154468875) (lf 3154468875)) (node (lf 14027382927) (lf 7084333445201925619756) (lf 14027382927) (lf 14027382927)) (node (lf 1144045712696983726) (lf 1130537657895387172) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3195235) (lf 9076843033735778336848) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 138551552508028) (lf 2617319431) (lf 2617319431)) (node (lf 7986421799) (lf 1135001673762045996) (lf 7986421799) (lf 7986421799)) (node (lf 778315) (lf 8265060178308352278580) (lf 778315) (lf 778315)) (node (lf 1693419988264484920) (lf 1130537660848177232) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6420178585566483398790) (lf 810742495423397932) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228243487) (lf 6420241643651337650206) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 90170355646472) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1062977062656868360) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 963869282075697204) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077023240) (lf 8264916056523206393896) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835670185) (lf 90170355646484) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 1062940778772758566) (lf 3350935) (lf 3350935))) (node (node (lf 7315234829) (lf 1117009263874179139) (lf 7315234829) (lf 7315234829)) (node (lf 6510223437) (lf 9150449846254446313516) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 1130533259983028262) (lf 16577880275) (lf 16577880275)) (lf 3424633))) (node (node (node (lf 1188989886728839174) (lf 878307491057238046) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 66524279119913) (lf 963869285968166964) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956932425629850) (lf 7896125303430559924288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1130534364192292972) (lf 2089211) (lf 2089211))) (node (node (lf 47830836371475) (lf 1116987273641295907) (lf 47830836371475) (lf 47830836371475)) (node (lf 614467) (lf 7895990176750040891422) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 138004682096648) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 7674584203072756809742) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583082487970) (lf 918839882200645667) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12175328511995280900106) (lf 8264952085320225423400) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 134150821412884) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 1044949469739221048) (lf 3260743) (lf 3260743))) (node (node (lf 7449468967) (lf 1135030262339436640) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 9371909854331165917228) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 127553751547960) (lf 139104933028083) (lf 139104933028083)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 105562780467235) (lf 1597573) (lf 1597573)) (node (lf 368681) (lf 918821195066474526) (lf 368681) (lf 368681)) (node (lf 12617996332616565440534) (lf 7822320302841473335342) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69827109511283) (lf 1098986071620747332) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 112711552835723) (lf 1144001175226966046) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056371) (lf 954875280852942924) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 9150503904843137646664) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 90163711868936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1581215) (lf 918829986596020270) (lf 1581215) (lf 1581215)) (node (lf 8412634141899923931268) (lf 7527172388865490616350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1044920335097200652) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 1044949469739221014) (lf 3408159) (lf 3408159))) (node (node (lf 7046897705) (lf 1144019866924613667) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 9371864816135868874792) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 90170355810340) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3473755) (lf 1153055658179723332) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 117660831580246) (lf 2483134469) (lf 2483134469)) (node (lf 64324987297813) (lf 1116985076229275688) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101239497) (lf 9298276001523035996206) (lf 15101239497) (lf 15101239497)) (node (lf 1144050661371822310) (lf 1107994370387132486) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 96216999387275) (lf 1116999921246863400) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980123837) (lf 1144037460319125600) (lf 16980123837) (lf 16980123837)) (node (lf 2105569) (lf 9372062999808240975958) (lf 2105569) (lf 2105569)) (node (lf 141304224751841) (lf 891820483057057800) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1466531) (lf 1144009971319816227) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 9371909846634584522782) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 882790748645785614) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 7674737337554715590692) (lf 3162411) (lf 3162411))) (node (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 9297942734051098345516) (lf 16040681615) (lf 16040681615)) (node (lf 7449944145) (lf 140754334023716) (lf 7449944145) (lf 7449944145)) (node (lf 3211625) (lf 1153055658985029712) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764852231) (lf 139651064135806) (lf 4764852231) (lf 4764852231)) (node (lf 7986274327) (lf 900815592649981998) (lf 7986274327) (lf 7986274327)) (node (lf 1810635) (lf 9150593965840568942644) (lf 1810635) (lf 1810635)) (node (lf 16712130805) (lf 140754334384208) (lf 16712130805) (lf 16712130805))) (node (node (lf 14026940557) (lf 878307491996762156) (lf 14026940557) (lf 14026940557)) (node (lf 12953575583) (lf 7527046288075924013086) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 16844783624) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 140753326931976) (lf 3318163) (lf 3318163))) (node (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 7084333443002902364200) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 16844783636) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506497) (lf 1153029267886997542) (lf 3506497) (lf 3506497))) (node (node (lf 130303739076749) (lf 1135023667417153620) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 7822320301741961707564) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1130537658029604902) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 5033271307) (lf 918841536971112478) (lf 5033271307) (lf 5033271307)) (node (lf 1007677) (lf 1144013271063314484) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 9371864829330008408128) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065756268) (lf 140753327317100) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10256777031044682629126) (lf 1135001672419213347) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1663171) (lf 9371729702649489375262) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 138005219033096) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 9076861011850404134926) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 954868679756480547) (lf 1384489) (lf 1384489)) (node (lf 1925323) (lf 7527136365566029725736) (lf 1925323) (lf 1925323)) (node (lf 8389501005) (lf 17181925396) (lf 8389501005) (lf 8389501005)) (node (lf 3424585) (lf 1108015258624950328) (lf 3424585) (lf 3424585))) (node (node (lf 91277957943849737030778894) (lf 1144037463741677664) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 9298276000423524368428) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 130852286480440) (lf 139104664576181) (lf 139104664576181)) (lf 116559171977283)))) (node (node (node (node (lf 1597575) (lf 109960827043875) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1116979578671136798) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 7896125293534955274286) (lf 16577716439) (lf 16577716439)) (node (lf 8121147479) (lf 140750642962500) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 878297596123529256) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227824150015983770) (lf 1135019265948090444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 9372062992111659581512) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310388927) (lf 140748494503944) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1843345) (lf 963877534318641198) (lf 1843345) (lf 1843345)) (node (lf 56630687899719) (lf 9298059819944828796958) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 1071941932861472780) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 1108015258624950294) (lf 3522847) (lf 3522847))) (node (node (lf 11342758052) (lf 918844280247222307) (lf 11342758052) (lf 11342758052)) (node (lf 8707854109071898132676) (lf 9150548923247225389096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1130512369127571492) (lf 8523735087) (lf 8523735087)) (node (lf 3375457) (lf 9076734941847163109446) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 123158389719136) (lf 4630814725) (lf 4630814725)) (node (lf 103366241173668) (lf 810742500590780460) (lf 103366241173668) (lf 103366241173668)) (node (lf 1745097) (lf 7822284277342989189172) (lf 1745097) (lf 1745097)) (node (lf 1144050111280365782) (lf 140754334302278) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 96217938927759) (lf 1144006675268616232) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564735) (lf 6346436652957855711262) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 10402881544) (lf 843843) (lf 843843)) (node (lf 1157564759124410592) (lf 140750642249736) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88255274378863047984037892) (lf 864790095440904244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 9298275992726942973982) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 1044920335231418382) (lf 7047028777) (lf 7047028777)) (node (lf 3309873) (lf 8781587017975575740452) (lf 3309873) (lf 3309873))) (node (node (lf 8633859947400709554314) (lf 1135019269370642508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 999913480043151502) (lf 7822230229749414133804) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 893033) (lf 1130511269750145062) (lf 893033) (lf 893033)) (node (lf 3408241) (lf 1153056760107286632) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208351879) (lf 878296495940796446) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544570589206) (lf 1008901983707070510) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1827019) (lf 7527172407557188288576) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 1130534363923857512) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 115460667555987) (lf 918828892922937388) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114325151) (lf 9150359766565317345310) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 138001997414408) (lf 1990819) (lf 1990819)) (node (lf 3449251) (lf 7674584201973245181964) (lf 3449251) (lf 3449251))) (node (node (lf 25841275035655) (lf 1135006073083625524) (lf 25841275035655) (lf 25841275035655)) (node (lf 14027399365) (lf 8264925063722461151272) (lf 14027399365) (lf 14027399365)) (node (lf 7315742795) (lf 114359611818004) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 1153051258119880742) (lf 3195205) (lf 3195205))) (node (node (lf 1062944631225090188) (lf 1117010366271782998) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 8265060173910305767468) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727597867061) (lf 140754334040102) (lf 68727597867061) (lf 68727597867061)) (lf 3416479))) (node (node (node (lf 11476787339) (lf 963857187447791646) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751533025017898) (lf 963875883037933632) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 9298113881832055013440) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 1130538762373087342) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 19059081228) (lf 1144008874291871788) (lf 19059081228) (lf 19059081228)) (node (lf 55530505150469) (lf 7822230222052832739358) (lf 55530505150469) (lf 55530505150469)) (node (lf 15638241477) (lf 85221546557452) (lf 15638241477) (lf 15638241477)) (node (lf 3244303) (lf 91263223513108) (lf 3244303) (lf 3244303))) (node (node (lf 3825541159) (lf 963877535526600768) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710733) (lf 9150449844055423057960) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 107762541953046) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375437) (lf 8560181070686570725444) (lf 3375437) (lf 3375437))) (node (node (lf 855780147877691534) (lf 1144050655733727352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531270608053633044) (lf 7822230230848925761582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905641205941) (lf 17180876856) (lf 136905641205941) (lf 136905641205941)) (lf 92369916657704))))) (node (node (node (node (node (lf 90117) (lf 94567664214060) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 1144052856904466556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416773) (lf 7822284274044454305838) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513108) (lf 1130517868833275972) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5167489035) (lf 1116982328389730334) (lf 5167489035) (lf 5167489035)) (node (lf 2056381) (lf 918844284810657864) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 9371909865326282195008) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345000124) (lf 140754334679156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288063580368977934) (lf 864786796906020910) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111747322053) (lf 7527136360068471586846) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1130493675819008012) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 140753863868436) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 1116998268757737507) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 9150485872852442087464) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307497500845) (lf 129752774836246) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424597) (lf 9076734940747651481668) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 112163273441356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089970077883973778) (lf 810740301567524904) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14430150857) (lf 9298113871936450363438) (lf 14430150857) (lf 14430150857)) (node (lf 140204444672243) (lf 1044943975603830854) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 918828891648401540) (lf 900827139132686376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 499765) (lf 1144030863249358932) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 9371954907919625748556) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 140748628738056) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 1116988373152940067) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 7896161313535881281566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 140754333827084) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1153012775078117412) (lf 3309861) (lf 3309861))) (node (node (lf 15570641060) (lf 1117002671837872200) (lf 15570641060) (lf 15570641060)) (node (lf 8707854109071898083468) (lf 9371954888128416448552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 1062939682415673380) (lf 140203773452463) (lf 140203773452463)) (node (lf 3514795) (lf 1153051260267364422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 138548129792035) (lf 1105927) (lf 1105927)) (node (lf 134153036538020) (lf 963864887921655852) (lf 134153036538020) (lf 134153036538020)) (node (lf 2040009) (lf 9371810779537410097204) (lf 2040009) (lf 2040009)) (node (lf 66528306077753) (lf 1071971070926241872) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671480967) (lf 878297596391964716) (lf 10671480967) (lf 10671480967)) (node (lf 516143) (lf 9150341752166807830558) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 16844488712) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1044949469739221000) (lf 3162371) (lf 3162371))) (node (node (lf 125905692598437) (lf 954862087988478004) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 7084324435803647606824) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 1098963530759962638) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391803) (lf 1153051257985663012) (lf 3391803) (lf 3391803))) (node (node (lf 59926403964941) (lf 1008922875703066708) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 7822284272944942678060) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1044926383417786406) (lf 7986913395) (lf 7986913395)) (node (lf 3309941) (lf 1153056760509939822) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1188989884648439812) (lf 810737553727979550) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8120705081) (lf 900818891184865332) (lf 8120705081) (lf 8120705081)) (node (lf 1728667) (lf 9298059838636526469184) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 140753058881640) (lf 1040507) (lf 1040507))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 140750441922748) (lf 7379481342685233922078) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 129752774836232) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9076861010750892507148) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 900825483422728227) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 7379508369780556333096) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 138004547862548) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 140750642249784) (lf 3162439) (lf 3162439))) (node (node (lf 3154468879) (lf 1144031966183538774) (lf 3154468879) (lf 3154468879)) (node (lf 14430150867) (lf 9298113870836938735660) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187077582389300) (lf 138001997414456) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 107214061830190) (lf 1138821) (lf 1138821)) (node (lf 4362461225) (lf 810734804009386014) (lf 4362461225) (lf 4362461225)) (node (lf 65426781003799) (lf 9298023799943902789678) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 1130533261996294212) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9887797121270128132100) (lf 1134993975838007326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056383) (lf 1117002668415320136) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 9298276011418640646208) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529118) (lf 107756703105032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095695) (lf 900815587818102830) (lf 12819095695) (lf 12819095695)) (node (lf 125907840311429) (lf 9150449838557864919070) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 891797947766325260) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 936856480001851414) (lf 3490077) (lf 3490077))) (node (node (lf 31338833158153) (lf 1135012670153392192) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 8265060171711282511912) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 17181925398) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539287) (lf 9076861041537218084932) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483101701) (lf 116561319952468) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 954855489643642920) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711868617) (lf 9150593962542034059310) (lf 16711868617) (lf 16711868617)) (node (lf 140204310421719) (lf 1071965573368102982) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9961448981879698046982) (lf 1008913530189774888) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1024061) (lf 1144031962760986710) (lf 1024061) (lf 1024061)) (node (lf 1843421) (lf 9150593984532266614870) (lf 1843421) (lf 1843421)) (node (lf 141304358969569) (lf 127550328602632) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 15503909063) (lf 8265105202209998159902) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 1107975676205924388) (lf 3227943) (lf 3227943))) (node (node (lf 7181033515) (lf 1144024269602144328) (lf 7181033515) (lf 7181033515)) (node (lf 16040845521) (lf 7895990184446622285868) (lf 16040845521) (lf 16040845521)) (node (lf 7449976937) (lf 1107975678689460260) (lf 7449976937) (lf 7449976937)) (node (lf 3309923) (lf 1153049061915164752) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 139647641436195) (lf 4764803079) (lf 4764803079)) (node (lf 7986421783) (lf 1144008873016803372) (lf 7986421783) (lf 7986421783)) (node (lf 1558312547588390986) (lf 8265096207105371308084) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 1693419988130267192) (lf 1107999867945271376) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 9731956877) (lf 878300894926897196) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 6641602572536254922782) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 91269867290632) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1108013059601661960) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 963877534721294388) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077006856) (lf 9150359772062875484200) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1117020816129425608) (lf 137999715434516) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375425) (lf 1098969576328593446) (lf 3375425) (lf 3375425))) (node (node (lf 59926403915789) (lf 1117009268907638868) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 9298023798844391161900) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 1071947981182058534) (lf 16577880243) (lf 16577880243)) (lf 3449251))) (node (node (node (lf 1188989886728839172) (lf 900806791725080606) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 66524816023593) (lf 1008905282241953844) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 8265060184905422045248) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1099008061853302892) (lf 2056435) (lf 2056435))) (node (node (lf 2080563207) (lf 1116987276527599660) (lf 2080563207) (lf 2080563207)) (node (lf 680003) (lf 8264925058224903012382) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 134150821412872) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1153012773601722382) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 918839888039215168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 9297969753449839362088) (lf 1679563) (lf 1679563)) (node (lf 8389501035) (lf 138005084798996) (lf 8389501035) (lf 8389501035)) (node (lf 3293511) (lf 140751447654456) (lf 3293511) (lf 3293511))) (node (node (lf 7449468943) (lf 1135030264486920288) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 9150593961442522431532) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 138004279394360) (lf 136905641320661) (lf 136905641320661)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 105564056191040) (lf 1138823) (lf 1138823)) (node (lf 532525) (lf 954849992085504030) (lf 532525) (lf 532525)) (node (lf 12618104422856248672278) (lf 9150485876150976970798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69827109511255) (lf 1130537660042870852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95117487743109) (lf 1144021518340046878) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400987) (lf 963882480107700300) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 9371864833728054919240) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 936838887815544840) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843359) (lf 918841538044854318) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 7822320294045380313118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1130531059214909452) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 1098992666072973334) (lf 3440927) (lf 3440927))) (node (node (lf 7046766601) (lf 1144019869408149568) (lf 7046766601) (lf 7046766601)) (node (lf 130306960629957) (lf 9298113868637915480104) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 137999715598372) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 8560226107782356140102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 123154966773795) (lf 4630618117) (lf 4630618117)) (node (lf 93091568025198314593337380) (lf 1134999474738790440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950549) (lf 9372062977818008420398) (lf 16711950549) (lf 16711950549)) (node (lf 1144050661371822294) (lf 1130538759688732742) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 9731956875) (lf 1134999476013858856) (lf 9731956875) (lf 9731956875)) (node (lf 12685058221) (lf 1135043455203901560) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 9298276029010826690656) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751809) (lf 936856480001851400) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1351717) (lf 1144009973803499566) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9150593953745941037086) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032805) (lf 891797947900542990) (lf 8121032805) (lf 8121032805)) (node (lf 3195179) (lf 1153030367264423972) (lf 3195179) (lf 3195179))) (node (node (lf 15772000427) (lf 1008918477656555596) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 7084360466799689891884) (lf 14966907023) (lf 14966907023)) (node (lf 909417) (lf 91269867438118) (lf 909417) (lf 909417)) (node (lf 3309929) (lf 1153056758496673872) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617434119) (lf 756694358199435294) (lf 2617434119) (lf 2617434119)) (node (lf 11437512784544570687526) (lf 918829991159496750) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2056413) (lf 9298167918430513791028) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 1062977065811017832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 114358941237388) (lf 900814488306475052) (lf 114358941237388) (lf 114358941237388)) (node (lf 17114341567) (lf 7822194193255813709854) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 107762541953032) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 140753863868424) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 1116991674574110772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 7379481348182792060968) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129196200) (lf 107762541953044) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522881) (lf 1153035864956862502) (lf 3522881) (lf 3522881))) (node (node (lf 130304812884109) (lf 1144030864524427348) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399313) (lf 8265042159511796252716) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867123) (lf 1107976778201088038) (lf 68727597867123) (lf 68727597867123)) (lf 3219847))) (node (node (node (lf 2885804043) (lf 954852741804097566) (lf 2885804043) (lf 2885804043)) (node (lf 516147) (lf 900825488254632000) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 7896161332227578953792) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756220) (lf 140754334613612) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1302683) (lf 1135001675037114412) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 7084360459103108497438) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 17181138952) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 1153051256509267982) (lf 3244301) (lf 3244301))) (node (node (lf 2751782949) (lf 954868679756505152) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 7822284270745919422504) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 90170355646486) (lf 8389500973) (lf 8389500973)) (node (lf 3457353) (lf 140753326932024) (lf 3457353) (lf 3457353))) (node (node (lf 96218744414351) (lf 1135043456478969976) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 9372062976718496792620) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 138004682096696) (lf 139104933028069) (lf 139104933028069)) (lf 86871082557470)))) (node (node (node (node (lf 1204363) (lf 109960827043907) (lf 1204363) (lf 1204363)) (node (lf 434227) (lf 1134993977180651550) (lf 434227) (lf 434227)) (node (lf 16577650887) (lf 8265060175009817395246) (lf 16577650887) (lf 16577650887)) (node (lf 69826975260759) (lf 140750642700356) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 774698310208405636) (lf 810740302842593320) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362575925) (lf 1144026465202847820) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 7896161338824648720460) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099734106334) (lf 91263223513096) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843393) (lf 1008901980485435427) (lf 1843393) (lf 1843393)) (node (lf 12027736550504451858498) (lf 9371846796239801221150) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 747687701855387684) (lf 3178789) (lf 3178789))) (node (node (lf 127554691580068) (lf 918844288233209928) (lf 127554691580068) (lf 127554691580068)) (node (lf 8117504253868195217548) (lf 9298122875837170237480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 936838892849070116) (lf 17114718443) (lf 17114718443)) (node (lf 3408225) (lf 1153035867104346182) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 136349106503715) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574692) (lf 864785696119324716) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040021) (lf 7896071253637961613364) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 1044949473161969744) (lf 2039929) (lf 2039929))) (node (node (lf 10671497359) (lf 1144021519011135528) (lf 10671497359) (lf 10671497359)) (node (lf 532543) (lf 6420223629252828135454) (lf 532543) (lf 532543)) (node (lf 843811) (lf 85221546491912) (lf 843811) (lf 843811)) (node (lf 9482770506747171569856) (lf 936857579513495560) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88255274414891845003001860) (lf 864790088998453300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 9372062969021915398174) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 1130531059349127182) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 9002947946860493013028) (lf 3424565) (lf 3424565))) (node (node (lf 1417261) (lf 1144026466477916236) (lf 1417261) (lf 1417261)) (node (lf 1071971074081079438) (lf 8264952087519248678956) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893009) (lf 891803996086911014) (lf 893009) (lf 893009)) (node (lf 3457393) (lf 9076870070726705397868) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 783715955963707422) (lf 13355835527) (lf 13355835527)) (node (lf 4362543157) (lf 1116988374764159022) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 7822320312737077985344) (lf 2056415) (lf 2056415)) (node (lf 17249018101) (lf 1099005862830047336) (lf 17249018101) (lf 17249018101))) (node (node (lf 3556941843) (lf 918828887084392492) (lf 3556941843) (lf 3556941843)) (node (lf 1581121) (lf 9297933719155262193694) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 114359611817992) (lf 1597603) (lf 1597603)) (node (lf 3482023) (lf 8707745985290935238668) (lf 3482023) (lf 3482023))) (node (node (lf 3154436103) (lf 1135006070465912884) (lf 3154436103) (lf 3154436103)) (node (lf 128107132035269) (lf 9150368779262130241576) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 138002668584980) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 1153052357631524902) (lf 3227973) (lf 3227973))) (node (node (lf 1062952877763674252) (lf 1117010363385823299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1008921229187940496) (lf 9150503889449974857772) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528306044981) (lf 107762541953080) (lf 66528306044981) (lf 66528306044981)) (lf 3441021))) (node (node (node (lf 13624270987) (lf 963877533244899358) (lf 13624270987) (lf 13624270987)) (node (lf 1564861) (lf 1008911879311720512) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 9371900858127027437632) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653533) (lf 140753461534830) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 19059408916) (lf 1144021519279570988) (lf 19059408916) (lf 19059408916)) (node (lf 97926090784102505085681668) (lf 8264952079822667284510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 76974068498444) (lf 15638241445) (lf 15638241445)) (node (lf 3178773) (lf 134148203675668) (lf 3178773) (lf 3178773))) (node (node (lf 2751782921) (lf 1008911876090232867) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 9371810772940340330536) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 108862053597206) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391821) (lf 9076689904751377694788) (lf 3391821) (lf 3391821))) (node (node (lf 1071961176664260774) (lf 1144050653250650179) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1531287650685304852) (lf 7896017207143898185774) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905641074869) (lf 17181925432) (lf 136905641074869) (lf 136905641074869)) (lf 92368640958504))))) (node (node (node (node (node (lf 90119) (lf 107213927612460) (lf 90119) (lf 90119)) (node (lf 3154485289) (lf 756691608480841758) (lf 3154485289) (lf 3154485289)) (node (lf 134705007206597) (lf 7896071250339426730030) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 1044942876092203076) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3020005381) (lf 1116979577060089886) (lf 3020005381) (lf 3020005381)) (node (lf 1564851) (lf 954873081829687368) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 9150593972437638709312) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513899808129212) (lf 140753998143606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1288081174635470870) (lf 878307492130979886) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 112713432342661) (lf 7822284265248361283614) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 747682759690207244) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 936838887815544854) (lf 3391773) (lf 3391773))) (node (node (lf 3825541157) (lf 1116998268757762112) (lf 3825541157) (lf 3825541157)) (node (lf 12248998395249496195084) (lf 9298059825442386935848) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127393965) (lf 130852286480406) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539285) (lf 1153035866970128452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 116557896908835) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 864783497096069160) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8265105211006091182126) (lf 16711868629) (lf 16711868629)) (node (lf 136905775538391) (lf 1130531063107223622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1171471) (lf 918826688060915747) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 1008923973939626070) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 9150593983432754987092) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002361) (lf 107756703383560) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 319523) (lf 1116988376039227438) (lf 319523) (lf 319523)) (node (lf 14430052551) (lf 8265096195010743402526) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 85221680791566) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 936838887815708708) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 1135017065582231619) (lf 1400875) (lf 1400875)) (node (lf 14027415751) (lf 9372062974519473537064) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 1130533259848810532) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 1153055658313941062) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 138549405024380) (lf 1006706695) (lf 1006706695)) (node (lf 3825623063) (lf 1008900884195442732) (lf 3825623063) (lf 3825623063)) (node (lf 1117015867253227720) (lf 7527172400960118521908) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693419988264583272) (lf 1130534362313244752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11745222791) (lf 810742494416699427) (lf 11745222791) (lf 11745222791)) (node (lf 516127) (lf 9297915704756752678942) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 10402054152) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1107999865461932040) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063557) (lf 954870335466537012) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 7379472340983537303592) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1130538755930636302) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 936839987327336486) (lf 3506491) (lf 3506491))) (node (node (lf 3020201997) (lf 1008922877850550356) (lf 3020201997) (lf 3020201997)) (node (lf 53331750395977) (lf 7896071249239915102252) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 1130531060959739942) (lf 16577896691) (lf 16577896691)) (lf 3252619))) (node (node (node (lf 9740205152082650513412) (lf 810734798842003486) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8120639529) (lf 918833289694380084) (lf 8120639529) (lf 8120639529)) (node (lf 2056395) (lf 9371846814931498893376) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 140754334580840) (lf 1007723) (lf 1007723))) (node (node (lf 10182981059645083369476) (lf 1008900880973979692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 565315) (lf 7527055295275178770462) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 138004547862536) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1153051256375050252) (lf 3211529) (lf 3211529))) (node (node (lf 127004935774343) (lf 900825483422752832) (lf 127004935774343) (lf 127004935774343)) (node (lf 7181279307) (lf 7527082322370501181480) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 130852286480404) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 1044943972181000248) (lf 3211591) (lf 3211591))) (node (node (lf 7449468971) (lf 1117015860944044067) (lf 7449468971) (lf 7449468971)) (node (lf 16309199059) (lf 8265105209906579554348) (lf 16309199059) (lf 16309199059)) (node (lf 112434528969722038816768052) (lf 114359611818040) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 98966986424372) (lf 1204357) (lf 1204357)) (node (lf 385065) (lf 864777999537930270) (lf 385065) (lf 385065)) (node (lf 65426780905495) (lf 9371810776238875213870) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 1071964473856475204) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 95117487743115) (lf 1135014319085289502) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466539) (lf 1135017066924834888) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 9372062987713613070400) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 114354578178056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581552459918) (lf 900827139535339566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 9298023791147809767454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1130512367516958732) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 1044942872669356054) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 9150503887250951602216) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 747687708499165220) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359067) (lf 1153051260133146692) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 117657408552995) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864357) (lf 963862688898400296) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761481) (lf 9298167915131978907694) (lf 1761481) (lf 1761481)) (node (lf 140204310323415) (lf 1130534361642156102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1215988393071165446) (lf 1116985077504344104) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953559221) (lf 1117015862554853472) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 9298167937122211463254) (lf 17248821457) (lf 17248821457)) (node (lf 141304358969537) (lf 129749620293640) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1368227) (lf 1135002771931029550) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 9150548917749667250206) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 85221681070094) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 140748494667812) (lf 3309863) (lf 3309863))) (node (node (lf 90068884478223274941366282) (lf 954875282128011340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730767) (lf 8264925065921484406828) (lf 16040730767) (lf 16040730767)) (node (lf 7449976913) (lf 1130538757407031332) (lf 7449976913) (lf 7449976913)) (node (lf 3342691) (lf 9076861048134287851600) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1543626759) (lf 139648916652158) (lf 1543626759) (lf 1543626759)) (node (lf 7986372631) (lf 810743600102408238) (lf 7986372631) (lf 7986372631)) (node (lf 1827037) (lf 9371900851529957670964) (lf 1827037) (lf 1827037)) (node (lf 141303956300021) (lf 140751448268880) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 114908697059469) (lf 864785690750451747) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341855) (lf 7084324430306089467934) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 137999849668616) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 140753058463752) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113757855906) (lf 1008905279020367907) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614661) (lf 9297933724652820332584) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425576) (lf 91269867290644) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 140748628885542) (lf 3408193) (lf 3408193))) (node (node (lf 130303739125925) (lf 1135023665269669972) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 9371810775139363586092) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 1130534359494672422) (lf 16309182643) (lf 16309182643)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 900827138461597726) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 1116991673299042356) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 9150503900445091135552) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 1130537662727225452) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371463) (lf 1116987273641484332) (lf 47830836371463) (lf 47830836371463)) (node (lf 1614019) (lf 9150368773764572102686) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 138005084798984) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 140747018272782) (lf 3326217) (lf 3326217))) (node (node (lf 1035920284480454790) (lf 918839882200670272) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 9371756729744811786280) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 138005219033108) (lf 7315742797) (lf 7315742797)) (node (lf 3342663) (lf 140753058463800) (lf 3342663) (lf 3342663))) (node (node (lf 25841409253391) (lf 1144037461594194016) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 9298167914032467279916) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 129752774836280) (lf 136905641320629) (lf 136905641320629)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 105562780491840) (lf 1204359) (lf 1204359)) (node (lf 532521) (lf 963857191340261406) (lf 532521) (lf 532521)) (node (lf 14430134471) (lf 9298059828740921819182) (lf 14430134471) (lf 14430134471)) (node (lf 8523817079) (lf 1107993270875504708) (lf 8523817079) (lf 8523817079))) (node (node (lf 112709673787525) (lf 774711505823563816) (lf 112709673787525) (lf 112709673787525)) (node (lf 2056363) (lf 1008918476381487180) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 9150593976835685220424) (lf 17114587295) (lf 17114587295)) (node (lf 141304358953199) (lf 1044925280483049480) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12953313425) (lf 954858789453594670) (lf 12953313425) (lf 12953313425)) (node (lf 8412670172895966150788) (lf 7896107270340352737310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1062934733606715404) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 140751447654422) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999369) (lf 1144019866924638272) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 9371900844932887904296) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735147) (lf 882795697320525860) (lf 8523735147) (lf 8523735147)) (node (lf 3539291) (lf 8781587036667273412678) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 123156242235488) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337364) (lf 1144006673993547816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843413) (lf 7379562419573154644020) (lf 1843413) (lf 1843413)) (node (lf 1117028513516142806) (lf 140750777180230) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 96216999387271) (lf 1134999473396146216) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091061) (lf 1144050654458658936) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 9372063005305799114848) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 1044942872669356040) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29140078370853) (lf 1144009971319988270) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 9298167906335885885470) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 1130512367651176462) (lf 8121032777) (lf 8121032777)) (node (lf 3244331) (lf 8560226089090658467876) (lf 3244331) (lf 3244331))) (node (node (lf 11745452171) (lf 1008918479804039244) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 7379508371979579588652) (lf 16040648847) (lf 16040648847)) (node (lf 909393) (lf 137999849816102) (lf 909393) (lf 909393)) (node (lf 3359083) (lf 9076861061328427384936) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4764917767) (lf 774706000279396382) (lf 4764917767) (lf 4764917767)) (node (lf 11437512784544570687510) (lf 954858788178526254) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810587) (lf 9371954894725486215220) (lf 1810587) (lf 1810587)) (node (lf 17249018103) (lf 1130533264412213352) (lf 17249018103) (lf 17249018103))) (node (node (lf 1204243) (lf 900827139401121836) (lf 1204243) (lf 1204243)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 138001863180296) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 738667307118788620) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 1116991671687995444) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 7527055300772736909352) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020815994978472) (lf 138001863180308) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3547567) (lf 1153049059096592422) (lf 3547567) (lf 3547567))) (node (node (lf 846771849111306380) (lf 1144030866671910996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 9298059827641410191404) (lf 15101206673) (lf 15101206673)) (node (lf 66528306159669) (lf 1130538757541249062) (lf 66528306159669) (lf 66528306159669)) (lf 3375485))) (node (node (node (lf 5033287691) (lf 954849988058832926) (lf 5033287691) (lf 5033287691)) (node (lf 1007679) (lf 918839886764146752) (lf 1007679) (lf 1007679)) (node (lf 16980353229) (lf 8265096213702441074752) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065690684) (lf 1099009161364930670) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269907) (lf 1135001672419401772) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 17181925384) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 1153052356020912142) (lf 3162383) (lf 3162383))) (node (node (lf 31338833174565) (lf 963875879145439267) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 7896071247040891846696) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 91269867290646) (lf 7315497005) (lf 7315497005)) (node (lf 3162443) (lf 140753461166136) (lf 3162443) (lf 3162443))) (node (node (lf 131403384938639) (lf 1135043453861691459) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 9372080991117006307372) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 138005084799032) (lf 139104933028053) (lf 139104933028053)) (lf 86871082819614)))) (node (node (node (node (lf 1335435) (lf 109964250185800) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 1144001176435408926) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 9150503890549486485550) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800691) (lf 140754334285892) (lf 8523800691) (lf 8523800691))) (node (node (lf 918813498284261508) (lf 864783498371137576) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 532541) (lf 1008922874427998292) (lf 532541) (lf 532541)) (node (lf 23623114846) (lf 8265105227498765598796) (lf 23623114846) (lf 23623114846)) (node (lf 9445881521099734106302) (lf 936839987327189000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15101075601) (lf 1008901984982138926) (lf 15101075601) (lf 15101075601)) (node (lf 12027664485213765386246) (lf 8265060166213724373022) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 1098963530625744908) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 7674593222366639472676) (lf 3195173) (lf 3195173))) (node (node (lf 127554691580068) (lf 954873085252239432) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707800064226900869260) (lf 9371909852132142661672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 1130517866685792292) (lf 140203773485231) (lf 140203773485231)) (node (lf 3440993) (lf 9076843028238220197958) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 136350381768824) (lf 13221601413) (lf 13221601413)) (node (lf 134153036538034) (lf 900814493138354220) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950537) (lf 8265006135112823734324) (lf 16711950537) (lf 16711950537)) (node (lf 66528440393833) (lf 1130531063778312272) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745239183) (lf 783720896249823267) (lf 11745239183) (lf 11745239183)) (node (lf 4362592303) (lf 6641584558137745408030) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 85221680726024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 1044943972181000200) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274414894044026257412) (lf 900818886352986164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 9372080983420424912926) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1062934733740933134) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 9076734923155465437220) (lf 3359031) (lf 3359031))) (node (node (lf 3020251173) (lf 1144026468625399884) (lf 3020251173) (lf 3020251173)) (node (lf 1071978771065159822) (lf 9297969755648862617644) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 860241) (lf 1130512369261789222) (lf 860241) (lf 860241)) (node (lf 3482023) (lf 9076897092324469669996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 783713201077731358) (lf 13356032135) (lf 13356032135)) (node (lf 3825639465) (lf 1135002773273673774) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 7896107289032050409536) (lf 1826971) (lf 1826971)) (node (lf 16712114409) (lf 1130537662458789992) (lf 16712114409) (lf 16712114409))) (node (node (lf 5704425491) (lf 918841537910636588) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702584) (lf 9371720695450234617886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 138002668584968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 1153029266142167052) (lf 3514795) (lf 3514795))) (node (node (lf 6912598055) (lf 1144013269854748707) (lf 6912598055) (lf 6912598055)) (node (lf 15638012101) (lf 9297942731852075089960) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 127553751547924) (lf 7449960523) (lf 7449960523)) (node (lf 3260741) (lf 891820483057057848) (lf 3260741) (lf 3260741))) (node (node (lf 8707709974640019669132) (lf 1135024762163740739) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 9298077842039919706156) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 107760394469432) (lf 66528305913909) (lf 66528305913909)) (lf 3473789))) (node (node (node (lf 7453250302387237781643) (lf 1008895937332641822) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548467) (lf 1116998270368809024) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 8265105220901695832128) (lf 8523620447) (lf 8523620447)) (node (lf 139104664527069) (lf 140754334629998) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 19059408908) (lf 810743593928343587) (lf 19059408908) (lf 19059408908)) (node (lf 97926681079912863791333380) (lf 9150395795362336374814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 137998104690700) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 140750642249748) (lf 3195157) (lf 3195157))) (node (node (lf 7046766631) (lf 1008911880586788928) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 7527172394363048755240) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 114359611818006) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457357) (lf 1153030369411907652) (lf 3457357) (lf 3457357))) (node (node (lf 1071952929991475342) (lf 1144050657881211000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443416787) (lf 8264952088618760306734) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 891820488761327684) (lf 139104664461525) (lf 139104664461525)) (lf 107213659177000))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95667175669795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461229) (lf 774706006990356510) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269653364932) (lf 8265006131814288850990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 1130531062973005892) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5167489029) (lf 1116999920575774750) (lf 5167489029) (lf 5167489029)) (node (lf 1564843) (lf 963880281084444744) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 9298167925027583557696) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 140754334695542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288081174635470862) (lf 900815587817930787) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 117111478853765) (lf 7896071241543333707806) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 85221546852364) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 107756703383574) (lf 3440925) (lf 3440925))) (node (node (lf 2751766537) (lf 1116999922857476160) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531386380) (lf 7822338313941447966760) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1135037413930598604) (lf 135250333057046) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359063) (lf 9076843027138708570180) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 116559172468820) (lf 872488965) (lf 872488965)) (node (lf 31339638579221) (lf 900812294115098664) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761493) (lf 9150548926545760272430) (lf 1761493) (lf 1761493)) (node (lf 140204444672231) (lf 1062958374113345606) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 25840603750411) (lf 918841537642201128) (lf 25840603750411) (lf 25840603750411)) (node (lf 499757) (lf 1117010364996714582) (lf 499757) (lf 499757)) (node (lf 15101305041) (lf 9298167936022699835476) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002337) (lf 108856349229064) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 352291) (lf 1116988373153112110) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 9298113863140357341214) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 1044925280483213348) (lf 3162407) (lf 3162407))) (node (node (lf 3154485291) (lf 1135017070347386952) (lf 3154485291) (lf 3154485291)) (node (lf 16040730823) (lf 9372080988917983051816) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 1071946881670430756) (lf 17114718383) (lf 17114718383)) (node (lf 3162467) (lf 8707908152260916215888) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543577607) (lf 138548129792067) (lf 1543577607) (lf 1543577607)) (node (lf 3825524759) (lf 1116987275252531244) (lf 3825524759) (lf 3825524759)) (node (lf 778323) (lf 9150485879449511854132) (lf 778323) (lf 778323)) (node (lf 1693419988264583224) (lf 1098992668690514000) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 11745353871) (lf 11745353871)) (node (lf 1040447) (lf 9371702681051725103134) (lf 1040447) (lf 1040447)) (node (lf 1876131) (lf 16844505096) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 140751447654408) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 963869287243235380) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532530700077023300) (lf 7527046293573482151976) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108474212521) (lf 140754333843470) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522875) (lf 1044926379994841126) (lf 3522875) (lf 3522875))) (node (node (lf 7315234853) (lf 1117009266760155220) (lf 7315234853) (lf 7315234853)) (node (lf 5436448841) (lf 8265006130714777223212) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 1062940781927301158) (lf 16443662547) (lf 16443662547)) (lf 3408249))) (node (node (node (lf 9740205152082650513412) (lf 864777994370547742) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023605) (lf 954862086713409588) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 7822338327135587500096) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 1071986464089030764) (lf 2072827) (lf 2072827))) (node (node (lf 2080563219) (lf 1008913530458210348) (lf 2080563219) (lf 2080563219)) (node (lf 581699) (lf 7822203200455068467230) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 130852286480392) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 1153055654421626892) (lf 3227913) (lf 3227913))) (node (node (lf 783718705347707014) (lf 900827140743299136) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5167996939) (lf 7822230227550390878248) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 138004682096660) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227975) (lf 140750776483896) (lf 3227975) (lf 3227975))) (node (node (lf 3154436111) (lf 1117015865977405536) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 9298122878036193493036) (lf 14295916691) (lf 14295916691)) (node (lf 112434676543674628493180980) (lf 138002668585016) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 107214464483380) (lf 1335429) (lf 1335429)) (node (lf 532527) (lf 900806796556959774) (lf 532527) (lf 532527)) (node (lf 12618104422856248672326) (lf 7527172397661583638574) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787531) (lf 1144003926154002462) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466523) (lf 1144024266179592264) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9372081002112122585152) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 127550328324104) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302673) (lf 918829992434565166) (lf 1302673) (lf 1302673)) (node (lf 7822338331541218279556) (lf 9371810767442782191646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 936833944040112140) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 140750642249750) (lf 3359007) (lf 3359007))) (node (node (lf 3825541129) (lf 1135014321366990912) (lf 3825541129) (lf 3825541129)) (node (lf 114912724033677) (lf 9298077839840896450600) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1130494776941264932) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391835) (lf 1153052359644790852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 117657408553027) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864341) (lf 1008898685172187176) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 9371954891426951331886) (lf 2040023) (lf 2040023)) (node (lf 9372063017957968363734) (lf 1098987171132375110) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1215997189164187654) (lf 1116985074618228776) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953559213) (lf 1135030261064368224) (lf 12953559213) (lf 12953559213)) (node (lf 1843409) (lf 9371954913417183887446) (lf 1843409) (lf 1843409)) (node (lf 141304358772929) (lf 17180327944) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 9298122870339612098590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 137998239203342) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 7674728330355460833316) (lf 3326247) (lf 3326247))) (node (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 9150368781461153497132) (lf 13624729743) (lf 13624729743)) (node (lf 909421) (lf 140748495478820) (lf 909421) (lf 909421)) (node (lf 3178857) (lf 1153051260938453072) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617368583) (lf 139647641436227) (lf 2617368583) (lf 2617368583)) (node (lf 7986470951) (lf 864786795630952494) (lf 7986470951) (lf 7986470951)) (node (lf 1810643) (lf 8265105214304626065460) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 140751448006736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14026940559) (lf 864785697394393132) (lf 14026940559) (lf 14026940559)) (node (lf 12953575599) (lf 7379472335485979164702) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 10402332680) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1108015258624950280) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 1008905283517022260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 6641611585233067819048) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 10402332692) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 8560172046994641551398) (lf 3440961) (lf 3440961))) (node (node (lf 130304812884133) (lf 1135023662652096579) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 7527172396562072010796) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 1098969578946330662) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321))) (node (node (node (lf 2885787659) (lf 918821190502998046) (lf 2885787659) (lf 2885787659)) (node (lf 499763) (lf 1135006071808557108) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 9298077853035035983936) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1108015261108060268) (lf 2072701) (lf 2072701))) (node (node (lf 5838725143) (lf 1116999921515298860) (lf 5838725143) (lf 5838725143)) (node (lf 1630403) (lf 9297942726354516951070) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 135250333057032) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 1153049057485979662) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583015338118) (lf 918841539252813888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 7379562412976084877352) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 17181138964) (lf 7315693645) (lf 7315693645)) (node (lf 3408201) (lf 1099008059235991608) (lf 3408201) (lf 3408201))) (node (node (lf 61026049777679) (lf 1144037459110920259) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 9371954890327439704108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 138004547862584) (lf 139104664576213) (lf 139104664576213)) (lf 107214463729699)))) (node (node (node (node (lf 1335431) (lf 107215269789760) (lf 1335431) (lf 1335431)) (node (lf 1369129474180087848) (lf 1008893187614048286) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14967038151) (lf 9371846805035894243374) (lf 14967038151) (lf 14967038151)) (node (lf 8121147495) (lf 1130538759554515012) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 783718705078321192) (lf 112711552868493) (lf 112711552868493)) (node (lf 2056347) (lf 1117004867438575692) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 9298276015816687157320) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 1062939679260966920) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1581201) (lf 963865983540813870) (lf 1581201) (lf 1581201)) (node (lf 1630279) (lf 9150485867354883948574) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1130533258238197772) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 140753058463766) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 8265105207707556298792) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 891802896575283236) (lf 7449960495) (lf 7449960495)) (node (lf 3318163) (lf 9002947965552190685254) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 123154966773827) (lf 4630683653) (lf 4630683653)) (node (lf 134702322573477) (lf 783720902826508332) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711852233) (lf 7527136372163099492404) (lf 16711852233) (lf 16711852233)) (node (lf 1144050661371723990) (lf 140750776918086) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 9731956871) (lf 1144006672784883747) (lf 9731956871) (lf 9731956871)) (node (lf 16980091053) (lf 1144052853481914492) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 9372081019704308629600) (lf 827427) (lf 827427)) (node (lf 141303956119745) (lf 1107993268392067080) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88253503491431971867082756) (lf 864790088797028387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 9371954882630858309662) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032745) (lf 936833944174329870) (lf 8121032745) (lf 8121032745)) (node (lf 3457327) (lf 8707800041680603316260) (lf 3457327) (lf 3457327))) (node (node (lf 15772016811) (lf 1117004870861127756) (lf 15772016811) (lf 15772016811)) (node (lf 1071978771065159878) (lf 7527082324569524437036) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726417) (lf 882796796832153638) (lf 7315726417) (lf 7315726417)) (node (lf 3285391) (lf 1153055660595642472) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 774708756708950046) (lf 4765048839) (lf 4765048839)) (node (lf 11437512781245633052694) (lf 963865987433283630) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827027) (lf 9372062981116543303732) (lf 1827027) (lf 1827027)) (node (lf 16712130793) (lf 1071984265065775208) (lf 16712130793) (lf 16712130793))) (node (node (lf 1543675923) (lf 918828887084204067) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 8264916051025648255006) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 108862053597192) (lf 1990851) (lf 1990851)) (node (lf 3416479) (lf 6125057699778824273932) (lf 3416479) (lf 3416479))) (node (node (lf 3154452519) (lf 1116999922052169780) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 7895990182247599030312) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 108862053597204) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 9076861025044543668262) (lf 3178821) (lf 3178821))) (node (node (lf 1062952877763674276) (lf 1008923977362178134) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724066449) (lf 7822338316140471222316) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867093) (lf 140748629696550) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 417835) (lf 954868683783176256) (lf 417835) (lf 417835)) (node (lf 1135030266232471756) (lf 9150539929242110165056) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020088513050675347516) (lf 1108016360619688046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 1135014320024813612) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 7527082316872943042590) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 698136016963354636) (lf 16443580645) (lf 16443580645)) (node (lf 3211535) (lf 936838887815544852) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 963875879145463872) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8265006128515753967656) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 16844783638) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293515) (lf 7674737355146901635140) (lf 3293515) (lf 3293515))) (node (node (lf 131404458745999) (lf 1135043458626453624) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287650685304900) (lf 7084360467899201519662) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104933028021) (lf 138005219033144) (lf 139104933028021) (lf 139104933028021)) (lf 107212988088350)))) (node (node (node (node (lf 1597579) (lf 112159850332195) (lf 1597579) (lf 1597579)) (node (lf 16308936883) (lf 774711504548495400) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951430) (lf 8265096203806836424750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162455) (lf 936857584546742342) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 918828891648401546) (lf 878307491728326696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389140541) (lf 1117009265485086804) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818512) (lf 9150593979034708475980) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099733975230) (lf 1044926379994693640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123158188507280) (lf 1008901980485607470) (lf 123158188507280) (lf 123158188507280)) (node (lf 12027736542807803314182) (lf 9150503881753393463326) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1130537656284774412) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941))) (node (node (lf 127554691580068) (lf 963880284506996808) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132620) (lf 9150593959243499175976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 1044925283906158628) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 1153049061244076102) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 136349106503747) (lf 13221798021) (lf 13221798021)) (node (lf 134152566751396) (lf 918828891647868972) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843401) (lf 9150449850652492824628) (lf 1843401) (lf 1843401)) (node (lf 66528440393785) (lf 1062963871671484496) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671480971) (lf 783720904101576748) (lf 10671480971) (lf 10671480971)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 137998238859272) (lf 1892581) (lf 1892581)) (node (lf 1157564758855778496) (lf 1107994367903711240) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 6420241649148895789096) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 1071941932995690510) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 1153035864822644772) (lf 3424567) (lf 3424567))) (node (node (lf 7315234859) (lf 963886874261880899) (lf 7315234859) (lf 7315234859)) (node (lf 1071978771065127054) (lf 7379562415175108132908) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260479568) (lf 936839992360697894) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3195253) (lf 1153055660864077932) (lf 3195253) (lf 3195253)))) (node (node (node (lf 108862792384647) (lf 878297595452440606) (lf 108862792384647) (lf 108862792384647)) (node (lf 8120639541) (lf 1144009972528431150) (lf 8120639541) (lf 8120639541)) (node (lf 1728715) (lf 8265042170506912530496) (lf 1728715) (lf 1728715)) (node (lf 17249018089) (lf 1108013062084804712) (lf 17249018089) (lf 17249018089))) (node (node (lf 3556941829) (lf 954857684640038947) (lf 3556941829) (lf 3556941829)) (node (lf 17248559295) (lf 6641611579735509680158) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 127553751547912) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1153035863212032012) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1144013272338382900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 9371729708147047514152) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261412394) (lf 138004279394324) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3293509) (lf 936856480001851448) (lf 3293509) (lf 3293509))) (node (node (lf 1062952877763625100) (lf 1135024766928781398) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 8265096202707324796972) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300565) (lf 138001863180344) (lf 68727329300565) (lf 68727329300565)) (lf 3506557))) (node (node (node (lf 1155085) (lf 1008893184392585246) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 1135012668878323776) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 9150548936441364922432) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131228) (lf 1130538762775740532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 156134677839884) (lf 810743601377476654) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926681115941660810297348) (lf 9371756724247253647390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 85221546573836) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 140751447654420) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174537) (lf 1008911876090257472) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 7822320299542938452008) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 127553751547926) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490125) (lf 8560226106682844512324) (lf 3490125) (lf 3490125))) (node (node (lf 1071961176664260750) (lf 1144052852273938467) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 7379562416274619760686) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1130512371275055172) (lf 139104664461493) (lf 139104664461493)) (lf 94567664025635))))))
set_option maxRecDepth 524288 in
private def p34533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5be79a816f1e62440432b910482df3c9479a8523025a43ec8838f3100960b9c27a910100ca1b9437686eb0fa61d243cb87590f7e1db439c816f210a3cbc17f82fd07e20dd488281e11b3a366c20c8f3b042e42cc79f45c18376162a10bc4d10b82162c2c381bb0cde085c12d85e28833171486d86350c060bcc17884190cfa11a286dc5c5221e18d431890db08320b5c35051079e623c94025910100ca1bb43a4876d220e012c88080650dca1f4c3ac8523220218ec17384f5210a3cbc17f82fd07e20dd48898f3d0c7e3cec79f867921c7438c2c351138a46440417384f50c76421479782ff07e23cfc8878f3b22230fd477b510f8b8a19e430150fb9e6a442487d510d8e0a1c42885c1b70531426e84d8758a21314841778357065e106c79e8f0504963c9287dcf371e6243ec79a51078f823c7287dd10121f6441679e8517214943ee025910100ca1bb43a4876d0cae43ea881d101214943ee1738f3f21f6144c79c86950c66102418e50fb85ce0c8420486330d2a43ea880c0291ded43fe0f3815ea1670b9c31a90b308123ce42898320a1fb1bb43a4876d0f8143ee2d78f38a1f3194c79f50f7801200642818403062543d63718066a1e7149434a90b321e313442d450ef89c214f2874d0e90a7943b629e90eb8bce43a683f87aea1cf07a40af50e58b12438e2688602a1c31bb43a4876d0bcd437e11780e4a1bb0b9c18e50db8c62167426e50d98b8a140c26e50d7805a019a76cc02b004e3b6286ac517081a0c82869d0cb00961ecc868c067219f1e5c37550cd89ee19742a8472b8e561be63e286f88e031edc3804243828a08fe121827d047d406602e9018a0530b5c814460d86b613e42a5460786d60ee22c8c60d0986181a2c6c5910982163203dc3bf076e01ec06450cb8a1e14f2864c50702a5431e2e28604a18b136401150c3897e13042d450c189fe0e5c2c841cb8fa21d8c2f34139824600c40e58138a17f1714859463780ee0322319c633099618da85ec12d0a5a05ba85dc2cf205942e63f6874784f21d543a350b784aa42d63f4873f8f961cfa859c5250d2a18c2858c077013942be07b809ca15b0f942e750ab825e06c401150a98d2a16a2853c5e7212a01a2852c04b21311f0628d85e785ce0c7a09ec4f1027a179c39087b70f81428e140829303a94286096852909b9427e3a986e294cf427c53785d714cd427e2ec85dd15414276032871d8e3a426e3e986e4a1330b9c18f909780ca42563b187d10dc5424e1a2833919b142460d781f8a11f37d41158d6aa11b0fdc845c7db0f071f2c3c150898b4e03241dc508789ba19ac2e48468a10b0d742a550838a3a15323ebc6710daf1f5c36b87c98f36127236cc6d90f91420617282fca0ff1f443b1507d88aa119c1cd507b824604e2338c6610ce141de3359076a0f30b94272833f05f941de2e3846880f306bc03c80c8a0eb180434140a3891e043204fc49505b21a82005c09f0016028a181c47106060e6a7f2c27504da3f92839c5fd0bde1372345c6630c261a2a838c2a90aee19d2837c7a10f461d42342c66905a61224357869f0a4a0ac423786850ac21b22836c4890cd21abc835c2d30d41104e20987890e2541a623a8684a0cf0dc433684910b361a8414385668d93199c34186850b8a13f426e46c7800e1b2436350658cd2188c34f84570b9d418e24f869120c31f8c3cc505f85ae1a8a82ec4f90619416e27d81970a9d41662738138880b106c19743ff87fe10142345057892e047a0f9c07903e6032282ac471073d414e17783550a420cba351c6690d45413e176904ea0a30bb4095803f0045413e18a83cd0625413627f83930619412e23884688f870ab408f46d18da21f0a824cd411a7e11a2823c507007e0c42822c7970ebd40463e9871c8e4b171431a46d58daa1c9203ec0f700f91c3e808870ea087149c29781faa08311b41b583cf073540fe0a08022a0730ea481c5033a0661c3a81ec59303fd1b8638786e120771e6424f5039874e07fa81bc66902de14a429686a2a06b04b40b750338fca1e62818c4d10c0940be063902d835e07fa815d013093d40a633484910b4e1a82813c12d0a5e05ba812c3e3080d408e3ad86f38f8a1bca37fc6ff01c940863db86fea03f11bc15a901d8cce1a1280dc7d30eb14066297816ca02f1e643c3c7e50f0d4056382879aa0273f643cd50118fca1f523c4c6d90f11403e3af87970e45403623a83a0a0170abc7f850098e761f2c383469d8cd21a72803c7590fa61ec2802c20f14a1400e2b08588a0031cec3e587da9fff06bc0fd4ffd8a3e152a2aac1af0b06050c0eb45538aa612fc2aa4ffb8dba1f7a3ddc07f0ad23fc236dc6db0f753fe61538fe49fef1f8c3ea4ff59fb23fb61518fec9fe704bc09882989fe306bc0ed4fef8cce0adc2c286868ce719843394fed8cc217643394feb9fbe0b72398c74d0e0b1f6438246c58d8a1cc40d64fe9827e0acc0ea4fe785e20bcc2344fe58ae619d27f1c1af05660a627f0c21314793f7e7ec874c9fbb1c6c3a9c7d10e4d1b7e36f87528f4f1b143d384bc8e6f1ef439b4fdb828a067a7ecc7d90fad3f5e3a58fd58fca1c3a7e9c7eb0e2f1e8c38b47e38fca1f8a7e8c07f03b53f3e15981d69f9b1f8c3f2874a8dbb1b743854fcb948e022454b4fc9853a03ea7e3c47f057e04127e2c371076d) (ReplayFast.packedGroup 6 0x19742e784dc9e73115c22f83b89e3f1f0428d81e70e5d3a4e7ec878e8e5702bc395815e8e5f1db4397815e8fcb06440bc8f1e8fb314a40b547bd889a1ef23e9c65f06391f4681080068f9714bc19747c58a420cba3dec45107711ed619e90d2827b048c09e47ad825a40da18dc2ed06351eae0228f388f47012487f47a185da43623cbc2e721a91e5609190588f27198483847918cce41d2342c68520d91a2e240868a8cef198433b4137824604da09dc12302750bee17282fa86030b94180432185ce0c820afc12502bd1a36331868c8d27198c349468f8cc61a3a3c7c6611ff10c8e17383228ceb198433a46918cc61a423aac64d1d251c663aa87188e1b1d5438647438f461d0a3bfc7a30f411d263d1877e8da71d2436946ed8e921bb2399c7970e651b3e3cb86ce8ed71e5c3b5477d8f7a1df23b9c7bd0ee51dc63e587708e771f2c39d47358fb21cd213cc7d904f11dee3ec877a8abf1f942af47758fca1dd239ec7e50e7906b63e281ac8d9b1f4c36646f18fa61bc21b4c7d106d11b0e3e886c28abf1ed42af44bd8f5a12f23c6c7ab0979112e3ca844a8eef1e4422547758f1a112a3a1c79308951cd63c7844a86d31dd41b447338eee0da213cc74304f106b639a81ac8d9b1ccc0d640078d9a001a365c6cb000d1b0e36180068d9f1b3c00346d38da6001a856c67909fa43922f1c0510bc5425e09590c8a10b19ac856413989da04e23e0c0570f81028e07980a2a0d3199c834506b8cd241aa826c2ed20994176176905ca0b7148c82d41f380b207ca06cc0f501b1173e33585ce837304bc0dc469b8cd21a6a34fc6690d3d1a8633486a082d704b40b54169825a05a20a9c12b02a505460958150829b04ac0a6414f8256053a0b3c12d02cd0c3e176830e862b0bb418a45678cda159a341c6670d051a0633386808cff199c33f432f85de0cba111c13104450fbe17983ee821b03cc08646878cce1a1a831c2ab0ce50c461768310861b0bb4186476389221d8a04fc669013d411e02e9026a00f0bb48234fef88ea3fba18dc38f0621077e28782e721d20c6a0ecc1d904fe077a79fc06d015d1d1627f90f88e171c2c13c87a30e891cbe3a4872e9e7b0dac1cf4ee98a4a3ba279ac5250ac21372798c45f083d3c962498f1d86d60eda782c3f70f361e063ec87809def040408f42ff85ca0bfa774c6950c5d3a4e27e910e8eb3143c2f340038006019237fc02900cd1bae0608022863f0494873416f863e3c940b7841b1e7905be0b78331063e3c941778f050dd60cbc29586fe8dd701743ac416f9d263cd418f8ef71e0a00a40b78193008e019c37590191e391bae0b785110dd61e5c3968f311dd13ce628890fe9e6305bc1da8f389dd343fc774431f863e3cc2393c50f21d50c7e749804b02de0cf428782e70e4e0c7a79dd00721953ce62d98f389e6b05bc29881a28ec7169c82f472782de0cf40c987630fa21b8c84b46fd8e4e1f441dfc6e300c10ece1d98468842f11f4831416f9e763a4c79a8f05008e3c94880818f02de018437287d30dfa085c77b416f9e6a0efc0b783310f7f14842a5445986d611a21dfcf3b0f7d0eee1dd8459077d3cee79f8f348bcb13bc1fa85e49e5f02bc37ac7d10de91efe8428f30842f13dc79d84f91e5e1efc01b8216a10b421486f8e92a23f12447f350df9e4a05bc1988f35066e066479784f90aa2147c79ecf3d04963c12842ce931e6a148c842816e8e831f943a08278a10b0cdc797831d89f2421210bc0d721bd05be0b7831d00ba085a20cc52108310c760b7831d1e6943fe092817b21fd44462e2862e8f7f13e427b87bf1e5d1ede27a806a8ebb12d42f344df8dda1d243b690dc863b3a4c7988f05063a3c941ae8443085a3cbc3ac91011e4a0b9c2918ef701ae137c37fc24b1e79137e77b8f2509be1c943ae8f3b0f6e08bc1fa86fe89bf3bdc3928f3b09de0fd417f431d9d263c94798831d09bd1d661238f1c89bf010c78282471e3a148c1739101219a018c79d86e50dda1f4c3a487590eda435479e86570aa2137c27c8f2f22220bfa18ec0431e0a0b9c0b88e932202019c37687490eda435479e86570dca1f4c37e8f251dee035c88f80e507e20c742048445022604640778a0ea23f195c28f822f223d05be0b78e92a03304b480c511f9e7613dc2a5511d855e0752189c2ed0625446e2f39119815e1be43b3511784fe07e287cc2ed007a43e288ac36b0779444e26684cf004544260258066a20f145c2f350fb85de13d401e835121f30e5c188441989f21062853c48b08d1425e88080669e6f425c3e047bf87ea3cea202c2ef0a3e0d5c20245e38a26179a0b7cf3502de1efc2f14d9d8a4615322f1d0f91e7a178c78e82491e49366e39387d10dc601a22f1c5230bc63cdc85390fb1e620bbc6ce8d9b06ae19741978f3b0916105421284ef1e5e4174826838b08d143e687c90a6a20b012c2f351038c4613722f1d0a709d2178a853c4df214e14841ab854aa1fb12d485250a79e62012c25a90a6a1f712d4881416f8f7e05ba86dc3510a9d1ea63e987a909791d7e27a81710a9905b6096816c8da31b443af50b38dca018a79fc65f1e7d1efe0c78f248e73012c87e806282df3cd4884816e8bc73cec32c8f3e80d715842c5406980d20004035441986a2152a17ec2e5005a0bfa0b7c16f042f3c7479282471e09)) (q (ReplayFast.packedGroup 6 0x12148d051e188de1a0a3a4c7490705477e29b8648a3bb055412951db8e7e1c4a8ecc52902d1475e3f18690a3ab02d40fc51d38e1a1e123e7c6df0f9d4746309868ea39f07542808150a39b0aac2b48674a39704fc11d50b58c2a086c0ab868f216a094a8e4c5d10479471e0ab8252a38b016401151c38efe12628e0c09703b546fe166868f237b3f4c08351bb80fe15a40ed4ff59fea1f9a8dcc28d03ad46de2eb8672a36b175c83151b3859e07fa1fec3fd08d146c6310868ea3430b1c8c6c6150d1d45d610d874081ff0a8404480e301fd1d263a487dea2db1f6c36c864aa1b71f743be83869f6b07540d985869f5b13ec0a64fa189e645927b8c18522c93d5e27c90da9e8313dc8d54f01808a0182778d1631dc71c740344ecf9d9e46347808ee31de20ed47d08ecf075a3eb419d917522da0192780cee31de20ed47d08ecf075a3eb419d91751f6a3c048b686e50dc6404483f87c10bce3d5c25a81971e823dc401591a1027546be28d815ea35b42748b251a7896a057a8bacee31de245d47674fb59de23b8c7678fb522eb012c8d34fb59de23b8c8d38ecf231a3b3c7da833d0a1e43848b680671d9d44ae015909d23393c067788ee3076a45d47678f011e8200ac7718ef10fb23d5c024916d21ea44ac7d051ab8a3a19642a651a989121a7a895d12b22eb3bc47718ecf076a3e8419e8fb51dc614748ba4f019de23b8c7678f0106620ed47d0833d1f6a147427d854e9e033b8c7788f01234f0ed47d04f019d9e3c040148ee31de21f647ab804922da3cda892c3f5224944ae7718ef10fb244aa8d2c50706b246423ecc0590fb1468e03680ab2327039c36351878dc61d4c3d55177874e0e7a78cc03b029d3bc67788f571ee2091c78c5149845604da7e0c50723253ef60c384f10462018438e813a9f1700ec0694ef1a2923ed47788ee30a523ef47c58f711f823d041ae905a9f8346847e04fbda2923ed47678ef1008a45dc7de8f711d9e00b4771818f230e1b9480891811e8213ec82d81970886420a8bbd1491f6a3bc477185291ee245dc0cb8f411f8245247da9177032e3d047b891a184563c028bbcee309ee45da8ccc19702a1462632e854a9f833b3c0c7802b008a0184372901123023ef4371907f027612d42798f8b2312463c7e051899d9e01141a88331231145de8bb9082a293452476781931dc614a4780802902da01748cc850f1f4146668cc8ecf00ba42947d051999d9e0cf48cc8fa0a33f433c0305149a33e45247d0519f9d9e0cf42878ef1008a43840b880691d9d466677191991d9d46762739164a337141c01f8314a2eb3b3c198833722ea153a8ccc345074e3eb28cbc4d1098218228cac027008a01928c9c03f062546262f38fa0882f0e9420ac417082a11a2390c721027545661ba9080a2a70d348c84ee39dc6454a8a8c1cb0e353eee27c835b23213b8e8c4916d1f763b3c8a88fa10096464c8ac8ee3004e3c048ca86e50dc640443a9831f1eae01641d98f41038a04dc1158f70a32b3b3c771802700c1464e7dd91511f4245b48c991471ead464e7dd91511f42144c767918922da01641d98f41005642928c8c03d0635462e01690a4a2a346247dd83a923150ece0cb9150875f0ebc1d9431f8a2a0c7a8c4cef11ee23b3c8c4918d80523c028c4d1891dc63b3c7dd804522da461c37286e320221d4c83f91911eae148c8c98fa1231a416c7e08f41231e46047de5193a2b2178a8c8c5150f4546061169180a31f13dc32c854aa31b3eec1aa918b8b6a3eb28c4cecf1f7607ac022916d004e01b4797918780c23b3a8c2c375230713cc840518189e204ea8bfc51322fb0cdc2f350d589e643528bdc51322f3009c852436d86da159a390c72101c945667679159066e00f47c551778cb23f028bac4f91f1545ce032909f02bd3cbe79786e2a2e30d44188516f8a5e05aa84ad0950bcd4566767833106760cdc8ac516b808a45aa8b6cf71031e3b3a8b5c5e3212b425403151698d86459e377808aa25744ac7ab51658062071483d5163806e08ac09d51618a0a05428afc2b31fe1457604b839ca2b713ec0a750a787c6429a8a4c5bd0b6645247d651599f5a3e2c27c831aa2af14742a55153a2a63ed28aac4f320f6403c17f51538b663eea8a8c52302d9453e2838150a29b1bcc365514b8a0e053a8a4c3a71f751c868108720874714440c1815e873b0e7422883a2a28f146c02b81e90e5d3cee2728f3b20b1451687c836b089a0eda3ecc1f50fb1450e2f484dca2831e6424e513f893a1cd43cd511980a2178c0f59118a27b013479f513b8b7a05ba89cc45d08ce0ee2876c50f09ca43b289bc4930219408e275806d006607240459023210144d628e913389ea1532856c659215944c61b58398a25f11bc33f512d8b8a1934774512ba0fe1f02894c46d07311e862b087a0a24f138c321853ca0b300cc82c512589de0bfa891c6f7015d44860f3815ea1ff43fc057472b83ce1caa543c0ef150d444628f864f2221443e09680228fcb1f94793817d1e35440625a9080a1ff1be436550f986d60e6a874c4ff1e79439e28e854ea1cb125408650df86de01f286ccd971b3211a286ac37d21011d763ae9080a1a713d42a750c98cba101a83cc04f03ce14440af50758a4e0cba838c65f0a9541661be9078a06f014478f472f8e5e1f027fcc5450cae) (ReplayFast.packedGroup 6 0x182887c1cb05020a4c0ed846701ea115407b9051074216bc7068d1919ce35941c081c9147e443c0a28bb701c62f5c08b843b17822f6c1338df0a21f2d1c0bd81931b96395c291816a83970a0414981db01ea03dc0e59255025641449348023221e495c0e49252a4af115423383a105260a2468a8e6724ae07ec6e381e90112244a92bc1970b66394a887c2810526076c92a80f701ea04ac011845508ce41441d081cb051223648878d151cce38241be88051c7e495c46180cf03fd495e0f580cf1a79443e140829303b6115423380f701ea495482883a10256008c09981cb0512495c0fd910f24bd49560e582810526076c07a828901ee49648bb88d924aa07fc0fd812d00460bb492d9265019e201292dcd1524b6368a92ad17701ea03dc461925f221e399c6d181e91b8e04b401184cd02d605c492a510f9186236423380f508ba03dc1bf838124de498c72183b703d20bbc8878dbea4df119c07a845d01ee4344096802305de0f02931c0f501ee03cc06483d324de008c263831124c549be17692638b5e383292fcd1524a716bc68c5177a2ee494c68a525983960a0414981db08ce03d4144845501ee0e7c1d082ed004604b40fd8f1f21a2230c8bb92591a2945de0e281c91b45434686881eb03ce372a868c46708ba11542318d2903d2412278fc0f701e60f4406441cb85020a4c0ed846701ea0a2422a80f721a2497c0e581f924de45dc095905100460e8417792631a0a33dc6848d0b009e3c7c19b8cbaa4c7072493188c2a2ef0a24140829303b643440e581f924be119c07a845501ee49640e491771186008c17683a124c723641c08db703ce34c292ccd0519ee34040f381c7118545de14482810526076c86881cb03f2497c0e4917724e2498c0e484c711b20e0440083d306224962938c1c91186135426784c70b52083c40088cf07a20f4c46c83110a960e043568e18a2ef0a0414981db24be072c14490d103f249bc44a84c708ce117422a839f077223648bb9264a4df434493781c9041a230a934c0f501ee49a2937c17124e1072e92f82810526076c868846708aa0eb41cf81cb02e249bc938cd0502e605f4680915b1a2149be07a80f703922364932837f20a236fc0b9816e83970ed41d680f501ee49bc0e488d924ca0dfc17690511b7e387c011816f0a36015c263813906221c6c19881caa4df0eb4936c5bb1a1d49ae84f8064a4d3053c09584c50045499e15f82dc91b303d407b88d911ba008a932d26506fe0dec68452659a1e0e047005261a4c205cc0c38ccaa4c336340bd8cc8a4bf0a0414981db21a203d407b8d151b8e497c011812b098e368c0e28173112a498470491771c4e146c68a812b1b4600c4263926506220cc48528ce2a4cb34540958da3038a119c22a839f24c70f44400517788ce115493191770621498e1a8819ca4c30a0414981db1b8e04ac6d181731a2a0714233845505ea3e841d0871b11b21d4c1be8e3f24c20e9c71352618a36015c930525f85020a4c0ed90d11b8e3454233845505da0bbc1d08e091c4e00cc28d805724be368c0e284f302e6237483d837d0e3638fc3a99261a2420eb469e525f9b8e0bbc713851b05da382401984c5029e05c467183372149434607a80f7025a008c17682ef098a434468a8e091c4e00cc92d8da3029e05c40cb8ce31ca60d0c92ec50f2149496e92a818719c549561768e0909e600cc1778e2719c60cdc92d50d188aa119c17683a124ae071c46e925d24aa115423382ed0742071c46e925d1a1200e41778d0b09da131429482810ae2348447b86872356463c0b8833120f632ec391804b21a149760e384ed098a0bbc17685290502115401883811bfa16e470285711c3223dc34391ab231e05c41988cd324b7012c8d65257898a0bb492b81c911ba0e046ca814f032e49662dc8e04a4af34040a7819724ab16e468848c381ea03dc46188bf0045494e0e38d008f2311cc15a8790a4a3022407e524f9fd619d2926c73f0e9d492e33685658aca11a2924c1b503fd491e17682f1073149162f885ff09b9490e23e9241a31a48fe830849ca47b132c25f8608a31b0b1c8c65015a02a127291dd015093d48e60839237a066127291ac7e31faa0b3490781070b2648ce05283c09e63122c79883c0a46311f423f8b0ea45f0b4416c86bea45b0dac1d04ec39efe3b0c19b8f92a4570d0419f8ecca4533e1475c83451f11436e05b832d077515de86d8576a3ab09fc13d816123a9489e0b08198a44b169c0fe42018c52123434f41fd84020a1c0fe52238c521d8a623c25b04c6311a910c5310c89487e24486ab243b0b5c350520d88de483290dc52d02d148661968606a42f0ac480e521580b2059a909d019077548462cc920f859a1214348437386e601f2906c6b5203943c626590f0a417198c30a821b21721a3a904c5c907dd40f6052903ca40f12448355001a00208ca902c21b04be08ca0a6c14d0a0a1404343518d88fa46322bbc5770ced09de13b81bd04651ac635892038bee1a0a900c5930d2147fe1b980b300f947f6367878ca3a312048e851fb85821a3a8fcc7e1236947de15285e10ce51f3624c877f0f9947d609f821d047147ae04991eaa3e306bc05e85a723e147ce0d791f185ae07fa8f7c13f047147b62cc8690a3d7023401151e9827e06628f3c4ff062547963a187dea3c7))) (q (q (ReplayFast.packedGroup 6 0x49ce01983a719ae143c9388cef0a1e158427283ad24de32f431e805119d6179c27e86790eca161c80d9158a4e315842928695075a16a465e81e100da014488d526f875a43b40288cbca4db001414980f5050203dc82881d50b66339c2b084ff0b160e34932c5bd19b5496e67986790b11495e1d38dfca4a70e340354dd3a4a614a42928dd2a4a739dc2968dcaa3571584850519f9c6238d43aa8e2e862313fc188511382920752862c0f501ee135c8624ff989fe0d64188c38d0621072e5a681ca9e5f03d407b91129dc7155c3d34e7b89ea35a25ebc00f002213d414784630c1b15842a58ff90a9d156619d90a48a1b0d741408455071a18345a6858d0397197c3414005800a072c67143b3814a44e20e5c005039615647048d15004a0ecc729850d17ae389c1da8cb98b66399a5ebc343176f064c92e450d800a072c2ac8e09004a34541d98e530686064c69e91950dca1b8c80d875320b241e471f8dc70b66399c28683a7214a389a286c50d0a1e39bc713841b06a61f2a1d9ce090fa60ecc19b83411c4e38fc1d383a91cce34f46c1806d03d6011479788d68fa7063c6f643b39c121f4c6d18d61176e1b94371901b20fe44947358bd71c4e1f041d98dc697af13ec290865d06ae10142a88ecf032e371c1248dec8fa7061c7d08723219e01a4780833706821f4a2acc025007e45dc6d18ce31ac2061c2ac8bb79b06235e02380608fa734f471383a91c7d15660c386e5202245246f644ed85020a3c5eb80e304722eda1f0c06d0115001600283e10b76336a1f0c00505020a4c0ed81cb0fa632e465d81c9004a119c22a80f3078613b417a82e509d60e041d088d715a212bc1d68bd9197a11fc24d806d0f32022c37786f3074e1d6c66b8301233e1b0c1f087750ab20da2276c1cb0fa6001465d80251cf6048c27683a719ae0b9c8cf83ad197a01b4771519f80a20eb465e5189830a333a276c4ed1ee33dc46674ee399821c6c36180d719892d3627b9188800b1f4c0028b4d1a160e9c9364b4d800a1f4c0e58ee319ee16e4688851d22ca2d3419b8d09063a197c6904b4d804a16e4688804b00ca1b94371901b20221d4c5a6919f032e341428d9120969b34042768b4ca33f009407a80f720a2342467c84eb2102449493292711a3945960c78d069dc700942dc8d11075a343c19d8ee302e205ec3ec8d049dc7012c03290a50dca12d428d90111a0a1f640cb8b4da2ee41ec68040058fa6072c0028b4d1dc645942dc83ad1a71459602580250b72443c702803f1b3e061c09c919f0e45443e19b90229dc700941d38e2303263b8c37283ad1e0234ca771c4e108ce03d422e845508c603dc80d9011027243648288dfd07020d0c8404d4fa33a1c8c86783b51e0234da5edc345076a388a5dec1871dc646725a6c0050b7616e471d40058fa6072c0128b4d09da061c8b28723219e2ef4887818709da459439190cf0e3e1bcc0e4802500c20014022808b06fe353a5decb4d0fa6072c1d38bbd030e13b48b28723219e14740128bdb221f012c0304bdb88aa0a04343818709da459439190450392009414981db1c5e2f6c5eec65f1c692f6e2338455063a0e846fe838106022f6c2eb8bdc977b061c27691650e46433c38f86f303920094929818709da00941bf8bbd221e0cc41ad8351235a012c70f510f86ea100c82e4d4f9a6e0ed470f4bbd870213b428e9265177a463c70c4bbd830e0cc41aa91ad009637f25a6c7d30a3a07240e582810526076c23380f508aa03dc8878b4d0332414427d814507422ef46a7838124ca376c6db82491c2a193c6b4c35f0a95353e5db8d4f01c62f5c21c865d22ad353e5db8d4f0cba097c5ed4bbd88aa119c1d0828108c61a1c2038bbd176e2f745eb85e101c635a25dec3811bb638446a9822f0ae22ef26d7d09b00c92d3688781c90fa60a0414981db24ae498450f8b4d09ee46ac6d74b4d8a3a119c14084550d0e2d342dd857102de2d1c1d083d709f2153a92bc7d305020a4c0ed846701ea115407b905109f63eb41d09257039236cc6ed817b24b5495e0e48281051e063c937510f8fa6443c92b526f847a2d1c8d583811c31495e28e816ca21f495c3e9851d0392072c012800f00220a3c231819724ea349c887927300da49bc37286f101160e046ca8ff90c1949d61d685bb02dd49ce3e9851d0b3e40d2937c18f004a3c0292bd257032e364292bc7d301ea03dc3ec8d9120a2416c1988d2d1bb6408e1c09022a21f0a0414981db08ce11541cf80d302de0dfc51f47d38fa6443c0c785af1be11f4e3e9910f8b5e339a73dccd3007e33223e9c2930512443c0fd81ff03960094937925709da16e42d785bb1cae346473d8e430a460ea4715804b235a0cdc3e98e0ca4df0a4c144910f03f60a040ed846701ea115407b9051074203dc07a90510b5e49ba931cd09066e498a938c35f219949be68c8e0d03920e045a381970b72395a934c3a91c85498e6848d0b06820ea468752578b5e369a887c1cb05020a4c0ed910f0b5e495a92fc47f247149666ca83371b2d495e8bb8da719ce496468c8025030e287c09c871f0e461bcc92b525b87022d1a92bd0cf24ae033c7808d3ea4af495c68c52599a3200940b881390e3e1c8c37990cf19ce495492bce4306fe494a92ac17108ce117422a84631e020184824804b075238aa929c08b000a) (ReplayFast.packedGroup 6 0xcdc02590948a1b13fc828838d0a1a0d64940450d9aba367c02580271f7a396a09ec50d00d6119c22e813d0a420f0209ec50d052601ac140813d03aa001427a8f1f2061414e6828dcb1b7644646944f1f825603d407b82ef06aa008c0a0854e9db313d414084550a9e154c264865d0cbe1a0c2c347d7804e00b4684450d81ee0a04149813d03aa01ac14480f3019e032489d81fa827b01ac002850d027a3b641e684f50ad20a4c1448f1f03f607fc291854b20a6033c1d4905b0a460a0414780f3079e4a249319259169a072c0e2823b148a281c51d8a49147211fc14e82bf249e08b43eb52899fc229ca829c2810512197c1714f1f80d6001476c83cd09ea3c7c818852120a64986217854aa063119c22e83c09fbb05ec0c78db29ee33dc4107820914753dc67b88a369f5b40c42c44f718426293a6a1ce2f1cea178c6a14ed986be001427a858b0b1a13249424d4f8a264292690cd210dca40449388e18976b230c6838de11bb6364402584f32359230e0c38557831e3642286c4f5071a162c264850c827b01ac6738cbb000a0a4c144813d0b1a155c66581fb0a2a3c7c65e806d009e1cac0bc8cce8aaf01ac00284f5197604f42c6858909920f342a780f701ea001427a858909aa134c0118197008104f66698ce709ea0a4c144813d0aae07ec27a8557199607a46678cf30cf2230c28f824919dd230e667812b19a60a0422a846319d61a0c5da88c3028a330420383f5045e2fe2461c4f501ea03dc01188c309a6084c2c5890510161acc1eb854a976b0a04147823d1f59155e140828f0a46065c2a68fad0bee08f209ecce71992462427a8cc91db2353c1ba858b0aae13cc0e281230cde00cc1728281051e3e8438d8ccf19e619e47b88ceb04761e9c1168513027a335c17b835517693dc633c8ceb0b8633bc3298e7a9db3332428585230a42332c9308cd703d2015c7d08fdd02bd353e2798f7109e600cc391904525124202035ced91a9e00142b084f50b121474035928986624a162a581cb850211540e552838056009c680406b800a13d403583cd000a158427a806b0b124a0c096851d0502115414784630a964a1434186530b9e1374943c3d110394a162c48281051219e42f482e309ba23541098966a5071474140845d0512115483a83cd0a961a94341864f0d3d49c60c38fa09a9f001476c92530e3e344466f8e05004e49b46a78d9f1f4213cc39190cf24aa46b48ca804b2505495619b92709a9f337c2808d4f24aa012c02292839c4649de1da8d38a4ab1404035837524da494c70280650dca406c84084b5074e4294711519d8022491411e4ed9800a1c7c149828103aa14046a78ed9233a49546885271874e388a92ac0f701ea414470283a71c460b9492a926d831e37a292ac0270096019437186f520fe1b941d68d39214a437403680ad09761b1c0748d7ea33b0014140829303aa14748ce86571cf5467628e80050ac21174144919d0d3e197c73d519d8a3a41d489dc35f20b541d614982890b520eb40fc4ed98e3e0014140829303aa3b6466f502799de49c46794ed98a3a39ec1af865720b633bc66782491995353e07b80f520a20cc41d387ab19be14745eec54b177b197c67947ab86621eac19b8e230a3a2f742a547ab8662381428e854b0cbe386238fc005052603d414080f70f562ef438f8d3f20a207549294d3f874e34741a1833d24ad347666b833519a51c7e0028bbd0ac21eac198829301ea0a04147846301ee33dc17684ff20a2075468e8cbb1992336c0e280310312467419c871f19ae1bcc29383b520ea32f4069841b07c220041ba84dd061a163c2f785ce9a3b03dc07a87ab19ee41445de8193068a0cf46878ed902de353c70f4cf799ee0d0c1a28e0099ef336c19f8cd2977b2ef43d59277068a44ea5dec7ab066200141498281177a075493b8343067a34fc6808d091a1600ac27f838d061a0ea467c840319ee34740228fbc9a7f064c140828f004e16cc6d38e0d038a467427f838d061a1c8c6b28403219e39d4120925504622d025dec7ab24ee03dc07a905106862ede2d98e0c8fdf1b9403047aba4da064c5de9027176e009c3f787ab24ba49ea3d5c7ef24da2ef40c9829305120ea481c80690dc61d4c2d98d3f0f56372c2978d3f0f5640d46e5527b8b6638aa3f7d26d177a409c5db802701ee03d482880050a0204ac0c9856124f6495c17284e5075a0e9c699806d008a465437286e320361d4c37a82ff21021eac05783751b7607842c5852902d6050409f80231aae037407187ef0d8d49ee9368bbd204e49ec5dbc0f701ea414468485b31a3200b45db5027977a49b42d990271a0234640158bb7874e2edc685527f9a12494e27f9252a04f16cc5de926d0326009c93f819308ce117422a8463074e409c6d3912b008a033c824528188060c325decbbd20b316f46874bbd88ce115407b80f5177a41441cd80050a0249b40138193250215842c380690dca406c82c85bd1c02393489286791c8d4a062de913b8b66390a5ded26d177a44ea93fd25d0326119c22e845508c64364895927d808e35ea82cc0f501ee41446ac90591aa549ee0138bb6a04f0ea41a98293051207fc528902721a149e6233845d076d49b693692778b66339a88cc06d223149b693692738322333a936c00519e649b46698cbb24e6499293ac3b501a5)) (q (ReplayFast.packedGroup 6 0x3241da81fa80d70c5c93c404180d60c1466d80411c3e012c46c8d0f0e3e1434233845d076e0ee42ab87391b7e1f644018171027a05ba2abc06b00820c1470f8cdb0e3e1434002829301ea0a0407b8331066e0c1c700905103a90c16002871f00d6010428684f508ce0a4c07a828108ba03dc18283750aae23641db83b90f6e075482887ab10062d1c1be8dfd179f1ce46db4b479a161ce468248d981ea03dc94190510fad155e18283750e3e01ac020850d000a119c14980f50502117407b8cbb06fa334c82881d518890c16002871f00d6010428684f508ce03d422e845501ee0c1465d8cd70aae3324828839b19a600cc19992790ac2161c1dc8cf30cf233ac27790810eae41fc3e08ccb1007065c3ec475d817a034a2abc04100d6119c22e83b705020a4c09981d5000a1c7c03580410a1a13d42b0851d0f6e162483e8e7506ba13b60cc854e860f13d42764305800a1c7c03580410a1a13d414980f5050203dc182833106760d046fe905103aa0c1c71584ed8ac214749428588860f119c22e8593076d0c16035871f008214341828d0b22ca012c07a80f7060e340482887d71a1212de03286e5203643f484043078096001427a8293050204cc01581d500ca1b94371901b20fe460c68485b51a3215843db85891cea1f0468243058e3e01ac020850d000a119c149828108aa009c2ab8133030e200c0ea8305073637f43db917b1c190c1625b855705020a4c09981d500820c1446c8bcf060e13b43ae8d56860b0bb414082930266075403580050e3e010428684f501ea03dc1828023025a13542c4875d030e009c6dd8e35009219e48d684f11c5d0c161408293026607540c3802700820c141848bd10eba355c07180690e3a04da3aec187004e012c09e455780d61c7c020850d000a119c149828108ba1154231875d03aa43642ab804b004e13d48bd80651b4e1b8c2b087b720fe43523aec4b7004e01ac002871f0082143423380f508aa03dc828839b0eba37f45a38171032e36ec6f080491b230194372901b21020bec12484ef07e2467a5a3c0f701ea04ac4cc8b4716fa229c01181491aae2d940718439170d26660c78de08ebb01ac013804100961d743b686ed00ca05c40bd818f08ce11741db83b90fb236ca3aec04b00d603dc07a9051004e1c7c020850d0eba063c03286e5203636440cb89989b23119c03584550736010451480d308ce11743e085e7096a0edc84087d91b6d26663e085e7220236da3aec04b01ee03d482880271bb642cc80d875c896f01ac002871f008214340e284b71eae364225bc9990dc641fc37281c50376009c03580050e3e010428684f5031e3c7c25b917b1eae369c2b087b721ab162483e8e750f82363273ac2ed0a3a03d41408455051e118c07b812d2142008c1828e750a953d5e0dd846701ea117422a80f720a20e6c622c7b7076d12de80d81c501ea03dc6cb90511bfa0b9484084b71aae02046224f1f80823c7a4ccc04113323c7e025927c9333009c031450d88ce03d422a80f71a22337c71d8e23004e0cec173804b1e3e14340e28d9f20a20e6c1b08e05133202046ae90b3188b406c36380dd05f514366888cdf1c76388c78f804b0676009c23380f508aa03dc2868d9f025641441cd83611c0a2f3c4cd80230292357462280e300c6426c17d450d80960cec013850c9e3f012c19d802701ea03dc1be8e0520a2367c286c187027b43f48d6404180d61c7c0208e3b027a16d472b413d80d61c7c0208cdf1c76344407b80f505de04f40968023004a001423384550a1a0e6c702837d1006367c78f87d901a649b45144f1f8ac214040a0858a90070d0478f92708a1b00142b0871f0082344407b80f505de04f4096802300d60a4c14084ff20a207546cf8123038a162c6ae8cdf1a2200941ba8309076a034c69c8a411006011403683e101ba4532020c357027a416c09e850d01ee03d4177812d0082008a373c485237d1436002813d06a21f2c27a852f24c104f6035813d0a420bbc23380f508aa03dc373850d20a20e6c7ab450d800a04f4373856100d613d42338293050211540ea850d0736162a373c6e700d61e8e66d85b519cd1b9e7ee806b027a1484177846708aa1b9c682804921aa1e8c1cd87d700ca1b8c3a9831f1a323d5e1ab8f56a13f019484f831ea1ab1b9c0358d0f06821e8c68446e78dce0bbc09e85210f460cc4013806b08ce11541cd8f5721aa44ec6df83411b6d44ee02486fd063d435672183411c193d5e00284f5052603d414080f70ac2162c2a781d5028204ac01146e780d604f4290800509ea0bbc233829301ea0a0422a828f08c603dc3d1839b0dce15842c5858703aa04ac01184dd028244d473ac5e90b9e194c34146e7804e1484373804900ca1b94371901b0ea60c7c7068d65224a39d41ab8b4c9e3f403c86a47a3827a03d407b90510a191b9e6df85b51b95143629081991ead04f6035871f052603d414080f71a22337c71d8dc302f616d472b813d1c0a41440ea8d9f033a071493a8a1e827b16d472b804902f6009c1be834100ca1b94371901b0ea6420425a87a324ed01ae38f813d19be1434149806b05120ea40ff8f1f1a2234e40368e5703d6011401380af0df21b9c7804f1f82e205ec8b78dc28a1b1c7c09e8cdf1a2201ac00280f501ee388c2868e571c46144c66f80271c0a) (q (ReplayFast.packedGroup 6 0xa2402c81ff02d11c860b884f50da20efc020800902a20064018812b05260a2414784630ebe3f7402c816903fe158426e85ed0b9d0efe01d83be8da3230c8c48cc88bcb0d541de450d8da2179225dce23066e381225cd25919910e3e1c78e3a877f14040e8814e87670e44857438f8a1a388a18dc0f501ee134c26a802282d71cac71f816b06360d7c729431b99c605ac3958e3f06360d4c713431b8326143c025831b1c1200b40b5833121ea012c18d8ded1c110c6e3958e3f06363454068838e86371cac71f816b19c60d6c72981930e5638fc0b58ce3004e0d34713804b06b6394c2878331213105ae3958e3f02d600241d98e0909761f446e3831b1a7a016c7138ce31b060cf47298fbb09f243dc68a83131ac239ac1df802707e2035c6d1817709e208c4390431b8636360a1dfcfbb05260a0414781db047a425a18dc3b31c1205ac004872b1c7e0efc671802b004e368c68a850706350efe3e981710fa2371c1d98e0902d6010c004872b1c7e338c40c8d1500da079c25c83be90333eec18d850703391f4e67180a50fa2371c1d98e0902d600243958e3f05260a0414481f902f6079c51080d103b6452c8bb8b3e8fa312ec1d98e0902d6010c3958e3f00ba389c671833d1ca63eec27c852321ee34546b08e6b004e153c0cb8fbd1b4512ee1d98e0902d600243958e3f05260a0407987d319c61f4402c805d1a7a389c6c1881901a2076c68a8027232a01b437286e320fe2d140b084bb15c62b3c103811716012d165a2914b22ed12ee173804319721b1c25d90a4997303a486e481982d61f4402e8e2705ce360c02c8d3d19c61f4c1d98e0900861cac71f80f3071e3454013919500da283c40c91930dc91f4e67181931ca60ecc704816b00121cac71f8fbb02e20a4c14081db030e456c6d143b399c61f4c0b587d119c600b402e8e270766010c0048293050203dc03286e52036404465c84b50a1e4204729837520b6368c0eb907b014245da65cc16b0fa2017471383b32316338a1d9cce3066e389c0b58d83003200248a683b282d700143958e3f01a205ac729872b1c7e399c71383a719710e3e01e838f215d399e0b58e530e5638fc737838f1c120cd43958e3f1cde0e3c704837502d6394c67184e50a1e00b473390809cdf0a4c14080f7013a002c01d81d69ccf012c3ab8deda0fe45f20b5cce30e5638fc0028fbb1c1200b46f6816b1b8e05ec7378dc702f61cac71f829301ea0a04144828f01ee0bbc1d483a70a4234f4733820303de225c011803b219a368c6b08e6b048208c45a7416b9bda1cac71f82930512148c0b590391bda1cac71f80051f763824713833701a21f4c5134ded8e5638fc0028fbb1c1200b40b88d611ce2368c2798ded22c61c6c391907f219e3c0469e83a9075a389c733804b22fd39c60b8872b1c7e3eec704802d01ea03dc095803b032e008c6e382ef1cdf012471383371e6d1cae87e8d3d19c601148138da30056061c8b780650dca1b8c6f6901120fe4604735872b1c4e42942f190dd0a2e399c2048e6f225a39c2395d0271b46338c015818721fa34f4022916f00ca1b8c3a9872b1a2a0a4c8a4803d05da0a248a68dc703f2066483c81e716a60d44729516fa1fa34f402290271b4600ac3958d15229200f419883451ca613e41898d6108063ef4735514d81ea03dc096805d004545268138da31c1213cc6718341229235847788deca293409c0c38da2a167075c859511b89e600e484e907aa1fb409c3958d1507860a4c14081d7019642ce233845501ee002c04d803d07310ece1d98dc6a04f1f441e1846708ba42cc02c9026a1ab065403450b38e56345401d812b0786119c07a845d01ee008c17783b90e56345407b803b0786115423380f520a20e64811c0cb215d1cae03f90231a7a1cac6e380590081408e67180a50786119c03f845d20460104813c05d0771408e6e3817b00fe408c1e1846708aa0e7c19d83450682389c7298e0909f245c40048004a04701b40228dc71b06009c8ca86e303ce12e609286f50ea6057c05584b901ce1b0a7ebc1e714a53d5e242810697b70cec5ed4f1f9c860c7c6df4e75855619d26c3c0ef0c42361a68ecfd705b932ee02e916e8fe70cec8bd47d19b8e1cae6c183b3848e37b2018c041006232f402c83b28c1b13d400b8019051e118c28e860c8df31f4407240318062335c020805d0767332c6678247198900c6052846708ba0c5c1dc86f902e21cac1d981eb19ce0b9c65d806d008200241498281051e00c40cb8ccf19be1fcc2838ff906b243dc0ed823d02a51fce287831719a634748118ce324de190481340318082331465d80431992330401881c5024605c406b86c30e36452466746f98e560ecc0f58ce703c247621d9c04119761cac66283b300861be466282e700da010c1e983d1015e1bdc3f98e750d8e035c6604e75806200cc664900719a51fce18b84bb0246446c664900720b61d9e68e8cde8df30b9c03680f31982035c01780af0dee1be4363876709761fcc077832287670c5c1d9472b862e029402f8040809f013c3954d0986720cfc6fe4c458b6634625e8c2ef076d2d1e68881c51b3d23660e2816e860b0c14684480388ce117422a84631a16071486c47ab9a72079c6e1471f9b1a079c69345578d4a1a0a286c3331c090c160e28d94827b0a4c14480f701e6) (ReplayFast.packedGroup 6 0x12da3afc3a31c0a17066ae84f30c9e3bc46f444f187463814279802d0c9e03dc032911b0dca06ec80d915901410e8e327816b01ea03dc17684ff007a0e5c18a80a1037607446cf802b0746370c096914d0046388c021805900ca34e46bf86e50dc6404483f907b0bc61e5c2788e571cbe374c3d043a38056012403286e5202241ec27884031cb502b6055816b01ee1d7c2de80ad004a00b401580290fa6354c0508795150d02b62de875f015617041d180ad05de0c5c8a6803d24ae38021d1c0ab0ebe170417783a3229a00f45db479589fe454a2e0c5c10b7a1d7c3ca80ad874e36fc024864f074e0ed40568d368f2b17041d1c5bd0ebe193c62290d116aa011403286e30ea60e8c46145c18ebe16f42e08d590b660e9c6b245c18c9e1d7c177914d015600ec2de816b00d21b9480d90111a0244946718561074e05bc723879509fa1702671c2ef229a00ec1498289188a07fc0d18cba988b02945aac5b308ce117422a846324d241223afc0ab0ebe2d54012802d005600a42de816b01ee1f4c05081d11a912d562de8c4516aa338a680c375143e1f4a671c64f02d603dc70f8391076603340508d33037607440228d9700ca1c743ca4cb9808a32e40658d32988b05ac2b0864f001234046228375012a338c80d8a1f0b7a1f4a680c03b0012193c233845d08aa118c0dd809319c640443ca8b5521b1338e65c86e500c932e607b80f3009601240228dbb1a6607d40644c45807600f43278c450dca01a2622c64f02d640446228d531b2a139c09d858b046213f47084c45a03605ac5aa8d57224a38bc27e858a97b745443ca475f81561d7c93d8b558c9e49725a9c1bb01412a1e0e8816e8fa70e441cb8e008ebf05ac012802d005616cc3af472188ce117422a846301ee43643908dfc8ebf03dc7068da70e430e5c182c1d1014107be01290a4815b461c03240ab808202ac02c80ad1186193c02080ab00b202b40b581ef060a1c843af802718891d7e02080430c9e01943718753074607a46c282471be11c8602080431a22370c72b8027213d0c1602080090fa60c143908e22860b0cf43af40ad81560eb402080ab00b207bc05683051c4634446e18999804e1ce2182c64f03de02ac05683050a1e42940139058860b193c0f780ab015a0c140b5804100b236ec6bd82511c6214944018e34860b010402c804303c20c147118dbb1b360e8a182c04100860c146888dc3004e146c8b943058082010c2de8d0f1b7e009c93583a2815b2f6c71d833d1c3d02ae0f7804100860064327816b015614041828e231a66342c036875f232a1b8c3a986f520f236ec6bd80ad015e07840f58e2b0ac214a485085610086119c22e846321e20ee45a389990b0e107c1e883cd150d2d1e2b0801700320a0422a8b45967e200c3644b3f88ba0a2414784630b9e19e434f475f868a387c19883430ebe37f2182c0410086193c182833d0a1e45e4287833d21c243546834a1f89ca4202182cd7f02d634e4688804100121c8488c8e570ac2010c327802700ca1b8c37a907f00da02ac28081ef002e006414084550f2e017c72f852921420c140f088030d9226662b0846708ba16a42c383b9079a18ac1e88a870159200e2b090a8860b05ac00487210086193c01380650dc61bd479f40ab83de0104021864f02d60a4c14480f321464a0c3e980650dca1b8c808907f10060b9c18281e103f207fc0b080ab1b3e344469c8d7f024646b40e2806d0d8e12d455c80e9064102ae02080430c9e4a0c03286e30dea41fc851850f064226646938d011ae601b407780aa93330104021864f0a1e05ac89585bd231649fc68748039c46200c3ca8d96860b0c14327928302d607bc3e9925d008206740b280430c9e4a0c0b581ef0fa60194371907f0dca404400b8d9f1a2234e46bf8fa1235a44643cb8e0509e2395c72f87a18f42396a3e9d0a3008200243e9833d0e431c8419d8e3a8fa7388c1a283431c3e37f4929927a8e430cf419b8ff91c090c160f7830520610d3669385e31b4d0c160f7913902d6428c929864f069a288459f8803060a0cdc1e98b52869b428c1a6820f0412045c5a141ef8082193c149828900ba016c0fc8721214606740f780d314420d361048a1e83df010402e8721033a0a2402d829303f2010c004864f02d60e9c1a681ef1b86363468287d31b6d0d361a6831083df010402181ef1cae369c68c8e0d0fa70d0c89541efa506428c0208043063e1cb486780650fa607bc59f830506862d1a390c04100ba068439048c39b8616cc6e54819869a1d7a3e9cd39068634c23d5d02b0ce91d7e1c690068e43010402d805d0c9e1c843d590d10ebe016c19483a701a6289a3afd0d1068a0e9c6df81e71a6d1c86144804100b60a4c02e81f9008603cc5108abb01a60f4c1e883d50786401c5aa8b590fae11fc24d879b0e0a11fc51080610dc6045c37a8b51053a0afc07e9239010602ba327c16b0e42193c0b8803119be0efc0c48cc88e43193c368c19324d9193e0b884670502117422a84f50da20efc02080310e42147c7ee805d00b21d7c2b0913521a6194c32786830b0e1f461e683b88ebf05c436883bf00621d7c0c78df08ebf05c436883bf006201047ee805d13321d7c198905a8ebf144c0b886d1077e00c48b280270082010c84a472182e21b441df80310e42148c7ee472b8526))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c016926a869b03dc6d38e0d0056446c03281bb0dca028480d9184860b36346db802b1b5e460a0fac34d0c9e01a40358041060a07d40218017003205ac05584f51a16009c03286e30ea644e402c8dbb063e38ac2b0851d0b0e13743cb872e86a301042898b44869b193c034806b00820c140fa8043003205ac05584f505260a248a6805b22e207e406987d700ca1b941a68d0519fe091c683434d81e60d346db8d751a520b941be806d103e464c508434d86a2091c6bc834d1a490d466ed8d2d069b0df47eb43058032387c8a68dbf1afa091c6f241f5a0fa010400b801900d205ac05584f505260a2418281f50a42453402d81f901a6294486885610b521374543841883eb010403580ab02d62d140fa4305a0fa01040358069015605ac1a881f50a3a144c02c8dbb1af638d43e082511c6107d62da8e2a80d701ac013802919f205ac055806900d605a4015802d062e119c22e81f51b2a0e5c40190ae83eb05ac055806900d600b432780f703a212dc050809b072e36dc81b80cb1a6105a6015802d01ee0c443eb8d9507220c12035c04b00d202ac327816b01ee05a40fa806b06220e441d980cd014206ec0e880650dc641fc1a6911b1a62178c706406b83ea01aa25bc197077d07d60b4831702d602ac27a864f08ba15843db85870b120dd41c883970376074404b84b70c0e07d4025911b179d07d607b80f303ea016406444b7809612dc6ca47b780d205a40b587b7062e119c22e80d110051ede07b809d0b0a026a39cc51d0ac2135c26c90c50f2e2d1439783d3076505a618b806902d602ac27a80410032005c5a981690ac2147426e851300b21ce43cb90750e5d1e5e2b0828108aa2cfc34a86c88e7305ac0558069062e2d4c0b4851309ea15842c383ad06ba41f2289c041002e13d428e80190ac21374233829308ba0a2428981f90b520ee41e68b470b0d144e020801709ea147400c856109ba0a3c2318513226a1ce42e785ed0bd2466485185888e73005c27a851d0032158426e828108aa188c329872f0d920f342c3451388ce11740cb90a30fa21eda0b4c04b0c9e0194371907f0ea602ac14982890e7207fc3cb8523214a12d42898d19235a0d340cb816896a7010418b80ab02d62d14035816b01560c5c0208b450096193c03286e30ea601a418887390f2e148c02580650dc641fc82d834d0dca404418b8bb523022d346a14797862e414c86891ae8e73010402c87390f2d2d1600b801909ea0a4c14485610a3a13742a7854b150e16a439783ad02c207e2543c45d05120a3c23186230d3e463c2e7472f88ce117439785a89007032c1dc47d3a102403c83d47c188ce1174401872f818a0ee21adc46708ba12bc1ed80d1019e010430683c086230d6c18841cb83a20662056c37516a501a60048041007600f401280ab0c9e05ac034872f015a072c3e087d300962a1c5a28b5500ce230c371907f06992d56706916b1a612d160128d4f1ac92a1e6a78df09187427438e47d39bfa355c6cb8de109e63bc23e0c16b015601a405680090082119c22e83b7072203341af87c08397148c0048041007a0cc40f78e7b0722072c2c680930f8312bc1ed40ad81561cbc2918069001201040b5846708ba02b40fa83b906be2f5a397c72f00d20024020803b007a00940b580ab0c9e0a4c1448db71b1a36ec02583370f82147405681f9017a019488d86e50376406c8c2800a8f830024020803d1b6e36ec19b80250f2f353c6e5472f809205540348009008200940b580ab0c9e1e5c3e0851d015a07843e9851b1c6214648b9451b8a361cba3e9c16b0c9e01a405581550f2e1f0400480410076195c0cc91348f83009402480650dc61d4c83f831f0f8238aa3d0c51d17ad1d7e004804100760e441af875e8f2f0024020803b007a0cc40f783910ebf066476c41ef83de0cdc1a08e1e83df37f419d8e0080d3002402080ab02d6119c22e852100d205540f7835717ae0ef409ec0cb0279170618f815f0a3239da056c00f002213d414084550ac213742d48b450b0e02642c4406985260a2403484f100d202b40558009008200ec03f85c102d51c7627991628b831484004846705021174144828f080a0d5c5eb86a3077a08e40529047017a03cc5478a0f14c6121416682a3020e1c4409dc70501f901a60568009008200ec01e80250c9e36dc6a68d8d09e601a4372901b20220bfc071813a83df1484004804100760d542e040ad815614840048041007605ac19880ad03de17060cc90d283df0024020803b004a193c149828903de13c681c904683df0d046ac816f09e635f46f288d70e3a458a056c009008200f405584051c2a35e41258dda815705ac05580ad06621d140f7834319ee34fc5db41ef815a02ac0b583310e8a193c0f78e04874703441d941ef868238ec19b8e23005a0a4c14492551cae0ea40ff913b208e370a056c64f015a17046e183a31c4613c428d81ee89e302b42e08dc3009202ac0b584f11b3e06841df43a3815a17046e1804901560e8c702802d0c9e05ac07b875f0012016c2788d3900ca367c37286e303a2406c3a980a122420dd4880475f85de02b405580f501ee1d7c6cf8795825600ec011475f815602b43af45c1815a02ac1d18e050f2a0bbc8a6803b0b82367a3cac3a31c0a00b4327816b01ee388c025875f1b3e074401d80a106ea) (ReplayFast.packedGroup 6 0x11a20afc25904e6095a015c02b09ce1ed209ec47106d6429a091c0f501ee1e52066c41b0c6502b633c806b895a1ae2034c3cd0c0d015e2fa8682808b0e342c3403589e600d2018c0970b0d0096012804500620d4c1ab8cdb0b7a337a018c045006205ac07b806919be015c664803b03a2028418383910f45015e02280570062032c022816b004a015c0348cdf00d600c4233845d197a02b418383bc815b3314026816b0e8a334c01c84f305de193c0dd809320f6453438d8ccb0ea6448418f851919ce33bc306840480af0334022803102d61d14012805719be02b467b405780620bbc27a85210246453402b84ec824700242028cef02463312066c045004a05ac0348cdf198a033402d840519de048e1258cce819b00c4056846708ba03343d083bc819b32f401880ad05de119c14980f508ba0a2407b914d199607e40f38909004618341de4069808a05ac01880ad24c90096022816b004a00c403480ad872212bc06883da80d3011493280688157342470f83351c0101a6034804519bd015e07b81d10135010e02b851a806b00e43e94025866201a4022864f02d600c466b8cdf004a0d8401a803d072e332c857903700850096287804500620cc41ac8cd3004a0114035c0d100610096272816b0722193c1d9800b004a00ec0dd8cc1199202ac8aa872320220fd482287b119d614f427e863b19e619e40664043819632f201accdf19ae143c09683310c9e05ac07a80f706c20bb401e83970046028402181bb03a23304664803517b501a6022806b06ba0d7c32780ad00d244e428e816b0ac201141ae8cd300620cc432780f7027a048c0e8803b0196026a09ec03109ea19742a6819903a2496a056c04500d60d74669835f19ae00c4198816b0c9e119c22e84b7177a02b409183b70b8a33cc77484230ea9048e6678cc9007233ac8c08723208a449466040ad85ce01146778517008a0d74669816b006212dc664803909e6148c096833109ea193c6678bbd015a33cc33c80cd0ec21b5438e8cc0819b00e4279918305fe0dd41f890e2815b333c6778cc902460a041478463047633ac2e7863f0b8608b48c089570e363b8c26e406b82d613d4022806b0a462f72035c16b09ea0334035800900860114327816b01ee00c46738ccb0e8a0c7c66980690e520e4480880a10376074466480ab807213cc83d406b8c9e01140b580410e8a01ac3af806880d705ac020874509ea0114327831b1e5e4a142c3839100d3335c66d8ce719a6332c1999146808b05ac034804500d602ac0568523066213d432782810512416c2a7854b250a197c171813d008601640b0815f2506428c7b880d3062212e4690806082bf0cc43a281ef07220d6a09ec33100820c6c2c38745072207ba056c16b01560114035833109ea02b4066c51d168a0c1c2a781cb008102b60359279008a01ac0b580ab00d20c44056864f02d2033419b913b1b75033689d8db6815b38ac19b833b1c1a3fe4721406b80d202ac0b584670526117414482ef229a01ac020805b03f20ca41de82ef00d245340b580ab0a42011419884f50a9602b432f8dd6815b193c055804505de01a48a6806b0082016c0b58289052607e4194816909ea1484198854b21a2010402186570dfa1702035c2ef00d24534035805b027901ae022833102d60bbc034914d0156148427a829308ba0a240fc806b0ac20ca42d4854b0cbe101434f406b88ce11741de816b00d20e8a022c06902d602ac327829301ea0a2407b815f02d20114177914d06aa0ea40fc83a721a22424011804307460a2414981f921a2241c48580650dca1b8c3a986f500d60c7c6828d29234635d2035c46708ba11542318d192092468c6c2404582d602ac034815f02d20c44035864f1bfa0114020804300ca1b8c3a980ad00b236ec18f83ad1c5502b622e806b08aa119c231816b015601a40af83111bfa011468581690c9e010402180650dca404493890d90dc61d4c1a88e2b063e36ec29181970e550116327816b01ee0e441d980cd014234cc0e88045015a365a0afc46708ba057c1db815f00d605ac05581f505f612dc6cb8523025a01a427a864f0ac20c146fe82ed072e137439c8586860b02b40218cb885f701ac0af81f500d205ac32780f71b76012417d813303a21c84050802d1bc20dd46c842fb82be01ac6dd804903ea01a40b5864f1b2e02b46fe8397204644e2056c02b00ca1b9480d80f7223602b48c1415f83ea01a4177914d05f604f41778069229a057c02480451a51057e14482ef00d2453414981f901ee03d417d8023025643140fa80ab02d643ec327834d02be34c46db8d9503ce00ac484889700ca0c942a486e31c321d4c77491210a3238520afc12b015605ac87d82ef00d24534327802d00ca1b94371901b0ea60c140af83752306420438f91a682bf193c03482ef229a02ac0b590fb02560c1401680650dc61d4c144829303f2148427a80f7014206ec276911b064a1c7c44b815f0a92146431a8daa860b03dc6c68305015a446a17dc1f5015605ac87d82ef00d245343278293051203dc021805b03f20ca4868834d03a202841ba85e3005a019437286e320361d4c17d90810a260fc425a90ad02be375a2f1cd791b6e091c6ed4513805a420425a84ef02be373a194c0170a420bbc27a85610b5213741948a870a950d361a685b51c02)) (q (ReplayFast.packedGroup 6 0xb3469447d3858a1f4a3ddc72b0f7619d27e9d21b23b21a8a7decff523c53eee38280fa9df308c477c4fa1807e453a7abc7051fb203ec117906284ab03bc241825523b604127a9c4f70c093d1e12e826118793cfe16782e2846b402411a4dbb855636ec3954f3b83b6075c01d91608fcb1f9479d81878312061c7554f3b830a1f9279bc03b04713cd679a8cb50c3232ba79ac6150c4232aa0aec15d0e952d4e2ce8b529e470f0419283da896f38ac25b4f1f856a08f278cc2b523393bc635490289dd3007c008809a9dc70b1c27687029db3121416681049cef0ad430084730d0d39c616684ec9cdf0b347ab4e6b88e20e8422f84069ccf06047514e5b89f613dc11f4e578b2602940fe4e53a42607f2268c4d1099218d2723c4fd0b1134e669c869086e706d41b94e43825e04b40fd4e3f891a1a8a71dd20f059a12148de414f847238240a74e318a021622349c6210d2538be336910a9c57167c2d284dc9a671f8c6998663058a3f543f18f57049a02943a081a503fd389e14681fe849b0b1c242851b049a04125e7c66b179d388e0ff81f90a5205b22abc2b50bee155a70fc3eb08d138562458da2936726cc4da80229c23382478c82389c1b3f648db4e098472141411e4e058c1e107a33bc5710ced05763f1851a82b705740ad91fc9c033f7c8314dfd88e20e626ddc70d1b7537c609f823e9bdb12547f34d9b8a3a366a6f4c73105b9379630c83df080b120c2024dcf8b36373a11bc28d046e075a6f0cd3d03ad376e09f8d3d027e0acc1a88238862b0c548cd803d03a9375e29485a89ba71aa41714dcf8b4249126e5c2b30bfe160434045e58bca0f026e3c18f032605ec7a34d338b26483a365c2ab01f50c9e19383ba8c4b0fa431285ed199506b60d686ca99bf0b342428d33241d1b46368927319bd370e2d387630a5a2f42684c21f1a1136fe19a8eba9ac30b346b04d258556349217dc2ab05f536ee3f086769b6f1f8c2794dab99b644da6d3ccd103223382228c44d08a20f026d1c36b0781367e23283c09b37147c3514d9780f218dc0ed4d95864a364624583b69b1b37ec732819519e936160ab8f4c9b071534841851f0d3935fe28f86309afb0aac07d870d23f1095e248830704ae1a826bdc483059a13cc0778d329af30b2c8e84d758366159a6b9cf4d1d46062c7914d19855634626b0c1af03f23ffc05285931ac23d5a6b2c0c7217535867e9920e9a870b5c6a14d5d890212e26acd1d91ab10dfe1bf86749ab3411c90a83ba99af125416c8cd69aaf0a7c3394d5382aa07f26a7c71f047d1f0615987c10471353609f81d89a931a948144d438b4616745ee45f98bf2051c11f480386d60e844018fc09a7f06dc2b34145828a08e269ec679047d34e654387ec9a6f0c941dd44b7850a0a3425b4d339fa60412698c44f08be0e82696c1311971343e1608d0e9a53483c81e8f569a4f043408f4d259fb21c14395867500fe34862b4915e997b169c65e4d199fb2345638282b30a321cac33a828d2375344633681b30531343e3ea87e11a1713b45434d098bda08f2683c14b0bf208fa66dc0c319b5341616481068dd703143754d0181ea08747f14cf7855633dc07d4cff829208fa67ccf531e2a091c7b54cf79ff6418a679c26104c62e7a675c6030479339e15e82bf15d5338e2b081d699b702fc0114cd78f5a01640e54cd389221a7a667c28d04fe08ea665c21f0b9d143628687289993238c47384dc998b15cc5ec4cc1843e17b48324cbd85ae40ba2b3c3710acd32e610e8022988b09844554bdd85663f8c7f9821f09b92f6e22f83b697a307ec5e881fe84070864146825302aa080a5ebc03b22b52f4602c816c979f087c14c4bbd898612fc31a4bb78f8209025dac2f117a117262e484dc96ab125416c86a296a7168c26e4b4783660db25a2c3cd07392a1e36f82dc92af120c0834909879a0c0a401c3cd1e791f5e2ce836c8fa703bc3e8c48302091f2e2b886748f830a340ee47b7827e068a3d1c48b0779085e3318216815b196c05647a1853e493a3cacd3f19ed09de15082768ebf0ce479d4755866a43b225cc2cb23d90e3e1b584b8815702ac1c74739809645f2332c2b32395157e332855e8d8b049c36241ad824e06b2366c1270d991cce174873286d30ba41b4472f854e494228dc4850a3513ce16384f286a70ad41a9472b855603f2183c491060d0c1623683048e5300dc892472182fa41e2086c49302191c7e01f914a8e3b0ac4906471b80ba1f2a37ec03f212d1be6169906b1e6a1a7a370c2d70b46058c7ff464f8792127a306c2dd0e6249422f1d0070e8a07522e0c1eb241d146e166868e8a333f648e490628a270ad4300823c89e712048d844ed890a3f543f1810504961a3a086c2d5018e043220ec52b083a0cba273c47d093912e6874839a896f08741a644b5a446119e3609028882711ec24e4405882604121d9c28704f6075a1d1c06d005e1be21c8c47f0cc6127c10b87990b263f5485d80a5020d0e3624e835ba0c21a3a1aac49505b21a7a1a9c5f70d010d46146827d027e075a1a6c1fb03fe01dc8e24329856646e411d431b856604fc8dc91ca86230a7c8db43078b42189c34d430586d60f3c1cf42fb81fa1c343f0867484e7016485e42598b0a41a212bc59b09b907d6370810683df189c88141cb85b243920b4c38b0726) (ReplayFast.packedGroup 6 0x350a94ec47f03e9412e15787ba8d630ad423786b09e931d443bf849c9d33098c7eb4d7386d6412a0bacd7302fe05d474c4f29913a096c44d4f21809205ec0324ead848e3d42750c47107413a5e23f849f20c2146a0c5c18b1d2e3ab40ba8ea083173ca40c5817f1e413ca679481771e910d6e23e835aa5370f2c5415299812e076294bc6b50d054a56159813f176d4a4e24c901320c5156e3cd87051fb21cac73a807f0ab512de10f84b6a52317dc92a50978d4a425a89dc6b322751a7616b869ca51f1684946c491076d0db62bc836ca51715fc2fe8686a5130b348e8509f8536427a85cc663034e42e425c50bf854603ea0c6c2cb071900ae0c6802a8be70adc2f947d78c9a42fa1f6c1b70fad0dce0608372844308841f64d3f8b3e34fa721c293004a15a414081da87230b341c8434d9c860d3291ac4852469482e163920a8f2f132c3cb4de9853a37a286cc0f521b14a0e3cd8412a3af11f48eb849ca5030aa4339527f854e03f293ec47d08fe2b1a93dc4f3161d49e69218bcc9bd337a407e4bdb8a3e2f6a93bc47d08fe11ec5985275869e1112939c45b077149c6201823ca4df11f423f8a1ca4db3fec3c9526b8e0a1cac03f82b303b60a3428c52698a321cac1468fd0a38b471450452659af63012819d033093d498e29784dca4c335ec5e24ea79d4a0cd4753525d8326496e0c78f659ec20cdc7b2519fa33e0c3a284c14b0a11496625f832ea4af0a9c07d5255856a1a1a8e1d1c30fd50d6e1ad849ea4a711f427382c123af475c3cc52138256484a928c2c1042d493e177924d88b611941db4bd1851a2f42306c2a70c19369e6d3818f032637aa91ec631083d48e614e80fca42704bc0eb520d80961d52900c569004903661f580d8a3fb0b3492f4bdb97b6107a8fcd007061a140c11f51f38c2a188463f519f807e467a11bc2b3046d3a7e14682389d370ad49228686871b11f41c64dc79b8e3a7c0be81911d353a7e6e38e9f02f23aaa8f6c4750731477614e9266a3b70a1412051cba396281a8dcc12b2371472e3978a10812b025401151c7898e13542c740d9843a03628e2c7d314ad0ff620083fca37f1e041fb51bd98da1cbc5e451bb8fa632028dcc12d033146c6382872ea35f13fc1865183a30609841318ac2a35b03bc8d35033a06604128d3c47f246e04128d1c0891421467e159803d176d46760a584f70651466e19784cb07dd4666280823ea32b1f4c6024cb99fe632e414c5193899612fc3014feb86220a7c7f5518b88fe0afc0fa51898576094a8c3cd1d020d4616164925ea3072afc1328b0aa2ff098c56c517d8586471a8bdc47f057e48e28bcc23d0b8a33ae7048ceaa2ef1dfc250517588f6103a2bbc2a90aed45c622785cea2df3fd4886d10d0fa545ae1b5809707a241528b2c4d7098a182284bc3070922425c2bc9066a2c70b0415f8b36a12f416484b827b0d3d45869008e52a16b097485a515988e641cc341515587a243e28a9c2b105c5078e08b81e2a1ef0aac3828fd90e5619d403f90f683c7078c814915314b108d62ee8234a2a70b4c87e82091489454625c8ff70f95078e08b8ab114d604448a88aaf05620b8c1678a59142e121416382a322a62ab430a920b03c61b9a8a9c2a314b2086c163866300ae2a747fa87031faa1d040f18e6ea2a3044450b8d7b154a42f42138a9ca29f02f40fc514d9fee19d287dc2d305c5312e62590fb18a5312e2ec8c4a918700b44614f479e8e2da412d8b76a297096c6294d8389f6360a00dc01b002a03222e4cfe70b9211a28a4c223053117ce2c085f30d01172e2e5822284ab0b1412a45fb8bf608f2817c0ef205d41ee151907a8d270b1c3494c4b8bae312a8a1c38f0b1144ee1588056a26f096c5fe512d865a017a895c29f0ce9421e2959086a24b069c15082789e47122c79187a2998b3314650857517d933162b88cc484b30adc12c512184360aec7eb924d04a543b60a090eca2370adc2f48682a2330adc14c510b8a02161a11ac2a3046a3fd2881c01d002e0322880c6a921fb0abc17150fb8bba329a87bc56903b143d61619174a1db02640ea50e985a61ab417150e58f761d322e6c5cd07d6088a871c25b1fad3cee15b85851e763fba808c2cf055e4042870c42f172d426687090991879438684c825f190934e61608d3887db0fb42e750d98cd6088414c50d58036003404e4d299faa1f8c69450d38536428a868c42f18491a4e24086928beb17d47f750cd8e0a3fd2862c2a50f9542f67fa8ffb23ed42de15587e70fda2a1e7ab8a86a15b04ac096819aa1530eb489b405788e6015a852c6b305c508d60718234a1470b0484fc26705b942763a587e323a141ee30a907aa133096c1318c50a12f07bc834c47520d142562418caea0f70b1c12f821b090a146c373920b0fd202940d2873f23ba07e283cc5c50c6141d609e923ca0d315fc2f9867ea0b311d483486830af215fc8a144bd8baa176c25e50538fc6478a824c52109b91c2e10d870b24a12f7e2138bdea08b096c57d4f5785563d5a81ec1bd0e8140c63569028a05f0b1c31090b709e540ae06d80df0da53eb627e8fac8bd717ac8425027814a408e2d391f2a02306bc3dd87e70e2234a2807c4fb03b140262d686748ab715a41ce41ad8ab606b27fac2a301c603ea7eec74d1faf0aec16e47bb85561c147ec87ba9a53))) (q (q (ReplayFast.packedGroup 6 0x1bce3b6852f1cca39f470e86f30b7239ca379c4e5009e009c3368667077e14042c38e311a460dd40dd803321021d6c37983e1075a351a3b6c5b309c7183c297804f1cca01ac394863b09c637aa3b5ce650e53196c035c6670cd201aa297c35f0a5d179e4248571104514be2f3852f004e13ec873804f052a0a2c82d81fb14a219a42cc8a8e8a5f179c01384fb21ce14bc027802720b637340bd8a268bcf033c22d8317004e13ec8738d9e8a5f009c297835f0aa514be32f8cf4809f0cc429785e7200e013c39485fb1bb11cb633686670b0d1ca6394833b066e380a394ccdd06663352027c3310bce401c027852f19b237fc1a08e210e4f38e42fdc4ad0bf5179e297804f0662179c7e08639095e4b242fdc6670cd217ea31cc02708ca114c1cd83bf073117ee32f86b88bcf14bc19880270aa614bc013845308c2179c7d090c88bcf0a0c14885fa8a5f179c0278331004e0a0c148852f2559179e0278331004e170c7d08fc10b860a0c14892708b87375466c833519a914568498cdd067a3882286ce07066638f2027c50d009e019c28a8e070b63019c01392d10e3d14560278331068a009c14182910a2a14be95f8fa08a2b145470140ada556382c0568e1c8a1b013c66a90870a4e33a4198806719c216c466e80270e3e141c14a8283103246440ed404f825619ac33682ef0a1a1374293804f068616cc674450d809e0d0c198850d00ba331c6668251005233c2286c4bf065e106c6638cf104963342027c067009d13c62d78e5880cf04ac27d9048809f37ac01390191b8a00a41248e60805319ac334852b0c71009e14a828b1b12065c02780270a5e421c014806719c20d042788e3c80cf0a541458343067e13c466e4029852a0a2c66a8e07068a13c47014027809e009c6c4819719b238941a283431c4200a46ff404f80ce009c0278e211b12065c712866d0cd6199c2dc85b31c5238b4280858723560f441e6881c80cb011c86b404f8256362426f850100ce065c2f385c302e236240cb804f0a1a14bc177802d1b02011c03286e520361ca46af45e79c7a16e472045c38b721cb2286c50d004e36240cb812b1bfe381c26f8501256d14360138d89032e19b4335812b05da141c85084df1c5a16cc71244e39cba381c7308d5f0b86143226fc66d0cd60bbc93140678b7616f40138d89032e19ac7128e550b6a0bbc28091ab1cb1013e0138d89032e19b4335812b19c23364177852f09ba14042dc8ce4804f013c6c48197004e33842878cd102e219a40338cdd09be1dac3d985b9224e339467680ad19e9137e0138cc7009e36240cb802719c201543ac40679b12065c01385bd19c100a6141829106b200a2027cd89032e009c670831705060a4419883352126335466e8029809e3f02013c3171b12065c14182910052009c198833b255a3f0471e804f880608f402740279b12065c014804b0cda19ac26f82ed0a0e428472c84e30eda1bb403380271a26469496744e389be421c285910489bf36240cb80290096381c01680670dc6137c83f804b0bce145c9658e6080cf05c403344df80961b8c83f84df220e398226fc04b206e102486e404589be019a014cd8902e219b4335850f067a00a41768507210e428429684e30e4e449c0228641258e39fa022c66d0cce43bc2de85b31c8a011473444e39b1200a4336866b0a0e0bb485085b31be500a62718171005234ec272802d0f6a18ec95e8e829a771394016804b02e219ac333850521ae1ed4372863b2036180c1f88d3a80530cf4287804b02e2179c3b686ed00ce00a46aa44e382e20cf4287804b21d6138a81bc66b0cd240da271c4e30a1e432c893863b258140de296862e9ff319b433385bd0b7233740228ce49a7713941a182fc8e5b0e9c9574515874e4aca027c6fd007e0a541418ff88007012481b8e25074e0ea472c8d3b0a2a0c7c396804f219e000a81bd147206e4b3472c4ff9a34a3fe40ed52d1a10e149c72c92d11a2607442d78e54a5a3421c2938e59052a0a0c03f81db10324b3e2da8e3ca59b0eb469d52cb8caa3992623cc47186a097c63052c99bb238e2824c66d0cd60bbc8244727867a012c39352c78a0e19ac33384030c06196c74352c58a420682960d2bd1bf54afe9388fc0a1af0d0c86b4639883618e26eac33d068637fa6c4c1a1257236242a08dd49bb3387419b8cf49b1304ac0d084fb257219b4335908709ba0bbc6ea865f0a9236246ec92bf1c724b0419b92c38492377a960c24919a14afe6788e33066e385a6eccccd1b7a0cdc6dc4dd59baa4af46ec82491d0d4af633392bb8cd212c435c4dd59b6a35dc1288df69b13116c23082ef083e19a44cf89ab0c4237dc6ea82471b114ae633586690a3e195c31852b78b72382a95acdfb0c823a1a958c5b31c891ca6336866b0256421c26e8e070a0a1ca472e50878cda19ac09582ed0a0e1372288c66d052a0a2c33485110b6637cc2de85270b5240e46f3451185de19b4232866b052e116c229812b0a22421c26e850b0a4e4ac4959c5b31c1d4ac627285b30a7a190473c52af8b6639a2288c5010a0a4abc28885b91b914abe2dc91271cd94ab67128e07066e3382955c4e509c6384a94bc2b1252d4aa61e485710f554a9e2ba857315314a9628e852903391436117850ca547139c8378fd6a543166410b529f855215cc3d54d438cd2) (ReplayFast.packedGroup 6 0x54471483bf1a1a0df40c98b7c82a300046ff80511c4a000c1e1804906c218e4027802708ca116c1bd8b7d030636f40c085ab1c5901460008003004e13ec0198e290b5a38b4841865f1c710126000804900ce000c1e186390b760544714404999c201162de80028067000c1e1863902a1000e0008033000633840338cd8800700cc02280010006389400087268007019c0198045009e009c14a828b009201440018dc48093019c0bd82ff1b8900ce02285b900020c846ff8e2919b2009c1df8d0d006601247128501009e19ac0c985b31c5a054418f83751b7a287c84d8f20863f46ac1e688a28093009c1df8d0d0a02013c33686670e5a0dd471881bb19b201246de83cd20b501260bd80491e421b9437186f10ea60f8418f8d35075a38b2190c04f004e19b4335812b05de019c1908e071caa0efc2808d1309be13740198dc50a16149c72c81e919c205ec024917286430e9c013829505160c84028817d82fa138a190c04f02560c84957850109be1442190c7af0ea604ac2d98e690a02137c6e687210752350217fc02705fb0a541458051a07232ea022c66d0cce18e417e80011c42019c190400180020c5c92680510002011418b802708ca116c1dc87d91b8205e46f3405185fe01140008639062e009c33684650cd6116c334812b086e014427d851d09ba00448ad872d0b520ee43ec80c709d637240bc8dee89d70a2c334837b137a35844384051800218e40a8805109c316ec72a4051800210dc18b8051008a009c3ec84e109c7064c66644e182fa011217fc2ff086f0c5c000924c85ff0bfc01387d91b7201140bd8cd485ff000418b805188ca49ca022c051008a000417f4051808a000431c866d0cce13ec02885871c150bfe70185bd1c0d06063ec83b880a3000402285bb1c050116000863905ce013c013866d0cd6199c334812b008a00dc02884eb030213ec17f837b16fa2e3c45388a51722420426e87570a1614fc28e851f171a16b42b58e790c221e9a17fc18109f601442758045006e000431c804f004e04ac21b84e107e20bfc3b086ed22123372270c66b0cce197430144378cda19ac229866708c2101c72484e107ea138c2b88b928303014402280010c72009c229866708c210dc28284070a2e16dc72483f50301145e71e8e5d06f60fd45c3443780a213ac0228037000218e4173804f004e19b433586670cd204ac21b8e3d06f62e3c45388a5172242042b584dd0eae16b42858e590f4e149430e8e60886f16e4028c0010c7219b4333805105fb442c72040ad8c06196c7284051808a000431c84370a2e16f402882fd09de0fd40a880ad1ca90146013837d170e0fd40288e5c8a2f19ac33385050c0618ec32d865d1cca1d7c7398027077e348a21bc0010c72013c013845308c2101c2de86f30a5e145c5be84371719145e013804f0de614bc28b8437086614f228bc0270cd2145c5cc86ff8c422e92379c42308422df429ec3c9170114be01386690a2e186430a8b9c8a5b428492645178a0a19b433385870cd239548888ece89cb16f472a42fd804e39b41df8d1e815b013c01380ad077e3394025802d1b5e0bf2271cb8f114e2e1c26e85d70a7e2e32270c66716fe2e142eb8b830cbe3942190c5b91c7906065c98571170d05463368667221502b627d866d0cce161c68b40519bea009c453866d0cd604ac27d84dd0a46147c6e882491cfd011602280011ab6054431c804f004e114c23084070a0a02b40288d5e82a3009c1bd837d1ac60efc67e40ad8cba19a45be8b8d1722108c5c491110c2635b2028c66d0cce16dc2c38d62808b000431c8d5b008a19ac33380510c06196c6b840518002356c18b804f004e19b433582830cce0a440958d6b047a138c0a8801100761374661836119fa1fcc28e8d66808b009c14184530cce0a4423085010a0a38246b18d6b080e0dec5c38b8f0bc22d92000c0450002013c02880ad19ea37ec28791270f5e41fc0c08e1c815b01442978d8c80a3011402884ad064218ec32a8e17015a483467843218cce19a435c40ad9bee0654678404580a214bc73092cb008901ae80b849a808b01442978e611c0e19ac334806b097e18bc2048d8119c20154027802d1b4e0112035c0510a5e39840008deb1c0e1744013866d0cd60a0c229829108c204ac11e84071abe054411783f500222d9c26e8ce10a5a05fc6e24001800214bc3b58e5c800319a400084e509c202b2000c06b0f621ebc3d9901b20fe433c0008e1319da06062878738800341fc028804f030200046aa8cd500961bfa000c505009e19ac33383210c060fc417f80010eb10c8632d86511d0d01ae287804f0cd6199c28b8505030214f431d806b0c060fc470e8d71006e0bfc3b086ed19ea012c86b41818a0a143c028804f0cd6199c0c08df71bbe354432880370c060fc417f875720fe1bcc81b8d770812015419046f39b6a060c6684181832a060466685050cd6199c67886510c06109c81b4517809e37d40c8853d0c7601ac74144e3970a2dfc2f08b6280a3138c379806b0c761ca43b685170a5e013c01392ab0f6a01447078cd51bbe1f640ca853d0f5e41fc3ad4051804e1d543ec80508eab33a46f9804b032a1d523dac6f300d618ec3b6852f0f6a20646f982491b9920661d6805180a2369c3aa47b5a58636e23adc04f0eb201460258051197d)) (q (ReplayFast.packedGroup 6 0xf0c176803703be12843cd87051fb21cac8318e7500fe17442b48e6b10550c067b38f63066a3db20efc03700920cc41ed403780a20f0c068803706021e6c7ec878f07a2077c7ec83c308ee237418189411fda0c8621d89b686073f6473a856920c617448af92951226083445343018786128201bc05107860f4425087990f363f543828fd906fa1b2c3959063006e13bc0878117060221c44b787571f8e083c8bd86f5227902b6093812904f101461e183f100a202b4250879b06060f0c1e88fd91cea15a423b878f07e649ac46e43038786012405684a10f363f6473a85690e0a1cac03f82ab236e1e647ea90bd06620bb41ed922d089a0c0c190904b0f1e0bbc17888cb11de04441568859246a43a447d4321901e0ab426984cd05de0064178801f0222032428c83c1050a16a442087f70d5a1f4c1008830860701241e180ad09421e6c7ec8e7520c61c143958051217a203c08f810d0ad20bb419883db00fe48b422685d1060608f41598f70860719bc266801905da0a1481a83031ec63d441238f0e8607047c36086bd0caa42a435140ad80a242f4024883912a203441e880110042007c00c89b30cde134c26684c509ae0bb42b88587015a3b6c6a68089199102b626284cd06620bbc176854f115614e492d8eb480a30f0c02482f705fe1e6c250883907a226d2024c303094a20e405683d300920c8418184a5138a0bfc3e38051015a19bc26282ef09ae0bb427183f5088610b41b0860313ce275c78985311f2e103432244e38606129419089c5015a35f422189e6894b0144215c4af0962128c2558e4d1ca23f9a190c43901590c0e02884a106420c0c05682ed0f361c147ec872b1cea01fc2b48b4486430124190879b06fb1c147ec872b070239d2190c05109410c0e02884a1009202b43cd82ff09d5077e23b89ae8093012422180ac8093014419084e305de014417684a51eee3e140248321015a0aac33782f100fe0df42158505136e0c0c1ce9145139615a42c985df1cea1ae43ee85a70f561b6c494847b041a077c2df450580a211dc190442b80a20c841df906286fb01fc02884a5064202b4282847700a2012419080ad0cde10ac1be450585da19bc26282ef05e2135c181839d228a180c2b485931f0239d43ee86db1ebe190c2df44a5815a0f4c25244e38e5612b638284a78f361282252c051064202b41e6882308ef0aac95487cb0ae211243a4442b887211da1bec37d077f45dc3ef437d85560bb41799063236e174420389ae86430144056804906420f4c41c4321815a0144024843913ce19bc26284d705da271430185d71f010126176804909623e12028c0ad064210fc155837d088610ac1e1805113ce38341df442b86f20df41df8439087e271205dc2ef05e2124c05d43bf86fa10b433784c509ae0fc430183bf087e279a1dfc7c70f360bb42eb8f91096212921bec3bf06f21e6c216837c817702ec1dc43bf877e1e6c3e384e306fa10ac25343bf8e0a3f641e182ed0e5601fc73a8569073a13ac15591b7088626da190c0ad07860bb419084ad077e0144271879b0e0a3f643958e7500fe15a41ce84eb887226ba271c3c305de0bc424e837d08f211fc2118877077202ec41543bf878610c41df89ae80a327144da847100a112b605682ff0f361f1c22184a7887e0f0c17782f1094e279c24e847908fe221c1dc80bb1081129e21f842d094b175c1e182ef05da0df44eb83610a621864322437d86fa127221bc2c105b90fce4d790bd12810efe236805086fb11ec23f847907860bbc178887b077202ec418437985561c147ec837f0e550d661e4899a86430df41bd82fa863f3fec73a42ff8e0a3f6436583f520c502b640e81190159060633484891fcd054617682f31fb2418c2e88406815b0544033899b015a19844d0849d0f361c147ec872b0e5e418c73a837911aa15a439a83df133a10ec4d185d924d624fa0a8c067133602b4330899f0852268424e879b0e0a3f64365872b20c639d41bc873507e6109c4ce40ad85de0bc423c81510302267c21489a108fe02b20c0c47905de0bc424180ad90da02b41dc415180ce266c0c083c3055612843cd8fd90f95019e033928708f20bbc028846d134211fc4368607015b02ec40e4067815a0f0c03384af1342127494981510f3611c4382899d07ea1b2a0c0c4af1341054617682f3093a4a4c3cd85d10e0a1b2c1fa84071339019e03380ad85da014423689a10ab61272033c0671342012625684a70091019e1e182ed09424a4c3cc879b0ba23f543828fd90e5639d403f85691cd626742eb89a3085e267c03387d310d9019e087881c80a30bc417692470736013e2b4807f05f501261768e191c3a12947f3404587ea0c02013c5610ac607fa001c46f252d000601380011f420a0c148800306b24afa001c00300920114724404980060004283866b0cce100c05640458002009c7d0828305224722019c24919e1000e0018001210e16f42d88e250a3a16d47164003862e0f0c336800105da19ac283852d0002421c28380031ff216d4670851d19d1000e2dd804f004e16f42da80451cd2373400183bf133200ca022c001210e013c013851d1caa37141df89991a2500ce8a38d1a800705ec6e64001800216ec00140018066000403380451ca900060248003078618e4000804f004e37fc0288e2506c2) (q (ReplayFast.packedGroup 6 0xfce42f820f10d10df691d8ff480cf01241be842f022e019c4ef89790d4a083c814891880cf110c1be8049022e019c4d38d4903e9019e21d837d021e019c266801905da0fcc43b876b10e20bdc8148f0f1ec640d475643f388f60f2c24d83ad8dda1e620fac967041e2432033c43b06fa043c221842f03ea0eb41e58066875b11d42ab83cb133e21b44ce916f127d019e03389a683eb0df421784cd05de0064178849107a20edc1dc85a7014a07d423d849b0f323f543e9876b206a33e20fac87b123211fc16481f486fb110c21d842f0cd2125c3d883ad0eda0f6c3d983f310f6270422a847f09361e6c3828ff51296155c1be47b388f6126c3cc8fd50fa61fda3b6c49105de0064178801f21120eda3b5c6a50e9d0eb622187b103961db43d983ad0ed51ece04f865516a91ec61e5881c8f5f0f2494d476b903a0cd617782ed0ed63b0c19a87a7867a3aca3b6c65f0cae0d523b5c2ef05da3ddc1818f928ec31df43cf475fa0de0b723adc6690eb315a4012911e8eaf46c43cd473981e61ce23aac04913ed1d4e16c82008e9f0124446474980fe49fa39cc6691bd91c9e7fa91d307f519763938f651d55138e39c89e70cba260414e84e301f61c143a68e988e731d244f8865d13020a7427180fb0e061c143a6873910711d2632e8981009227ac27182ed0d4a3bf426984cd098a008400c801109ae007c1098cc9056e096402b89b3138a0bdc22189a08e730b0416e810f09da2202396cfdf24cd1b5616086d48de311d42ab44e39072197417782ed021e2204378842f088610ec4eb89a1138a0f7c071895109c603bc7838e89066e3c2230ec5f71e3d138e4c084e3057e17dc11f8c4501de1f4c09f84050e22239c310870513e21cbc30e85568de319744c086f104c6279a379c0a50c1e3cc2378c9e70de2268432e8981107200dc4f5810f11020a7417782ed05e6499c3a786d90de6271423984070ba2192c393cea7067a0d0c7ae46f39072043c440865d13020a74933874f0db21d2c4f386f113421bcc82989f08e430bb417986010deb11cc20346f385de0bb417983f1088a123420f860f0c92191c753833d07ea3d72378c65d130220e40878881053a10b44eb826324ce1d2c376cfd50fa51b5614d909d2145095610d825f0c32095232ec117107118e617882ed0b0a025c806461d88ea26d22c7c73101f5129e7c283811dbd0dee02489b909a6131400882ed003e02842c788f701121cbc76e8ee50e0a0dec25344ad895a1cba308c2cb23ad16c62d88fe705021a0c1768e1905e635bc20383f50bbf01244e845b185220a0c0008241000236c41768e1d05e635c420383208b5b0bc41798e811d0611a22d5c2ad21f5158e3cd8fd923ed156e3fb920f10a115464cd84d3098a0bc417989a70b0e15c40b58e7308d1153e00c8011215e010229fd2af1ca914f606880408a5f11bc296c049134d145e7fb83108a2315c42b988dc8a0f01244c7450580922122277c2cf212113ae1678ffe89c701244f544a59fea258223bc48d08d110ae067845087e712447f3847506fb01244ef432187ea08c44a24301909215cc40242ff85de0bb4180415188fe0b148194051890e2ed2024c049006e011602282ef05e20bcc21584b1094612ac1998e351c7211a2022c2ed0962128c2558e1d1c323f9a01bc0490662133426282ef02a200dc1a08333067e3b048388ebc806f05440288037008a00dc0248331099a131417782ed05fe0c0c7618321066e41c4763432180fe1cac38687e11cea01241988037098a0bbc7cd865f22ae16bc7ca4303868636fa17fc0371072045c4c080d3017a083c4904139827e0acc74f8fe8808b05c417684a10f361c147ec82ff06fa1b2c39590631cea00bc03f84ef0ad20e7402289af0ec21b5409c816f0606250409f81c911b90c0e2ec832082a30bb401b81511f0a0bbc7bb8049066213342628eb3067a41c47bf415180920bbc176830302a23de41bcc3451d61054617782ed060605447be430380920bb419d8eb900920ce419d82ed1d6a05460248331099a13148384051806e01241818331099a131417782ed00a23acc7638ebb066a0542028c331099a1314177837906660cfc76080511d790de619884cd098a0bbc1768eb91d620ce40288eb4860700dc0248331099a131417782ed06f20c0c3cd84a106820cec1a28f7d00a23de2181c2ab05da1c147ec83030e5639d403f8569073a229c411810f022e21c44b7847f1e9212921bcc03705560bb44558839021e045c4408981094a1d343828fd90e5639d42b4830300fe0e744da430380920cc426684c505de0bb41bc837d1f0a3ddc19e81519d86014632f8550806f01240288037138a0c0c455815108ee0fca252c18f24cd11de19884cd098a0bbc176843b0aa249721f9c0110042007c00c89b311560cc433784d3099a13142a785870ae214e47644151806e0c0c02889c5009219bc23881510f7220e445583c309a6131417882ed01a2033c1d085690b1214e42df820d042a164c49090bb13010c7e18f86ca8607014401b89c505da0bcc23b8303136a11c42034303806e0c0c4f384d3099a131426b83f31cea1e4c7f68569199220e44a880d11a990fce01b82ab07e511de01b830313ce0aac2e8906307e71f8441c86df022e3a644c0430380a200dc21d89c483bf49b4397403780a2) (ReplayFast.packedGroup 6 0x134c262858905e20bb47f383a1015605aa08ac13b004200dc35786a90d5a131426b860309a6162427186950b26045c1808ecf09421d543cf86db0b7e190431e8f6e806f04ec010866909a6131400c82f105da07dc01b86ad0d2a1abc3548589023a04540c08fe702d602ac29e8398830311c4271804911ee26e4446847f0eae126208ec02109a613142c484e30b263ba408e80ab1d9e060402488f6830321243c787dd0fbe1b6c3bf85bf0932208c420863d089202242bb40ab8a2223dc2ba89b8806f07dc09d8669006e0ff42399201242d00de0fb80210276134c26684c505de0bb42c480371dd204741bd84e308d610cc21885510302152c25780aa823b0bc41768ea0806f008426984c50b1200dc235847106f6138a01bc037023a138a01bc02103ee04ec3348fe700320bc4176853d1bfa00da0fbc491027500de26984c50b16485c1bd40218ca2008405d813b0b4e00da0fac0a5019f01fc0694037804204ec0fb84e300ce19442c984cd098a0bbc17884910772029401b854b066a24348c2886c806f138c24880370942124417882ef077207d43cf86db0f323f5405282ed0a6216fc2b4915d019e21c43a786a90196129a067c2d308fe041c16487f30f6900de17882ef0772029427184a10f323f541f9847f020e0afc37640218ca20f4c32881170ca20344067813b03ee138c03384cd098a152c207859305de0bb4250879f0db600843608755006e14d47cf8eef1f123b84766910f0b7d00860fb84e30276019c328866905de0bcc31c82b70922169c1fe8493064211148b2841f0d2a008434041f78ca204ec24482ef00320bc41ea81f70771194609d85a70ca2205c345c20f1015195e03f900c8ca304ec02488490bcf1aa42adc2d321f914be23781808a1b06bc16b84d3098a0abc0ed87f30b0d12ee3548258892704ec27180670cd20bbc17982890d320ff443b440f803214f21d5c13b095e0eac25587388757122417882ef077200643b681f7819612ac0208180827707dc26684d30b520eac2c982ef05e20bb42078493017a1ef41dc839b08f2121c03f809709c6110c25d91d7093a09b409d44bb91f626ac15383cb247603f2249c59309a613342d483ab03ee103c24988510fee121422084e30ab61fac3bf84430f621262207c493099a131417782ed097621443fb8841241e12143f487eb0f121dfc24e84e3090e11b42148435087e20c4415854b103a184c1ef80ab0a6a103c2868fe68977124c17782f105da02f43de83b90736122c243807f012e138c2f3852f06b212ea2f3c9fd06b2221a297c9e311f6104c153813b82761e6a25dc87b0d1610f6830841283ef133426985a907560bbc17881f70976121c1dc80bd087a10fc220881d09a613142c388231082179c1e385351f4d10f626684c5087a0cc4220854a887b12c4328843d0a5e1542328c4c5099a10fc2a5454f8002075a25dc1f709c6133426985a90756124c2c9874f10320d6616691d683ef133426985a90756164c0fb84790916121c1ac84bb0ca2138c1e58493066a195c32f854e8ca313340fb848709760d6419883ab098a0bb435f854b066a18be915922889770d6419884d3099a07dc24384e3075616a426286f50d66152c08b87b306690d6626984cd03ee121c271848b08f211342d483ab0926164c1ac81170f6612ea1acc4e30c5e1afc271844306b22202317c4d3098a1bd43178767056e162c328867e8ecf1a0c328c6510a9d1bd616791528c5f133426b862f0a9f0bbc24e87991faa1f8c37a89bd0a9e0f247cd46f5a3ae483c44c454f932e26f444989e31f8e0f242068fb28a5b0ad490141f78cce133426985a90756124c2c982ef05e20ee405e854f1fce11bc27187b303ee12ee271811f0f8e22944d541f7899a134c2d483ab05e20bbc1dc80bd0cce153c7f3846f09c61ecc0fb8493098a0cc408f82b1066a0b8c359854a875712bc42f83ab107214b419883db0976138c1e1859305de0bc425087990fc6206423e92350d220ae4854874e89770cc426684c505de0bb423a8fe7250a1e5425d87668a5b20e4271885f07560f0c37a83db0a5a128423a87991fce03cc44f46f590be164c45388a287fb0bc417682f307fa1bd2453c3c309c6229625087991faa044421687c711261f4c4f148a390be133426985a9023e0b54854483985de0bb445185fb0b86199c41c48a38cce20e41778e3905da37622e1c5c32559227e17782f1135648d4436485f89a613341d585a90b26217a44cc2c110d122064d5925112cd21de20f844490bf0f441ea83c3003214f4068811709c612843cd8fd90e0a217c4cb89bd042623ec0d788770ed6280a43bc21311f6199c7f3847313aa129410a8fe91175217e27184a10f320bbc1788217246a0b040878868806f00dc4d34859854e072407e48398092269c1e9884890330124501480f80020a5414181d68fe70ac46e9449385de0bc424980c707711f6623a85888f8f085c16687f68f730f2410b4321899a006481a8067099a13148f4854d1b8e227c107889883eb0bbc17683d306c1067617782f3083d008626984c50b16008403391650cd2135c1768223053206bc0e6819d1f0a3bfc7d8832102dd067600c84cd206a019c26283d30a9607d40ce8dc705fe22c4131889e8f6b244c2b8892e8f670f24411476b853e1f2a376c2c91209)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac95c8e86815737ec1258d8a812b37ec31d809501563a1c31f816b1d05025631d8dfb000219ac14186670cd20a447328643256a3a0c31884bf012900a60148e3882d7000433582830cce0a4411c8f52815719ac3348d7e812b08e48634077800a076c0eb8077207d019e1698e3e808b0a3413f8238803300140478094802300140918040800b00143d286df00210016002816b003221ec190841309c5004602281f700210066022832109c645ec052801901550046022832109c602ac0338011041e24a2008c32109c602ac0338045042623bc8f88840800b0c8427180ab008a001417782f1091a0044919917a802310b4055848d0642138c033816b008a0044002888710da0f2c29a826309421e7436c86490c1e417c1f9411d84de0b7205dc2bf234d02ae05d804501560b0419084e305de0bcc1c6860f077102ee055832109c6047405d84a10f32011405582c10642138c27682ec81770c842718045000a0bbc1e180ba823b0114160832109c605ac43d8621071902ee1dd80a522f502ae19084e3008a047405d8443087202ac80983908177214408e8439023a01140b588930642138c17f80bb22f60e441eb8639014a1e6c06988fb0e0a1d2217fc443023902ee022829d023a0c84271816b112627f48bd8391014a1e6c3d287050dbe02ec07e83ab24ce01fc13580d311760d7c3db411d8642138c17f843b07221e6c3d287050dbe047440c42ff808a05ac449832109c645ec05289ab064227f417882ef000a0f042458445008a004426684c510321afc2a5872105fe099c4b042e18dbe07da0b5c10f008a0434345411d808a02ec14e85f7047e3f5c13088bb027e084c47d40518c2647ea022c01100a2265c0228479000a0bbc17883d32519014623c810f08f20114008800505e221a41e980511b2a25e42218613130d01461668479008a00141e98051071a138a022c479000a011427183d500a10116008816b130e01144cb82e1084e25e43098479021e04741c642e1802201144cb849702d611e400282ef088a043c43482cd071a1bcc92f416b8022259c21780450882138c0b58979132e0f2c24c819d9b6e1e62022c04500ce110427140458cd200444b38479000a136c26984cd098a0bbc178804508521234271854b0796067419a840f08561722022c01112f201142228011008a138c1708869075b0eb420944798022205a022c011087e01144b34391800a0bbc178849d094211e41e183b685db139c837801e85c3138c0088005013e1ce403384730d8102ae4fe89d50622280a024c3cb238612e200fc29d086d004608b80108033001417782f108d500460028011003e214400c8504803f0c842718011092602ac002847d093e1e643f184b91aca202a00cc49507f900463fb80ab0642138c17882ed00220124424858523da12ec1e18851059a0e44950880a80230c8427187b30fee02ac00c8011003e027417080c90a1a0e4442842e18642138c3d980ab000a0bbc17890bb0782202c24882c905c1124e19084e3000a0bbc1e18f250f6511ae24883c088a711f425c443385964a82218d1c323190ff6354906a8773122c20f40ab822e02ac40282110ff90e6616590b882d711f423d89e2815702ac0b581170642138c16982b907320f0c40582e1a54221420dcc2b1214905ae00c81171dd20104055811102d60b8c158850482d7007c26981b902d60b8414c82190a0a0c8427186a9100a49bc3fb885110160a9c16490b881570e641dc83fd01561acc26684c51ad102ae1dc839907fa045c19084e3099a131432f86b90a960f0c00282f109220f342f280ab0862031c3cd849f08fe1d3a218cfd91cea21221fec2cf07320f0c19084e3000a3cfc13f82b10222481c3a7881907b311fc694903a8773131400883b91e7e0ab40a981a28773012408b832109c6212435486b310a2490c4204399822e0014176839905de3ba48a24399822e0e6419084e309421e6c38288230e5e20121d5c9bd0e5e23ea1ccc11706421ecc271416b88b6114c266839907560d7c2fd8b4d02d50eae33384d3098a16241d580050b7213c21d5c0050a7d0e8636b867487330014927437b852a153a1bcc33906f10c8600284af00a10c067fb879282d716c42d6413b9e3605ec748411d859a21a208ac2c7042d02ee25289d4806f4534907400585e20bb409d8669000a0f0c01b80bb08ea1d648f640bb806e04ec1d584e3000a0f0c1778049109212442d38607017624bc05291850e9d00de09d83ab000a138c24887b305e20bbc1e183b9014a02ec08b83c910e245ec4b7402181960102002c005022a008409d801105e20bb400f803702d6047404d80a107b244a20b5c46f0a5e0a0480e4037822a00dc010813b09c6019c25087a50dbe05ac18088d082d712843cd804906421c1410982f105da05ac153865701f90c86283821311ed001608a8037004204ec34b80050952138c03386c108ea138c03384a10f361e9438286df02d6084c180c8ef03ef0a7474c416b91a21cbc4b740058cd20064008801f1fce05ac050800482d7006400882f105da007c1d083990a7a026a08ac13b004204543ad4037822e00da08ac4d3098a1f642c540378276008401b811502d6060616987f282d73ba426284d7023a138c03386030bbe1d5418084d3098a16247df85d71091047633484890956) (ReplayFast.packedGroup 6 0x4ee0cd8040815704b4095817d01563682020c12f026204ec1588040813b04b4095809c8277062c09d84e3822e200209dd1b9001e007427181c90276045c04d413b825a04ac0e3813b02f23b5a271c5731165010614c8117008107e60fc89f312b217744e641f989da250c2eb8952817302e40fc418b89c604ac09684d5098e16240c544f1822e2032276c5d90bc2271a271c12d0256066408b87f88083003c00b801d01360102270c12f02620abc90992010531137e2c282b72425137649c90c512d5117608c83d7842a46e43fc42fd84b643dc7ee42f18e0a3f6420742918d7e40720c3c8eb118e176447941238c5a129a060caad0c2a2ac202ed2a7147e15c452440138026390c0cd82cf1a0206bc156828f1e6e0bcc171823d047204fc7a0812300ba04ac3eb81870da2382411b85a7051e03cc15680c1158e2e743e986190e222e9428c86b3174d08de22e8463083d03063eb80f30182185432d8ac2830f00942dc8e5e818311742319011083e361c5cd85f10741004e0cd82cf035e0ab47f98fe30182061c16782ad05c603040e8823f0cf206bc5e784fd03363f8c0098497046e340417980990522180c2c384c917a21edc21c918e852313f416782ad05c619e432c85870f6e13245e8423783a208fc27e867905fe196c35c402783fe0bc40fc401381820b3c15682e3004e004c0e88d3c80270b3c01380c103363f8c0d78fcf06a208dc01d8fef022e004a013c0c1059e066c7f182ad1fe606bc01381879f9e052c01d8004802742c40098e22804f030416781af055a2f3c0cd8d0105c6074411f84fd004e025c04c857d05e60bf4178851d254a1f942588a2e804f03040e8823f09fa17442b4807f059e161c01380cb023636ec55740c183360b3c7f181af055a3fa40ea8149030e0f5c0608e228327161435c4187855a06bc0ea82cf0336457c2808bcf1fe60e8485d805909d5017602d805d03f106160c281870322063c74a4187830a3c9c0c98e90830b06140c3419b855a0a440008238813b066c3f288948027004c004809c80d3122c192806889b73474082436d836e0db226bc3d11e79134e2d390ba899b059c34f44c58c5a18ac06344bb8c5217a423c84a6869310341a444b7853a163c00f44b385ee0e0a254c7610705129e246869a894b1a9c15a868289131224237869f02ce1a82249c0e30e4d11e62d0859b018d07360e681cf05311196341844d08aa1a7c7f981ee88b70adc88d85f3203a15ec06341678a4a40742b081668857158429380c687471b2c1d1872a881f1cac73a807f0ad20c121dec5c50c9a18d21b8c49106e2166c1de4005800a12da1f9c0051d350f5e0028d2c87ab001465c43c1800a45621dcc005212d0eae0029058874300147154391800a2d4a1bdc0051b9d095e0028256869b00146d54335800a1baa190c00519b50bfe0028d4285fb00145ee42f3800a0d320f7c00503dd048e002812285e300148d542ef800a1be2176c0050f2d0a560029244849f00148f54249800a42aa118c005214108b6002907282d700143424167800a1b22063c00509b9008e002802280671234314869a805300cc0148655046100ce116816702d6031c124824f0a2a0ed40198345256100ce0198cd08493031c0b58167045a0924666833d075236f2124c16b02ce08b414a824919a20cf41d48de2852b05ac0b38cf1067a0ea4719424f9b820d14666422d8462059c0b580c702fa14c40148001052a0a0c14586670cd20a4432a865b0476066c0fc824f045a0bb469784b103ce2d7c5ae8b59169e2d4415292a285db0004148828304760bba116c295051607e40008291050608ec3348db51b1e3744695822d09622d845b68b4f16d20b040f591d6849f0a5414581f9000214c40cd8291050608ec0be86b7049e36d46c78dd1045a2da41e582ec849f00041488283047619a41778df71a5e093c0f38b5f16b216cc8eb42ef800209246d68e7f1a8a08b40f38b4e84df11f41d0416782d614c40638001033e05f40148283052208e45b181890cb64af2063c16b0a6200040d180c704de19b4232845b0cd2059c02c8dd707810bb63348b4f16da10cc5b440c780524af4176816b04de031c2c980290962000414882830cb608ec0b585310cce19a46d382ef16c62dac5b68b692126170c23e849d012a085c3cd8b411fb23f92177c65b0311031e0b585310052196c2588295051607fc6d380a505da00041488283047619a4063818916da2af48fe8b6885db05ac2988001034509be298800104dd091e2598e4882d705ac014865f257908c633392bb0051071632c8f52831300040c48d931b5208bc6a54189a11e08b41188d5082e706140b98db482d700a40008da11bd60614141829119c2068c0c4823b1cba08b45b1824702d6381c2e1834105fa38f20b5c0011b4202545a081c7038a05aa0c4c001034633846d08deb030a06243948e3d05da091c45084df09fa13820c4c0011b4233846f581851c4a0bbc02581891c0e230c6af42ef8312170a176c3410312381a123cdc51bd6091c6c04189800219ac14186670522140c11c865b0c0905ae68987451ca902ae0c481731b8900ae00080ab00563692055c1c7038a345a04ac001052a0a0c0ea874506f500ae0e48d02805333d404a816b1cca02ac0148001005636c2055c0ab1d0d09be0d1901882d7)) (q (ReplayFast.packedGroup 6 0xa14101428384b6448212ec2d71b8508ee8d7919e83a70a145e8400f801e3c620cdc4f52339062626c82ec81ef0f4409e913901ee03d4196801900460c2483e4187891a417c1b684c482630dac1e887a2825f1234262869e825b1234095c2b105a603fe35484cd07f9032625090612511027616986ad0401014e211809c80871d7c24e40358d4e1222018c2b70b0a470200bc25d09aa133c096812f026204ac01a8043055e484c0ea8569004a014c01880ab0b520b7c07f80c90196005a064c1891dea079c7ad4053825e04c433482d3053100c60298845055e00c2029c12f02560abc0ea807f242615a417d4043806a014c02140ab8cce4462029c20f042a46e444b4043806a240c10691b9113900d612e812d025e04ac02980351026010c04b81d504f6453a021c04309aa131c097812b12d60b4409780430ad20094096813100fe074c17d898b0cce0a6415c82d71326032c08c81fd12fa164c3dc4043825604bc90981d91f9e0adc03f809713161cac38687e109b900d60f0825d09aa131c096812f025613ac06482af09de199c407802903aa0cc42c38375072e0ed401a8443015500d6096812b030e010c6c780351b71061e6cc80351bfd014e029825c81730b5c14c405387ae02e410a805305b604c4095818704c60a0c8dc88ad056608ec2fb88b2830f0aec14e828b09be061c0cd888885171354263812f02560a2c03f81d905a3075415b858685170aec6f44283a3723ca2029c12b07ae19bc01882b300a60a7417e425d8056233c8dc8215112907e62e08e6e80631354263812f0256075401892128217086c81740c9859e138200ec4751e45005e00b801d021603220d6c79b0c9d061e22e89e881570abc0b8812d09d60b3c90984e1226a02aa090c2ab04c20b72029c05308ba253c0c38121053a3f5c3a8877f084a104c4a3418792b2254c13182bb030d014e14e805303f206b44ac89531aae1f840e4c6df1d3106b602981f9098e136430581c904ce06b4133829d139a0aec0f441ad81c63bea029c4c709b2182c14e828300a627344ac8ff50e0a1d34871405380a60aec14e812105ba3d2423d842f128d04868dc82611135014e12d829d05163f5c85e8661053a1d2c3a687051fb23f243958d571cea037c06d822900a6043c41340539faa1fc40908873057e11fc12e81070e82014c0f6806d038606b2145c12d02563c6c77c8f4a850711744f4894f217a270a0e4c9f312a642f44e34187853a04ac16e81e90f4237a43a681c921ee061a12ec47f09b5091e14f82670e5a3fb2102d013082507a670082dc83cb03bc6f241c5853a066a0dece6f1cae483a0cdc47f05ba37a43a5875100fe3f543bf8107093e02941e180d28317041c0bec0a501a502e6096812f05aa02e204ec0290279026e16e87cf0c9101060ae801e80570104015827b02f9010604d8661008200ac16782d305a20ae404e88f9118e215c45f82a50436121433987d502e71f8c3a081e50d2102768dc802b059e0b4c04e8933040a22e204ec09b055246e4020802b059e027447f8897043604d412e90012501027610291b900560b44429809d113504ee154857301430f2c3d5409d813600ac24286610572086c89287e70971026e01582d101360b3c42d8857040a46e4429409b80560b3c169809b02e623e204dc02b022e121416984cf09b204ac04d8631101a20f404e88008137045c050880d022e00ac15c8845100244ec04d8826814300ac16788088083028402081171089010601582d30082045c426404180560b3c02080ff822e2022020c041027600ac16782d1025a03fc9078189022e440a0c4c1eb03d23baa07fc4f10cc21f9c01582b9043644942714041808200ac16782d305a2218c447847d10b6223c07f885682770b7c01540ff84360aa41cc40418082110408b88348143174402086b3001e0074015827b0d0611d4050913b059e0b4c15c84e30276257c49989bb13a60a8410d81a701fe0224071870319f61d0209dc4f10542198c09d8915135a069c385413b8542198c095821b0136243c7fa80e301121c0c81e8ed48137086c1508663034e1d043818ff48083174401582cf05a60ae4096812b0136000c02088f9118e23ac45f88e308fa42d40cc88948083026c26c802b05a6133c31882cf00820824492404185a20b4c16785d10006010409d8173841224ca09dc47d0256027410488fe813b1854150825f241606f4795404193da21f448e8041129d026e01582cf05a60b440c3809d238e026c04e856905a60b3c1688173027617644af848523421f9c7ec8e7482770aa40fc8953027627e204ec4d905a6133c31882cf05a2062415481730ae63b3c04e895313f2249410d848507310626104892a82e7220c2ec8862827724940d3866105720a2c14485d904361d1c3f684f3027a276204ec5d90c2a257a04dca0113e62564444892b00830a8424281a7241500ae020809d022e131c33384d5001e007404d85890055027609d84c709b20104333809d0c0a13540c38e8302e6162473685bb048d05ce09d84c709b20104333809d0c0a061c33486b91d05027609d844100820a0c333866909aa131c171858902e602ac856809d116622e4454847d0ae6139494f41738cce00a426c81c50a9205cc1088189113505ce096812b118e225412e81731b2505f6098812b0471) (ReplayFast.packedGroup 6 0x1fd21a7c44b05ca0b9c29a83cb0b820d1a0e4c58f089501ae22585c30cc20724423834f0896170c33081c907c609c423f849d0f361c1413a854f01fa497c4238439134a01fc052879f0ee60b9417380d3084e10ec1e189dd13ea01ac320834687c7112c2e1866103920f8c2b2821311e9159622585c308fe12743cd81c90cc2273c1fc895b0f020bac17283f70ba20f8c2a7823f027e098445a43e38392112c2e18661131a045c423434f822e26320e4c34f084e0722097c48d07c611cc333867f203a17f413d8281025e159435041c98896072413885c28393112c23f849d0f4a1b7c2d8834f0c9a19b4352868b03923a644b941c9889611fc1a7849d0f361e042e182e505d60fe41fb85d10392153c49d8ddd047e10b47e041c9889611fc24e879b0f020bac17283f70c861e7c3b9834f05ce0724216868512c90726225847f093a07243d2468b889612743cd878105ca0bac4e4898507f20fdc10989550ba223b410a823f027e22ba336c44b093a1e9436f865b132a07dc21789fa8c9b196c354866c8b630d3c22582e70b8616c413a8e85234e092c6fc45c98d9a448a2a8c2b704b20c348d785030d011386107892682571244095434f8c9a0d3c345843b13b50d3e22585c308fe1934270865b08960b9c4f085c913b61a942ab83530aa238dc1a7904c8c9b112c23f85c3093a09c43d286df0c9a1a2c74c89768c9b112c23f863b0c9a170c348865b0d5213844f0469188961064173855124ea38da326c44b08fe1934345897704c6153a345c44b08fe1382342c3cb068d1936225865b0b861934336c117109d193623982e50d5219342018e1a8cb7112c17582e90cc611f489f4659821e20a232bc5b50d2101ae225847b00d518c62cd812e8a0f141c4d843f387e645c423c406b88960bac173806b22e917264df894907f33fd407187070f060fe2278c3d12229112e20c86310832195c4bf86590b9227bc17482eb0cc61d0c3f591fb08961c643ba874b003e092c2784659883217244f784850c6318c443f4657822e106441b45c9883217244bf8117106d194617584928c9b0ac435486828c7f0a74077848309b518f61b589088c730fa46654631821e20da11ac21b04be08d2317c2b70c5a12ec127858102962eda305c6251a0e00aa302c32506d60f346c845e5892217920b3c69502cd12a617282e9079212a432745fb8e221f4a1fcc2e505d60fe22f6c3af083d172620c821311ca083c2e488368a5f083c109852e8bcb1b0434f45df841e24b22e4d1f1123d1716107885c8b870bac174847f227d170625087710f3916e62c980bd026116c620d8e368b5b0b64051458f85d20bac330913e8aef11ec17282eb093a14342a7879b0c7e46fa2a7c2eb05d212742a7879904e21dd2102c2051fd9154617282eb05d2386c89f454f85d60ba40218275227d04ae239812a8a83124400b453f892204aa286c2eb05ce45d480b841282bf055c0af44198236106408c881489bb1a9c81444ab8a6a191220cc43f0a9e137429f850d0c7614d425884ab086a1062255c2e505ce03fc7cf8f7d0a3a0c7220cc36b096212bc255843f05ca10648988f8909ea1efa20cc4b1095610fc01484191f82398c20a871b02321f940cf87fa8a1b046428640f7827a03dc05b80208a1b110441f44ed840e242a187c30f061a002492c44dd89da198c17482eb0a8212143ba877909ba1f9c286920e89db10fc276854f8232206a293c9e11292155c4ed44ed878e15042938483085213b2293c4b1087e0b9417582e705d2153c39a87770ede1df41098383041e16e41a385268a9f12bc7274541822604643fa453f8232208229ec2d7006914be48891f111b5149e485881b135247c446944938bba124a28ac88510ea0c44288c2e10fc1143617282e90b5e16d41c145078e5e2382282c29f24cd13c676c8105057e2652276c119105d13962b88e7489c7175c846831089c30bac17380ef08221e2c38c87d2880b186416280ef080905fe7b68ecd02fe3d5226fcca9196e42f462a41f99faa1f8c0fc44dd85d20bac39a44d985561eaa02dc05b0f8913566258c51194a178465943298a8204fc7e7819b065206cc2f6802a899f11f423f8b28802f0b4c1588475002d133692885af0f5513162d7925081ff121c1e78f1c802f005c07f412b802e04aa096c017025904be00b812e830f005c0c340f7802e03da215c017085511e600b84788977005c2624167802e059a22dc01708b50fce00b84ba806b005c01a4077802e01da00cc0170031001600b80048783005c1f943b9802e0f021d5c01707710e8600b83aa8723005c1d0437b802e0e421a6c01706f5095e00b8256866b005c1a64321802e0cd2177c017064107be00b81ee852b005c177424f802e0a52116c017049d05ae00b822c818f005c0b5402b802e031a011c023002f00ac1088016805746e4015889d099a084c44a402b805613360dd801682ef48a43178fab06863b1a0bac1751e9a3cb40bb8eae898f3f340fb448988ea1a1a22ed1d924361a6a1fec0d7009a1b0a1ebc04d00da43fa1cbc3e51ae50c0e2dd867485fb0a7402142ed84ce010a16ac7111faa3f643cc912b0b76127a141c5930261073614d8282800300040e641e5858a0792028c47d00a101960ca806485a30cfc181428b88ea4a2a0adc57d168d0496092815a8407))) (q (q (ReplayFast.packedGroup 6 0x5419745658be607ba24dc49b0ec20e22173c1ef0d3903ce24882d901e6199c1738d7301320f9c19a454f864207fa22dc6a50be6116c88d837b0c4e1a7229ec6a505d114be311837a8a4f16042bd802a82bb05740fb4515853e3d5c933450d854603f2283c12504a513b62c1860289c3103c20c44d98e0a49a20cac1951ccd131615480c687fb04fc7e7404380860ff21ebc04307ad0e8e02183a2897b010c25e44a9808640aa092c0430249001e0218006892b010c369444b80861b0a20cc0430f19104602187a8881f010c36743ff80861b1a1f1c5350c910f3e2c98d3887070efc8da437f854a4aa21a7c7bb0f35095e248825685d71a942f9825685cf11d47f7836b0b0a11a42e38d311e7a0ffc281904f001a0fba12bc69f0c46095a138c74d03ed031e36b91b680d701ac50a80c714f2043417541c9898a1362063c06b02222852035c27114f2031c0e482b700d60b9c29e82eb841e295a174c30708b50b9e77b8271818e01ac1699101039309c423f8aa5155201ac0e48a7905ce083c3a68a5720521aac0fb8aa6839309c423f81c885cf0aac1734271955209c455280c700d6046c53c82bf041e295c17482ab0e223f543828fd90e961b2c39590631cea0b74117807f0ad2457c53442e78e0a3f643e5840f152509c60638aa904e2295c03582e714f20afc16a82e9a04e041a173c27114ae031c15787bb0f910b9602682e1814e0932138c2c9018e06ec41691411faa041c08280a9014e1f24126c7051fb20932063c0c704e229e2063c2e1148601ac0638aa508fe032c2a08a9285c3290c170821314f10b865218aa900d60b845218aa903be2a4c035847f154a11b483683cf0b3615cc17d807f22860c12170c20914ae09d455286af205109d636b878e849b010c15586cb01fa1f2c06b802f22d1027e16686631faa1f8c126874080d701ac52b8aab03f21e64242820f14f2046c24e8aa480d701ac555409ba3423f3474c406b813629a404f8a7904b601aa04dc09f14f2026c138c2131485026e04f8a7901360854516409f813e2aa415882cf05c61ad43598aa524862a9a0e5c7030faa216473a409fa022290c0f0882d013d072608d8aa481971d5c327409f80860a9c3c785730faa1f7c17d8fd50dba021476c8e6f01f6035c1eb409b835e3fa403f8073002629e2039c2cd1bd23b8c91c406b83c20afc10a8213145a290c0d7806b14d20c0c7f4406b890a198c15f829b043634e493384db0b2a1d2c0758fd50e8239bc03985c88087010c04f83e3130a01ac08684e08087112c021847b07c6026c4bb834f085a259204dc44b0b1e10640e481cb013e0f8c03582d90bca183c065829d04c60aec3d085b70135032e0e580ca8087072c1f1844b05d60ba489f866104ea09c44c682630085072e17381c903960b84297882085c30b9c170806b021a3fbc172430380fe37a2172c20f042623020e5c37f060601ac22582e505d20dd41e484a10f361c143bd872f070615a432c82e705c2112c2398e770d0e0adc28388c908f6072a1bfc30300d6043c213882886070d3c17382e1089619442bb830306fe0fde1e4858e86ff01ac0878820860701ac0868fef06fe3fbc035810d0606181427688d286ff245c10388e086070724334847500d61254079836b08d20fa423c857f24aa10b449e42e780d60f8c087881485c3112c170849d0f4a1b7c0fb81c900d6174422582eb05ca0b8424e879b0f020fdc3cc878707c60b9c4b985fd0bde0d3c23c896516aa108c307917512ed0b862e881c907c6112c17282eb08f60b844bb834f12ca108c4b9865107ee24ec3c0834d0f36181425083c912d90b86225847b05c201ac0878829084e1042170c5d105ca0bac1fb82e10f09072603583e30cb607244ca41cb84ce153a04fc3e30cb6027c4ca806b039304341078934813f10bc1f1844b0396183c04f850d12ed027e14e809f1fae096c22581cb0c1e143418181c90c76196c22589dd12921a94293835308ea15a425489b0860701ac181844a839301ac22581c9060711ec1bf41cb80d6112c17582e906aa2d5435285150cc20aac0e587750f321f54181849e83970f8c225847b12ee169c0e5451587c626342d385de8197032c03541cb841e245a04fc7510efe1d34382874b00d6112c17582e705d210ec28a85650d4a027c2d8847b0eea38dc1da81ca8b6301ac3528753013e0b64334863b0cb626fc7fa89490a4e17dc1a982b508ea08fc2b084650296141a2b2c44b082610bc4ee45158e96112c17582e90cc21dd423d842f082301ac1bfc10f105d032e087884680d701ac1f18867053a112c20888790196222c2b2874d0ea21c147ec877f247219d4250807f0ad20f0c1bf886f06d6415421785148acb01ac1f188670aca07dc442456580d6104443c83e310ce196c44892230b89104603583e310ce112c17582e708f6104c2a787990f0e104412591748197109c03583e310ce196c448844b0aca1a9444280cb0b1f12841fcc2e10f49032e035865b112215943528885069e21ac43a83f910ca0ad422583c3079221bc3fa83250c0a0dac0348475251e059c2cd834d01960e3c31c802a8acb01ac43a83f910ca0ad42258565094210b41e5886a8acb01ac1f188670cb622441fc886505ca0bac3cd87a50f021b7c1fb81f70ba2221411e828504010f8e0358111022e) (ReplayFast.packedGroup 6 0x4f6246845c8247473426c40f18b32184203dc59906b101e61e58432800300b4000811121fa0b4c15c807b014a01e4216925f0796283a03cd29d00f101ee21680f1085e00a4231802d00020abc17182d305720a2412c848b00f6368c09f801123d103c6217802d055e000424b82e305120b4c23183db09160ec43de8f39218643c4174924b046216da03cca0908662872000c42d0001006e1e5929c800300a403c8001005a0abc24b82df085e118c2e6801b00b209cc2d68f2f0a4614243db848f0492107a00dc2df0052006c0cc81a106aa1ae409f851f1fde08dc83a4079800201a403c407b8916181c70a813d0786164c10b831c80f301e4000849700f603c432f8523231e1722078c07b00f2411c000849703461edc0a180f11c2a1ae47f78dd7084e465a078c02d05be0abc823848b1b4614a40c1812280f700b416f8079208e000404e848d0d52335c3d680f102ca416c2a5819b0c5201fc213864108fe12743cd870521ee1434537401b891a006a03cc0010916068403c832b0a3a368a03cc1a10cbe0d5200dc1a1013a170a008c1b31bad0006230802d055e0fac00d807b00b207cc6cb863700f240d40088fe90996088c16f800080f70684216846107d6125c1ed865f00f513b680385e303ad0fae216849707b6122c1f5904722721ef479c83bb24960ebc6eb43eb8342197c1f583b089d70f2454d44d38a46149a0bac5df02fe360c0ba43b187b6118c1dd43218ac214742d441d589fa090203cc0790c6e07520eec42d0a9506ce0d98ce2832b0b4c318415b89d6056c0d781951e76097435c4195835e1554876816309da0c82048d0bb09de14a40ca8013035e122c269836b084e1ae40ee84751e761b0c0b08090875f123434a841e84030abc00981af059e080424583af08d20ec42758503216200342e585ec8a0703142458013059e06bc15781d50caa0c8428190d902c648f232ac00d02821a6201dc1af055e00ea326c66708e6429a23bc66908ed18a627a900e8a13006c2d6863700f2132c7f4914880f7122c231807b00b214241f58bdb06a901ee23185ad00f614a41f545cd801205042d681a30a4606622e1cd9b06a9111e09f85c281e3123416f82af034606843db81430f5a111c0b2823701e1118e82384628b933fbc35c45ada06a0d52231d2c506ab06841aa819887d706840cc84fb22ad09261f58249040100ee805803b03ad03c6078841e82f31abc0c78178832b19ac32c880e8307118c078417f82fe065475781831e99142602c81a08a0706bc15791cf201513b686c802a88c3044401643f38e1e39d2186cfb503b10bbe823921523b2486c798417982f23a72174d24b0b510a660bc8ea28477076c28081d4840311842e682988247195420f40f187d21734688802a8147080414280330c52028a05fc5a10245028e2f983f305d102661e4843280cb125c69340558c8a092c32540478b420d3431c84790a4e1422016c047005a125c02a8427023e10bc35f825901b2123c159809901460a143268239065a05241774061946228ac1c18a32808f125c08f8055005a109c21780be805b109c0164045861a140c11d402d892e17242178497023e040402a8409085a1ebc8fc80451d8e3dac77f8f151f0a011c01680d701e21c04374806500c23eac0b88552808b047c36086bf245e036419a814919fe01142ff834d0cf2159c25d8b54888f1a5433f40c3888e127205fc5ad013302fc06182b301b2008c0a4809919fe08e43e0821f0b0a13b2342c475078119fe0ad84ba8cdb0dec0c3460988961bba2a8c403245914565828ff515e5143e63d8ff518850d5627d854a807700ec858417794ce05da191c79b0f4a1b7c28a431d8c122a8a02ac42700a905de3368a9e80ab10b424b811f063a10bc02a82590a1e05dc3cd830b879612820bbc7051fb21a2c33f8aa11fea29ba02ac10d020210bc18e84970f5e0f6c02a84a10656106c3cd83551fb23bfc18583230d0a15447c2817707ea2d347d846c9a17a2aca18ec497023e125c21786c10052122c36481dd06391b2621787af09421e6c3d287050dbe1b2436686cf9fea2982366cff503ee29b2364ca7703ee2a7a304ca71217a2ada287ca8514c642f45464323954610cc52a430b94a210cc54741dd81320dac15b85851fde11d4806880306160774304829320ed0c761b5848b0d8248bc23a86c30669015621683db085e102478a8f9b00aa3bfc76380d701e21c043b4832321ba142c28783371f560c747c242ef85de0242363c65901320ea41da839d02b60c2c01546c381ea387a320ca0b142642f450d40918c82024401146b79f82479c0ee40b98cd206bc05c46b5857e427a33fc67f14ce355a342c6c10b223ec453386848d5f3aa40bd8f448d3b3ce420f431195ce2bbc1888aec8d33088c265816c8d230b043cc8d0b0f491a2e53b8a7f23ee2982342cab30cff29b48fb8a9e8cdb2acc2f08a6c8cb739bc54046598b0615f401546418c82008a0cac19502fd19462fb8fee8c9b33ac8bc83e9083d0fee2eb83fa8c873b0c16887a71eed190612490de8c7704fc9134627841e2bb2311c29b21c5180e6378c6723ee30da2fec1af03a9177e8ec921b00cd172621683da8b8f0f1424c45c587922a5a2e1c0451bc1170609f8fe903b219e466745b78a3a06822d8c51d03f9015e15b80568aef)) (q (ReplayFast.packedGroup 6 0x17c0518c8502be02fc0978c75046a06c461e415f80be028c642842718ea08d461e8ddb00be47c40a2c655180d017e5e3868b0e5e08242ba8709180e1df42d3818318be0f1c1c3838906c60bdc012864d18e900b602b82bb005a017c0a28c55085e32d41318de900fe04e41834145885e32d411a84271951017e051805f017e057c0a241b19b960a1c34d862b0976149c833415fa13233cc6e581dd0f6d051615d91f1014602fc09781451bd201fc0d8813d0406372c0af82878b360d3423c84bb0c71057e05f848b02be1a6a101cbfd1b0a2da20d8c13923e2197a0a2c10f044a0ef2097c2b7025e15ec1dc405fa3e2017c0a28165842a19aa0b0c1b123fd057e315862f0a4e35d20a2d1f1041e376c5fe405fa3e2188c3a687051fea109c1078c1e805b015c0af81ff0576106c352848b04262fac5dd826303ee036415a8de90e9601fc39e8629005a1684316832b0d460a14143814523fe008c05b816500bd00b6352802d0b4e43cc1a68639047e051c23c402d80fe0ad406c86a517d6098c15d848b005a1a8c307820f175a02f4912816106e6080c29ec145004500b615a8285050e08f433c802c88371a9411290990c1a2fac11a8bde877b083c6158aeb183e2ff41338ff50e6247720ffc21317dd022631885ec80af043c0448057161231f46449029180e08245e382e9190a079412a8c750f2230f202bc10f03fe0ef402b82e9166e32a4657916f18aa17dc6f88307842a2e8a174c5f3056e0c1c174853d050a15b4833841b0d0115b6227857b0a4e19f418e85ce8abf0ffc37288d6877b157c65790290779157e087855f2052043c1078c2b0cf62baa0ffc1ff17ca32bc1049029184907fe2b68b3703fe2fba2b6d029041e2eb40ff8aea8abf32d433d8b36877b083c612415f84262fbc81485ec8113043c04486a519122cdc657821317de0d5412d826118aa376c5d14089821e1afc04491f1077a2c246428c7d180e03bc30c87d304aa1c4c61e873f1bb6057c5bb43bd81120adc35f91f105760ef46f49099088e33ca1dec10f0b810d961b285970ada06ac2af4089821e02245848bc718fa07fe886872e81131afc08780890c221d8c2d380bd05ae0aec6f4909919e60ad491281ff02c60a341de823c81131a2c33f808917d51a2e0448bc68cff022456b8be50cf7098c1aa466b841e2d6232fc20f17f919561068b768c830f7c24945c1810e0a74107807f1856246c5758c250c82099c1358bfd0b822d62320c483057e499c139874b01d23f541eb89568c7f049c09487408c6f08445bb46118c2218c61048213180d18a610a8b488c232f1c2f6c20f17590fee1ef83fa8bc70f7c8f291b68a2f0b0428b91d08b7f14d42df45df8b3200da01ac2b500691476872850487fb14743e9404f809e0ff208ec485057e185413186e723f602943f487ed03fa1cfc36f8155023a094a2e6c2630f410c0618091e28b970a8c90545c984b60d520aec61502b90c9e1c883268b870adc2c084f70d0d0c360c986ca83ab0acc09f8fe91a9a0c3414681d48b6f035c1d145ad8bb2099c0f445a99db2159e0c98e6e8acb1f4c38784e48ac303a41eb4555853e343c3b5453985760bf2296c47d0e061c1438687e30f361f849079009093d14a63978bbe8a3b1c5c3f586928a13084c5644503a5522f2a14cc2b30cd21a942fb83530be615ec14c427f851a09fc11e44fd8bee37c2277cfd9053e34520e5c3dd227d06fe3978a3a831b184c0c6409f83960a7c687809f037e39d2116c22d1d31136e1e58c5889b31acc296448f8a1a119685f80df01b60f5a231c44b0dc51186058845d816a008a218c27b0f75060e05e818282bf09940af43bf877e1e3a215c3250761106e2f4802a87d714d40f585be87631f8c24592350a36117c702439787962c421aac2c50c7d00ee878803a863b1a942b242eb856647d2174c49105d50b7e33583968573000403542998d4a11920f4c29d03d109ce15f84da82430aec09042498796324a11bc3cb192108c615e82c1057e2bc2116cfcd2319088e0008a3e8403122c34e41f3856a093c34141b38e5e2f320cac0870327035c1eb418fa042001a0c1c3d31a6d028e35280a282eb083455f415b82ae14e47a740c58a6a0bdc1a540b9849e1a02055c22d1fd1024623e843080ef2a6c2cc8a528077430c215402d8ace093a000c02d055e000416782e3007602e40168001002606bc157849709160dac21786b90326024433384751e7603143618076807700b405c80010026044424b842f0d7200ec213815b02e900ee33382cf035e00ec2b4867b004a0804055415b800200b485d859306b201ea05cc02d013a000400984970172024404e82cf055e169c0ad40b9805a00043548497091a004c0d782af2046169c3b1803b0c5615a401280b904464354216823b07b6161c20d8fc482ff1e6c091cfd9024505d655a8aa3046a29c203dd24314310006213800080c30aac954400180020bbc0ba8061005a0444000842f00f610b42a9817e82f7060c7a6817b1d5d060e0c7829882eb018401682d3091a1a840ca802d05a60274088800102ea28c45158183046a372c511406180020bbc2168001005a0444217806100f6154c6e3407b944228d403d8a0480c310b40304183946228cc5158a05055611fc0634061805a1aa421780010aa6371c51383cb00c1) (q (ReplayFast.packedGroup 6 0xe7c52d8387000201ac1d9c3f908250a4623a858505210e86309838c873f0e7c1c382b9041e2934328829914a60aec52f83c90c420d6a1cfc39f041e29321cfc38705720acc1c4812325050e261078a5c870f0b6c7b8437389e62a8a14cc2d905310db68b582df0cb1016602c83ba82cb372c09f82b7203a1a041a883b3089a11542f88d110d421a7c292802a828b05940a240a3817a0e440fe402d81460c7408b802c8653010c8b3431d812e161423a84d6861b02c492441958d8600620b3c485241502d65de84d10b15028e08781950146045c5e340a38146065419440a3861a065418e81170c6e045c01681950146045c0168475032a321405a8c890d7e0a442bc81f30c2a058c37381a1014a16c205ac117056a199c16b818718fa079463a86010486144c0b3828d051e02c405a83d4861b0654194830d063a045c0ca802d014709f40518c88861b06541868329822e2c22186c117032a30f41868c84863b045c0ca8209180d0c3611a825518ea109c63e430984ca477a0cac10f04260bfc0ca8bd9053a2b5c1018bef090a35ec5f285b91a72098c2178bea85ff084c2f642f386120e6a148c2b525220a4201dc36b00750ba606b82e781c20f5a141c0a505050a1e242909480771b0c24583d10262181c01d832d05d1061e0c385790afe19b425d85f10c71061e23a925507da1a142ff85a3030d00fe15a848d08ea199c1b583d105161b0c05980b70032008c79e839b071e15e401f82870976129c351867923b50a2e24684750cce0dac1e891150c0e1b0c1b8832d00320e7c1c7847909760fa459f847682cf0b5c15a85131c4e0a2c23a86670b3a168c0b3837b077205ac1f290850d2e1224203828f02d1080e24880bd040509f616b86a520d20b9c1d0827d05e60dec1b6802a85e71a942f4906485cf13242d182e685d3006479e42718afe1a12101c5a709e1065616d8375005904be1e384b2823b0a14146821f004d015e0878afa805b00b402b810f1639015e0168c6b00ae328c242829d041e306c1098bd91af632740978d390b2610bc08e8c9e825f096c1308c4903062e2a02bc02d00ae31ac8f8820f1835015e0168c6b04262f62016c195005a043c584402d805a015c0ca8c8705561f2c09787d4836302dc0114195805a0b0402b810f032a2cd42b882e90f420bec03f8215158204e48224195805a015c0ca81e1036204a473887d50ed608545d041b1836206bc0f0812904061f9c388851b04963b62101c29d0e0a3f6407e876b00fe3fa48a5403385d600ca0d8c2130aaa2fb20cac02d00ae1214160820f185a246c2b8876b05f61f543ef80871faa1b7476c830d020d015e016810f00ae2c240ca80a3021e2c240d88b77190a14dc13286150a361fa436c86488363080c0d880a39af6028a0d8cc851af631f40c181b11879080e5e3868b24fe1c0c097cfd50fc604bc8f18c84832b015c0168c0704122f1c0a28c07021e2c2490887e70e0a065410184fd1879080e7fa81ed887631d20cac10f161212141668c0724221fac38b8107014a1fa439f82b70d121afc6428d7b18fa065484c91e90f6e372c6f890470a46152c83c83d30401065660385990d12065461e91e9027e00447ba41958c2a172c10d812783da094a02bc02d00ae05940878127042a2b02093c127042a35ec8704129853a0b04331801f0e9a02b4138412783c20b043318cf3025209c204dd239032a3f2202bc02d0136080c15b810f0cce015c27e812715f6188c12d874b096e1f8c07184f3164a1094595412789fa07846bd8127085e313a093c29d0582198c311825b04361d34138812704f109c6242829d0582007c6f48273096e1d2c04380d71faa07361eb8106830703640194057835e0b0408786890cc61afc09480571666060c30a81f71bd21d2c03f87e31fd21a3457d8593039a02f46a94129853a049c09489e504f209c202bc0bd03c20bcc02b9099050a47ba179c485053a0b046f48eed096e0654139415582aa47a2101c10f05d2080c1098d7b085e2f92101c10f04060ba61098ad684070a74242821317d6047413183ce813700b404d810f041e2bac6bd90d08137043c04d81d7841e2baa04dc485041e30ac14e809a828715140a181a280bf1a9402f414b856e06bc0eb8ff105ae19a4680814b05e6168c2ce82ff08aa0f020ffc6a505d107761308ac083ab0ca43db418384c62cca019c1af0065057e17b8f4e80970d1c025813d87fe1fba055c2b7053217dc142823c80bf0b5c22d844d243a1a7c2ce831c80af06bc84c8cf31a0200ce31d80aa805b043c016805700be00cc6444089855617847fa8ffb0ced00ce0af810f1612060c63e80bf190e04f40448033187a166c305413d990e15c417d807f02be043c58491f1180e060c63e80bf190a06c461e81d5027a2ddc29b81571eaa44cc7ac41b1846a109c63a41838aca321a0afcc870556043c58486c10f961f547ea812f8fa6028e2178c7c81130aac3e587d51faa1f4c63e90bd084a31d202fc10f005a015c02f8cb722c615c43d082fb042a01fc5d1813904b6315202fc2bb23e2017c1078c2d185615c42e6405f885e47c4087820f185a309448d8aeb0ae21dac17d8483057e1f540438fd512ae1584082405780ae321c0ef8bc680af331404481ff096a084c5f68ad717ca44ac38787d2805b015c245802d1912) (ReplayFast.packedGroup 6 0x10bc0084297812e05841b583d10262436c6c8802306561b1a0bac5730552177a0b2c13902e902e615a90670171004609183d506b20044107897502ca0a2e640815b859211fc8d3925f093a0134053879b1fb2056a0b2c2c908fe497c05280f119060a2c63480cb178a05941068b74851712441e89115069a3fbc022c20917890046091835907aa00441078044838711fc8d381c324bd079e63680611915057e029829701ed011609182c908fe469c92f849d014a029c3cd8fd903ce10b4213804518da13946454045809a11fc24e879b02be039c24e879b0e0a01144b883a318f1011629a84c9093a1e7c3b9879b1fb21c1424b86c1236a262463780cb01f20bdc0628bcb027a01140b8824d8aa63e220f3c3d108aa036400c80d282bf3f64631896302b71e3c1264011802200fe10781228077122c3338475051600ea008c12306b20f5401f8123084e11fc24e80f10f361c142168011191a31dc8de8c6d18c2059402282f705de154c0ad8b788023109c164925f234e10b4264847f093a1e7c3b9879b0e0a029c02680f1092e083410481eb03ce004463d8b7302ca2f0a008c427056a057c35f8c71036631945bd804505ee04fc8f480111f1d057e21384d301f212cc0b2804505de154c5b7853502bd12ce25988cd018a039c09e40f9810e038407c44d3978205945b844c98792136a259c52918b100fe23a86670592497c052848b007e00ea1acc29902460d6423bc20f160d0d6614c812306b2083c5858b0d084e2c141c183cb085a2c021acc123041e0a6409180f1161e0d640b2817488ab122c1e89218873f083c1acc2091599070e1d287050e1a1e6c3f0849f02ff16ec73a41238246045c0238bf705322b7c15f88fd053a05fc209917b234e1e6c074870501fa115407d417f808e2fdc14c8adf11fa05fc5fc842717f505fe23f847682472934023c01d0532011c091811702fe000415c8359082505fe1cf817f022e0ab40e18a36877b0f24529439f822e0e7c23f8a5d146e0f3c0658a52873f2bbc5648af1079e11f40658ae48247011c00e81218d5a16aa01bc5b50b7600da023c01d02460a6402383bd09660e7c15f847f085e46b414f92a91e923064090809702722d5a1cfc39f057112ce1de89010376116e162847f093a469c92f879b01d61c14126806d0e55106e68c874c877b10bc5748311877a104a023c12305320c440234123803a0a64091841b08b6302a23bc49d07cb0afc23f87990f363f5438283e488b70a6457782bf003a10bc8d68c28884b18241f0441b815619442fb841b084a10bc22d847f08ee193c2098c1888ef0a7434843e59f8e041c1f28fc888b708546f88b5e884b11fc3288c010c9e1e647ea842f2329106e2fb8ae1042a37c455d412385320074023812308490f9617492388247048c1cf842f07c9105e348864e873f0afc8d6412388fe0a443788c0d085e4992023c50915c100760238117003a011c1cf82b908261e6c156812283870aa423f8661093a1e6c3828fd90a3203f433a821903860b1413c439f85320074023817f08fe09d451b417f822e2822023c01d0532011c1cf8c0904262ebc159847f02fe12721d2c04d0b6e03ea1cfc299003a011c23f849d0f361c147ec831109de19bc24b86c1055603f48da807f180604e421c8b510aa614dc1328f6c862311fc24e879b1fb21e3c382866f083622f414f917b017603f4026806d0499011e5708aed008e098c15d82fd08f6026e2138ae8808f19bc5768ae10a220c4200ec299008e045c04d8a5d022e007423f849d06b31e647ea91c4803b199c23f8497093a1e647ea8181073e30cc1ac82cd071a39bc76c8593014a0ec41929047182639c412883cb1e8a36cc20b83a5022e00721cfc117073d026e5778aed0302490c57840478532011c04d847f0782127405d87a50dbe03bc0fb8c2687cb084c5d543c1875a3012141c3c907c9026e5708ae908261e6c3829239042a01fc55d81390a11011e14c845b008e30c41e08c0a808f0a0c23f849d0f361c143cc8fd5008e248c6048c1d22f6026c7e34047808e11fc24e87a50dbe07dc9218c0c852330040658ba88507125c02382911ee20a0c23b83c188fe0fe424e4283981a0b34141404788fe12743cd8705008e302415f821305fa48e45d7826100fe0f02023c47f093a1e9436f81f7008d05966ed8df123d21edc0b285f109a5011e21384b308fe12743ce86d90f3e1dcc6018c01058a0f24065925f234e2ea4052842d008a2ffc29a82f7068e0c5c023824b04ca19145a882018ba237c2023c48d056a192c32485d10c1e080420f8f31089e16840238e7b0d0d12ce01f80011ee111de1098bae88b72b845768aef08b60fdc572445b95c2125c22d82910a11116e01f8a0888ab00bc1eb441b98161b5c20d44259816084c5d8441b8f1e2ea21f2c0ef02a10a0e1ac828324bd0e1e1e58ae28533043c14c83870222293a1e7c47509b10a660878299070e04445304335874230fa14cc10f02220f941c383cf08360a64175c41300d50a6614c841b00d6186466b82d90f3a1b64175820d14490bae09f82eb047e0cd42e892211fb50a6653e8299083601ac23d849d0f36346453f441b80020f960888f70879f043c1e743d585723dc21e7c111070e03c45404387821e0e1a1e0c13916b50ef668c879a873f490c52f4387841e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc0e9847f01960a5408b8c7b18ce09c405e8d7b18e618941c88130852b29dc1e78a9083a711fc0f0849d0f321e6c7ea870524fe495c04281d3022e31ec4b885a883a72a8c9218a9e837f019c0c281bf054e11fc24e879b0e0a49fc92b872f010a037423f849d0f323f543cd81e103a6045c13e8663059a02b403d427d88fe12743cc8fd50fa610bc64141d383a60f3c540881100f5074e54d881f00f506fe23f849d0f361c1492b80dd24fe02143cc8fd5030a07840df81d3022e32344c1807a83a72ad441d807a837f06140df811703c211fc24e879b0e0a495c06e927f010a1e643f182c5231a497c8d3899107ad06fe0f0847f093a1e6c382925701ba49fc04287990fc60b148c6925f234e212c1eb41858426019c0c281be83930b5c35285f70aae0d4c660844d0d4246641bd41bf837e045c23f849d0f361c143978c67030e0eb463941bf829e29da0c2c0671a9211fc24e87991faa019c0c28117037e07240e6c7d318fd0726162811703ca1e647ea847f020a041c3cd870524ae037493f808503c225d41eb41bf8f361c1492b80dd24fe021439787991faa061408b847f03c2061c4b482c5039a04120c2c47f202a0b5c39781850d4a17dc2ab827d06a6330411f844d14ea140414a4185829e06fc53e818703ca01aa0a7c6a90965019e033814f021a281c08b8acd15b6061456e847d0582072491f8656830b0434503811715b6125c0c2847b096a2b520c2c10d0556281c954820315a1053e0a781e1044a0974033814f03a60aac23f81e1093a1e643cd8fd50e0a03ec07e802f030a045c5e688cd178609be06e807a83a7053c0f0822503a6097615f82ab0cc211fc24e917b234e1e6c38280ad07ca0e920e9c14f055611fc0338185022e140c1018bc0830b1ffc22d414f80ce29245f181171796053c5fa88f103c20f94273414f80ce053c23f849d0f323f543e9842f17cd053e033814f1491019e1538067021a06140ef81d3022e084c0fdcb030ae609bc1018b0e83a7077c1538a110f1e15cc3ef826f0efe2874209830b0b4e01ac3028a0e830b019c086818482f327fc33180ac80cf064423f849d0f361c140f0927f24ae02140bc8aa1108603740334179822e05e423f849d0f361c1492b80dd022e49fc04287991faa07840e98213191e262403d41d388fe12743cd87050e5e084c08b820318dd064623f8274830b286c08b8213161905e61098c7882db0e9476c414f822e0f52022c47f093a1e6c33082ab018e02b4022407b9db20f5c7374067858a469c032c3d724bd0186213806a801f01840868497023e0b3c0328427070639dc30084730872144c201863300d608fc13f84070aa60a3c10f850108ae117c1c8800f20860edc1e184a10f321e7c7ea87e30ee613640c887d3141d019624b810d023e019403385310aa6396c1af835706ba10b46ce908300c206040869277059e0ad40bc81fb051a09fc70885d1228a171424e879d0db209943254067892e019c2228061021a047c03281811b8e4064937849d0f32119c1d8807a80cf0434032842d030a01ac1e183cd09421e643cd8fd50e0a1f4c8e54065821a019493e849d0f321f8c1b78a30801f0ad40e9814f1c5e003a032c497021a047c7788061821a125c3e18065059e018435c82e280c301941678497021a1f0c0338427087201ac2a980610da2371c80c825d084e01ac23d84030872125c11e8e111c5e174472384010aa20f6c3d7864309f9018623d849d0f321e6c7ea8fd900c1019e0868065092e0b3c3e1834902da019c26d85a703a5136e8bc87628693396c2a68d9d0996136c675416d821a01ac23d849d0f323f543cd8fd900c2125c3e18dc702da0976146825c82db053c0b6823c80c31f4c0304191a4ba19740c88ecb06923a3a0b6d193001205b2201c4031a9d06ce0d98c708a53104c1ef8f04837f06fc53a44c1968607dc5a5436fa31a28d20fec3cb151906d623d9277040601aa058c3cb093d023e1d381fc80fb06d4058836f011e01f2033c5a30c5a019a138c4bf098209c2030c061157114967dd879a86a71a941a945119f723e7c2068f1689fb4a4c54644f19e2a10347cd44d38e0a134a277c28d2365136e146821f06f607ea26cc4f31469134e395927f149106166e3818520321c7c1b044b3855a3cfa233c211149511660d782b322250f5624b846685e711c41b580b7016600641798022874719a4248845887071aa43c842a98a92068a111c3cb18c501a60088017022e01aa00bc1230022005c1118069022e0002034c117013201a2111c017044611fc0088181022e00040d6c1ad06ea01743828fd90e5e39d452442238022048c14c81170002082450340178022045c09180170412088a0e1c3a50209005e00881c30246005c00080f100d308245254017824602742468017084e0e0c15482ab00020b2423f9237018e041c52380a5027601a454543838002082452442a98592209402241c38022048c14c81c3022e0aa21accb3d00f22c62154c09d051703c450e41c3822e03c45088a1d091a005c2168a1b084e28645098a0f07960e0a055c66901ed01863c78ac4808b0aac0e14011855200440918299008a11dc055820f08fe31a40308c808157083c63483c9041210cc5e280ab19050116154801102460a6423b820f12ea0a2c3288044869b31c40308c8e8553) (ReplayFast.packedGroup 6 0x2b72115c4a10f4a1b7c3cd870508e2072c007820307a209fc14d8fc9247201fc87c86fd02de08ac21b821315b90a2e566820915c10a0e1048c02845f0824091406388c6018a067c39f0a1100ee067803b0396003c098847f093a1e6c382822f17863fd45d9422f8e5e495c63380e3186d04c656681b71605033e067847f057e45ec24e91a70f4a1b7c311849d0f361c1400782131f9248e45dc88c5041e0ba2067c03b039609fc11784a104260f24568403b8262033c0e5800f092e09e423f849d0f361c147ec828b1fea14345e1807f0f1e31e423a828300750a2e23f849d0f363f64382800f092e2ecc3c7927f188201fc23a8203007712441e88607075600ec93a90f88507080c067427995e62c1485e80c3161a0eac5854131826209e415f847f06ea45ec24e91a70f3601343828fc924723fd406f80db00da084c46f842484f304c40e5822f0826128413c8b23079610b458942799fea1c143a68622836b06d4574422f8f361c147fa821315a504c609882bf08fe0dd4007917b093a469c3cd804d0e0a3f2491c80d7005e01b410988c5084904c60e5827e819f08bc0e5800f019e04c4918849d0f321e6c7ea87050a1e09e433182cd054642fc286863f005e036c138c0f100f504c61e1813108fe09c424e4131839604c416085b523ad04c659480c307962cec2218b1a819f003c0e5822f0786033c5798c43059a475c1e58593186a04c422183351875033e0e5827f08fe033c24e427f801e081a13ccff5160908be1e8822f094209c63cd823d8e0a034c03f850c845f12843cd87050f321f8c7ea81cb001e08bc5798c43176624dc76c921124ae49fc0428566845f1284067c79b0e0a033c91c420784262b2a0fdc3e3045e19120efca9b0196292a0e5c111021e072a0e9c25f0c320f8a061cff50e0a1e6c0618492839704347b841a989e63f34311414794de1e3c51c40f587a20bcc013c0f507ce0e8a007c225001e009c0ef8299028d011e1078b04804f045c156802721d2077c112800f05320a2c0234147873e011a013c027044a003c14c814703be01a402384130f363f6410381a90f1e2c320d4c117044a003c14c814703be01a413f8027844a003c14c814703be01a40238adb15b2104c3cd8fd91cea418c27485d10ba607ec0ef8147044a003c14c8adb00d22b64209879b1fb239d42b482ab0e0a03f403f80470f321f8c6bc8add0f3e1dcc3308855004e11ec156823d04320a3c1618279035206ac2728ad108e210e47358acf05ea0f2c29a8347063210641d187330395051e11281df001e0a64023839f044a003c14c81df004e01a423d849d0f321f8c279838303a5009e112800f0532051c0238027073d07ee1078acc828f051c112800f0412011a013c117004d061e0d9847522a9051e0138225001e01a40238409022e083c0a34027844a003c034847b0532009c0ef8187054e286450980c71435077e112800f00d2019c0234027844a003c0348299008e019c07884130f361c1450e8027141a15048e54187844a003c14c8a0680cf0b248d6400f80ce10ec0868067030e003c213821315aa45fc23d8538804f0ecc50c400f830e019c086800f022e2b341538027161a077c0fd4027822e0a5424b8427160e1864209879d004e10e436c918307c62c02007c283030e0434007806b04e209fe2098a1b1d261e6a138c187021a281a0c3c0670876061a121c7d50fbe3f5436e827083931c141214187856a07240c38117042611fc13f849c856b061c08b80670506051c23f849d0f361c143cc8fd508fe0fc411282a701fa03ec0428081058a041c082804d01ae039437d844b01de25d213fc7a50dbe08542604271820a090e7ea8661020e18fc1d241c9844a019c0c3811703c2125c14180270392084c23f849d0f4a1b7c12e8270839311fc0a3849d0f3607247ec878f043b03bc6404147875a2f12013c1170c021e4473b8513048608fc13f86bf050a087c10e814706f6009c186845c8507109c033427183ee2fc20e4c47f0f323f541628104830f061c033842705d5061e3cc8fd500ce109c3e9806a801f019c300800f0486144c11f827f050a087c10e81470722153a0c2cb3d09e62cba0b1cbc105062f120a7c78f191d019e0b1810d030a09c456e806703922b640a78acd030e0ecc56a4187821a061c1fb8ad084e306140b18271021a0b1c1c68621085e2b52138c10d030a058c9218ad882c711fc0c28067093a1e647ea81630bee072430e827f050a34a43e9842f17d1058e23f849d02c606140f087a50dbe07dc5f088e907c906fe9308bcc82c7019c0c2847f093a1e640df827124f2019c0c281bf08fe12743cc8117059e003c0b18a4a84e32f245f98117059e058c00741bf830a019c0a78bc3179206fc0f28bc4837f019c0c3818517820f2416291a708fe12743cc8fd5020e1e6c3828bc30f3a1b643cf87730ef61d8c30780e7009a03e446681bf085a2efa0dfc535018a0bdc32482650abe0d9c0418384830b084c0df818500ce0724086842f24ee12741388799079e1f8c58784f3160d09c60db8b03022e28420dfc21300ce061408681bf04e2490c14acb0b022e2862138c10d161e074e08b8a1c837f04340a781b71606080c50641b7879212b2056c79b015a0f920c2c2130309058e3f18fd51a5206f40db8163049e09fa0c2c18500ce)) (q (ReplayFast.packedGroup 6 0x32c0fe85351532127c18684710f361e7c06f80db09a61dcc03f8081025605c402582f5245a3eb40a6412b863209a40588211146502c6005801b08e614fc00d822f06320ac40db80b11e7e0ba2058c22f08fe0c64058849d0f361c1493f808100fe1e7c3b9800f0036002c09a812b054e0c3406d80df02e20f2c29a81b703be212c02582f505410ba61048a5e8097012c1a542a1801611cc9168679029b101c81283dd080a01aa058cab500f202c209ac00b08e6006c158822f0632003c0a6812b0a7e154c1178319026902c623f80b1156904d61508135036e28d2150c211146104ae095832884d310ec005413b845e11fc09d4135826a14ec1348f26845f002c21c822f0632072c507831903960f2c1df8a1a845f08bc00d812b001508be18c81cb141e0ba4150822e85d3072c00d800b0632283c1e5913b143212843cc87e3231a2872150c47d143909d6213849d094211ec1e58b1483a70d64577409d879611ec3e681d28017002c04e8319148109c623f849d0f323f541384189801e28e2063cff708a50276005809d018e0606151812c818f006c0078117147102760e5800b0632281a005c00b0632072c04e8a1308fe09d4550409d8036002c18c81cb142611fc0658a9108ea06dc29f8aa28017031c007800b013a11fc18c818914de131453640c786320274150801b0396003c19485410301027600583190396003c174400b8886002c04e83190396003c153833508fe04b453680c714dd0cd60c48a0a80170c64005800f0396283c53182a1854e04b6071830c8017006c04e83190396003c24b82a1066a0b4c354812d091a11d434f83db0f5e002c3078edf1f96468c23f84990f3a1b640c085dd09550cd693782e9093a1e6c3828ff506510ba650580c314310a8624b8444845f04ec50d418194160ba4532409d8632072c04e82a10302038c85e830d1435051e0a384128303006c04e81cb085e060493b849d028f43343cd409d8632006c0e5800f045e051c04e8a0b065306dc5384147801e01ac209879b1fb2051a117c01b05621acc17182cf045d0c6608b801a861b11fc292849c85d72cec2798b2c85d311fc06542b588f611fc58342918792126a145c3ad19050a0e1e284a0845711ec17641bf857a2bba0d9c439147903d62b18412819f0eb461d404d98f2030c645403b98f6030c646401b8076072c067801b045602f4145847f014a4614148401b81ea033c01d81cb05060ad423f801b147629fc09d81b280370ad40e5803b019e03d41418471014a02f421c82f3004e109c0df82c70036013215ac1cb0076033c07a8283159a2c343c787df08721dfc1858b008507003c13c828317662f2c85e8bc28507029414180bd14fe298485e8a76850711fc15a82831fea42f43818c0b1faa341215ac47f024648dc682427995e62c1485e8b0c81eb033c01d81cb04f20ad45668a3b08ea03d417442b584f2109c23a80cf0076003c17583ab056a009c1798a6100d6095453e42f387a20bca15ac03b019e072c15a42eb8076033c0e582b505d206dc54042e9814a02f4163925e856b283405e828a84f3033c01d80a50396003c13c8acd17662f0c7fa80c30e062f247ea83ab1cde2f3213cc0cf007602940e5800f056a09e45068a770d9e030c3818a7d1faa0eac32d4279801e072c01d80cf014a02f4174827908fe40548c2829485d348c414582c7020e1c44382820905290b1e16682c918190ad653080bd045d0a560918ff51805033e0e58497023e00ec052917b0076072c05e80ce84ff2bfc2298122845728ec506847f019629d20d9c43914e500ee0e584970076047a0c4c0c30d91061e1668c6d0742081a0b1d18b03d6494201dc03b02c502ae1f5853507020d1c2068319097a1912026cbff18ca05d4631403b86ea06cc055804d007611fc24e879b0e0a003c4668bb31752143485f82c9005e497c8d3814f814e0ca201dc0ab08fe12743cd8705007611c493f807f029e0f4426b838f09220dc488a81890b11053e05581b7007611fc24e879b0e0a49fc03f84391fb20134007814f030e0f4437e822a836f11fc24e80f104fd02c613f80b0836706cc0b1c0ab009a00ec0db842702c506de23f849d0f323f540db87d3040f109c63441b3840602ac23f849d0f361c143cc8fd503c20134007820703663b64737827f119a123c5d9427f8f323f5476c879b0e0a0a9c92b927f010a09fa103c03b009a02ac23f849d0f361c143cc81e1001e0a541038bb2852b0f44238879b0e0a1e647ea81e1001e0a9c92b927f005e01fc31e90f90dfa08ac76c827f81ae04c2115cc6507962362103c2a30a1a42fc06f80db179a04c67ea8663059a18fc03d40ab83960134566803b026211c41038ae101e22c3c24883d101564454583859308261e6c3cf87050db649fc03f863d09ae10ec580856916160f2c2df42078406072c5669231093a1e6c382927f00fe063e1e880d2831311e40c482de809b013401d827f001e072c103821315a20f2425080bb8f4a1b7c311404d807608ac14a837507e211fc8bd80bb093a01343cd87050426063c7e49239041e037c06d806d117a109214ac22b0396033a115c03b045609fe1f8847f093a1e9436f879b0e0a0afc8d3917b0426188c0c7c04d001e23147e49239005e035c072806d031d08ae01d822b0396084c2da820324a6) (q (ReplayFast.packedGroup 6 0x3fb40264187830e319a0c6cc050846300a063c04902c200440df83a1087200ea032c10f041e2bca024c0650246043c107804880cb01940c681c9018d01960c68065018f043c5708b0f161a031c7f64065831a16b4061810f00ca109c59341bf854608aa0c6c1bf0392063416581c48393043c11841bf8186002c24b86bf04b206fc087801d0392083c04c8b0283932cc42138b28838b043c57041bf85460e84115818d821e2c3a022c3a1008a323a0b2c3a1085a3ef4640409b84ce0712032c065161e2b840c68b0680cb0a8c11885ad04562cba024c123161e2bcc16583a10189007604d8ae68023002c02491f1003a0044609820f022e3182008c11700ca00740b2803f186a0eb4008416580ca00740618165037e316c1d6842718b906fe03282c903670a8c23f82ec82cb0a8c23f890717fe0afc35a82670e9a09cc6f491870e0a1192033c1c90e99019608b801d00ca0074033810f0246083c5804067844a00746238067021e2c02033c0c305460aec16e87510efe043c13a8b1280cb043c58b401d8092002c8f8811702ca0194112801100ce0072032c16508fe01940d98c3f07960df424f8c770f323f543e9842718fd06ce01f8165057e11fc12d82fc82cb01940b2810f16150596032810f0c4d02760878afc80cb0194112809d00210546005810f0366083c395807f02c902761d684130f3a1b64005810f0a6a18641f186450402460a032c10f00ca02740df8151024624dc0ad8c4082a311fc24e879d0db21e7c36d87730f363f6438287990162030c28690bf1fda31e401780db0446302c4c482c924be469c03680a90086125421386ef03a6320204ec30b0f363f6404e8af31fda2c3204ec163007d0196024800b056e027423f849d0f3e1e743b986db0db206fc0328123019e0b241e5853502a2015492f831d0ba2029461b83eb0ad21a1c340844f08e630e417b8347062e0ebc2284065813a06fc23f849d0f3a1b643cf86db0f361c143cc800b056e030c28690bf005e036c1e58535063a0194164925f234e01b4054825f00aa19242e885d50bb6185c0fd8c6712e20d9427041fb88e61a1c2b483ea80cb2404162806502a10276087830b0f361e9438286df03ee2bcc28a809d03f3109c58341d381160d9405541bf88fe12743d286df053a499c133803e837b083c57341b3961a48e4105807f02722b120b1c7a50dbe1e6c7ec8fed037e427a024c117021e01240b18c6519322c6c0c1c2bf04c607120b1c4970d7e0124005810f08fa490c6308b17053a00dc64b8259082e3242048c20f182d01e61078c1480d3099c0944049822e01a4005810f0092323459d83cb08fe127c10a879b0f4a2e9438286df2472477403f825b0272315a024c4970d7e01a4005804901620f2c29a807909421e643cd879d0f4a3f5438286d90dbe07dc0a887d300aa264464185d10122116c6474091835e0adc01884ed18e21a0c239850f18f6060c17b824c80f3043c2c78b0e80d3045c23e804900d20f2c24f87990f361e9438286df003e3a5c73891dd0fc6002c7ea81bd23e60ec4213901918ee060c7fa8c3e803f11f4005810f093e1e9436f879b0e0a2c2c91c801f042a01fc561813904b62bf2034c3cb012101460c191828093045c02481fb009201a40878051181a323c4c8815b161d014601f823104ce16b417e847f03a501260348049021e014403c8c0880a3077c01f83cb02c5012623e849d0f320124087812303f20142024c47d093a1e9436f879b1fb2434c7f68049181501a603481b303f732341078c328367002c24b86bf04b201a40c482b709421e6c3cf87a50e0a1b6c36f810f019630346388b0f02c24a741f58569203a1a0423985d10a1e31ec01d801105ee14a2065c1b3007d01a600584970d7e0964034810f03f6032c2198122819711f424f879b0e0a1e6415181df0a1a42fc01780db019507ee1e2823683bf189c585406988fa043c24e879920a6014623e849d0f4a1b7c3cc87e303be06cc028806904fd077e0788ae082c711f40b1849f064630c20e5cb391a4a2bf20dbcb3d1a4a2bfa0d9c231213d05ce165866302e506c604681b0835b0f440d64037853e11fc01b84cc835b025c0694191850a18720a5c66905ae0534680814b08c215a42c0811d004a3f8a0c4c3c90491009e238802682c30afc163414d8126116200bc409002d0076112801c827702dc22a413588fe0a1a095c12317f902c60dd80b0818b0894034408d811a0582030c2c30a0d006e1e380c48017072c05883190016281c23f81ad0162018418c8a3e801702c400d800b00c2072c89d84730a7e0c645038a4b02560b343d785c508460e84035412b81620c6400d800b08e614fc0e58a072276109c035847f093e1e643f1812a80c3018418c800b016206ca095ca4b2512291a030c12b06320184005412b882602c4134812b0f363f6418c8a4714923fb40c4412b8016006c238853f08261e7436c879b0e0a1e643f182690632072c058800f025604d49448a4a826b0c640588a4682572b2c56e8ad9217e184c29a81fa819710cc09840b1801610e4117800b0036003c18c80b10256298c545847f01962a0c09a8a8f02762a341028060827711c429f4135859a0e84030412b80160c64117801b016244ec0c88a8c816304ec117847f054e0c64005800f04d202c44218a6f1566) (ReplayFast.packedGroup 6 0xbc7ea8fc7041e04c449883d680771e6c3828fc9024600ec0718c22807f0afc14e847f2316127c3cc879b00763f543828fc724723f24036802f07c21bbc0bc804280770afc022825c803b124404b83d108e245ac013838f0afa0bcc0f791150b4211e41b6828f0bd500460058011017a06b4005810f002247c400e9231161e02f4581803b07a6034c03f864f0f321e6c3f187050a1a03f4579826d0066458201dc01d0016043c581801123e248c40028b010b8e1e643f1927b085e2c1a00ec00b002202f40d6801d003f110c002401d8062002c00891f1021e0074224847d099e2c8458d82830f361c143bd92391fea04bc03f8d2115fd007600580050022043c0238031017a47c424f87990f361f8c00e80bb036e0b0410b8593205a09ec3dd842f030900760058005021e011c24f879b0e0a48e403f80bd23e206bc15b823b03b6007408e861c803b02ec14e87a50dbe0aec16e879b0e0a3f2491c802f0f3e1dcc0238af915ee2bd457f886101ba020c08a826105ee16cc02540118016043c008831d003a007c586800b04f20c44062401f8016043c008831d003a2c3415580971c8618f48b58053160215a415a80a0803b002c008801f063a043c00e803a803f002c00880971c860c74087863d22d6014c2b4801f08f6083c0da401f807644ac3ef877f093e083c1c34011821e00140088ae11606007c58683c909ca1f7c3bf842f056a126200fc00b021e00140ff8099161d00460878011006200760de90bd007d0046087803b0016043c00281ff002211f41078af08023002c0878031000a07fc00f879b00221c1423d84cf018a3fd400e404787920e5a008c011041e2b92008c20f07920044091403b841e2bba018c43b0009007e24f820f009100760328122802308c414e849f0f321e6c3d287050dbe3f247fa82dd15ce2ca41138172800b002c008801d003e11fc018800507a647c405e80d3022e01fc04b803b0066394c2c981e724721c0c3f1920f008d00ee005801107a6007405e80d3012e045c018801f058a00ec63680c7187d00ee00f800b003a47c423f803b0939011e10a8ba4800b045c005801d23e2002c00e82b70062007c00884970d7e0f4c05e80d300fe024c023804d1b9600cc0028e530b4a167c127868103a20902026c04d187e01cc62b404d8a1a1c143a686230249011e15b8473203a1a0c2c0857b0bde0c9c0b5403b803e1e647ea87d30062004414e842d0d2232c2018c117001600748f88031003e11fc005801d0022011c1e980bd01a6025c1a6800b003a00ec019801107a602f47298593056600c4023801f231a337c3f387bb085a087201dc031008e007c23f801107a6014401d82cd02c9011e0c1801e8077323c7f682c5009900c6005801d23e2002c00e81af00620adc00884970076011c35f8051029a372c18a803307a602f40698e53000a16942cf8391210607cc1278361089e03342e74051803e00440c1842d019d011e21c80108077002c00e81af0062007c00880c3008e0144633803b059a0f4c06340518022002c00e82b7092e11cc35f901d0d0616042bd85ef07720f4c05e8326803f045c005801d23e2002c00e810f01722c2c14e8b3b0582007c065809d03961f9c3a682eb00a20b72065c0b9021e007c59c8b0b16760b0402284e6803f002c00e810f01722cec0d78031163e02e41e4801e8173002c00e91f10016007408780b9025a2c340658af305662c3c8c687bb0fcd04b6005801d021e032c05c8af3029648c49208b0e8173002c00e91f1053a032c005801d021e004409680b90066460a096c22d15fd032e08780cb025a089413c80cb021e04b4586820503f104b6005801d23e2002c00e810f01962c3c91881af00622c0c32787990fc64632065c01d04ce004405cc3d3017a034c15d8302803b045c06580b9003a04b44c1815102b6322a0a8c12d003a02e4008847f00160c74636864f0f323f5421681cc825b083c0654125854604b463b40cb80220f4c05c801d0016048c0a88c1d024a032a0a8c097063a18f461890bd1841049615f80c68197045c60440b9822e007408781de808b0a8c3cd8a870f49007608b8045003a026e1d680c4803b011400e812300220eb4107842d1875011608b8011003a048c005810f008a00fc57982b3018a104c3cd870502a2083455f87b71be2111c2a185f10a4e02e200ec117003a026c164801107a6030c23f800b008e01347f680cb018e049404b863d063a31e2092c20718cd031e23f83c90c9e031c94e40cb8826497c063c79b014a08f204dc047022e030c6018427078101363ea87df1faa1b7408381f50a19011e15f809a803b045c08780c3009a0074023810f0186013400e842708ed013608782a300160134209831d0f321e6c3ce87a50e7a1c1436c86df0a1a42fc06f80db018e018c581808306ca097c10d86190586192432382530a66175409240c783ee2b82031c2bd045501360878413040a058c5864045822e0112024c3c915c9011600884970d7e01240268123008a031410780f118850116091816102020cc400583a10826497c8d3879b0f4a02a405380e90e0a1b7c06580451322310c12c879107a631c463d83c901f2018c763404d8092058406381b3009a00ec2138c82809b01240b080c70366030c008800b031a484404c87e7030e3f6404b863d063a)))) (q (q (ReplayFast.packedGroup 6 0x794556400f8002083c52c400b800230bc9448c2a800b3cd4000c017021a0004008800f002e004c82b4001802200ec000800514e10006008801f003a00dc20987990fc613cc01b84130f321f8c7ea800b00020014022803f0fa600c2022c03708261e9436f8045040a10ec0028623191901160028623191d00fe00b82b9055e0d3c209401d8076007c002803708261e9436f803f227600740888a1c807f188c022403b806e067420940318222061200fc01f08fa12743cc87e3006e00140a38372803f00fc01b4017807600c400b8299000a00dc00880470876007a01bc011006d011e0188017053200440a38a54806303c40184045800a00445404031841e00c201fc005028e2a8a01dc111002d00c60028011002e044454040178022005a00fca5f14b61b545274017806e005c002926f1412007c50e40178136005a00fc43d0971005e00b801f006e001452f82cd100e048c1d08a5b001600c452e82a50a5a1cac36580df01b609c2018c1230bea060452a401f81e2005c0028a71006e02c4002884b05920dd4151841324be469c186879b014e037c02187050dde022c07e401788fe005c00f812306fe294a00fc47f002e007c01f806b000a02c40188077103e12e466f87e723fa03b41704031802e11fc04c801f800a2a6c1bf8a70802f00fc035847f000a005c52f880714a60ef433182cd0c9e4a741ad82170f32186c30f85951faa3b6407680e9081644fc1b380af0dee0ffc208856f05f2021c1484017803e00c401d820f002e03c489d800514e20604551403b800a2ad404c8a96803f00fc0358005003e297c1de80c88063001455b80991531007e164803f00d6001420983a124be469c3cc879b0f3e1e7454d8a71109613ac05480a706ca1c143b986db0db20a8c18680fd030212a455180ab08722a3a00bc005150229d404c8a4e800b001400b800f197a011a002c0110016005c00f8005197a282a00fc2b908f60014018801f14de0b543e940318022002c00b80310b0a0adc00f81af0572104c3cd87051fa248e2018c01f002e0014005805f007e01ac23d8a6514da0fe4327401f800a00c400f8af3002e32f4005401f802200c40809056802f0044002829900890016023801f0076002c65e8017087600c4002800b057203d41078a54807700c4002800b002e07fc65e8388803f00c4002800b0572005c0ff843b14fe03d453b4017802200c400b8a7d007e01ac05d8412802f004401f806b002e0a6c15d822a802f005c023801f0076002c00080f2807700fc03580470826002c3cc879b0f3a1c1436c861904be191c2ed803114ea143404190bf01b6037c01f806b007632f4527403b8e7a0d9410d861900c217543234017802200dc20987a50dbe00ec005909f057a011c65e8016807700dc018822508261e6c382803a808f0044022c03120ad00fe000800a80771b3c53b401f803e00c41ea401f8076007c018800500160004035820508f6296c15e8045093900ee0188005003e002c000806b040a29f200fc00b00620014559801f197a00c4002800100d600ec14d806314b9007e0188005156600ec0188005000201ac14d822b057e007a01dc031000a29fa018c00b0bce00c201bc2b9001500c608880370022002c000806b006200ec1888a0a8077004407a801f0876284a01bc011143600c6008800b00020eb4035401f9436081450c401d84aa2ad200bca5b0c822952008c117000b002c00b80bd035a002c002801723e20074008847f00620d34221800b08fe132424f801f0f323f5421791ba80630014221800b002e00148f8801d00221324018827d000a002c00b8011035e06441ec4031802211fc00e800b000a005c264849f0f361c148f8803103c2143c01b837d075a10bc61d40378f361c143cc8fd512e2319c61c850d217e036c043807a803f06bc23f849f07b210c43cd4017803a004423f800b0162005c1ba8031006e007c24f803b05920f4404b818b0e223f640bf403b824642f46014037802200740058017063a0f4404b8c0b059205f492f401f8556198423f87990f363f5438282950d961cac164802f0c7e04140a78106802f0014221801d002211fc0188017003e102406284c9093e1e6c7ec860309ca31e41be8c40803f0074264801108fe0074018801722823f5424f879b0e0a0a541648105006e087200bc01f00620074008847f000a002c0ff8c7b03120df462180170515007e00e8005099210bc00e801108fe127c3cc8fd5003d00de23f84c9093e1e6c7ec84e5180225a40ad401f9db211fc24f879b0e0a1e643f192110246240460290bf0a1a03a406f8270803b0044005801d017a00c40d680050886002c8f881e108fe00dc00f8189093e08543cd83e50e0a22dc7fa803312b9007e01b81e108fe198c00f849c806f002c8f8847f006e062424f82150f4a2e5436f80330c46313201bc037085e001201bc0371af6326a01bc29d08fe105a00fc2bf053a02b200ec01f003a002c023831d0022083c01b847f024600ec85e849f0796304201bc20f00760c2c60a401d80160014023831d012e0dd4008801d0c7a00fc1e58079006e024201fc0b1041e00fa023c011000a0124023847f093e00c4107803a808f011c002804988860f241e5820f181d011e002800b03fe0a7423f918b093e1e643cd8fd50e0a3f1c91c8fc901ae) (ReplayFast.packedGroup 6 0x394a03bc4850cc20a7489582fb0faa090c0178fd50c7e09ba029c10f022e0084016812500ae040403c82ab0cc20b34242857122a2025a022c117008a00b4029810b041e05aa029c021022e01140298101041e0242029c117008a007402980dd011201a6213814c80a71dac3ef820f0dba04ac7fa8427029501360298124808b043c08b8021005a06ec8f88045009a01a403d8125024604b40c285ac80d3078403b810b00e6059403480d680ef01dc067807880ef15c404d4045822e00b48f8810f004206ec04a804d0ae201ec08580d7008a00ac0718427028d0136016812f0202058c0768077059a096c0264095822e00b48f881e1021e008404a812f0202058c076829d00ee39d418f82fb0faa037c06d8130812b045c01691f1021e10ec0c480950136042c0a380d701c6011204dc2cd090a198c0f080978556139418f82fb0faa00bc7ea863f020a064c083409580f604b4044814e80e315c40484027817602bc04d867b015900860108071022e007404a842f07a2025c06980bd005a1b040af8591031605147738fb11da63c0c0b8802f004e1964285832b0ab23e92013c097004e0e7204ac07107a2025c08b801d09160084721802d0986132c16f80950b221b040c5854b1f6e16f47d8409580e2045c217801c804301c404b83d1085a045c069802b004101c604b818f017a045c024c1390289009e7e092988043025c087802108e218f41799155012a009c07b804900f1008605b8021005a015c15580bd0106043c0928097016602940ac807101aa076403c85690bbd05660878125017a020c164802d00ae025c1e8836b073a0e6c2b485830afa113c22683f3014a39bc4ab8079028212ec20f842f076a1b0425340d5821e049410180830592025c016805706d61244334807103b213fc0b4839321ee1c444ab81410d860fa423c829680e3053401680570556020c164866103760dd408a8fc120a210b406a8141003a120c1ef8957027e1c4438a80ad0e0a1cd439b80fb01fa01c4070808b0dde0da4225855d035605640f840cf819e091c03740a1808a00b4365831f0e0a1c340c1874d0fc21dac10a820f01420244019862301d9011601682131f92032c382874d23ba085410780ab02d600cc022419d8fa60502000c00119cd0516000814483230004183402d800200b20c6c00103b9062e00084d48313000426f40c1800203020c3c00103c506160009162830700046624181800242620bfc00119e505f6000883282f3000452c417380022eb20b5c001185905960008cb282c700046504161800229ea0adc001152905460008a9c829f0004592414d800231d20a5c001183d051e0008ca6828700045f24141800231f209ac001195904be0008b1c825b000457d412580022c22091c001166504760008a16822b00044bd410b8002321a080c00118d503d60008c5e81e7000464240f180022eea076c001189103a60008a6a81bb000461e40d78002314a067c00118a903360008a44819700045f640c980022b5a063c00117b103160008bc6818700045f540bb80022e5a05cc00116b102c60008b48815f000456040ad80022dda055c001174102a60008ba2814300045c5409d800228ba04dc001173d02660008aac8127000455740918002306a043c0011849020e0008c0680fb0004615407b80022cd203cc001191101de0008ca280e7000465b406f800232d2033c001156101960008c2e80c700045f740618002325202fc001151101660008bd280af000408c8c86809300045848d7b18f900c6355803105ae46a2018c52f243d0076015810f000230f463e801d000230f4000802d190e42f40f6402b80020464016810f0056314c65685c9166900ae000810f006204640248057189e2bec1098355041e1f4c5dd8f4702561c4437081431fb21eec87b84e520c6073c8ea8141189217441f6807d005607bc110802280af0464087803100ae47c415d825b0002084c0268ad680af043c08c804b000206ec15d8053009a083c89b40538002075a026c29f0cc247746f481e90f421d2c3a6856b0ae21c1436580df04521d04037808b0dde083c362404b80020bfa018c001023200b40188cad196e043c0268b348063000408c810f0062012c62a4031800204640879163216e084c02b80bd006204d4029920f0d1e164c02c902d04f6096c28e4059800218845f24031800200c459540578002458c02b813500a6083c34786211849015e0008b2b166e3574575405380021724657404d8002314c022810a809700046278d7b15f5012610980010092017c0008049009a0464087805280930004025804900ae04645f68cb7041e47c46164057809a012c08c810f0002099c7f687e10dbe083c8ee8ad7166e47c4575404d8002013400080590002046433d805680b304646274051857e0a748ee827300ce1d2a025c0010092012c028805900bf046465540598092012c028810f00020464029c5c91665014600086d500a204646564051858216b2025c04b0002013608c8c508097000402482c10232313c4a68c530c2612048e885170fce1fac382871700ae0aac16081c30dcd012600081190059011e823805920690116000914a807f000452c820f14f500ee2438468806f120c33085e2806306a459b401f8582474200ec001190a09545844017a1160fea008c001142e)) (q (ReplayFast.packedGroup 6 0x474013822500220aac0038067018200ca003c04505a6011401382ad000e0b8a008c02700220114003807b001e004c00d80490199006e007807b000e011400880270ab6004e049879102a2089408e82c5081202640be80670182121434786e70fce1fa43f587050ee21b6438b8ed901ce03ac01782a7019a0964009815b02f203e410680a7013a04f41ff840f027e006c3b2872300be437409b83251e6500be0be80fd01f600bc0368309008604f437784b3085a05e402f85350036192404582450731009e0038187008900460358045000e01ec08e800f00aa03a400887d302a21c443c887051fb2024c83185d11cea15a4395807f004e0144805817880ab01140038225030d001e003804580f6047a003c07b023a003c04c8007008a024c15886a900ce03042428d7b041a12e42cc86e700d602743f48cdf0e7e0154074807d054e111c066407d89721fa436c87e70e0a083404e80fd00fe10b409c805f019a14d41cc82450c91015616282a30436097c0938166808b003c00380990cc20aac02280e90bb23fb43ea87db0fbe43d439d86dd034a069c902872b019a04cc03f911c808b003c03d811d01320114381870d1faa1f843e991b500d6109c0a84045800e1cac03f80450272082406640518e5601fc155878f0ce639d406685d10ad24a54022c20d013900ce01991e2800f003c03d811d00a2024c0bc8099000e0c7c67b85730bb2033400980e8800f014404982ab0cc21ae40bc82c50132011400380e90436097c2ec8fed0faa1f6c3ef87410e761b74119872b026601fc0e085fd0199001e0498179058a02641128013019a1e3c2b987d50fb60bec7ea86d9010202143e9806b000e040c05287630b4e109c2779178800f05f407380eb085a001c02f90210a6a03942eb805480a305e4167809902fa1aa403380c11af641ec28d86e700d603a43f387eb084e004c382871702a2033476c82a701ce03ec17380fc808b19bc3308099055e0ab406680e9008a086c12f85d90fb61f843a3873b04ed00fe1008d56801f01440b0803f021a003a028c111007d0126104902902f100fe0248067023a00fc2cc842f07fa01aa01fc11f023a012403382cd007e056c0bc82cf037201440494049823e0484046403f809201f40bc8089024200fa044c089011b1ab40c34089841e058203ec0492062047a024c11d02fa019c08f808902f2023403e8049012502360448179023e0474033817d079e01f40494089823e019c08e82cf01120f3c0098093019a0aac3c78d330fa9022608f8067023a061c07482a3059e1acc69980930faa404402280cc80fb05d403e40878ae6030a01dc46d06d600ea041c0dd029a42f4085407b8226043c0868111007d0146155807b00a101f62cc921119be38ec17287e680a31214331805080e701cc32182d106f101ee242915080ef10548cd40738c8601cc1a083331d7901ce75a833b1ef101c631980051f8501be08c800080d302fc293406588de129202ec00b042a0844062405380a60314107817280a70824109808280a315c404b404d819600b406640498d66061a022c78f0125009e2b480cd004e15cc04982b1091101062369130804f017438e815b0aea0332012c293050200942b490b2804745b43384021805a1b02005c0ad042602c2000c045021e045c010800b23e2008c21780410002009c02487d3041e021a013c02d004d01263888705247201fc0244041824a050402085fa804f013403d4023821e002c8f8805100020a7401187e10dbe0b748f88045056605fc09f91e90f6e411c0cd8523206a02dc09c823901a2087c23c83ba8047043c00591f100a2000402280530046418c2e880648047014c0138051021e002c8f88001008a0acc046802d02ca04d413180d91bd201fc09c823905de05240d8912d0045014e028800b23e2011408b802d04320a142f2860f00a605940b581f704c61d2c39e917d23120554055405380160114028829d021e47c400090631cea17442b4831b02fe106c16e4027821e002c8f88051000212440228117005a102402990631cea17442b4806506360a1410f80270bca3f4c31a851f1b8d019614e82b30a321d34332817f05b9014e03d867b02c9014608b804500821c4401680570556002c8f8808301e6043c09287d3028201443ef86dd01fa01fc09c80ad05de09940ab86c11e99014608b802d00ae46d40344041805a346402b400b808a08940878117005a014c0058115024a015c03c80f3055612148d0861500671f9c3f586e70e0a3f6438b91b502d9002e029810f005a002c03d807302ba0592005c10f008a014c00580330245002e0228053001601bc019c41b03ed002e029810f008a00cc14e8185022e00b435d82b3044a0234242800b051a01940bf82dd03d237a425b804100a21d2c2e883f500fe00141f8842b19fe1adc7b14065851a1edc8f48fe906a2148c0688321008d002e28c87e70e221d3428d920f1cde14143078593014a07ac03e800b04d6021c05c80d91e620cb429e4033808a0acc019817f0a39014e0298045021e0084016806500f6058c039820f02d604a4019826101550196029810f030a011408b802100ca01c4026c12f009a15c4019818d0f4101960298045041e0644019806480e3083c02282b3004202846848d07044a01dc2b4807103aa02f47f8839101a2) (q (ReplayFast.packedGroup 6 0xce01d8000805f03fc000402d860a0002015c4350001009e214800080430464000401d887e000200dc46d000100662208000802f128c00040138026005c762806d1d95005e00880731f51004e7c38eb700aa3e0a007c06100ce3b12005c4b10001001e2578000800b00cc00b4003a082000600381170006006c0008007004240a40294003885e001c08b8003000e002c015801d0f6e014a001c00f005e001c009800b001e000c01587b7001e000416b8005000e17e401587b7004e095a005c007022e00dc03d800100061984016843b001600640a68125028203141ef82c501de120c3c787d5006a3f543ba901902120d8c05285a708d500de0078144806b00ac6e3402d800e47c400040238aa6008c2a5402b800e045c000802b205200ac00080070042194c3b1402b8036014a002c0050189006600c82130109006603d82130101004e015843b0105001603d878f0faa3f54109819d0249000e000802f000e015c8f880368003001c017800100261aec0018019000a084c01a4019800e00041e8813b005a060406c80190eba014a016c007085a00a409d836b07a2122c00080530eba00b404c403580f60324061815d00c50016028807b01e601e4092810106020312001c013000a001c01786bb0c66000402e80030b1a060c7674003800a001c31983d11f6600d42de80031f71004e003800100ba00fc009802f0d7a10bc003800100a20aa40d1871b0a46151402183d1003e012c2b98045200643043ae8046809701ec06480631af6050a022ced11f5e01947d14043805e16340c180950876417201fc013033200fa009c02f0d7a10bc009803f034200bc35e80070002152402183d10b1a060c0299007012a02f404740438a9213ec003800100861bf40a9801f00b63e2a021c4fb000e000402980bd01460244684403f805e1af4217817b007d004e00380010086004c0cb8bd70eba3562021c02f000e0f4c1e8871b0b1a060c8038094802710ec2218012807f01ec05780a91af602ea01bc213009900d60028633005e16d42dd807120063b3a018c55300463ff200fc0590085005e00b803714e9005e01a8a11002e007c53280311532012c0ae8a96806300d45088017090a0a746878e75006216bc69c4031803e299401a8a11002e027c51f829d1a1e098401f8a28802f2a6c00f8a65006a28440038031152e098c1aa806b008a2a64353804f203e17c40348016808b00d450882bf000e3fac2108a908063007c5328007042628fc1078a531a0e00c200fc01f008a08d45484045803e00d4508842704aa01aa00fca97006a2844003842f00d6172408d8a74802f084c00b807d00d5005e00b80371475005e5238007003e292401a8a07002e011201ac113000d007e523805f147201bc50380351496131c00f403585b200d2037c67b148d017e52380070c82011621a8a408073154c0119156805b0e540ca402380be151c011804509f613e427a84f702e200b47c68fbf1e8600e48c08723219e01bc77983a9012901be0b88f011da100b601184af000e00b41e8807480bf151c011804509f213d47b18f731d5e017c7b383a70b5e3dd2011c54509ee13d427d8003008a008c8978fb1023210d411f8176804713ec001816f008a13d427b80071f5e3ec401681c70002008c06540458962003c2a280210089010e0498f848047151401184fb09ee15cc2ec823f01e1008e043816480070f0c27c84f50006008c1ce807f0b760bea011c547006601bc01181010426010a011c119004501be08b80238006151c27d84f909ea13dc2a28531000e01bc08d8033000e0f0c0508a97047e299413385d90b76008a037c0070786029a001c54700660f0c27c84f509ee01bc05580070006010454c40ab822e01be0558051800e00b4028806f0426032a055c54700660f0c27c84f5023202840538a9908de170c1098a3e814f13e427a80408143010453a409d9f0a3b1c0088faa8137027404d807300da3aaa04ecf5f1d5200447b4409b9d4a01547b040999d5e3d8c0398f6a812f3c440398f0c80b3025c02c80651d71025e76080731ef902567688fa300be3e32049cec700be3e6a048c27b222d023675b80591d7d022e7c18f9900be3b12009c71b0025022630c86fe80eb00040c14043803628fc08c80c6806f046c003401789060afc14f8661236a005c01b83df0faa1f7c07084e31faa18fc36e87d1020e1cac03a804306ee459a042c2610161005e00b91b6810303140a18355019101f6214800680230d0c008407386820042036c33f0021019e19e801080cb0cec00840618672004202fc33700210166199801080ab0d14008404986ba0122015c2db0055014602b8a7e809f01940174035806a00ba025c6b1005d004e7e08012809310d482e4033878e0042017c02d000d009e16d802d0d7a012c2fc802d04061d8c2c68d3f03dd006e000800680270d8403980118026004453980110026046407a40138236003a008c01b0232401410980130036004408c8a8e8023006c26e80270e9a00bc0088a3d035e0854513862314c6013c7f44027804e00be54691f117a9009e0138011a3e2004400d40279fb2006c3b582f11505004e00d84410026009c50781130035004e0ae8012804f046400dc05f0002084c02c401395160464030401182323f82007c117000f05f4007809900f6) (ReplayFast.packedGroup 4 0xe80190056009c0058021000e0014018800d0a560cbc0048003177a0c4c000804680070064013801d0052002c002800d000e00ac00a800f0a560cbc004802123ce2ef426885870b12000c01981d10049003e295800f0e4a00d414082b7006602d2007c52b0e4a00ea006c01d000e0064002803100790016003801d003200a40158027000a003401c8023005a010a006c007002e004c007830f001a397c725805519dd0016013802100d6005c005801d005200ac00f802f000a006c1874005804e00ac00e80290016005c010800700d6007c017809d000a006c01b801080371c6c00c8fc1001a00fc00d40378e36092c128809b1b660032017c01f004e0084035800700160074022401f800e002c00e80190072008c00f802d805e00da00ac41d002a482200dc19f0fca0222006c01b005a05a48f38041001a002403b4047800a0272007c00f1f523b2c0328f9c80830e2c8d7403f8512334a01ec00b0079004601f809700220154785403d808e010401e80651d99011e7d58f9b00ce3b1a022c511001e13c401ec061008100b60168033007a0c4c26184bf0aee0fba007c00f1d7e01547cc40438116023403980651ef501067cf80551d8100fe7468e8b00da3a3a011c521004500060208000807744bc00040378092000201ad1e10001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34533 : (runProg 6 (evenMask 217) (s34533,get4 s34533 0) p34533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h27 h46 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3990 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1199 u88 88),Z4730,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2174 108),Z5533,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2991,Z6538,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z255 14),Z4236,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1487 93),(R Z4858 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z5741,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3206,(R Z6706 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z724,Z4377,Z724,Z724⟩,⟨Z1737,Z5258,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6046,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3427,(R Z7285 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z998,Z4536,Z998,Z998⟩,⟨Z1943,Z5377,Z1943,Z1943⟩,⟨Z2778,(R Z6272 u75 75),Z2778,Z2778⟩,⟨Z3708,Z7745,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4015 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1299 93),(R Z4785 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2269 108),Z5569,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u27 Z3018 27),Z6572,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R Z298 u78 78),Z4274,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1505 29),(R Z4887 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5809,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3261,(R Z6813 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z830,Z4404,Z830,Z830⟩,⟨Z1789,Z5284,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z6098 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,Z7496,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4572,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1975,Z5410,Z1975,Z1975⟩,⟨(R u103 Z2830 103),Z6380,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3762,Z7789,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4040 u8 8),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1358 u74 74),(R Z4806 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5606,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3061,Z6612,Z3061,Z3061⟩⟩,⟨⟨(R u103 Z342 103),Z4315,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1557 29),Z5203,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R (R Z5962 u68 68) u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u120 120),(R (R Z6855 u64 64) u68 68),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z921,Z4436,Z921,Z921⟩,⟨Z1831,Z5314,Z1831,Z1831⟩,⟨Z2663,Z6156,Z2663,Z2663⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨Z1101,Z4652,Z1101,Z1101⟩,⟨(R u103 Z2029 103),Z5455,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2893,Z6420,Z2893,Z2893⟩,⟨Z3847,(R Z7848 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4201,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u27 Z1418 27),(R Z4827 u8 8),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2323 109),Z5714,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6668,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z477 14),Z4347,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u80 Z1648 80),Z5224,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2523 49),(R Z6008 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3341,(R Z7026 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z968,Z4468,Z968,Z968⟩,⟨(R Z1867 u68 68),Z5341,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2708 113),(R Z6214 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,(R Z7691 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z1148,Z4691,Z1148,Z1148⟩,⟨(R u45 Z2090 45),Z5491,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2965,(R Z6498 u92 92),Z2965,Z2965⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4770 u8 8),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2189,Z5539,Z2189,Z2189⟩,⟨Z2996,Z6550,Z2996,Z2996⟩⟩,⟨⟨(R u14 Z267 14),Z4246,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1491 93),(R Z4863 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z5746,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,(R (R (R Z6768 u68 68) u75 75) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z750 u13 13),Z4382,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1756,Z5263,Z1756,Z1756⟩,⟨Z2574,Z6062,Z2574,Z2574⟩,⟨Z3455,(R (R Z7344 u75 75) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u24 Z1002 24),Z4545,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1950 u46 46),Z5384,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2782 u120 120),(R Z6288 u75 75),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3719,(R Z7758 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4023 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1317,(R Z4790 u8 8),Z1317,Z1317⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5575,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3031,Z6584,Z3031,Z3031⟩⟩,⟨⟨Z317,Z4294,Z317,Z317⟩,⟨(R u29 Z1509 29),(R Z4892 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2473 108),Z5846,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3294,(R (R Z6831 u68 68) u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4412,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1798 103),Z5297,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z7517 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u29 Z1056 29),Z4587,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2010 103),Z5420,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2835 u120 120),Z6392,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3767,Z7806,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4044 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1369 27),(R Z4811 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2303 45),Z5620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6620,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z347,Z4319,Z347,Z347⟩,⟨(R u29 Z1567 29),Z5208,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z5974 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,(R Z6869 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z926,Z4447,Z926,Z926⟩,⟨(R Z1843 u44 44),Z5322,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2674,(R Z6178 u74 74),Z2674,Z2674⟩,⟨Z3613,(R Z7583 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z1111 24),Z4663,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u56 Z2044 56),Z5461,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z6432,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4212,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1428,(R Z4832 u8 8),Z1428,Z1428⟩,⟨(R u109 Z2328 109),Z5719,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6676,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z525,Z4357,Z525,Z525⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5229,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6016 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3355,Z7087,Z3355,Z3355⟩⟩,⟨⟨(R Z984 u91 91),Z4517,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1894 u39 39),Z5347,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,(R Z6222 u74 74),Z2734,Z2734⟩,⟨Z3647,(R Z7706 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u24 Z1155 24),Z4702,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),Z5498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,(R Z6510 u92 92),Z2973,Z2973⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4005 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4775 u8 8),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2211 u44 44),Z5544,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3000,Z6558,Z3000,Z3000⟩⟩,⟨⟨Z283,Z4251,Z283,Z283⟩,⟨(R u93 Z1495 93),(R Z4869 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5758,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3235 u64 64),(R (R Z6795 u68 68) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4387,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1761,Z5268,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6078,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,(R Z7371 u75 75),Z3462,Z3462⟩⟩,⟨⟨(R u24 Z1007 24),Z4549,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1966,Z5389,Z1966,Z1966⟩,⟨(R Z2786 u120 120),(R Z6358 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3738,(R Z7767 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1327,(R Z4796 u8 8),Z1327,Z1327⟩,⟨(R u108 Z2279 108),Z5584,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3047 u91 91),Z6594,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z329,Z4304,Z329,Z329⟩,⟨(R u93 Z1530 93),(R Z4897 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5861,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3302,(R Z6839 u68 68),Z3302,Z3302⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4417,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,Z5302,Z1818,Z1818⟩,⟨Z2628,Z6130,Z2628,Z2628⟩,⟨Z3517,Z7531,Z3517,Z3517⟩⟩,⟨⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),Z5429,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2846 56),(R Z6400 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3794,(R Z7816 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4048 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1380 27),(R Z4816 u8 8),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u109 Z2315 109),Z5644,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u108 Z3081 108),(R Z6628 u64 64),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u80 Z394 80),Z4328,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1582 93),Z5213,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,(R (R Z6877 u64 64) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z933,Z4452,Z933,Z933⟩,⟨Z1847,Z5329,Z1847,Z1847⟩,⟨Z2678,(R (R Z6192 u74 74) u92 92),Z2678,Z2678⟩,⟨Z3618,(R Z7596 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z1140,Z4668,Z1140,Z1140⟩,⟨(R u103 Z2060 103),Z5466,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2946,Z6440,Z2946,Z2946⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4220,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1472 29),(R Z4837 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),Z5724,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6686 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4361,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6024 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3373,Z7165,Z3373,Z3373⟩⟩,⟨⟨Z989,Z4525,Z989,Z989⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5364,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2748 56),(R (R Z6232 u64 64) u74 74),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3654,(R Z7725 u92 92),Z3654,Z3654⟩⟩,⟨⟨Z1174,Z4708,Z1174,Z1174⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨Z2979,(R Z6518 u92 92),Z2979,Z2979⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4009 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R Z4781 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2221 108),Z5553,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u27 Z3009 27),(R Z6566 u64 64),(R u27 Z3009 27),(R u27 Z3009 27)⟩⟩,⟨⟨Z292,Z4260,Z292,Z292⟩,⟨(R u93 Z1499 93),(R Z4874 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5787,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3255,(R (R Z6805 u64 64) u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4400,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1773,Z5275,Z1773,Z1773⟩,⟨(R u49 Z2590 49),Z6086,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3467,(R Z7390 u75 75),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4553,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1971,Z5405,Z1971,Z1971⟩,⟨(R u56 Z2796 56),Z6368,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3758,Z7774,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4800 u8 8),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5601,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z3051 u91 91),(R Z6600 u64 64),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨Z1553,Z5193,Z1553,Z1553⟩,⟨(R u49 Z2497 49),(R Z5875 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3311 u120 120),(R (R Z6847 u64 64) u68 68),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z906,Z4426,Z906,Z906⟩,⟨Z1824,Z5310,Z1824,Z1824⟩,⟨(R u56 Z2647 56),Z6146,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3550,Z7542,Z3550,Z3550⟩⟩,⟨⟨Z1091,Z4616,Z1091,Z1091⟩,⟨(R u103 Z2025 103),Z5436,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6412,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3827,(R Z7842 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4196,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1385 27),(R Z4821 u8 8),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2319 109),Z5708,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,Z6660,Z3089,Z3089⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4334,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1595 93),Z5219,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z5996 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩,⟨⟨Z942,Z4462,Z942,Z942⟩,⟨(R u108 Z1855 108),Z5335,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2687 49),(R Z6202 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3633,(R Z7626 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z1144 u88 88),Z4682,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2071,Z5476,Z2071,Z2071⟩,⟨Z2959,(R Z6448 u64 64),Z2959,Z2959⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4231,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4853 u8 8),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z5736,Z2382,Z2382⟩,⟨Z3195,Z6696,Z3195,Z3195⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4366,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1731,Z5240,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6034 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3385,(R (R Z7216 u74 74) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u24 Z994 24),Z4532,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1934,Z5370,Z1934,Z1934⟩,⟨Z2768,(R Z6254 u75 75),Z2768,Z2768⟩,⟨Z3671,Z7735,Z3671,Z3671⟩⟩,⟨⟨(R Z1195 u88 88),Z4726,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5514,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2987,(R (R Z6531 u64 64) u92 92),Z2987,Z2987⟩,(R Z3986 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3991 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1200,Z4732,Z1200,Z1200⟩,⟨(R u108 Z2176 108),Z5535,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2993,Z6540,Z2993,Z2993⟩⟩,⟨⟨(R u14 Z256 14),Z4242,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1488 93),(R Z4859 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z5742,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3207,(R Z6708 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4378,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1749,Z5259,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6048,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,(R (R Z7291 u64 64) u74 74),Z3451,Z3451⟩⟩,⟨⟨Z999,Z4541,Z999,Z999⟩,⟨(R Z1945 u46 46),Z5379,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2779,(R Z6274 u75 75),Z2779,Z2779⟩,⟨Z3710,Z7746,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1304 u91 91),(R Z4786 u8 8),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u108 Z2270 108),Z5570,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3026,Z6578,Z3026,Z3026⟩⟩,⟨⟨(R Z299 u78 78),Z4276,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4888 u8 8),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5810,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3263,(R (R Z6817 u64 64) u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4409,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),Z5292,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6100 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R Z7500 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4580,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1976,Z5411,Z1976,Z1976⟩,⟨Z2831,Z6382,Z2831,Z2831⟩,⟨Z3763,(R Z7790 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4041 u8 8),Z88,Z88⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4807 u8 8),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5607,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3067,Z6614,Z3067,Z3067⟩⟩,⟨⟨(R u103 Z344 103),Z4316,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5205,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u113 Z2508 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z6857 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z922,Z4442,Z922,Z922⟩,⟨Z1834,Z5316,Z1834,Z1834⟩,⟨Z2664,Z6158,Z2664,Z2664⟩,⟨Z3591,(R Z7560 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z1105,Z4654,Z1105,Z1105⟩,⟨Z2030,Z5457,Z2030,Z2030⟩,⟨(R u49 Z2895 49),Z6426,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3848,(R Z7851 u64 64),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4202,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u27 Z1420 27),(R Z4828 u8 8),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2324 109),Z5715,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6670 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5225,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R Z6010 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7029,Z3351,Z3351⟩⟩,⟨⟨Z969,Z4513,Z969,Z969⟩,⟨Z1871,Z5342,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z6216 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3642,(R (R Z7696 u64 64) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1151 24),Z4692,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2110 109),Z5492,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2968,(R Z6500 u92 92),Z2968,Z2968⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3996 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1206 24),(R Z4771 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2205,Z5540,Z2205,Z2205⟩,⟨Z2997,Z6552,Z2997,Z2997⟩⟩,⟨⟨(R Z270 u8 8),Z4247,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1492 93),(R Z4865 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5750,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3232 u64 64),(R (R Z6769 u68 68) u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4383,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1757,Z5265,Z1757,Z1757⟩,⟨Z2575,Z6066,Z2575,Z2575⟩,⟨Z3456,(R Z7354 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z1003,Z4546,Z1003,Z1003⟩,⟨Z1956,Z5385,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R (R Z6292 u64 64) u75 75),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3724,Z7761,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4024 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1321,(R Z4792 u8 8),Z1321,Z1321⟩,⟨(R u108 Z2276 108),Z5578,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3037,Z6586,Z3037,Z3037⟩⟩,⟨⟨(R Z321 u8 8),Z4296,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4893 u8 8),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5854,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3296,(R (R Z6833 u68 68) u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1808 103),Z5298,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3501,(R Z7520 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u29 Z1057 29),Z4588,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2011 103),Z5425,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2841 56),Z6394,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3773,(R Z7807 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4045 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1370 27),(R Z4812 u8 8),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5633,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6622,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4320,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1568 29),Z5209,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z5978 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R Z6872 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z927,Z4448,Z927,Z927⟩,⟨(R Z1844 u44 44),Z5324,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2675 u120 120),(R Z6180 u74 74),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3614,(R Z7585 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z1114,Z4664,Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z5462,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2934 113),Z6434,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4215,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1431,(R Z4833 u8 8),Z1431,Z1431⟩,⟨(R u109 Z2356 109),Z5720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6678,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 Z529 27),Z4358,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5230,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6018 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R Z7106 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z985,Z4518,Z985,Z985⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5350,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2736 56),(R Z6224 u74 74),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3649,(R (R Z7711 u64 64) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),Z5500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,(R Z6512 u92 92),Z2975,Z2975⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4777 u8 8),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2212 u44 44),Z5548,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3005,Z6560,Z3005,Z3005⟩⟩,⟨⟨Z285,Z4252,Z285,Z285⟩,⟨(R u93 Z1496 93),(R Z4870 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5760,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3237,(R Z6798 u68 68),Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4388,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1762,Z5270,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z6080,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,(R Z7374 u75 75),Z3463,Z3463⟩⟩,⟨⟨(R u24 Z1008 24),Z4550,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1967,Z5401,Z1967,Z1967⟩,⟨Z2787,(R Z6360 u92 92),Z2787,Z2787⟩,⟨Z3739,Z7770,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4029 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1329,(R Z4797 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2280 108),Z5585,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3048 u91 91),Z6596,(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨(R u103 Z330 103),Z4306,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1531 93),(R Z4901 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2481 80),Z5866,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3303,(R Z6840 u68 68),Z3303,Z3303⟩⟩,⟨⟨Z883,Z4418,Z883,Z883⟩,⟨Z1819,Z5304,Z1819,Z1819⟩,⟨(R u56 Z2639 56),Z6134,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3519,(R Z7538 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R u93 Z1077 93),Z4602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),Z5432,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6406 u92 92),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3799,(R Z7817 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4190,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u27 Z1382 27),(R Z4817 u8 8),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2316 109),Z5645,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,Z6654,Z3083,Z3083⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4331,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1583 93),Z5215,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),(R Z5990 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,(R (R Z6882 u64 64) u68 68),Z3327,Z3327⟩⟩,⟨⟨Z934,Z4458,Z934,Z934⟩,⟨(R u108 Z1849 108),Z5330,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2679 u120 120),(R Z6194 u74 74),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3619,(R Z7611 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1141,Z4670,Z1141,Z1141⟩,⟨(R u103 Z2063 103),Z5468,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2947,Z6442,Z2947,Z2947⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4226,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1473 29),(R Z4849 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),Z5732,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6688 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4362,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,(R Z7166 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z990 24),Z4527,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5366,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2749 56),(R Z6238 u75 75),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3656,(R (R Z7726 u64 64) u92 92),Z3656,Z3656⟩⟩,⟨⟨Z1186,Z4722,Z1186,Z1186⟩,⟨Z2146,Z5507,Z2146,Z2146⟩,⟨Z2983,(R Z6520 u92 92),Z2983,Z2983⟩,(R Z3981 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4011 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z4782 u8 8),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u108 Z2223 108),Z5554,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3011,(R Z6567 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z294 u78 78),Z4262,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1501 29),(R Z4875 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5796,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3258,(R (R Z6807 u68 68) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4401,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1786 u39 39),Z5276,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6088,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R Z7490 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4556,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1972,Z5406,Z1972,Z1972⟩,⟨(R u103 Z2827 103),Z6370,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3759,(R Z7775 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4037 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u92 92),(R Z4802 u8 8),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5602,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3052,Z6606,Z3052,Z3052⟩⟩,⟨⟨(R u103 Z335 103),Z4312,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5194,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u49 Z2498 49),(R Z5954 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3313,(R Z6848 u68 68),Z3313,Z3313⟩⟩,⟨⟨Z907,Z4427,Z907,Z907⟩,⟨Z1825,Z5311,Z1825,Z1825⟩,⟨Z2648,Z6148,Z2648,Z2648⟩,⟨Z3566,Z7543,Z3566,Z3566⟩⟩,⟨⟨Z1095,Z4618,Z1095,Z1095⟩,⟨(R u103 Z2026 103),Z5438,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6414,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3829,Z7844,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4198,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1414 27),(R Z4823 u8 8),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2320 109),Z5710,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u108 Z3090 108),Z6662,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u14 Z465 14),Z4335,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨(R u113 Z2520 113),(R Z5998 u68 68),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3335,Z6996,Z3335,Z3335⟩⟩,⟨⟨(R u27 Z953 27),Z4463,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1856,Z5337,Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R Z6204 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3635,(R Z7629 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z1145 u88 88),Z4683,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2082 u120 120),Z5478,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2961,(R Z6494 u92 92),Z2961,Z2961⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1484 93),(R Z4854 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z5737,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3198,(R Z6698 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4368,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1734,Z5242,Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R Z6035 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3412,(R (R Z7245 u74 74) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u24 Z995 24),Z4533,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1936,Z5372,Z1936,Z1936⟩,⟨Z2769,(R Z6258 u75 75),Z2769,Z2769⟩,⟨Z3672,Z7739,Z3672,Z3672⟩⟩,⟨⟨(R Z1196 u88 88),Z4727,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5515,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2988,(R (R Z6532 u64 64) u92 92),Z2988,Z2988⟩,(R Z3987 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3992 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1202 24),(R Z4768 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2179,Z5536,Z2179,Z2179⟩,⟨Z2994,Z6546,Z2994,Z2994⟩⟩,⟨⟨(R u14 Z264 14),Z4243,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1489 93),(R Z4861 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z5744,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3208,(R Z6711 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4380,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1751,Z5261,Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6050,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,(R Z7312 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u24 Z1000 24),Z4543,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1946 u46 46),Z5380,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2780,(R Z6278 u75 75),Z2780,Z2780⟩,⟨Z3715,(R Z7747 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4021 u8 8),Z35,Z35⟩,⟨Z1307,(R Z4788 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2271 108),Z5572,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3028,Z6580,Z3028,Z3028⟩⟩,⟨⟨Z300,Z4277,Z300,Z300⟩,⟨(R u29 Z1507 29),(R Z4889 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2470 80),Z5844,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3291,(R (R Z6829 u68 68) u92 92),Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4410,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1796 103),Z5293,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R Z6106 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,(R Z7514 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z1042,Z4583,Z1042,Z1042⟩,⟨(R u103 Z2004 103),Z5416,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2832 103),Z6384,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3764,(R Z7795 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4042 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1363 27),(R Z4808 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2289 108),Z5608,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6616,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4317,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5206,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u113 Z2509 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R Z6861 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z923,Z4444,Z923,Z923⟩,⟨Z1837,Z5317,Z1837,Z1837⟩,⟨Z2669,Z6164,Z2669,Z2669⟩,⟨Z3595,(R Z7580 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u24 Z1107 24),Z4656,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2041,Z5458,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4203,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1422 27),(R Z4829 u8 8),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2325 109),Z5716,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6672 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z483 u12 12),Z4351,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5226,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6012 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,(R Z7030 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z972,Z4515,Z972,Z972⟩,⟨(R u45 Z1879 45),Z5343,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),(R Z6218 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3644,(R Z7699 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u24 Z1152 24),Z4697,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2115 109),Z5494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2970,(R Z6502 u92 92),Z2970,Z2970⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4773 u8 8),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2209,Z5541,Z2209,Z2209⟩,⟨Z2998,Z6554,Z2998,Z2998⟩⟩,⟨⟨Z276,Z4248,Z276,Z276⟩,⟨(R u93 Z1493 93),(R Z4866 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z5751,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),(R (R Z6771 u68 68) u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4384,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1759,Z5266,Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z6068,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3458,(R Z7356 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z1005,Z4547,Z1005,Z1005⟩,⟨Z1962,Z5387,Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6350,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3733,(R Z7762 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4025 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1322,(R Z4793 u8 8),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5579,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3042,Z6588,Z3042,Z3042⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4302,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1527 93),(R Z4895 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2478 108),Z5855,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3297,(R (R Z6834 u68 68) u92 92),Z3297,Z3297⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4415,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1809 103),Z5300,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z6126 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,(R (R Z7521 u64 64) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z1065,Z4594,Z1065,Z1065⟩,⟨(R u103 Z2013 103),Z5426,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2843 56),Z6396,(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3774,Z7810,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4046 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1376 27),(R Z4813 u8 8),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2313 109),Z5637,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3079,(R Z6626 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z383,Z4325,Z383,Z383⟩,⟨(R u29 Z1569 29),Z5211,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z5980 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,(R (R Z6873 u64 64) u68 68),Z3323,Z3323⟩⟩,⟨⟨Z931,Z4449,Z931,Z931⟩,⟨Z1845,Z5325,Z1845,Z1845⟩,⟨(R Z2676 u120 120),(R Z6182 u74 74),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3615,(R (R Z7587 u64 64) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z1128,Z4666,Z1128,Z1128⟩,⟨(R u103 Z2057 103),Z5463,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2939 113),Z6436,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R Z4835 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z5722,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6680,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z530,Z4359,Z530,Z530⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5232,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6020 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,(R (R Z7127 u64 64) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z986 u91 91),Z4519,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1905 109),Z5351,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2737 56),(R Z6228 u74 74),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3651,(R (R Z7722 u64 64) u92 92),Z3651,Z3651⟩⟩,⟨⟨Z1160,Z4706,Z1160,Z1160⟩,⟨(R u109 Z2128 109),Z5501,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2976,(R Z6514 u92 92),Z2976,Z2976⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4007 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4778 u8 8),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u108 Z2217 108),Z5549,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u27 Z3006 27),Z6562,(R u27 Z3006 27),(R u27 Z3006 27)⟩⟩,⟨⟨Z286,Z4254,Z286,Z286⟩,⟨(R u93 Z1497 93),(R Z4871 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z5780,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3242,(R Z6800 u68 68),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z811 80),Z4394,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1763,Z5271,Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6082,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,(R (R Z7376 u64 64) u75 75),Z3464,Z3464⟩⟩,⟨⟨Z1009,Z4551,Z1009,Z1009⟩,⟨Z1968,Z5402,Z1968,Z1968⟩,⟨(R u56 Z2789 56),Z6362,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3741,Z7772,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1330,(R Z4798 u8 8),Z1330,Z1330⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5598,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3049 u91 91),(R Z6598 u64 64),(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨Z332,Z4307,Z332,Z332⟩,⟨(R u93 Z1533 93),(R Z4902 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z5867,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,(R Z6842 u68 68),Z3306,Z3306⟩⟩,⟨⟨Z894,Z4419,Z894,Z894⟩,⟨Z1821,Z5305,Z1821,Z1821⟩,⟨(R u56 Z2645 56),Z6136,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3521,Z7540,Z3521,Z3521⟩⟩,⟨⟨(R u93 Z1082 93),Z4604,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),Z5433,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6408 u92 92),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3801,Z7835,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4193,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1383 27),(R Z4819 u8 8),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2317 109),Z5646,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u108 Z3084 108),Z6656,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z5992 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R Z6903 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z936,Z4459,Z936,Z936⟩,⟨Z1850,Z5331,Z1850,Z1850⟩,⟨(R Z2680 u120 120),(R Z6196 u74 74),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3620,(R Z7622 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z1142 u88 88),Z4672,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2065 103),Z5471,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2950,Z6444,Z2950,Z2950⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4227,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1476 29),(R Z4850 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2363 109),Z5733,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6690,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4363,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3382,(R Z7169 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z991,Z4529,Z991,Z991⟩,⟨Z1924,Z5367,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R Z6242 u75 75),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3661,(R (R Z7729 u64 64) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z1193,Z4723,Z1193,Z1193⟩,⟨Z2156,Z5508,Z2156,Z2156⟩,⟨Z2984,(R Z6524 u92 92),Z2984,Z2984⟩,(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4012 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1286 93),(R Z4783 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z5556,Z2229,Z2229⟩,⟨(R u27 Z3012 27),(R Z6568 u64 64),(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨(R Z295 u78 78),Z4270,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4884 u8 8),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5802,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3259,(R Z6810 u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z823 80),Z4402,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1787 u39 39),Z5280,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z6090,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,Z7493,Z3489,Z3489⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4564,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1973,Z5407,Z1973,Z1973⟩,⟨Z2828,Z6372,Z2828,Z2828⟩,⟨Z3760,Z7785,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4803 u8 8),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2285 108),Z5603,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3054,Z6608,Z3054,Z3054⟩⟩,⟨⟨(R u103 Z336 103),Z4313,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1555 29),Z5195,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z5958 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3314 u120 120),(R Z6850 u68 68),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z908,Z4431,Z908,Z908⟩,⟨Z1828,Z5312,Z1828,Z1828⟩,⟨Z2652,Z6150,Z2652,Z2652⟩,⟨Z3572,Z7544,Z3572,Z3572⟩⟩,⟨⟨(R u24 Z1096 24),Z4620,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 Z2027 103),Z5441,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6416,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3830,Z7846,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4199,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1415 27),(R Z4824 u8 8),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2321 109),Z5711,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u108 Z3092 108),Z6664,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u14 Z466 14),Z4336,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5221,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6000 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R Z7000 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u27 Z954 27),Z4465,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1858 108),Z5338,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2693 49),(R Z6210 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3637,(R Z7688 u92 92),Z3637,Z3637⟩⟩,⟨⟨Z1146,Z4687,Z1146,Z1146⟩,⟨Z2083,Z5479,Z2083,Z2083⟩,⟨Z2962,(R Z6495 u92 92),Z2962,Z2962⟩,Z3877⟩⟩,⟨⟨⟨Z244,Z4234,Z244,Z244⟩,⟨(R u93 Z1485 93),(R Z4856 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z5738,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3201,(R Z6700 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4369,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1735,Z5244,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6036 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3413,(R (R Z7256 u64 64) u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u24 Z996 24),Z4534,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1937,Z5373,Z1937,Z1937⟩,⟨Z2770,(R Z6262 u75 75),Z2770,Z2770⟩,⟨Z3675,(R Z7740 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z1197 u88 88),Z4728,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2165 108),Z5516,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2989,Z6534,Z2989,Z2989⟩,(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3993 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1203 24),(R Z4769 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2187 u74 74),Z5537,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2995,Z6548,Z2995,Z2995⟩⟩,⟨⟨(R u14 Z265 14),Z4244,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1490 93),(R Z4862 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5745,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3209,(R Z6712 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4381,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1753,Z5262,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z6058 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,(R (R Z7343 u75 75) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u24 Z1001 24),Z4544,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1948 u46 46),Z5383,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2781 u120 120),(R Z6286 u75 75),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3716,Z7757,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4022 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1310,(R Z4789 u8 8),Z1310,Z1310⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5574,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3030,Z6582,Z3030,Z3030⟩⟩,⟨⟨Z314,Z4280,Z314,Z314⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4891 u8 8),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u108 Z2472 108),Z5845,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3293,(R (R Z6830 u68 68) u92 92),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4411,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1797 103),Z5296,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R Z7516 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1044 29),Z4584,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2009 103),Z5417,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),Z6386,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3765,Z7803,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4043 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1368 27),(R Z4810 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2302 45),Z5614,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6618,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4318,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5207,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u113 Z2510 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,(R (R Z6862 u64 64) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z924,Z4446,Z924,Z924⟩,⟨(R Z1839 u44 44),Z5318,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2670,(R Z6168 u64 64),Z2670,Z2670⟩,⟨Z3596,(R Z7582 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u24 Z1108 24),Z4662,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u56 Z2042 56),Z5459,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),Z6430,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4211,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1426,(R Z4831 u8 8),Z1426,Z1426⟩,⟨(R u109 Z2326 109),Z5718,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6674,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u27 Z524 27),Z4352,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6014 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3353,(R Z7035 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z983 u91 91),Z4516,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u45 Z1880 45),Z5345,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,(R Z6220 u74 74),Z2731,Z2731⟩,⟨Z3645,(R (R Z7704 u64 64) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u24 Z1154 24),Z4700,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2116 109),Z5497,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2971,(R Z6504 u92 92),Z2971,Z2971⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4774 u8 8),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2210 u44 44),Z5542,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩,⟨⟨Z277,Z4250,Z277,Z277⟩,⟨(R u93 Z1494 93),(R Z4867 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5752,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),(R (R Z6773 u68 68) u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4386,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1760,Z5267,Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z6070,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,(R (R Z7361 u64 64) u75 75),Z3460,Z3460⟩⟩,⟨⟨(R u24 Z1006 24),Z4548,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1963,Z5388,Z1963,Z1963⟩,⟨Z2785,Z6352,Z2785,Z2785⟩,⟨Z3735,(R Z7765 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4027 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1323,(R Z4794 u8 8),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5580,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3046,Z6590,Z3046,Z3046⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4303,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1528 93),(R Z4896 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5856,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3300,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4416,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z5301,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z6128 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3506,Z7523,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),Z5428,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6398 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3793,(R Z7811 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4047 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1378 27),(R Z4815 u8 8),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u109 Z2314 109),Z5638,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R Z6627 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z388 80),Z4326,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1581 93),Z5212,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R Z6876 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z932,Z4450,Z932,Z932⟩,⟨(R u108 Z1846 108),Z5327,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2677 u120 120),(R (R Z6190 u74 74) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3616,Z7591,Z3616,Z3616⟩⟩,⟨⟨Z1139,Z4667,Z1139,Z1139⟩,⟨(R u103 Z2058 103),Z5464,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,Z6438,Z2942,Z2942⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4219,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1469 29),(R Z4836 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z5723,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6682,Z3158,Z3158⟩⟩,⟨⟨(R u27 Z531 27),Z4360,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5233,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6022 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3372,(R Z7162 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z988 u91 91),Z4520,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z1906 109),Z5363,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2746 56),(R (R Z6230 u64 64) u74 74),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3653,(R Z7724 u92 92),Z3653,Z3653⟩⟩,⟨⟨Z1167,Z4707,Z1167,Z1167⟩,⟨Z2133,Z5502,Z2133,Z2133⟩,⟨Z2978,(R Z6516 u92 92),Z2978,Z2978⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4008 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4779 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2220 108),Z5550,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u27 Z3008 27),Z6564,(R u27 Z3008 27),(R u27 Z3008 27)⟩⟩,⟨⟨Z289,Z4258,Z289,Z289⟩,⟨(R u93 Z1498 93),(R Z4873 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z5786,Z2435,Z2435⟩,⟨Z3245,(R Z6801 u68 68),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4399,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1765,Z5274,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6084,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,(R (R Z7387 u64 64) u75 75),Z3465,Z3465⟩⟩,⟨⟨Z1019,Z4552,Z1019,Z1019⟩,⟨Z1969,Z5403,Z1969,Z1969⟩,⟨(R u56 Z2791 56),Z6366,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4031 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1342,(R Z4799 u8 8),Z1342,Z1342⟩,⟨(R u108 Z2282 108),Z5599,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3050 u91 91),(R Z6599 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u103 Z333 103),Z4309,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1535 93),(R Z4903 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z5868,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3309,(R Z6846 u68 68),Z3309,Z3309⟩⟩,⟨⟨Z904,Z4425,Z904,Z904⟩,⟨Z1822,Z5306,Z1822,Z1822⟩,⟨(R u56 Z2646 56),Z6138,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3540,Z7541,Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1083 93),Z4612,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2024 103),Z5434,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2852 56),Z6410,(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3823,(R Z7841 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4194,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1384 27),(R Z4820 u8 8),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2318 109),Z5651,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u108 Z3086 108),Z6658,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4333,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),Z5217,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R Z5994 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3331,Z6946,Z3331,Z3331⟩⟩,⟨⟨(R u27 Z941 27),Z4460,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1852 108),Z5334,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2681,(R Z6198 u74 74),Z2681,Z2681⟩,⟨Z3632,Z7625,Z3632,Z3632⟩⟩,⟨⟨(R Z1143 u88 88),Z4676,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2069,Z5474,Z2069,Z2069⟩,⟨Z2958,(R Z6446 u64 64),Z2958,Z2958⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1477 29),(R Z4852 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2381 u78 78),Z5735,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3183 u46 46),Z6694,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4364,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z5238,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6030,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3384,(R Z7207 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z992,Z4531,Z992,Z992⟩,⟨Z1931,Z5368,Z1931,Z1931⟩,⟨Z2754,(R (R Z6252 u75 75) u92 92),Z2754,Z2754⟩,⟨Z3668,Z7733,Z3668,Z3668⟩⟩,⟨⟨Z1194,Z4724,Z1194,Z1194⟩,⟨(R (R Z2157 u44 44) u46 46),Z5510,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2985,(R Z6528 u92 92),Z2985,Z2985⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4013 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1287 93),(R Z4784 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2241 u75 75),Z5567,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3016,Z6570,Z3016,Z3016⟩⟩,⟨⟨(R Z297 u78 78),Z4272,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1504 29),(R Z4886 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5808,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3260,(R Z6812 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4403,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1788 u39 39),Z5282,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6092,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,Z7495,Z3491,Z3491⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4568,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1974,Z5409,Z1974,Z1974⟩,⟨(R u103 Z2829 103),Z6378,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3761,(R Z7786 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4039 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4804 u8 8),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5605,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3056,Z6610,Z3056,Z3056⟩⟩,⟨⟨(R u103 Z341 103),Z4314,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1556 29),Z5197,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z5960 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u120 120),(R Z6854 u68 68),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨Z1830,Z5313,Z1830,Z1830⟩,⟨Z2662,Z6154,Z2662,Z2662⟩,⟨Z3575,(R Z7545 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u24 Z1099 24),Z4651,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2028 103),Z5454,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6418,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3843,(R Z7847 u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4200,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u27 Z1417 27),(R Z4825 u8 8),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2322 109),Z5712,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u108 Z3095 108),Z6666,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u14 Z476 14),Z4341,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u80 Z1642 80),Z5222,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2522,(R Z6006 u68 68),Z2522,Z2522⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z959,Z4466,Z959,Z959⟩,⟨(R u108 Z1861 108),Z5339,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2705,(R Z6212 u74 74),Z2705,Z2705⟩,⟨Z3639,(R Z7689 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z1147 u88 88),Z4688,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z5489,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2963,(R Z6496 u92 92),Z2963,Z2963⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4235,Z247,Z247⟩,⟨(R u93 Z1486 93),(R Z4857 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z5740,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3205,Z6704,Z3205,Z3205⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4370,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1736,Z5246,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6038 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,(R (R Z7271 u64 64) u74 74),Z3417,Z3417⟩⟩,⟨⟨Z997,Z4535,Z997,Z997⟩,⟨Z1940,Z5375,Z1940,Z1940⟩,⟨Z2777,(R Z6270 u75 75),Z2777,Z2777⟩,⟨Z3677,Z7742,Z3677,Z3677⟩⟩,⟨⟨(R Z1198 u88 88),Z4729,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2170,Z5532,Z2170,Z2170⟩,⟨Z2990,Z6536,Z2990,Z2990⟩,(R Z3989 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34533 ok34533)

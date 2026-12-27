import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s28879 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1135006073083625524) (lf 286727) (lf 286727)) (node (lf 128105521160329) (lf 9298167914032467279916) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 972885282054144068) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648378493627318318) (lf 9076861025044543668262) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 13624270987) (lf 6641611578635998052380) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520925874) (lf 7896107283534492270646) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9003002018649834406084) (lf 7231763262812585050120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597305) (lf 9076897092324469669996) (lf 7852597305) (lf 7852597305))) (node (node (lf 14295670933) (lf 7895990176750040891422) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 7674521151578461880332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260709)) (node (node (lf 12819095695) (lf 7822284270745919422504) (lf 12819095695) (lf 12819095695)) (node (lf 117111747289221) (lf 1130511268542185492) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 7969822183543728963604) (lf 7047258149) (lf 7047258149)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 963880277192015939) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 7822284274044454305838) (lf 7315234853) (lf 7315234853)) (node (lf 1712271) (lf 1130531063778312272) (lf 1712271) (lf 1712271)) (node (lf 17248886993) (lf 9003056044246666379320) (lf 17248886993) (lf 17248886993))) (node (node (lf 918820095354028164) (lf 98966515908636) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 8265060184905422045248) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 972852292208590856) (lf 16577650899) (lf 16577650899)) (lf 141304224653533)) (node (node (lf 14429642899) (lf 7527172388865490616350) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 140754333794312) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 9076626823570268815372) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 1400995) (lf 116559507521576) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 107762541953060) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 9076734915458884042774) (lf 7047274535) (lf 7047274535)) (lf 810737553593761820))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 123156980039726) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 140754334449752) (lf 15101206729) (lf 15101206729)) (node (lf 8389566549) (lf 9002983993249698086980) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435940877) (lf 7822338307344378200092) (lf 5435940877) (lf 5435940877)) (node (lf 4362543145) (lf 116561655005256) (lf 4362543145) (lf 4362543145)) (node (lf 12691792317210438565960) (lf 8707691939896383438856) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326211)) (node (node (lf 12416376969) (lf 7084324435803647606824) (lf 12416376969) (lf 12416376969)) (node (lf 12953575599) (lf 1044920335097200652) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 9076842996352382992396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539287)) (node (node (lf 127005338443943) (lf 7822230229749414133804) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490495625) (lf 828753601303609382) (lf 13490495625) (lf 13490495625)) (node (lf 13282128667113555558440) (lf 1062950674377408548) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 774711505823563816))) (node (node (node (lf 1122313) (lf 7379454319987958022172) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 109963242962996) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 140754334695542) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041811574325428) (lf 1153051260938453072) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46732801122323) (lf 7084306415907579953182) (lf 46732801122323) (lf 46732801122323)) (node (lf 516123) (lf 138553498501216) (lf 516123) (lf 516123)) (node (lf 680011) (lf 9076770936559321677832) (lf 680011) (lf 680011)) (lf 3227927)) (node (node (lf 1269907) (lf 6715425583125804515368) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 1130511268139532302) (lf 680003) (lf 680003)) (node (lf 827427) (lf 8560226076996030562318) (lf 827427) (lf 827427)) (lf 3195235)) (node (node (lf 2751782921) (lf 105564659515436) (lf 2751782921) (lf 2751782921)) (node (lf 15772262603) (lf 1130511270958104632) (lf 15772262603) (lf 15772262603)) (node (lf 16980484331) (lf 140753058463780) (lf 16980484331) (lf 16980484331)) (lf 11543085091)))) (node (node (node (node (lf 1138821) (lf 963870381587324982) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468488) (lf 7822230230848925761582) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629957) (lf 1130531062973005892) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 8781532985775163473976) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020136461) (lf 7527055294175667142684) (lf 3020136461) (lf 3020136461)) (node (lf 1098981675520925844) (lf 112162400469046) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9003002017000365523092) (lf 8707502788712033533960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693417238545760312)) (node (node (lf 117110136283269) (lf 8264952079822667284510) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 1130522262853320712) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 936825693676011532) (lf 8389402717) (lf 8389402717)) (lf 3211559)) (node (node (lf 12953313437) (lf 7527172394363048755240) (lf 12953313437) (lf 12953313437)) (node (lf 1026932878649892996) (lf 1130531059751780372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564517) (lf 9002947938064399990804) (lf 7852564517) (lf 7852564517)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 963882476215304259) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961386) (lf 7527172397661583638574) (lf 129754989961386) (lf 129754989961386)) (node (lf 1958111) (lf 1130534362313244752) (lf 1958111) (lf 1958111)) (node (lf 140753462198480) (lf 9076897063737167347768) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1171471) (lf 100066027552796) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 1107960283042971656) (lf 16577650839) (lf 16577650839)) (lf 9445872513899808129212)) (node (node (lf 12282159239) (lf 7822338308443889827870) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 85221546688524) (lf 16980091061) (lf 16980091061)) (node (lf 9298167940976408625308) (lf 8560172032700990390284) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 118757658394660) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 9076861016248450646038) (lf 16040927463) (lf 16040927463)) (lf 1008895937198424092))) (node (node (node (lf 1543626759) (lf 6641539521041959993372) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260750) (lf 8264961099116549947444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 1130534363923857512) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 9076861041537218084932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 106505) (lf 112160655638556) (lf 106505) (lf 106505)) (node (lf 106115288719529) (lf 9298113888429124780108) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 8560172030501967134728) (lf 123709622509769) (lf 123709622509769)) (lf 3547567)) (node (node (lf 12416360585) (lf 8264916056523206393896) (lf 12416360585) (lf 12416360585)) (node (lf 864796144030826654) (lf 1071941932861472780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401323098192) (lf 747675606019506190) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473755)) (node (node (lf 127005875364007) (lf 7084369473998944649260) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 936839992360697894) (lf 15638143177) (lf 15638143177)) (node (lf 15638241449) (lf 1044942872669356068) (lf 15638241449) (lf 15638241449)) (lf 1008898686447255592))) (node (node (node (lf 11342520455) (lf 9297915703657241051164) (lf 11342520455) (lf 11342520455)) (node (lf 16308953267) (lf 8265096207105371308084) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 6789032397843495747592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 9003056061838852423768) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981046450943836164) (lf 6420241643651337650206) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548467) (lf 1130481580922486792) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 1153056753664835592) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 10478164998020038606868) (lf 8264952085320225423400) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412128261) (lf 1130522263255973902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1153035863346249742) (lf 1990885) (lf 1990885)) (lf 3342697)) (node (node (lf 3825541157) (lf 109962706092076) (lf 3825541157) (lf 3825541157)) (node (lf 15772246155) (lf 1044936279022436408) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 8560118003799113007142) (lf 139104127639725) (lf 139104127639725)) (lf 819750794189783086)))) (node (node (node (node (lf 1204359) (lf 954868679756505152) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 98967723868206) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 1130534361507938372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936173) (lf 8560226100085774745656) (lf 17248936173) (lf 17248936173))) (node (node (lf 95118293049483) (lf 9297942725255005323292) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 123157516910646) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856315822162) (lf 7674512142180183867400) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2056427)) (node (node (lf 47830836371475) (lf 7527091324072197799966) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 1130533257969762312) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 140746883891212) (lf 8389369933) (lf 8389369933)) (lf 3424565)) (node (node (lf 1843357) (lf 109962437656616) (lf 1843357) (lf 1843357)) (node (lf 1892553) (lf 882790749182656534) (lf 1892553) (lf 1892553)) (node (lf 15638241477) (lf 9076861015148939018260) (lf 15638241477) (lf 15638241477)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 963886874261880899) (lf 4630814725) (lf 4630814725)) (node (lf 129754989961356) (lf 7896125293534955274286) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 140751448268880) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 8560226106682844512324) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 7896071240443822080028) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 7969741112153366380552) (lf 5973401685) (lf 5973401685)) (lf 17248821441)) (node (node (lf 118209782210711) (lf 8265096195010743402526) (lf 118209782210711) (lf 118209782210711)) (node (lf 9298023808193998979228) (lf 828747552983023628) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 8707800028486463782924) (lf 6376054815) (lf 6376054815)) (lf 3457353)) (node (node (lf 30239724216359) (lf 7379481350381815316524) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 129752774836260) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 972868784883023908) (lf 16577847527) (lf 16577847527)) (lf 756694358199435294))) (node (node (node (lf 11208302727) (lf 7822131141761518780444) (lf 11208302727) (lf 11208302727)) (node (lf 4362461229) (lf 7527136372163099492404) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 1130534364192292972) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 8707836094666878156880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023080049508360) (lf 8265105201110486532124) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953526453) (lf 123158993305676) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 7969930263337716285448) (lf 15101272277) (lf 15101272277)) (lf 3293449)) (node (node (lf 1777801) (lf 6715398561528040243240) (lf 1777801) (lf 1777801)) (node (lf 12953575609) (lf 140747891376140) (lf 12953575609) (lf 12953575609)) (node (lf 17248821469) (lf 7674674275065304383502) (lf 17248821469) (lf 17248821469)) (lf 3375457)) (node (node (lf 8486322021408760414342) (lf 9297978762848117375020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 1130531060959739942) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1071971067906097188) (lf 16040960235) (lf 16040960235)) (lf 810742501865848876))) (node (node (node (lf 13490266249) (lf 6715389547731715719196) (lf 13490266249) (lf 13490266249)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 8559919828922833928200) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805122822326) (lf 9076897081329353392216) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14295408787) (lf 7379472335485979164702) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 1130485978969063432) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 7969633027961332547596) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 14832345229) (lf 7527091329569755938856) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 1071941932995690510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 9076842997451894620174) (lf 1892515) (lf 1892515)) (lf 3342701)) (node (node (lf 57728185999397) (lf 9298077842039919706156) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 1071957876786708536) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 8560172046994641551398) (lf 15906676909) (lf 15906676909)) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 1135012670153392192) (lf 1335443) (lf 1335443)) (node (lf 15771984011) (lf 8264961095818015064110) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 140754334285892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936145) (lf 8560262128882793775160) (lf 17248936145) (lf 17248936145))) (node (node (lf 112710479093893) (lf 7379508363183486566428) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 9298059838636526469184) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054551) (lf 9076473698983914684424) (lf 14967054551) (lf 14967054551)) (lf 14020088513050138345532)) (node (node (lf 10256777031044682629126) (lf 7822284265248361283614) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 1130537656016338952) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 7674674273965792755724) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 319523) (lf 112161460944936) (lf 319523) (lf 319523)) (node (lf 1892567) (lf 91269867290660) (lf 1892567) (lf 1892567)) (node (lf 1099008067021611204) (lf 1062931982679572502) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 711654505380560924))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 116559910174766) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 1130533263338471512) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 1153035866970128452) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745353871) (lf 7527172387765978988572) (lf 11745353871) (lf 11745353871)) (node (lf 3825655849) (lf 7822338331533634011208) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 7231952413996934955016) (lf 53332287332425) (lf 53332287332425)) (lf 3195139)) (node (node (lf 10134659209) (lf 138549069316126) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 936833944040112140) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 8560262104693537964044) (lf 14967038111) (lf 14967038111)) (lf 3424597)) (node (node (lf 88859811120682653817520134) (lf 95669054717996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 138005084799012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 140748628738084) (lf 16577781927) (lf 16577781927)) (lf 963857187447791646))) (node (node (node (lf 1171591) (lf 6346436651858344083484) (lf 1171591) (lf 1171591)) (node (lf 368681) (lf 9298023803242437673012) (lf 368681) (lf 368681)) (node (lf 16309182611) (lf 140754334613612) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 9003056057440805912656) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161436819) (lf 6346436652957855711262) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 123159530176596) (lf 516157) (lf 516157)) (node (lf 778333) (lf 9076734907762302648328) (lf 778333) (lf 778333)) (lf 3195157)) (node (node (lf 237595) (lf 7822203205952626606120) (lf 237595) (lf 237595)) (node (lf 17248559289) (lf 85221680906254) (lf 17248559289) (lf 17248559289)) (node (lf 9445746397716005191888) (lf 9076626824669780443150) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490145)) (node (node (lf 31338833174565) (lf 7822284272944942678060) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 1130534359494672422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1044953867785797668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918828892922937388))) (node (node (node (lf 9597722763) (lf 7822194192156302082076) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 7822284278442500816950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 5534662808028219293704) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815065) (lf 9076897090125446414440) (lf 7986815065) (lf 7986815065))) (node (node (lf 12147990677) (lf 9297933719155262193694) (lf 12147990677) (lf 12147990677)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403)) (lf 3522847)) (node (node (lf 10551960965571011592206) (lf 9297978760649094119464) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 137998641692692) (lf 112713432342661) (lf 112713432342661)) (node (lf 1089999768121016482) (lf 936830091722522644) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3285391)) (node (node (lf 7046766601) (lf 9298113870836938735660) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939107644646129676) (lf 140754334187576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 8781587019075087368230) (lf 139104127590605) (lf 139104127590605)) (lf 954862087988478004))))) (node (node (node (node (node (lf 286739) (lf 12080930868) (lf 286739) (lf 286739)) (node (lf 101166412513416) (lf 123156845821996) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912724033677) (lf 972885279906660420) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958123) (lf 7674728341350577111096) (lf 1958123) (lf 1958123))) (node (node (lf 7453250302387237781643) (lf 6715398554930970476572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 9298059833138968330294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 7674485120582419595272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852466233) (lf 1153056760912593012) (lf 7852466233) (lf 7852466233))) (node (node (lf 99516339626117) (lf 95668115193886) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056347) (lf 936833943771676680) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 8707538819708075819020) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 14966579343) (lf 8265006128515753967656) (lf 14966579343) (lf 14966579343)) (node (lf 125908377182341) (lf 936833944576983060) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 7674728321559367811092) (lf 7315693637) (lf 7315693637)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 1135017068199903304) (lf 2483101701) (lf 2483101701)) (node (lf 7315234829) (lf 7896071250339426730030) (lf 7315234829) (lf 7315234829)) (node (lf 16040730767) (lf 1062963871671484496) (lf 16040730767) (lf 16040730767)) (node (lf 1153052362330144976) (lf 9076843020541638803512) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 918828891447050372) (lf 7084369465202851627036) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 9298077853035035983936) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 1044909887320260616) (lf 14430134423) (lf 14430134423)) (lf 9445872513900345131228)) (node (node (lf 10671546503) (lf 7822320294045380313118) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 698136016963354636) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1153022669072302092) (lf 16980353229) (lf 16980353229)) (lf 3522881)) (node (node (lf 1466531) (lf 8265105207707556298792) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 138001863180324) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 9002983967960930648086) (lf 7986864231) (lf 7986864231)) (lf 819744752848519196))) (node (node (node (lf 1006706695) (lf 16912449603) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 138550143057966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712329) (lf 1062977065811017832) (lf 1712329) (lf 1712329)) (node (lf 8389566517) (lf 1153040265016705092) (lf 8389566517) (lf 8389566517))) (node (node (lf 122889) (lf 7896125283639350624284) (lf 122889) (lf 122889)) (node (lf 106115288719541) (lf 117661166649416) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 9002839845076273135624) (lf 123709622509781) (lf 123709622509781)) (lf 3350935)) (node (node (lf 1220745) (lf 7379472340983537303592) (lf 1220745) (lf 1220745)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 9076861010750892507148) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211609)) (node (node (lf 100616656707719) (lf 8264952087519248678956) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564335817) (lf 1130504672680280102) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 140749836845092) (lf 15638257865) (lf 15638257865)) (lf 783718705078321192))) (node (node (node (lf 2751537159) (lf 7527028272577902870556) (lf 2751537159) (lf 2751537159)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 5239505895649074839560) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 9076897076931306881104) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 7822176178857304195102) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007679) (lf 698134917183275016) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 1153040260990173192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277079)) (node (node (lf 1269899) (lf 7084360464600666636328) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 936833944174329870) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 8781587005880947834894) (lf 843843) (lf 843843)) (lf 3178857)) (node (node (lf 7046766631) (lf 7527172396562072010796) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 936849887965347896) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 140753863868452) (lf 15906726093) (lf 15906726093)) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468488) (lf 7896017207143898185774) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121509793800333) (lf 1062957274601717828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 9076680890955053170744) (lf 1958063) (lf 1958063))) (node (node (lf 5167620109) (lf 7822203199355556839452) (lf 5167620109) (lf 5167620109)) (node (lf 1499191) (lf 8265096208204882935862) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 8781289765007005958152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1024123)) (node (node (lf 7822230220957683957892) (lf 9297969747952281223198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 1044920334828765192) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 972854491231846412) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 1581215) (lf 7822320299542938452008) (lf 1581215) (lf 1581215)) (node (lf 1026937276696404100) (lf 1130537656821645332) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6778560549) (lf 9076734914359372414996) (lf 6778560549) (lf 6778560549)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 1008918473160097859) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 7822320302841473335342) (lf 129753983303820) (lf 129753983303820)) (node (lf 1826959) (lf 1130537660848177232) (lf 1826959) (lf 1826959)) (node (lf 140753462165712) (lf 1153055657374416952) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 2080497675) (lf 7379562406379015110684) (lf 2080497675) (lf 2080497675)) (node (lf 9076626847213796245654) (lf 9298113881832055013440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 140746615455752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9335178535360133824700)) (node (node (lf 14429642887) (lf 7896125284738862252062) (lf 14429642887) (lf 14429642887)) (node (lf 12684992669) (lf 137998104821772) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1153029266142167052) (lf 1826911) (lf 1826911)) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 138549740404776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 138003205521444) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1153056754604359702) (lf 16577798375) (lf 16577798375)) (lf 1134996726765027356))) (node (node (node (lf 2617368583) (lf 6715326497336932417564) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664227982) (lf 9297978767246163886132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 1130537662458789992) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576181) (lf 1153051260133146692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435924489) (lf 7896161312436369653788) (lf 5435924489) (lf 5435924489)) (node (lf 12953526455) (lf 116561923440716) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 9002893888271801679880) (lf 15101272279) (lf 15101272279)) (lf 3383707)) (node (node (lf 14563844233) (lf 9297933724652820332584) (lf 14563844233) (lf 14563844233)) (node (lf 1581121) (lf 1098963530625744908) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 936826793187639310) (lf 17248821471) (lf 17248821471)) (lf 3490139)) (node (node (lf 6715398561535624495238) (lf 7379517379178834346028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270217) (lf 1130517866820010022) (lf 14564270217) (lf 14564270217)) (node (lf 15638012073) (lf 972891874627551268) (lf 15638012073) (lf 15638012073)) (lf 1134999476013858856))) (node (node (node (lf 11342520453) (lf 92369446043676) (lf 11342520453) (lf 11342520453)) (node (lf 16308920467) (lf 9298113875234985246772) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 7231754255613330292744) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259798) (lf 9076843038133824847960) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182981059645083369476) (lf 6641602572536254922782) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 698139315229851656) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 6789041407241773760524) (lf 2056413) (lf 2056413)) (lf 3440925)) (node (node (lf 10478164998020038606860) (lf 9297969753449839362088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115943860034904130) (lf 1044920335231418382) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 8560262105793049591822) (lf 1876131) (lf 1876131)) (lf 3178861)) (node (node (lf 2751766537) (lf 7822338316140471222316) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 1130531062167699512) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1153022670817132582) (lf 130307900154029) (lf 130307900154029)) (lf 918829992434565166)))) (node (node (node (node (lf 1335431) (lf 963875879145463872) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 7527091332868290822190) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 1130537660042870852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960209) (lf 8707800052675719594040) (lf 16040960209) (lf 16040960209))) (node (node (lf 112710479093899) (lf 95667980976156) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996333166656897046) (lf 9076464691784659927048) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 2072701)) (node (node (lf 47832446984211) (lf 100066161770526) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074909) (lf 1071941932593037320) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 7674593209172499939340) (lf 6241755165) (lf 6241755165)) (lf 3424567)) (node (node (lf 1843393) (lf 7822338313941447966760) (lf 1843393) (lf 1843393)) (node (lf 1646727) (lf 1130522263792844822) (lf 1646727) (lf 1646727)) (node (lf 16443613413) (lf 1153055654958497812) (lf 16443613413) (lf 16443613413)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 1135023665269669972) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 140754334384208) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 8707800059272789360708) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 8265006121918684200988) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 9298167925027583557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 9002758780282980319240) (lf 53332287348809) (lf 53332287348809)) (lf 141304157438144)) (node (node (lf 118209782145159) (lf 116558836432926) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 1130504670935449612) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9002947933666353479692) (lf 15101321431) (lf 15101321431)) (lf 3391821)) (node (node (lf 88858040197222780681601030) (lf 7527055302971760164908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 138004547862564) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 1044926379994693668) (lf 1958119) (lf 1958119)) (lf 774708756708950046))) (node (node (node (lf 1122439) (lf 7895918118056491204636) (lf 1122439) (lf 1122439)) (node (lf 385069) (lf 7822284277342989189172) (lf 385069) (lf 385069)) (node (lf 14295916691) (lf 1130537662727225452) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 9002983999846767853648) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 138552156323916) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 8560226073697495678984) (lf 14564368585) (lf 14564368585)) (lf 3326217)) (node (node (lf 1777849) (lf 7084333443002902364200) (lf 1777849) (lf 1777849)) (node (lf 17248559295) (lf 140746884603916) (lf 17248559295) (lf 17248559295)) (node (lf 15101272273) (lf 7969822180245194080270) (lf 15101272273) (lf 15101272273)) (lf 3408225)) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1062940781927301158) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1098992666072973348) (lf 15906726091) (lf 15906726091)) (lf 864785690750451747))) (node (node (node (lf 900812293645844612) (lf 7084324429206577840156) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864357) (lf 9298167918430513791028) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 9076428662987640897544) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913385) (lf 1153055659521900632) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516339626131) (lf 7527046288075924013086) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 85221278253064) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 8559928838321111941132) (lf 2056415) (lf 2056415)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 7822239234749645635624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 1130534357884059662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9076861011850404134926) (lf 1990891) (lf 1990891)) (lf 3162479)) (node (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 1130534360702631992) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 7969930279830390702118) (lf 16980484301) (lf 16980484301)) (lf 11677491246)))) (node (node (node (node (lf 729663413244969092) (lf 12886237248) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8633859947400709554314) (lf 100067235512366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712331) (lf 972891879123910736) (lf 1712331) (lf 1712331)) (node (lf 17248919785) (lf 9002983986652628320312) (lf 17248919785) (lf 17248919785))) (node (node (lf 112711552835717) (lf 7527082315773431414812) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669491) (lf 109964048269376) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577667287) (lf 828737101985251336) (lf 16577667287) (lf 16577667287)) (lf 114852565098911132447113276)) (node (node (lf 10256777044238822162438) (lf 7896071241543333707806) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 1107970729612066824) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 7969822179145682452492) (lf 16980386013) (lf 16980386013)) (lf 3375425)) (node (node (lf 352291) (lf 7896161319033439420456) (lf 352291) (lf 352291)) (node (lf 1761415) (lf 137999849668644) (lf 1761415) (lf 1761415)) (node (lf 1892455) (lf 7231952421693516349462) (lf 1892455) (lf 1892455)) (lf 756694358065217564))) (node (node (node (lf 13221601413) (lf 1135030262339436640) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 8265105211006091182126) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 1130534362850115672) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 8560262135479863541828) (lf 16309182643) (lf 16309182643))) (node (node (lf 783713206178758790) (lf 7822320292945868685340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953542185) (lf 9298077857433082495048) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 7674674271766769500168) (lf 6510288981) (lf 6510288981)) (lf 3219847)) (node (node (lf 1237129) (lf 6420241649148895789096) (lf 1237129) (lf 1237129)) (node (lf 4228309023) (lf 1130517865075179532) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 8707836057283482812428) (lf 1826975) (lf 1826975)) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 7084360466799689891884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 138005219033124) (lf 14027399365) (lf 14027399365)) (node (lf 1892519) (lf 882806686598234148) (lf 1892519) (lf 1892519)) (lf 1008893184392585246))) (node (node (node (lf 11208417415) (lf 6420223628153316507676) (lf 11208417415) (lf 11208417415)) (node (lf 532525) (lf 105565196386356) (lf 532525) (lf 532525)) (node (lf 1089988771796639890) (lf 140754334629998) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135041812513849524) (lf 9076843033735778336848) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7748434236364146507923) (lf 6420223629252828135454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 138552693194836) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1153035862943596552) (lf 761939) (lf 761939)) (lf 3277077)) (node (node (lf 253979) (lf 8264925063722461151272) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 747682759824424974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1153022669206519822) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 22542605918217) (lf 7896071249239915102252) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1130538757541249062) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1062968266563715108) (lf 1941613) (lf 1941613)) (lf 963864884029186092))) (node (node (node (lf 11476770955) (lf 7895981168451274506268) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 8265006136212335362102) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206597) (lf 639585916293333000) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815033) (lf 1153055660595642472) (lf 7986815033) (lf 7986815033))) (node (node (lf 14295474325) (lf 94568603549726) (lf 14295474325) (lf 14295474325)) (node (lf 1466523) (lf 828747552714588168) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 8707529812508821061644) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 10551960982613777399830) (lf 100066832859176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 828747553519894548) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7674593213570546450452) (lf 1876069) (lf 1876069)) (lf 3342703)) (node (node (lf 101716168335497) (lf 116559775957036) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 936856485035114564) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 8560262118987189125158) (lf 139104127590573) (lf 139104127590573)) (lf 963869282075697204))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080144436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698237606) (lf 138550008840236) (lf 127555698237606) (lf 127555698237606)) (node (lf 121510062301325) (lf 1130522266879852612) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 7969876246530466807864) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 7084333436405832597532) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319124) (lf 109963377180726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406036) (lf 7969633025762309292040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7047159865)) (node (node (lf 117108525670533) (lf 7379508364282998194206) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150015983770) (lf 1130517864806744072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1153003977374351372) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 9298023796645367906344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964864197) (lf 972862741596012564) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693605) (lf 7969930269934786052116) (lf 7315693605) (lf 7315693605)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 13423108168) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 8265006131814288850990) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958091) (lf 1130533262801600592) (lf 1958091) (lf 1958091)) (node (lf 140753462198504) (lf 1153049060304551992) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 918828892453707914) (lf 7822239228152575868956) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010591510958326464662) (lf 112163071557696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716439) (lf 1062924286098178056) (lf 16577716439) (lf 16577716439)) (lf 9445872513900345131196)) (node (node (lf 12282224791) (lf 9298059819944828796958) (lf 12282224791) (lf 12282224791)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 7674728317161321299980) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 114359611818020) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 9076770944255903072278) (lf 7449927719) (lf 7449927719)) (lf 864780749122306076))) (node (node (node (lf 1543577607) (lf 6198817663272125448220) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 7379517383576880857140) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843409) (lf 1130533264412213352) (lf 1843409) (lf 1843409)) (node (lf 7852433461) (lf 9003056050843736145988) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435940873) (lf 8265060165114212745244) (lf 5435940873) (lf 5435940873)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441764553) (lf 7674728314962298044424) (lf 119311441764553) (lf 119311441764553)) (lf 3449251)) (node (node (lf 1515669) (lf 7527046293573482151976) (lf 1515669) (lf 1515669)) (node (lf 12819292319) (lf 1062934733606715404) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1153055654421626892) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359067)) (node (node (lf 127005875314855) (lf 9297969755648862617644) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 882796796832153638) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 936856480001851428) (lf 15638257833) (lf 15638257833)) (lf 810740302842593320))) (node (node (node (lf 4899282953) (lf 7822176177757792567324) (lf 4899282953) (lf 4899282953)) (node (lf 16308936883) (lf 9298077846437966217268) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 5460866824533992112136) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1153055658985029712) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 9297915704756752678942) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1130480481410842632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1153049057083326472) (lf 1827037) (lf 1827037)) (lf 3293463)) (node (node (lf 1286173) (lf 7379508369780556333096) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1130517865209397262) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 9002947934765865107470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625)) (node (node (lf 57728185999399) (lf 7822320301741961707564) (lf 57728185999399) (lf 57728185999399)) (node (lf 1925323) (lf 1130517868027969592) (lf 1925323) (lf 1925323)) (node (lf 15906726061) (lf 7231952430489609371686) (lf 15906726061) (lf 15906726061)) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 900825483422752832) (lf 1335429) (lf 1335429)) (node (lf 127555698237576) (lf 8264952088618760306734) (lf 127555698237576) (lf 127555698237576)) (node (lf 130305886822541) (lf 1130533261996294212) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 1153029269094957112) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167751181) (lf 7895990175650529263644) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 9298113876334496874550) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 9076437670186895654920) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1130531058946473992) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 1062926485121433612) (lf 8389369941) (lf 8389369941)) (lf 3309863)) (node (node (lf 1843359) (lf 7896107275837910876200) (lf 1843359) (lf 1843359)) (node (lf 1026937276964839556) (lf 1107970730417373204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906709733) (lf 9002983966861419020308) (lf 15906709733) (lf 15906709733)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 13691543628) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 109962840309806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1958031) (lf 1107999867945271376) (lf 1958031) (lf 1958031)) (node (lf 140753327947984) (lf 1153056756886061112) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 3154370575) (lf 7527136358968959959068) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 7231871349203642138632) (lf 1777753) (lf 1777753)) (lf 17249050849)) (node (node (lf 14429905047) (lf 112160789856286) (lf 14429905047) (lf 14429905047)) (node (lf 16980091053) (lf 747682759690207244) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 7969930265536739541004) (lf 6510338135) (lf 6510338135)) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 6715398563727063498796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 127553751547940) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 828753594659684388) (lf 1908967) (lf 1908967)) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 7379409283991684235292) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 100067638165556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1130538761970434152) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 1153055658179723332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 663565) (lf 9298113862040845713436) (lf 663565) (lf 663565)) (node (lf 12416639145) (lf 117661435084876) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 9076680864566774104072) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 14564139157) (lf 94569274638376) (lf 14564139157) (lf 14564139157)) (node (lf 4362575929) (lf 1130537656284774412) (lf 4362575929) (lf 4362575929)) (node (lf 141302345474265) (lf 7674593210272011567118) (lf 141302345474265) (lf 141302345474265)) (lf 3539291)) (node (node (lf 8486322024707362447522) (lf 7822239236948668891180) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012041) (lf 1130522264866586662) (lf 15638012041) (lf 15638012041)) (node (lf 1049465172316979368) (lf 1044949469739221028) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 11274838056))) (node (node (node (lf 13490004101) (lf 6420241642551826022428) (lf 13490004101) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 7674476113383164837896) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805928259766) (lf 1153049062452035672) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10537312403) (lf 6715389548831227346974) (lf 10537312403) (lf 10537312403)) (node (lf 1548443) (lf 1130484879457419272) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 7231763265011608305676) (lf 1810587) (lf 1810587)) (lf 3473693)) (node (node (lf 85837127663780156267462668) (lf 98967321215016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926090784102505085681668) (lf 1130531059349127182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 9076770939857856561166) (lf 1925351) (lf 1925351)) (lf 3244397)) (node (node (lf 7046766629) (lf 7896125292435443646508) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162629) (lf 1062950677531951160) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 7674728331454972461094) (lf 16980484325) (lf 16980484325)) (lf 963865983540813870)))) (node (node (node (node (lf 1204363) (lf 1008911880586788928) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 7822239238048180518958) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1107993270875504708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936169) (lf 9002947957855609290808) (lf 17248936169) (lf 17248936169))) (node (node (lf 112711552835723) (lf 6715425576528734748700) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 7527172407557188288576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 6124994647185017716744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675347548)) (node (node (lf 47832447049751) (lf 7379562407478526738462) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 1130534357481406472) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 8707610877302113878028) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 123158188507292) (lf 7896125290236420390952) (lf 123158188507292) (lf 123158188507292)) (node (lf 15503909065) (lf 1130531059885998102) (lf 15503909065) (lf 15503909065)) (node (lf 15906676933) (lf 1153056754470141972) (lf 15906676933) (lf 15906676933)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (node (lf 3154436111) (lf 7896161322331974303790) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 1044953871208480856) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 9002947964452679057476) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480967) (lf 9298023790048298139676) (lf 10671480967) (lf 10671480967)) (node (lf 3825655861) (lf 123158187999296) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 9076545756577952743432) (lf 6510288983) (lf 6510288983)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 117658348077086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 882790748511567884) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 9076734909961325903884) (lf 1843423) (lf 1843423)) (lf 3457357)) (node (node (lf 88859811120685952419553314) (lf 7822203208151649861676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745161) (lf 130852286480420) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1062940778772611108) (lf 16040911015) (lf 16040911015)) (lf 864777994370547742))) (node (node (node (lf 10134610055) (lf 9297870667660967264284) (lf 10134610055) (lf 10134610055)) (node (lf 385065) (lf 7896071253637961613364) (lf 385065) (lf 385065)) (node (lf 16309215443) (lf 1108015261108060268) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 9076770976141740277840) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 12953526441) (lf 117661971955796) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 8781587002582412951560) (lf 15101272265) (lf 15101272265)) (lf 3457297)) (node (node (lf 14564139145) (lf 7379481348182792060968) (lf 14564139145) (lf 14564139145)) (node (lf 12953559225) (lf 698139315632504846) (lf 12953559225) (lf 12953559225)) (node (lf 17248821465) (lf 8560117990604973473806) (lf 17248821465) (lf 17248821465)) (lf 3440993)) (node (node (lf 1384489) (lf 7379562415175108132908) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 1130533259983028262) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1107999865461932068) (lf 15906726059) (lf 15906726059)) (lf 864785697394393132))) (node (node (node (lf 1138699) (lf 7379472334386467536924) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 123157382692916) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1152998479547695112) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913369) (lf 1153056759033544792) (lf 7986913369) (lf 7986913369))) (node (node (lf 117110136283283) (lf 7822194193255813709854) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 137997836386312) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1152999579327774732) (lf 1826971) (lf 1826971)) (lf 3408159)) (node (node (lf 1302559) (lf 7896026211044618059816) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 140754333843470) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1153055654555844622) (lf 1925283) (lf 1925283)) (lf 3211631)) (node (node (lf 3825541129) (lf 7896161321232462676012) (lf 3825541129) (lf 3825541129)) (node (lf 100344237589254090412032012) (lf 1130537659237564472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484269) (lf 8560226090190170095654) (lf 16980484269) (lf 16980484269)) (lf 819754099167117364)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 7379562416274619760686) (lf 1417261) (lf 1417261)) (node (lf 1827025) (lf 1130522267685158992) (lf 1827025) (lf 1827025)) (node (lf 15906709713) (lf 9076770962947600744504) (lf 15906709713) (lf 15906709713))) (node (node (lf 112711552966797) (lf 7896017197248293535772) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 7822338327135587500096) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384919) (lf 882780298319003656) (lf 14564384919) (lf 14564384919)) (lf 141304224719085)) (node (node (lf 10671546515) (lf 9298023791147809767454) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 8707691942095406694412) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 417827) (lf 8265096200508301541416) (lf 417827) (lf 417827)) (node (lf 1892487) (lf 101165472088100) (lf 1892487) (lf 1892487)) (node (lf 7449944167) (lf 7674674279463350894614) (lf 7449944167) (lf 7449944167)) (lf 774708756574732316))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 1130537661385048152) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 8707836088069808390212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739465) (lf 9298059818845317169180) (lf 1006739465) (lf 1006739465)) (node (lf 4362543157) (lf 112163608428616) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 7969822176946659196936) (lf 5973385289) (lf 5973385289)) (lf 3260675)) (node (node (lf 1515671) (lf 6641602578033813061672) (lf 1515671) (lf 1515671)) (node (lf 4228243487) (lf 972862741059141644) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9076770938758344933388) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 100617059377319) (lf 7379508371979579588652) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 17181138980) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 936849882931986468) (lf 1908841) (lf 1908841)) (lf 10940039198))) (node (node (node (lf 1237127) (lf 6641584557038233780252) (lf 1237127) (lf 1237127)) (node (lf 532521) (lf 7527172400960118521908) (lf 532521) (lf 532521)) (node (lf 1744981) (lf 1130538762775740532) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 1153049061915164752) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1220629) (lf 6641584558137745408030) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 123159664394326) (lf 499739) (lf 499739)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323)) (lf 3162391)) (node (node (lf 1286299) (lf 9297942731852075089960) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 1130494775464869902) (lf 565315) (lf 565315)) (node (lf 876645) (lf 7674728318260832927758) (lf 876645) (lf 876645)) (lf 3539297)) (node (node (lf 57727112241189) (lf 8265006130714777223212) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996939) (lf 140754334040102) (lf 5167996939) (lf 5167996939)) (node (lf 68726792233005) (lf 1098997064119549988) (lf 68726792233005) (lf 68726792233005)) (lf 1008900885470511148))) (node (node (node (lf 13624254603) (lf 9297933718055750565916) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 9298023804341949300790) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 6124958618387998687240) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986683961) (lf 1153056760107286632) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147925125) (lf 6715398556030482104350) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 1130504670667014152) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1153002877862707212) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 10551960982613777399822) (lf 7379562412976084877352) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 1130504671472320532) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 7231952420594004721684) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 128105521160359) (lf 8265105209906579554348) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 1130517868833275972) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 9002983976757023670310) (lf 139104127393965) (lf 139104127393965)) (lf 1008905283517022260))))) (node (node (node (node (node (lf 1106053) (lf 900819991971561526) (lf 1106053) (lf 1106053)) (node (lf 127554691580040) (lf 6715425586424339398702) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323533) (lf 1044942876092203076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 8707746009480191049784) (lf 1958119) (lf 1958119))) (node (node (lf 1946263563) (lf 7379481341585722294300) (lf 1946263563) (lf 1946263563)) (node (lf 1098981675319574676) (lf 9298077847537477845046) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9002984002601856041108) (lf 8559928836122088685576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693418338862825560)) (node (node (lf 117110136348821) (lf 7527082316872943042590) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 972862740790706184) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 828739301008506892) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 1302685) (lf 105564391079976) (lf 1302685) (lf 1302685)) (node (lf 954875284611965060) (lf 1130522263658627092) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7852564549) (lf 8707800032884510294036) (lf 7852564549) (lf 7852564549)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 13422362691) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237196) (lf 105564793733166) (lf 103365704237196) (lf 103365704237196)) (node (lf 1663119) (lf 1071971070926241872) (lf 1663119) (lf 1663119)) (node (lf 130857723298000) (lf 9076861034940148318264) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 918828892453707908) (lf 8264961085922410414108) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925158) (lf 7896161332227578953792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038103) (lf 1098953083654012936) (lf 14967038103) (lf 14967038103)) (lf 9445872513900345000124)) (node (node (lf 14429708439) (lf 109961766567966) (lf 14429708439) (lf 14429708439)) (node (lf 12685058205) (lf 698140415009931276) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 7969876222341210996748) (lf 16980353181) (lf 16980353181)) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 9298167911833444024360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 138002668584996) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1153040261929697302) (lf 7986798631) (lf 7986798631)) (lf 900809546141335580))) (node (node (node (lf 2617319431) (lf 6346391615862070296604) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 7527091336166825705524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 1071984265065775208) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1153049061109858372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 663567) (lf 9298077833243826683932) (lf 663567) (lf 663567)) (node (lf 12416639157) (lf 138551887888456) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 7969876220142187741192) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 1777813) (lf 7822194198753371848744) (lf 1777813) (lf 1777813)) (node (lf 12819226783) (lf 1130533258238197772) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 6789068429939049660430) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 100617059360903) (lf 98967589650476) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399305) (lf 1130511269750145062) (lf 14027399305) (lf 14027399305)) (node (lf 15638241481) (lf 972885277557686308) (lf 15638241481) (lf 15638241481)) (lf 819747502097350696))) (node (node (node (lf 9740205152082650513412) (lf 8264898035527627112476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 6124949611188743929864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805995245751) (lf 8707908156658962727000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182836931262867980292) (lf 92369580261406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564861) (lf 698136016694919176) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 9076861008551869251592) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 10478164980977407000588) (lf 7822230227550390878248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 42336097181701) (lf 972862741193359374) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 9076734911060837531662) (lf 1892581) (lf 1892581)) (lf 3309929)) (node (node (lf 57727112241161) (lf 9298059827641410191404) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 1130522266074546232) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 7674674288259443916838) (lf 139104127639757) (lf 139104127639757)) (lf 810743601377476654)))) (node (node (node (node (lf 1138823) (lf 918839882200670272) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 9297969756748374245422) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 1071964473856475204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960233) (lf 7969930289725995352120) (lf 16040960233) (lf 16040960233))) (node (node (lf 42334217805837) (lf 8264925057125391384604) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1152999579059339272) (lf 65426915254295) (lf 65426915254295)) (lf 2056435)) (node (node (lf 30238650327059) (lf 7084369466302363254814) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389140541) (lf 1062934733338279944) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 1107962482066227212) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 1581213) (lf 9298059825442386935848) (lf 1581213) (lf 1581213)) (node (lf 1761481) (lf 140754333892628) (lf 1761481) (lf 1761481)) (node (lf 16443580645) (lf 1153040261795479572) (lf 16443580645) (lf 16443580645)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 13690830915) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 7822338317239982850094) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978771065159822) (lf 1130538760359821392) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 7969930296323065118788) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 7822284264148849655836) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 8265105220901695832128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7674593206973476683784) (lf 53332287348821) (lf 53332287348821)) (lf 17249050817)) (node (node (lf 118209782145171) (lf 7896161313535881281566) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 1130494775330652172) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 8560226075896518934540) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 1368103) (lf 7084333445201925619756) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 138004279394340) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 936839987327189028) (lf 15638257831) (lf 15638257831)) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 7526983236581629083676) (lf 9597689991) (lf 9597689991)) (node (lf 3154485289) (lf 7379562419573154644020) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 140754334580840) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 8560262142076933308496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 663561) (lf 116558702215196) (lf 663561) (lf 663561)) (node (lf 106115288703145) (lf 9298167931624653324364) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622493385) (lf 1153029265873731592) (lf 123709622493385) (lf 123709622493385)) (lf 3211529)) (node (node (lf 1515657) (lf 6641611585233067819048) (lf 1515657) (lf 1515657)) (node (lf 1441187619047702584) (lf 140746883817484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 7231952417295469838350) (lf 15101305041) (lf 15101305041)) (lf 3318163)) (node (node (lf 8486285992611741450374) (lf 8264961094718503436332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 1044926383417786406) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1062963868517138468) (lf 7449976939) (lf 7449976939)) (lf 783720904101576748))) (node (node (node (lf 110512261111941) (lf 6641602571436743295004) (lf 110512261111941) (lf 110512261111941)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 7969624018563054534664) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 9076861052532334362712) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12147925139) (lf 7084324430306089467934) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 698140414741495816) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 7674485122781442850828) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 10537312397) (lf 7084369471799921393704) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 1062934733740933134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1153040261392826382) (lf 1990887) (lf 1990887)) (lf 3309933)) (node (node (lf 31338833158153) (lf 8265060173910305767468) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1130533261190987832) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7969876236634862157862) (lf 15906676941) (lf 15906676941)) (lf 1135002774548742190)))) (node (node (node (node (lf 1335435) (lf 1008911876090257472) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 7896026214343152943150) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 1130538759554515012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927441) (lf 9076734934150581715000) (lf 16040927441) (lf 16040927441))) (node (node (lf 95118293049477) (lf 7084360458003596869660) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855638) (lf 7822320312737077985344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384979) (lf 7674521149379438624776) (lf 14564384979) (lf 14564384979)) (lf 14020088513050675216444)) (node (node (lf 47832446984199) (lf 7527136360068471586846) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094009373) (lf 1098963530357309448) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 7231952416195958210572) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 303139) (lf 9298077839840896450600) (lf 303139) (lf 303139)) (node (lf 14430052487) (lf 140754333909014) (lf 14430052487) (lf 14430052487)) (node (lf 16443547845) (lf 936831191234150422) (lf 16443547845) (lf 16443547845)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1135024762163740739) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 8265096203806836424750) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 1130531064315183192) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 9076734940747651481668) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 105563585773596) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 138551351017536) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 1153012773199069192) (lf 5973401673) (lf 5973401673)) (lf 3187075)) (node (node (lf 1237141) (lf 123155906297886) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 1130511268005314572) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1153035863212032012) (lf 1827031) (lf 1827031)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 7895990184446622285868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039078920) (lf 138004682096676) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023655) (lf 1098969576328445988) (lf 2023655) (lf 2023655)) (lf 954849988058832926))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (node (lf 532527) (lf 8265006135112823734324) (lf 532527) (lf 532527)) (node (lf 14430134419) (lf 1130538762238869612) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 1153040265822011472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (node (lf 864792845495992488) (lf 9298167936022699835476) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905638600) (lf 9002947931467330224136) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178773)) (node (node (lf 972878684649324680) (lf 7527055300772736909352) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17248559293) (lf 698140415144149006) (lf 17248559293) (lf 17248559293)) (node (lf 17248821457) (lf 9002839848374808018958) (lf 17248821457) (lf 17248821457)) (lf 3473761)) (node (node (lf 2751782949) (lf 7527136367765052981292) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906121) (lf 1071947981182058534) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 140751447654436) (lf 16040943787) (lf 16040943787)) (lf 900814494413422636))) (node (node (node (lf 1006739467) (lf 7527046286976412385308) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 5460875831733246869512) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 9076861061328427384936) (lf 7986913337) (lf 7986913337))) (node (node (lf 10537312389) (lf 7895981169550786134046) (lf 10537312389) (lf 10537312389)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 6789068428839538032652) (lf 1728715) (lf 1728715)) (lf 3440927)) (node (node (lf 10551816850382935736334) (lf 8264961092519480180776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840344261) (lf 85222083559444) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 7674521155976508391444) (lf 1990819) (lf 1990819)) (lf 3244399)) (node (node (lf 7046897705) (lf 8265096202707324796972) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 1130538758749208632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8707800042780114944038) (lf 15906480301) (lf 15906480301)) (lf 900818892459933748)))) (node (node (node (node (lf 872488965) (lf 918844286085726280) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 7527136368864564609070) (lf 3020201997) (lf 3020201997)) (node (lf 1958097) (lf 1044949473161969744) (lf 1958097) (lf 1958097)) (node (lf 17248919761) (lf 1153040264211398712) (lf 17248919761) (lf 17248919761))) (node (node (lf 774704907278172292) (lf 9297969746852769595420) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 7896125303430559924288) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 936823494652755976) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719069)) (node (node (lf 12282159251) (lf 105563719991326) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 9002839847275296391180) (lf 16980353237) (lf 16980353237)) (lf 3440961)) (node (node (lf 1368227) (lf 9298113868637915480104) (lf 1368227) (lf 1368227)) (node (lf 126458200129670) (lf 138001057775652) (lf 126458200129670) (lf 126458200129670)) (node (lf 7986815079) (lf 7674728322658879438870) (lf 7986815079) (lf 7986815079)) (lf 783715955829489692))) (node (node (node (lf 882786900221427845) (lf 15033172035) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 105015105872015) (lf 9298167915131978907694) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712333) (lf 1130538760896692312) (lf 1712333) (lf 1712333)) (node (lf 2007157) (lf 8781623064364780814404) (lf 2007157) (lf 2007157))) (node (node (lf 122893) (lf 109961632350236) (lf 122893) (lf 122893)) (node (lf 3825639465) (lf 9298113886230101524552) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 8560117987306438590472) (lf 6510288969) (lf 6510288969)) (lf 3293443)) (node (node (lf 1777815) (lf 6715389554328785485864) (lf 1777815) (lf 1777815)) (node (lf 12953575607) (lf 1130522263121756172) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1153040261258608652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 96218610196615) (lf 7527082324569524437036) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012101) (lf 17181925412) (lf 15638012101) (lf 15638012101)) (node (lf 7047028777) (lf 1044936275599491108) (lf 7047028777) (lf 7047028777)) (lf 10603749406))) (node (node (node (lf 1368199) (lf 7084306414808068325404) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 9298059832039456702516) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 140754334679156) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 9076861048134287851600) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139004465171) (lf 6715371534432717832222) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007677) (lf 138552827412566) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 9002983960264349253640) (lf 778315) (lf 778315)) (lf 3211543)) (node (node (lf 1302683) (lf 95668786282536) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 882790748645785614) (lf 614467) (lf 614467)) (node (lf 827459) (lf 7969930266636251168782) (lf 827459) (lf 827459)) (lf 3162467)) (node (node (lf 3825541159) (lf 9298023798844391161900) (lf 3825541159) (lf 3825541159)) (node (lf 1679563) (lf 882806692436803640) (lf 1679563) (lf 1679563)) (node (lf 13429720636300764741676) (lf 140751984590884) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1135001675037114412))) (node (node (node (lf 11476787339) (lf 94568469331996) (lf 11476787339) (lf 11476787339)) (node (lf 846777897163571348) (lf 105565330604086) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 134704470204565) (lf 6789041405042750504968) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597337) (lf 9076870070726705397868) (lf 7852597337) (lf 7852597337))) (node (node (lf 14295408773) (lf 7084333437505344225310) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 6789077436038792790028) (lf 1663131) (lf 1663131)) (lf 3227941)) (node (node (lf 10671546511) (lf 7527136365566029725736) (lf 10671546511) (lf 10671546511)) (node (lf 125908377247941) (lf 882790749048438804) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 7674674278363839266836) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 128104447402121) (lf 117659287601196) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 972885277557686299) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1153049059096592422) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1008905279020490804))))))
set_option maxRecDepth 524288 in
private def p28879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x940108dc51af210347bc42a38b562e9c5d280c30192352c68482a3004a00846e28d79077e3de41cf840b07fe10ac7d5c4a10a010a8e1518daf008e3eac0334fcb8a6e14027e4c4651ba53f1601c8d78854716ac0cf8f071b963f140e88fb9054637146cb8025008a019c36787871f8f1ca41b74fc59e0e372c5d38ba5018603246a58d0903063714012836f0e521e1c3678067008a365c15184a90cdd0dbe012835d019234241b7837107d611847bc8d78830716441df81829e0f16ac1e48f069ef300e40618f791a953f0e0b780390141060e03c819f00760e241c5801b08160ffc22985010a6e060c7a981bd0cdd3f066e285831f5a373a7dfc28b0cd93e6e318819f1efa0f9430185010c5211ec7cd4fbd827e365a7ddc19f03a13ee62d683bf1f6f16442e64fb583c236ba7d3c6d10e9e1c347d34fb39ba210b46a54e718b4e39c27d8c2a103a13ebe318869d0cad3eb630d8dd69f571b443a7870d1f553e9e0db8fa7046e37427d5c0470332375c30a8dd10b4a3e227d4c1b9036616946e88fa7885a08d46a54fa58952365a7d1c1990372169430a8dd09f43085c1824f9f804a3e127cec6310cd53e6e34f86569f3306642d3829303713e5e2d683c9073e126c6ea849d1b2e067c7cb828b05223b3c0fe8dbc9f2f16b41e4839f093a365c022848d023603540a38d7887a300f41e84f958b5e3c2a1e8c3d107153e4e11a81b69f23372c0a98dbc9f1f001c2cb847507153e3606a8d789f171dec3004f89846e06da7c3c5730cad3e161ae858708be0dc27c1c3c11e513e062638f7f889e12aa7bec6310b2e15e27bdc46106e13de60b78f4a803f008c00f8d089eef1d3c3684f758b6e0ab6029839e85570aac17882ac9ee700cc7a84f718b1e173278fc1971e3d3dbe32b82650cb53db624e839e9ed706dc79dcf3b00cd3da60cc80d5051a06e408d870b05131de4371428585120ba41424ecf80be3b3a7b3c1270a7212aa330c0fb0a42121232dc6610ad2196a7b2c6430c8a2aaa7b1c0db00353d8623885009ebf01e404f4f5d8c6219627adc6310b2e19627acc345068e074a7abc34305493d562bb801a9c233d547088f571c9d38467aa8e109eaf1a0c72c41a9832e00a411281a89eab3d5472986811c1d3d56342867f1c293d4e03c80ba9ea301e405146718d1a1aca337c66f0ade19c27a7c19f0b72074a3c1c3411db91c4e3c187129e9b08a4118821101413d2e03c80a09e93058c0ae80a09e8f114431e4f458342084400d4e71851e06e2714c0130af1387671486810cfe3872714ce290d0a39c27a1c26106093d0633b86751c313cfe17682ff044d3cf60cf85b50af13cee39186cc9e73013c78e4c73819a033c63946fd8dfa1e1c3674f378b8206dc79ac7230ec53cce107824297172fd41388b8a9e6303943208b8a9e5f19044b34f2d88ce3cae3c787398f061ce2794c037071518de2bc868f0c6e1402793c1971d8206b23c0c30d069d1b1636287808d2b142434a4f2586ba0dba791c19703511a5634586948c671a3c3194f2186ba15fc1d2836e8c6718cc2804f1f84e2160401681aa9e3b083c03f80ba9e37194c35340a7824e14e40c240a5814a00240534f198a3a0dd42084f178c9e19242bc4f158632177434c473f8eb21d6c3904495892a1cfc37b4f1382b2150c23181688d53148c3544f11807a0e1a787c6cf0d77001435d86b89e1b16441c24f0b833e0a7c0fe81d09e1316040d44f0789360e7a782c46f08f61402781c1651e0314f40ca4eff80fe08f405d4efd84d20c121e2c3c51d8f16b41cf4d7184c20a9a6b5cd6b1c1e384433c8e169ad735ac727867d1cb535ae342867b1ca935660ae8ec69aab35546b88d6d0d0a35626aacd551ad619ec6a94d558cfa19e46aa4efb8b2a10241c24ef98b2a10241c64ef787120e2c77ac51d0a013bce3c386d88ee71e143b94ef1863a06525b9c41b083a128c2804b7196e62dc4280472d8e9e1cb2777c7870df91c1624e83c3073d1b0e36187048107058c0414ec78a020bbc0b946f39d8e1bca776c5b30b760912775c51907be10f42084ee788423b9a770cee10de53ba630f835a8d971bcc36587510a893b9e20f82489dcb067c0e94ee381720922770c7970ea13b7e07880ff00353b7610782489db714742414ed99d92151276bc19f0b76074a36dc7790db51db63bf876c9dab18c432b4ed38d1a1aa2768c7870e513b3e2dd81d09d9b1d4439ec7970e793b2e37487529d931e2c3a94ec78f2e1e2239fc6c50e7d3b1675d891f1d87063c42b4ebb83163aea760c72d0e9e1c0a75fc523082d1c4618f8ea88dd71c443c186ea9d7b062c5524ebb830e22da75cc7290f0e1d9275bc643062a1a5a75ac20f04893ace2b3866c9d631b1c3c94eaf810a176c7544ea586263a92756c2f904993aae0d081a306093aa6107822c9d4f1a3419685fd0d553a4e3458e929d4b1a2c28a86430d2d3a8e74a834e9d431c74374c78d0dd13a7e19282269d3b113424a4e9b84c23a66107832506093a5e0ac851502d13a563c5871c9d27145434b475f8b2e0e2a391c7850e0d1b2636487228d6f1adc3af85649d23113c242478b8f1a1e2a747c71b1d1b1e5c3794e8b810a08b2377c32504511b1e36386ee9d130564285830d02d13a1e0ad852f067205ea2a4c3e1081d151e2a484d90a8d3a162ec82ff0a01) (ReplayFast.packedGroup 6 0x1741cf8f6d0a6e128c6e583ab0db23712001c00303a112962528faa83a3373400f81d100020a4c6ea86e11b960eac6e285ad07420e7c29b84a10db337342c8801f07422e9c5d286d88dc3074414586dd893619ba2d3c05d1ed9074600f8dcd03a216446e283ab0916372a0e8cdcd0b5a007c1d08ba7174a07446ea848b1b960eac6e285a71b2e01741cf853709461b6606180c91a963424213803b0a02102c1c445a7803e0eac6e280010332011c2d381b90e161de437183a1174e2e94247811b01aa35e406180c9007a352c684838b07120ffc23e84710acb10ac280448b82a6074a0e8c01f074237342d68001008e06642f48d9703a2372c1d58dc5091601646a5823503661c2c3bc86e30ac9122e00f83a11b9a16b42f48d970002066424586e30ef21c2c7d445e980ba12a41cf4565803e0eac6e28001008e000c245cdcd0b5a007c1d08ba7174a0e7c24685370942046c2458f8c83a33734783800380b23f42000cdaf0bd2327c0e98dcd0b5a007c1d081fd1ee2374c02f819f03a20a846ea862f0516073c119839f091a3c2c6cb855f0b9a1b646e2860b0b1a0d746e88dcf0b46173c30087750eee1e1c3bf87610dc2159400080028bd3017c6e685ad03a63c2c6cb8045003e0e840fe8f711ba6067c0e882a11baa18bc14581cf04660e7c2468fb90b9a1b646e2860b0b1a0d746e88dcf0b46173c30087750eee1e1c3bf87610dc23eda23bc51d090908fe11b8fb283a711dc6de8dcb1f1611dc6e58dbd0bd237342c78dd703a636bc6e685ad003e0e8411f8053073e12a46cb804d0b9a07546de8fa51f4618547c9877a88ef373411f80531e0e37546de8fad1b9a08fc0298f6d1b2e3c1c6ea85ad003e0e841cf848d1b7a3dc47d38476891700f41c5838908fa3f1a11fcdbd193e373411f858f1ba6122c00f8dcd0b2237141d58dcb0ad216b42a6c49b0cd508fe0e98dcd0b5a007c1d082030b99074e00f83a11b9a16b402f8dbd03a607fc2e6858f1ba61c9c6e6801f074216b436e41d39b7a327c0e98c9f1b9617a46e58dcd003e0eac6e283a1174a2e9c2d6805f073e14dc2508f8b0b22067c7cd8f7d0ba6178c280847b1e19074e6e6805f1b7a3c1c6ea81d30b1e3eb20e9cfd1003e0e846e685ad1b7a017c7b68f071baa0e7c24b8537174e2e9421385011f5a067c5d38ba51f92074c11f823d1bae11cc2a6869f0cb63dbc359831d06093f262398dd70a9a1a7c7b782a9067e1aca7c9c6150c363e4a7e3c3df0a013f06111858307e63daa1e8c59107a1158e2c88dc50af6158c017837288ef052c6bc43d188ee0f4238ac7970e2a0b927dbc5650007000c08d4fad8cee374a00fc01f00b2352c02980c3193d3e5e06a8461005e03aa7c9cdd10b9e373a7b4c19903c23e4a77bc5350ab1158e2c8858f1f92371200fcdcd003e327c0a7813b0b5a0f346cb8fad1b96158c2e6858f1f2d158e6cb8fad1b9616b41e6839f00d6050c0ff8daf009a36f47d281d50a6e12341e68ba7174a35e47cb8fa71ed2163c6ea855b0ac6169425081831ba237142128ef69f5b36f42d683cd073e12347838dd5029635e47d386dd9ee21b727d3c1d503fe36bc02685a71ed13e5e6de8f8b8d06374a7bcc19f1d9d1dee3878dd10e32169411b8f8a8e4f1a0c6e546dd9ba636f4783848b8cee3752243c48709ce122a2b0c1411b2d157e2d781ff07a63eda0c1c02f08c203541b8811b0e4e018e3c286dc803f37340c18063003e07542af401f803e15842ad86d91b5e011c7d380668db307f42afcfb91f81060e6de81f51f2e018c5d38ba50306011c0218daf1a96067c03c842b084e3f4c7e0455d871e04d20c1c0630306365c00f855b0aba019c36987190ef6030c6a5817f1ea610b411986011ba1060e0318fad1b96007c02280670d9e1b443c3874f0e521b64386855f1b5e060c2f4c67d1ba9157e2b0855b06db0a340dc41838186352c00f85ad00c615ec2af8ba7174a067c0c18dc50b06161c6e78dd30c6215e47bc8d7908c203541b680e901d60fac0b2826f014a17a432c4f798186352c01c816f1ef217ac7af4fad803e16b42bd83c91e0e3db41cf85cd1baa365c24681d5008a0a4403386cd0f0a1b747d6811b1b9e19dc06a85831ba635e46e2847907a13f1601d8fce9f6b0f7c2174e71833239c200fcfc7003d3e96147828d1f4a3752031c0631f2f03246844f6b8b9e177a151c08701cd018e15180631f693cee0b780a086df035408d40638b5e067c15181d503a20a2c03181f5018636f46a58f0b054201e46cb8dd502a6372c1b7848f0e4e1e1436e811b01a603547e2801a85470a8c6ea85ad1e76011c0228daf1b2e3c2c7b68dbd0cfa372a79dc2a31baa3e5c6d78f6b003e3f546cb8f3b0b4e06640dc828f027a36f27b5cfd11f8e0a8c6ea8f971b5e169c0cc8fd71b2e05fc7a982331ed53db62d68f6c9faf3f1c7eac5a703320a4c79d81b89f2f03246848f971f8f16b45d38ba5003a00940108dc51af216441df83890716102c1ff839f08e23f2a7cbcf971fa13db61e48f6c9f2f0324684819f174e2e9403c842708563f4c6e280670d9e3e5c3c38fc71b953f4e2c8803b077e0e241c5840b0036114c2804fd18186352a7cbc6cd0f0a1b747cb436f80f216b46e5836f1b8a00ec1df801b073e10ac22b84aa9f9f10341c4418383063ee27e6c0c91a12)) (q (ReplayFast.packedGroup 6 0x12340ea8201046a389c14681b30e160a241b78d9081a73e6c6a18033009e034c03984191c020e8402783c1079a0f1c7248e771cbe078c09c4419809e3e6c6a1803301a601e40cf85bb1ef2006c0e7834304ce053c15440d380e239bc7cd8d430832013c01981d500f236a462b8c5505621a143418e771d0207fc70082ab009a0a3436c870b05123b1c246842b023611ec0698e4900363e9440346d9836608dc36c4f9b817e35cc0668f9a9f4b0e8c7cd4fa380a601ca7cbc02f06ba03540028f969b23050c6c84f9b8842397a73fc03707a601ca4bac2b105560a344ba4dbd806216042e087651da23bbc7928f2307d608747b946d9885a39fa09cc5a11b7a01cc6e587650ec63b4439183cb1cde1b646c881490272389c1b68da89b7b00cc6de8d429f2b39bc0a786851c4d37462d08dd08833053c7134413882613a420c4f938bee189a6e9c5b51dc936f66e98dbc9f23150c7c7c6bd0ea53e36130827e9f1716e40e74f8982de0a127bdc2170af13db612482f9042a006c06d8f6989de13dc2174f3b87be0f9c79d4daf9b5e175a7b1c0db00353d8611c86009eb311fc1c645d78a76061210dc5d700f6086a790c3ed1e413d1e1ef840e86db01341b64f418e8a1b9a79bc517090537466e881b69e6b18c439b4f1f8c1618a26dec02b1b793c6e2c383709e2b14ec1a281849e2700dc785c59107113c2621783df00fa028277fc4611b9d3b5e0ff805100e53b3e2d58f9c9b5b067c00d478d8f1a36fc0f18dac9d6f120c27b84109d4f0f7c20846b98b6a1ae274dc389070e165c2424e938b2a1d82742c47f0ebd375e0298ec69bab0f8c0414dd39d72372a6e8cf351b95373e6e5857f005e1d9476883709b9b0f9c21741b7809608d42d081b69b9715fc2e04dc58b660e7a6dec3ef1e4136ce2ca83888f2f0f9c00d478d83ee077c6d947858b6a073a002c6db00091df62dd839e8eb7142c789447b878211ea394c5a10e511d663488e848e9f19cc7a0474d832e3c223a5c68b1e291d263468f1a82d305640b4417782b605da0bec15b02f91a6e345869a835b065c0d641a7832e069a0d5c197035505ae0ac816a82db05640b6416782b2059a1b5c35d06d50dce1ae837282f7056c0bd417982b605e20ddc199037506ce0cc81b2836f06640db41b5833206d2392c68b1d6d1a5e34586968d331a2c34c46d987521b6237cc7250df11bc639286f08e2f1d6c38b47198eb61d62360c7190d811afe3a786be8dcb1d3c37247358efa1cd2398c77d0e611b563be86d48d7b1e3435e42e58f1a0b92399c78d0e651d163cb87448d6b1e1435a44e38e9a138a3a3c74909c51d163a284e28e2f1d2c27146bd8e8e138a172c71705c9001635e80048d6b1ad400246bf8d7e0012360c6c1000936be0cf8f589b2f1a3c7a341a98b0a06a2053c15f014d1aa634686a89af307c478f470580ba1c126a5c0571dfd036e0b080da8c7b1a3c31e421b8342086a0e7c19f039d07360cf81cc82e705740b941cb833e072a2ecc6910bb11a9e34686a68d4b1a3435246a38d1a1a8a136c1a304d906160af81848d571a343554d0986363a4a2f4c5b70bd1016e02d8f94993f017c76b4ba78a463a9a5d2c403071108fe08e801a846307ec11f422b84560bac118478789d210ba23dc0370b2e3e0c1c4847b08de3f1a3bfc60b0c4d1dee305862a8db300bc36c472983c61ca23bcc3cb09363dd23bbc5951f891da61a18e9a83a701440fd81d286db07941b6429985320c123b0c3df08291cde2d8866a8e53066411b8f36800300040a7800280031ca40008dbd0d0a372a394c1510005074e0cf81d28e4f119c3a9870f8f1a1cda36cc35d0afe3dea369c015021511f623e8f608917066411d81b686e30d741b841b9833206e21b6c1990b420db20e8c5931f5d000e64f81d10da6000c36981d1000216f410380010db2122c2dd80010cfe374c383c6310cd9122e3b08000847f067c3944003891600041da81f90eee36bc2d0823f0e1e1c1c38c87850ed2000a11fc0010b4206640fc81b70e4e08fa3bbc001033e3b3c3b0c2a10db11b8601080668db319e46ea46d3800207443428dbc8da302cc00d46b9833e182c0e7456383323e220e8cdcb02a600046e58dbd0db2327c00081d1075a37141d08dcb1b7a00042b1839f0b6e1ae22b1c0011f1e1a046e941d1993e1b846bc81d11f21122e0238761033e36ba0e8cdcb00021b646e58fbd00021ae4010800103f201140338dcb0b6e122c0e88dae891700042d081f90da61b4438c874f0ed21c342b1848a8ec3011c0228daf1b2e1ca614f8ece8e4f16847b446e380fa1402370c1471b951b6624d86b98cf637522b1c05900020e7c1de842d1b8a37442b0c57f0b3a1702245cf691a95074e2dc8fb083a30004340867b1ba6375400fc6310b7219aa001c6cd00ce3f346e7857d0b8100060e98003193e158400f83a103a6000c64f8dcd0402122c6e585ad1ee2374c00086751ba9000600f83a103a6000c64f80531b9a08040a48d7901aa000402685ad0b9a15a41cf848d03a23efc08d429b84de3e5a0e8cdcd0b5a007c1d08003193e014c1cf84a103a608040a48d7901aa0004026810d1f72371401785cd0b1a373c1ae856b0ad206645d286df0f0e1ca435c8563000a0fcc03a866d1a120a6c0198f62800700040f08dcd0b5a007c1d080031b2e) (ReplayFast.packedGroup 6 0x36b400e8e5f178a3e9c11085851e461bfc3b69073162600dc60750739f4e161411082ff05ea173c2ef905f006e3b9c834505f85fe0bd48394bc585da0bfc11682f5049213fc2768363082e2f1482f907395c603347738b02a0bf13b427f8363082e418482f8b28978b160c00e82211e461bfc3b68bc516922c4c82fc3f300d625125e2c58306c6173c5e285de9f4f2e8401b8af29cbf2c9c17f82f5019e03247738b3897af10846134bc5884241a25acc52f20692c9e5938b5902c6057c05f8bc501762b9a5e2c0c9164f2d6417682ff045a36b45eb9061003a2ca4571858503d63c8c37d8723178a2c9c7d38b2c964f173c5948585003a07ac79186ff0eda177c77787650df6018c5938b4103fa397c82f9068a0e3030c5914e5f96622ca417682fb007a2c9413f8271138d2c9e2ce85c107420eb41da8b35167a00f472f877d193e2c94593848d0516311e022836e978b0bb417f822d02c6057c49d823901762c8a5acc2ed05fe08b46d68bd720c22d645948bc503aa07b40eb8b4120e22cb25e2cfaf164608e4035893a96b313b427f8dad006e105c17682ff045a2f5c830816302be2f145ac81a90dfe1db47e080bf01762d7a5acc03702c6057c5d083f3136608e405d8b58978b00dc5e28ba107e6311a5e2c1d5006e07b40eb8c4707e6301c8388bc4988f09544d94bd7a0c213fc2768b49176a311c8398b13006e105c60783f3128a07b40eb8bd6a0e703245a44c47969203240358b1297af2f5c62390718b5e073a835c49b055141868389061168936b66d682ed05fe08b40b082f502c6006c0cf82451f5e41bc831907120d62d12838c21f04462ec2837d06f047208d45eb506f89fe13d427684fb16b6419611b8b709f5f058c0af80ba9b5b0bd417682ff045a36b4216824320ca05840b1906b1f5e006a835cb2d16462ca411a822120c53ebe17682ff045a41941118faf087e0574111879d011641aa7d7c2ed05fe08b48328dad20de1f042b584ff09da10548358faf20d141be6d684ff09da41c45cc8617082a41ba838cb2d03ae2ca2837c22320d60fc45e481d7000141b619c834ea0d705840b187d9003541a683483f107da2cd2834cb3907e62fea5ccd06903da078c5cc5069975a075c5e7506585da0bfc1168dad02c2058c5a28bd3003615ac5d8821f03ae1f048328c0b1f5f13fc27690671f5e0e22833c3c1077e081a832c2ed05fe08b45d88b45043e13fc2768363082e1f641f7841f184536b60b081631b5911ee0f6847b0e99418e0b081630f9e006a830c2211651417e0618421164541760e1820a8e93147c1948748a0b7023c0b55059837a0b3410550578bc617bc2bc471f8b2a164c24047138e261c7a82ac1a1033e090a829c44706f20f62828c44f098a120a827c215049141362f685e10af1412e32586510af141262968ab08cbb15bc2b3865ca08f06f47ab820b05f2185412250458a1640b2821c3df2076103a820c50b205a3b2c2a1503f8a1640b481ececb0a8940ee2cb8e85071640e604c8172a06f13dc27884aaa06b05f4819cee10a8540c6263901aa05f10fc7da502d862e02240b5502b8a5e247a814c3a7074a3392723ce39199e0ecc72350278ace15b42ff8626a04b0cbc35350038a4e400a811c0f9050940860df820284970b340e18202848f092c1798246a03f06f4155501d8c66116a80dc0fb0905406636484e2a02f1e2c7e250158c86191455f50138a121c92076c0ed2023115c06d500f806a01ca769c3231da5403627384aaa017015c0e550098bd21df4153408387ce020a803c319062e22f27eec0dd1fb940160de8244a0070cbc769474b8a221d2a800c1c71ead3ffe2f885e50af13ff63ca8fc49ff70c5432386969fb30cb47ec4ff984c20a0a7fbc4f108293fd674a86969fe716541c54ff1890a3fbe27b84148def1c4c37b4fd98a363f627f6c59707113fae2da81cc9fd3114c06d473b8de21cea7ecc6ad1fb13f9e3c586969fcb0c6c28a85db0d313f8e07c82829fc31a741144fdf8e4a22627eec63f05053f6e02b801a9fb317d47694fd78f261c6429f4fd5896a151a7e9c6330cb93f4604285db04593f3e1438fcd85f208a27e4c2f304513f1e28686410d2d3f163208d0888db11b42804fbd9f7a0fd20b6c0e502d93efe2d781cc9f7b1cd43764fb78f1e1b1434447918f221cd41fb4fb3890a120401e8db29f6306f41214dd7879a375a760c0310b123b047c24f1b88ca3c6a7d7c41f0829069e13881a69f5b0c1431a826c9f5700ec1c340298b0200a27d4c5810b3a11ec0144fa7808e158a72fc49d077a1df26b9c499092e1402673c4210c4d0eee1dd8ba481a7034c67380cf1cbe10846b94e85807a3a125d2c03b17493e962c88e268acb109c2b245638b4a158a7cdc16f1ebd35ce7cd8d728b1309cc2c44f9b81a6030c6734f958b163c922c4c58903553ae608082829d030f842ec4e7784c20aa2737c5ad077e3dc2724c5ad07921732713c3bf071138062dd81ce9b5310c41f78413128936467928eb90b8100a6014821f1e45034e0a880d29a8709841a182a898af13942554c55864a3aa2403c5ad0b991c2e0808e908db3048406d447b9dde1d942e04419889e3f2a144c51d0ec106ce39786c3035504e6230837081a704ec6d48f9b1a8600cc0698d730092014c7ca8e77079a3b5c76380731c02))) (q (q (ReplayFast.packedGroup 6 0x3b447778f7708c22d2c03380a500860874210874d00012d5e216841f0c011c162b08b508087010c3828b6296a313fc27a84ed09f62f5c5b84b4b87d62d2c203c407081a2fea5a5c57f1e49184e309805a96933b6434c4b3180b62d2459881f903d62eb2598cb4916622c2c0f68af296932cc458f81eb16ad0f1627f84f5078a10ba598cb3103aa2d141e68fa296632cc45a2c007006600a2598cb45029e2fa459881df179d2d160a78b3103ee078c5e04b3182c2058c0cf805100352c3e2038f48879f05840b183ce80b72cc402d8b0e9663014c5984b418076100c7a44b3985fe0bb40ae822901492cc602d8b31161d016e02d8c230842030c5b74b35806601ca598c2ff05da05740b18029045200cc04f4b2d82c2058c0cf805f0035016e02d8b4508620bfc1768b2984522c9627f815d09da058c052809f0076103a02dc0c116de021402c805a9647145418d869895c73a3c1a7479f80be38023b9c15d02be06523b8c2d106b51ae61a581948bbf08d449d456d82ba057c2ab8194800b001407544238bbe2c3a1e5c231079602fc0618ae2879700a41e5805916450f2e11880c915ce0164014423180a600a6014843f079500a61e5805b0ada08c4036806b00510f3e2b5801a8463058c0b0801b00b60f2c17f82ed02ba0bd40cf82270c26187c1228faf20de418c3cf87eb011e2d42036c595006e0f3c11840298d720f2c17f82ed05ea00a40cf822717321f04036821f0ee23ebc21182448ee3067c59682f520aa2c8c11a87c280db05743cd8089165100a63b982ed05fe15b460382270ee22cc401a801d02ba05440368b2516fe2e1410f802907522164381808b0e5a3e52036c4fb09da00d42418b3517e2087c59e83a908c201b44c54b3585da057417d894710b203945bd893c966300d4030815d09da13ec7d38b2916ee05445d4848308c2251c04488648ee715b43b881f703da053c5ce47718ee61dc41e547738d722d041e5877308420bfc17a82491c011dce17f82f5048a3ebc05f8b6a8d731dcc1e5c56d177a067c0b08163079601ac00d43cb977a1ae42b68bbd033e303c0b0815d17da0f2c0ea81fb16722d2c5948b4116922cd459880310b020e942b087651da23bbc1b881ab1af211741378b25006a042a5a5c56d177a067c6078bed079607540fd80cd16732ce45fd8c27183e2f8c0008fa90752306c3bc867b18590f2e5f684ff09da15b45de819f181e104417f82ed02ba2d2c1e58b39183e089c00081ed10b230560458944879715b45de8bed033e303c603801d006a03345a08b35074a0f2a603c16102c6006a5a5cc07033e303c5f88c15074a2d2c5a04c15833e303c5f8816102c6006c00e8035019a0f2e0ae8b2916822d24592858b03da16746e7856108c21d9459e8eef079606ac072886097db15b45de805b0b1a07fc2d78bec980f2ce410f800097e32fc459a4bed879a17325dec2ff05ea058c0af8bed177a091405d4bbd97da058c0af8bbc97db2fb40668c06981713fc27a8c0a981f05840b180370035302e307842e980f2fb40638b229803182c1224bf1843e2e825f6cb3917a602fc5b14bd385fe0bd40b1815f01762f162168244977b182c05d4bb584e624f25d8c2d304052e4630d8c30971b04b40ab4b6785ea0bec78385a705512d5e30d8bbc963f186c58f4b4b843e2eb2593c42116d51dce30e805a8ee3184c02d476f8ede0eb41d98bfa8edf2c0c1d28afe8adb1dbc2b6877115c51dbe3b7805b0c3e2c7a382c043008a2d9c3828b568edf108406180c9164500a60f680288bbf184458f456d8192033c59c44018ba23cf21ebc16102c63d52118c4010711074e2b685fe80df0a3c4b0405b80b636b41eb8b0f17620bb417f822d00de302c5a281d320c208c46118421017e2dba118c06b1b51074e27a84fb03ae07a40f68bd317da310c11881d31bae055425543d780b603245a2406f968a00dc0648b0e80b736b417682ff045a13fc276805b0ede0f5c2ef8773006e105c5a5806f171a0f1c5934b8d84460fcc4a282550c1626ca5a5c4fb09da00dc01a848309fe105c1eb822316960fcc4f189eb171a2e141d1841f17052e360ae887705da0bec07289bf16f7053c13f4b4b806e107c593c0cd17f51dce17682ff045a36b402d876f07ae107c3b845df85da0bfc1168dad00b61dbc1eb81510bbe1dc60668b028bbf107c02d43d7803a13fc2768ae3006e00d420b8b3520c22ca43b88b410b52177c30b90690ee60f5c0358f708ee72c9459a84ed09f62cf4241846113d5177e5928b29166a0bb427682fb09f62d2c14384890bbd1dc60f6874d0e061cb4790841f16711dbe064805b085a41c2300c0c316c5016e5e2805b03d62ca4064805a835b1dbc3968f2480b7016c82f8b2680b736b483084ed09fe00dc20b82ed05fe08b417a8b27048a2f145da815d09ea13ec0d68fa7166a07b40f48c0717be074c02d8155182a2e4460084ab091e21ec04589ec835b0bfc17a8b271b5a418427684ff006e105c01a8bc5048a08cc00e82ed045a06b459480cd1dce00020d6c1d505da13b417d84fb03da07a40d683f320d22d045928b3107aa16bc7b881551696121414385df88ca09dc4e041ad8b06173c0ae88770bbe1dac3b787710ee61cb4361860106e606b42cd85a301ca3eec5bd82a117192ed65898bb503d2053c5f84bc5964e) (ReplayFast.packedGroup 6 0x1ba4192851516e22bcc34c82f91fa1423e07c8f9ea11b1a441098304a11714dc817508985e20b9c141508784ae290211fc123047d421602780729f3f02747cf508384ca09fa08ec11d1fd1409605a90248cc3131c2278660a103145434c507f867a05f283ec78b0d311b4605b86d0a0f705841318e98a0f3145418d907102d141de07e8284a0eb040c81c5073815a0cf472450719d623422278c4f11b5941be2238f92a0d33d4c0038f50a0c70c94605506181e6040c00d505f85f2091282dc12516bd3ba62e58ee8a0770dd420950318b8e189a812c0b100353dee17c82eb05fe3dea80dc2f905d60a027fdc2650c793f8e1f285d89fbb098c00d4c318a3a0dd461884809f533ea43734ae7863214545738c2c9fb727741698fa69f6304f45af4fa99d1a05f27d3c25913053e7e2928172964b18fc14344ff848a3ddc12444ed89da13fc59284149f2b00ec1ec4f7b9d563dec1824f7780ae3eea4a4c25d04b625227acca2504aa260a7aac145050d3cee78e8f531d3d3c9613283049e4309941434f1b860a3aac10985789e2b00ec1c6495b84ba095c4ad4f1386ea103a6bcc3751af13bfe08381729dd306f4038820a9d53084c7404e9d866a3a8a749c25b13853a3e269901a9cbf172c3134e498a6205f2713c43b0ec13876195809d04593806195809d1d5137461a283049b9f2c3c13f4dad842617626d4c5cb17d935e6269848698f70454621c53102f530c627b840e985b14548164c2784ae096c5208be31405308e17c822e981705bc13f4c078c062fee303857897e3110c3154bed80e208325f4c537085d2f8e1928bd7841e08a25e9c6050c1215e25e7c25d13512d9e2cb8b6696b70f7c5ad4b1b8a5a2c6a1ddcb2d0775092e034824a9793113c8184bc1864e3f8a5dec3250501069e01681a6975b07b47d44b7f80723cea09cc02f02710c5e18b8b7e96d714d45b54ba98a6a2cc2579c31b15e52bbe28c8aee878f014c1e34ba180623e525cec50d1ff52e661d58f9e836f078c0db4b919c3a19cc33d86791c352d7e29d8b5e8787165c1e14b858a4e40925c1c3d31e251df602f877c96ff144c82d4b7b8eee089a5bbc10502e52dc618d85150dd21e2c0b48fdd1a112dbe0de8f5696d70f7c21e842e96cf0e14292903a96c7143c81646138a26184a5afc347017206125adce9308212d5e5a885790d1e099474c4b5584c62bfa5a8c1c10c123ad25a5c27f0c362c3a5a2c52d0a16150a59ecb3f167a1402098c1311e292cc628c843d0ab1125624a817a964f0bcc58fc2e70451001603b802700092c6e2578e9c962f0d0c7d84b13824a0d141524b0f85f20ba41144aff848a092403c8fda95f70c947e6828095ef0c3c7e34af38a2a05aa577c3df087a1052575c16b15cf1bc43ca8698948b13d4217476f8bfa1aa2394c6cb02f91c1621f87608c27022c0b545a7a05e13d602c8f52884709fc0798f4488130ff420485008803164c20043c7878e2cd21e1c03d1eb10eee2c883bf1c4e017c1c58ec7036b14741ef841880b731f40eb8c7a808709dc4b3402580aa04d2001c003036a00945818043018e2b9a012c05b0c3a0f0c00181b5004a2c1c1e58b3100b62c2c3098b130b3a2cb41dd803915fe2bac1d48efe8787000c0da804315ce0094583805b15ee012c57b83cb0776107c57f8b130482187458542418afe0ea4394404380b22f4c2108241036a000c5898025160e0f2c598805b16062cb400e803b00722bfc5758af3074611842c583711da21d942b0804284630b5410141b5836a08c217ac14f040906d65a28b0e836704ec255402582a2016c0018b31004a0e841de8aff07922c2c2bf81b5165a00741e5803915d62bcc0d98b1707860bd4589859d0ac2373c3b2845d1dde06ac137865b0d3a18aa17ac003084506d61de8aff07922c2c2bf83a115ee16846e88dcb15ce1d8c391842d00b22bdc2d083a102c2057c5898729046e01340da838f15de0a2c09a4043963e2c2a012c04300060f2c02d8777004a2c2c17a876e804b0f2c382858d0796001c30780391d8e18747838b1b15e62bac2d38aef09fe0bb427a82fb160610bc5e9802515f62d9c13f829104e210e42658a488087000c1e5805b05da0bec5228b0b0b1a169c5778b2700b23c1c5e98b1b165a009401c8afb16ce2bcc575827f00852c9e17a8c0a948b000c02d83cb0eee2bfc5988b270afe001c52287650ac21704589859f1b8a126c58d4b2787962c3e382805a85eb0bb40ae82f502be154c0a98ee903292916777803915d62bcc6bc815315f506ce78d827703651d9e018858b1e451c160ae8163013e18062fb80a0880f01645e9424182c6057c12080570175000e001805b0c3a000c02d80cf1721010e1388291148900960fe8e488007018402d83cb00060e843bb8025075a18043b740038006009606780c3164e307a001c3cb00c2016c0678043004a008c5d083bb0005010e0678b570796033c0218407165a00ec5fd8601818610845af44078796033c021840700b618041dd8001184e2f242c087048c032f4c0618b5e877716541dd440780b6101c0038f488087033c1e5805b0086001c02c8b0f0c01010e0678b57008615fc0678bd301862d6c5a88705808e1ca2021c0cf07962cb401c80c300862e0c2108b5480872d5c2dd8b3100b605740618b510e0a16743b287671b9e)) (q (ReplayFast.packedGroup 6 0x2f4c5aa45e584c20b1c605410382061792883c00f000e028a3b8c3290ca6147c3554103a20e0d0408186af06521dc289bc51d082e13dc2444fdb8c1640ba74bc21501263752683c58f050920f605c8e96820744dc6838103107a3f6a89bc2d11a0d44d67bc8246a26713142278edb86ea3b6a897c5dd15cd341e68385e49feb3fd41a7512b842a020a894c1a1033e0912827c6d1209d341e0c78d06a20b07041234fa18d223e82687c44f098a14741ba84809a0f341c0ca883d1166040c41e89dd156630b43788795220e1d2c8508aa09a0f341c882825915c20c7488383411a1e0d6a827c247209e071c00d4d0f84c2441c1a0831d226618fc14181370286040482391349a0f441c8828d0f0c16341a687c08911a9341e882912f225244ac5708d0f11aa2b9c11086771a0d343e12c89a911aa406c1e5831d220e0d047928245038219b457382211a1d44d6320899ca26741c446a512fa20a18fc8954f258d1e3c92896c039050944a618e9107020644a4899912d225d44ce17c8215013e44c601c827ea25f029418e834106b60834101861b0b8a172430a819f04923a047af8039210615e2896c34100663d7c04f860b209d44ae46a907115c144a60818a0304b226a283ac525064e41d25f8c5cb17e1449e374902ca24b18c47598656a247115c28050dd864e4372890c6330cad447e041801a89c31ccc38783f509c2119a880c3df087e10bc30191009ba309846e8511d820e0a1287fc3df21fd446e102820d00a23b9288cc5230be61aaa144c5db087e0a2288bc0f5204944563b0840f222700ec7af51119ea6001c7af510f9d2a3422886c51d081d442e29d902ea21316dc3365107a20a094c5204f0f9e1e019a838d071185944160818a02902b1bc440a51038b26163c3115101887e10bc303857920ae43fe2cb840e8197032c63f50fd8bea2f5a85fc32505a603e485f4ea19d420d3a863c665089a12562988494a0033d4c0038f4a9eb304a48004103820617924adc95b1eb1040e1928103218e0b3c87dc6af0bea43e67e4835aa18f0b4486350e1864a4322863c103218e0c9486cc3410d5e0d6a84ac32521b5424e19286510bf61a92847c6af0bea189276ec08b02cd0d4618d861282070d4441e810306822ad274bc60b048d0d4641e83511569289618d8e9686a3040c1a88103067e289417982f1064a431c74f822904fe17dc7e1800f1dca050c2d7820c944b040c1788325144a431a62acfff177b3f8c2bc4a25a19e080a081c1030bcb20f455a4177864a423a081cbbd020605dc0cf820f064a08a42ed80030bc905de5de810302ee07240e3819f2196436434786910af105de5de8103031e062c1078ae10c161e0c27f80a90b7224dc54888d506760c6c5128c550dea1bc40bb817d0f2a043408a852b1f8a2b747c08ad8977b040c3058eb4944b0c6c849498384c20a92081c83d177a289412a883d177a040c1698982964b0c6c5924bbd85a2040a5a5c08521c12c3e78e830495d70c6c28a8aea902b1e5434d46019642030c5ba44238c02089a081c83d064a2d2c40a8edd1eb243e413081c3038a09fc0818b0f0329040e0818422961f0c94130815f211a2ef441e8815161e04941069095055143e664f8edca1ef04ec1014edd907a2d2c40a8edd040632dc587819500d2108e1928422961f20f457083250286061c13f8b0f11653b7641e8f5916970c941ad8b4b218e327c13081c3177a0c94130827f026e03f408080ef05523d140e8822888473b7474f82f9084543d657e81f7161943ce19290eaa1e3195c1404b4b864a0d6c86382031696081284ac6310b1e15e2587c51506360be45878e9f0bb642525a5c32502862d2a877c5c50af143b678e8f530459431e5208255135132de19280350066431a655ccab196d43ae2c78280a1d316ac3364ffd86363a5c3788ffca1cf013c0398009017543960da8134a1c7116c28041238a7640940c2842f02461e5a870c6c715e5437e19290dd820609fa76ec0971db93f4618d8fd0a1b700cc11350d98ed241ec0b180030796006c2ed809b1671435e02a8f1ca1ab16bc12250d38492090c2da90d180a23eea867c14304fd3b76192816f01223f7413f4b578682182c76e45e5a19617945ab4f4f841a08140288f4e9ba701446e950cd841e3b8a865c5f117c53b8e1a38ee2a193025c11350c79d3e0be413f4eff8a423bfa862c51107e21a62672c09d0a4a1d82655ccab03ba3392592ce971a1203745924ff18a3a3fc2861c2f9050d43061878696a17f42dc13f50ad838217148568246a17b083c19490bb8bea08a2771c60b1dc542e609b8b5ea16f17d458750b582020a12859c325184609fa858c5f704550e761ce801aa15f1aac855904aa15b3dcc10550ab842e3f8a613cfb9082520f641e90a515c217d461350a99e9a2c3c853c0fd04fd1aa62f986a8979f0c34309483d907a0b4c5e74b5585e20be45aa50a18a76182c850483d907a429612d8a02a147413c00d50a1817240ba84fc27f0122025c84ec1a31fb931565798613010a2b442fb8c54a137049c5af5099a0b6065284bc3f31c0542560428aeaa1271e2c374851515e61a6404285db18a942462728ff6907b421c192909102ba03e441e825d184e26a42f285f116ae0bc413f5091861e235428a8c270bb617dc34c8ad10f261b1c3094fd18f16) (ReplayFast.packedGroup 6 0xc7435782d123ba00a48718627247e09fa871c61b0b8e438a7e7c0fd071e10ac21384430a7a1acc1948fcf0c4e176c350869d000632c41434fcf8a7a1acc07983910c3603f429e819501723f3c4d752418a46103a7e7c00d0dde084c8258fce9963098c658523f801a002c1328cb120ae14a291ec5ed0be60e32890d0570c660a02871c00b23ba309c294912119630bf413290e281e70e3c1c8842b084e110c29e80f9064e063c079862719621acc91dc5270bea17cc7a881729963063c07c800d19621aca91ccf8d026932c6193904d0d3a3c82079c3270c363ee480e800b01e5328691c8cb103ae328291cc1eb03c236c26d6c525081d05c613f8f6f050903ce19386b3203a149c355801901e605cc8258dad02e140760ae86b3246e149c80e86aaa46f057435986710a4e140291ac61b0b8a172485591eea467022c42352318a5e1b2c0bc522f8c3617247f191eea45b0e240068578a457142428588688aeb15ac2ba85fe8db3098c36c41d38ace074a914c6550501231e284850b0a0e231a6cbc64d1b2d489e1ec837506f617fa239c009000e02ea236c47308d9489611589aea44710dc54a4a1d886e2aea4bec97d04ba095450e497d92aa095c4be52218202120a78dc3251e35487e3878466984f309c3135121a2420a02466c5090a1614144665097a12e384a45dc4bf097622ea90ec19f0405486e1e18280a433109c6b94fcf864a3f3a6b9cd7309ad485e2b58593241e006c13180ef01b604f414252158b2a0e1278ac5951e29484e0a3815304fd484617882e7050d243e158834e91bf243c16082b711bd483e07e803e9db314bc76c520d883635cc1cd8b390051482e12d825d23794826192822b17ae40028e2d1c52381481e0ca80b9135d3d8e0a481411ec54816770817aa06714bc819817aa4070234044884ea403272482088a2a3ff05fc0ab51fb81fa47ea8fed1fd23fe07740f98cb0a3ff32840f38db0a3fb376466e81db1bf547ee0779024a3f3165c32b48ff91d223fa8fbc2f905d60a1a7aac3250b1e08a457d82f91ea947d630d85c90716104a8f9c4b509762a9a818c5ef206147c612889e2a3df15e48949192a3db03bc07e86d0a1873d3411582290072430a8f5c4a10ac9015602a8057130547a681a88d984ba096c46c51e782a6120a8f2c5092181478e1298a22954714242838aa2a3c310e455d4fdd9d563f7418251df85a608128e2c25704ba12ec4ac51b5a36a14bc2a2518f8186031c66848ff91de094c47f49afa31e26bc12a91c4a3bb44c48968f6f0b26163c31351db8ade159c32b51d38346474a8ecc5f7087e33928ebc055009e055a8eac5bf0d11236e8ea825704ba236a8eac8ff04aa23828e9c5770ad643c28e8c8f511f2471c8e7caf7061e3a8a8e6c257238523a612d825711d11ca629783390e5146e68e688e0a36b46d48e4874b2371473612c88eea3970cf45ac490f91c20ae448751c991e212f447a51c7856e23b28e2c2531281470e21c84371451470625f84bb152d46fe21b8988935f254c12c89aea37b250c25e8946a37714242838505159146e625f8924a36f10dc54f51b5897624a281ac52f067240d28d9c17f204a098c7f451b18e32151a8c7c25b04ae097449d44918a5a1242840c339126d35d628f8f170d4d2b5e18d86e90f162bcc8408085231d29ce322827894d329a456b8a7294d3190c5344bc98a422f2237ec0670dfa3c8a6adcd6f1ab61a0c6ba5193a32615e20b8c171081e3d42012c025235f005400880baa35b0b2c1ad51ab85a646a60358202a34f18e413651a584be0a5e19d829682db0c4c287816c8d83047c36051a386563e7a5bbc5210656025c5bb46d38da63f0a534c64114d146860ae81b4a33f0c3c34c519d80763d428cdc4550a01466629084188c6f16dc31b5197837a20f270ec44d06ca119a3b7c5f71c391a6e18a869a8e270cb43b7429584be0cd48a58713052946561968304962706f41668b12a1df17248774279862609e48a65193802e004c05d5167863e459a8c8cf5b09092b5e3228ad6a31f176c11546358c6a19628c6c63b08ae09b28c5c2b3229546268c48a57056e29228c4c2bd056a29ea3c3c4e50f0d461e0de83431d69461622c863ca307460406680cf18e935a66b480c319b5460669b80c919b545fe347826b060945f600a800b014145ee227851d098e12128bcd14d1d622e728bbc1250bad45d6035820ca2e7067c102427981ca09e28b8c09b045545be01980a0837316840dc516d857a0d3a8b5c5f30d4545a619a8a90a2cf0b541ad51658b5a15e28b1c5cb06ea134c1ec51618a4617cc38251158a4617cc1ef91148c6318c432e866ca2bf02a40869159a2b22c5a8aec2d50dd5456e12282cd22b30be45b74289810a0a22360c26716dd038e0548b1681bf037c07186c0a2af071c121503b888e40ea8aac6f10f2a3a928a9c12d22a314dc7c0514f8b22121a7bbc5af1eed4536189850f01ca05a28a5c335069d3abe18d85150dd21e2c7574c7b867631ea8a4c64320e1451e2b386589d5f2bcc75786988def1ba40b44297822a14c414b86f702f545162c78658a287022c40a46eb86820d6a13cc6eb04f1205628a831b102a2bca8a0c017001a028289fc78d227e32fe0f681eb197d44fe0f4878ca27b2a443328adca277346465d80bd1aa144e60b7828696ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3448dc818f1e76187c90451f5897e264279dc123031e0d6406883250d5e3cec059820f216e089a79dd1b901a2016479d51f19c3246fc70851b98316048a85bd1dd014109ee163834904f5048e068853d0246065407c83250d6617d47e691b904fd339e02c90ec8247034429e86b30bea19c407991f10246339a6e7c3251b9d048e0a384d70db2054c192815f03023aac31090b7024547c629e867101a20c940af818721c646e629e80d10d6617d407991b919cd470e186816aa3730b4c29e86b30bea3d5440350b7a16e429a857c1a1045142b6283850515392a562838505145d236646c91b8869b44b47a841718416189c0e98ee481a303cc29e80d1069a05c4359831d031605c421f82d306a6063c92a8edd23ea2a5431385db00053b7616990a720ee483c2cb8f6e952b487421f91f50c4e4994105434d81a20b4c1a688858c42083236cc4570db10d3676e868d06521abc29e80d1215a06540af80b901e60b4c92e90e3095a02943578a950a8e1d4c3748885208a42bc04586131a3234941a689d506ca2762857c9d704ae26ca442c88510e6095c436488584b6094c4424a95887210dc8e191f1152942b619482d301f2061c29381731ea241a4856800d20ee1a748574edd81a23b7431082d3041947268e4808b208a12fc4f151c9a4d202349354edd81a20b4c29e86b3063a494407980a91dba481c30d8f87095a2ae47084edd8a7a1acc0c7818b23760b4c92e9207095a2ae469891b5208a472429792310a8a04343a981570f16037476e9266a36b46ec8da4d31a4d234c4935c4bf10e934c60468c6d1a6234942ee83ab117949a625f88b8a41712fc443520785a6497435085470ea61ba43c59207208a499c04583511a4a279c1b289f8a40f14f4359818f23db21fc55ec8c90e96235a350c439086e2af2068c53d01e603440b886b305a20c7421f818b031e233492a92070bb6186c934920b0d4246f489c8ae7097e263a350d1d323da1a8489f52698a7a03cc06881710d660b4421f831d031e495490385db0006186c0c5835323a649a443085470ea61ba44359045129949a689f92659a963c9492dc5bb20ad482e0668861019e31c40fb8c6890c310e44c7886115ce250a903c43f184d05c621f925a81a303cc0b88621086202a429e92650d5e034490351e9a0163e2c73b40d1865203e40c3852702e6021406886d5a4164702068c5470eae1b540689269130e47a412d8505128d49a612e825900ca2752932c53d0d6646ec18e82d10316063c8e9926524d247b48de9139205a46d637486f10ea61e548da51ed895a02a412c91c9246204348f68156a4d346ec2a387530dd21e2c934886b205a499c1a8894aa4d3096443f926706a22812933c9f11f8a27aa932c0a90d4243c489f91bd22724936129895d225e255a89cc4bf10c143c68dd913f22411a8602b90f082e31a840b886af0a7a481c19480f9030e149c0b9827f0bca3d4483482f105f244b412284ff0d3a16bc313427b86521a340ae8527060a09ec35546a181e605c492686270d3a1a84357853d240e189c0a282c70652061c91d817308e644e417882f924c73de4122524d8d5e14f430d92070652149c35585ad1ee148661108000943b04b44c1417181e614f435982d1063a49440c7852902e2189c2ed81d31f0e000c14082fd04c20994336921924962ae46b541718a7a1acc07982d1031e14a418e92510c36493417d82fd2432492c0b880dd143a000492f91bd24c3088410f8d3082e3341c0b84ab9887210dc25d8ab8a4bf07a40f58cba943b10e421b8a1d15723ff445c51bf887246fa878c1cf0ade43c292ec3851e22165c1424e199c3207d40fb8cdc9c3332f40fc8e18a1e3015c0e7900b0ace0984878525b8652148c88a91190be6410a92cc26105523b541405257a42a189a92ad1dd1ebd494e2e28ee49f0f164c7c385fea4a347747a8524ba496493e66880c91a59493687585cd050215bc32b524b819e033463752498c36103c923c59107152aae28485051555491645b808b154936963328da4a487150c3a9878b0dd21d44746842b859e05f416c833b0d322a4a167c8fb205a215a079c0f30b960b3c215523f867e0d0464f42cf859e0832215c53d088603cc2e58627084e10ac1c785db00061acc19486a10d3a32c4169921d17820a0c8fd8194a427142c2838505118124be25a84bb125d47fe63480cd197544864af91cb11cd3f361928fcca06312d425d8ad49f9f003478dc3291df3412c3554e9990d626ac838894c965b32c413f414d801648e2079c0f3071e0e442158427088614f47e7814d063a1abc16891d3165a3a6430d8ef907b2051c78d8529206205c278dccb124253be62ca8ef9071a32c48904e99965a1abc1c780590856109c22186270b8e3ee474c4b2d965a101a74cc2d1063a0d4c0c58f1b09d614a420980791ebe3d4c84e8e989e37474c658827f01de006c03f82811e4a195a0a6cfcf01e60e3c2158427088614f435983291e36189c2ed85ed0d421a742f9800319620a041c68287029a0f6278dc53d0d660ca4338839100b2109c221861b0792171c7dc92411e9600a478d90e3832a06048ff8eab23f53c6e02c842724823d2c01483290a7a065409e8145030202e40588eab213a006c06d84591e3626ba7e7c0f3071e0e4402c842b084e110c29e80fd1f9e) (ReplayFast.packedGroup 6 0xd16068853d21c60d126d7c32521510d160c583448dab463c6af4345804a14ec068853d0d663a641de86d5041a0d147bc8247238a091c6d74e998bea0c9431085ad085e42bc27483e51e351b561de80250daa18847d88e9905a63fee8e28dafa3fa257c12b89868dab034429d853d0d66009421783e50bea13a483485f5064a189c85785ad20950ef6012853b205e034429e8443072210bc27483e507ce062c19286b30bea3c6c7e79255030e0282068c18b004a0ef436a853d0d661dc4329861b216a3ec474c80d097c7159c1cf4885817e030c63743bd8daa009429e818b088614ec35987710ca6147c308842f09ee040424283bd09111b56012853d110a1b540a990e48dab062c29e8025110a4224308853b0c3e10bc27b86b30d3a1b540cf85bb00be36bc82685e91ff51b565f1853d004a2214844861b04161b52861d135135d4226308853b0c3e10bc1f2902f0c360e44861908907b243960c586b30d3a175a844c5950bfe1a7484450c386b2187c1c8861b0d661a74844815307b14226194923d001a00f4790904ca0d30ca4355500b84a6278277cc2571c33096c4dc45d7828e04fc84485d6868b0d148bb4abd85e20b9c1404997a05a2af2442ce1917c622144cb4e99993e04c43be4e198316265c310844317c614f436a84d7213626ba36ac025030e26bc1a380a70daa386472f90491282410442f4e5f84b625326a5cc0b02e5265e5f189971a9618541064d4b97c6265c90e853b004a14f4217862709d20f942d68f1b2365265e0c589970c1626ba00cc6b3065205c400c901c932f14ec012842f0c4e13a41f2818b0b5a14f43598329132d309e19486030c0e0f7c2919119248243fc7e7838a97c70d641698fb1135d265e355904b03423b8c4d7452b802a002c05144f5a05e188421783e507ce16b47e780a288d7075c0f58cae869b0c94861417182e21aca131c5270d550096216802482e3149c77c40d1840e26ba05ac5f7045100960688c270a7a009479d86b3016a0d04080820f048a0c945f1861b041a09fc1308f78816b009429e80d11e761acc61381710c3608342fb80b501520d4c1319001069a12b409f842b227e015c8f4442b918e44821a6c101064a055c86b822684c7034405a84f5021105c60128325016a339a012c421004901fe2848507132d009605a8c2701a202a429e807f0c4e00940b88195063a1abc1a9810104c612b409f84d3098e402c1a682f90efa09121a6c51d050611d475391311ebd098e08080b70c4e176c0018157069a17bc2f18f8d0856098c74c442b850619348f78399082305fc09a434d83a609fc10683f682e3189c0848d4b0ca617cc1a640258a7a034403f86270bb6000c05a8c270152397c0ca9111063a1abc1a98101004a05c4256813f098e402c1ef851d082211ac23a828305fa0984204852b20d2151c3a887531d1a1ba43c5842b21ab142428588d6a0d310e48348543145a1d4c12980cd0dd221fc57989e6a0d3142428588bca017074c236826105520a0c326866a82e304048d786270bb6000c0ab91d702e23bfe13f8e9985fa098487241718202475c0ab86270bb6000c01281d30bd20e7c0968171201644fc8df8d6a804b04042698157244e0e3c34885d51e86009272fc4730c4e0c9c083923b1a97063c359407f8a7a034430d87710d6601fc1ef851d0e0a44341c0818f1ebd25f621c825312a901fe29e80d10c361dc43598353063a02d4613807f016e42ac4be8e5f014a00a474c81011dfe352c79292349dff091417c82830c9a48d274cc1011a0e201a72fd129020e0424683834d1ea21934898857905f243524bec5c30b8e397c1fb82810c9a47ba1fbc2f904c213fa03fc53d01a2186c3b886b306a60c7405a8c27015211cc83481090202341c1fb85cb071201fc2568f8d08db1a842a387530dd21e2c8f6407f8b8a040424391d70c9a02ec03f922e87ef309c06880b50a7a41a408481011a0e186c3b886b3063a09fc14282f904ca18fc7f191930b863a64350925f0001062664f820a830310dc21c88b882ff098c07a827e82130c9c77f40b581a214f4903853d2462189c926818102fe309c05a80b901a248c429d820d23d244fc31385db12fa12b4058815f24b246fc2a387530e661e2c932831d0d5e062446391b9021202140509131225a0bf431f846d0d2a0f6c1fb89968213495488b810924a211d414251b98a8e1d4c3c586e92371499629e80b90d663cec4d7525981a2134c4be52558342089a928c109007d481e30f9206a49b17cc8d950e39e7646ca4bec18b184e057c068853d0d6619c4194897d21c548c6068853d0c36481e3b891b383161aca88bd1172365309e068853d184e481a8f6c8c723da40b447d8b590676274a904c3b31759481e1ac819502a625f435951b9a372481c4a2894b06a22162903d24d157946e612c82551371365e1328d96a1eb0eb47174fdd87b2489c1be86910baa3f726e8c15f1ba1309e068853d06b2309c3598f3b8bea1dc2613c35901720b4c4d7497d864e3bfc08387710ca648ec01d8486824743d40fa81f917d503ce8fe91bf19a238bc72783ad12f9034606880f302463cec2fb86af064a0d4c1ac8c2717ae43ce2fb8ce6984f10fc7c98325017202c405a817f184e17241019259193d309e7c985ad0bee0c9461385cd23ba42748794f3b8246)) (q (ReplayFast.packedGroup 6 0x14f40688153003212b401287870c4e176c13d831d0d5e0d4c0c783bb029a131c3be913f048e260c91588e70a5e150c3a9878b07263e4c142842b0c7e02b434a895c872748ac1c9414d81ae176c0018eab0f0e135c6b986d907ce0f7c0a690b7242a483a1ddc02501ae14f4068801502a6051c3c380190c4e09ec18e85db00060d4c755818f0d5e04fc256839109a60f141dd90831ffd0f163cf83f704fd0eee466913f048e260c1c9c8e7129a14bc8209243015a216a13dc1950d660c9c7c4817282ff48742e64019802a00942d6861b01a214f40a981471a0e0d1400c831d04fd05c606180bf018e31b20a6cbe907361e5a00cc6210792051c3c3861b032a0064359832702e613d43b8853709ad0066192861b215e006435940d789e613f421740198c4218543c385ad0c363a642788f1a802b006421f8015029a187c6d7818f01a214f40a6819501f2055c00c856d002a106c20e861f064a1acc33892371e76149c5b980d72039053600c80150c42110c29e83590d663cec85e82d30f3e3fea00cc14d00320d640b8817f031e00541928611215e182c10680250f3e44fc34f8daf1b9e03f408080ef0bae0e6c7a2801b012a08b20bfc015064a05c430890af0c06181c0a6801906b20d4c01283d9071e0e4c214842502fe36bc1ba905306ee15e4347826507ae0c147a284590a02102c430417f8c06181c6728afb064a42bc7e6859721be15e4326838c82e3053400a801906b208341a980250c4e3e4c3c1879f0bb644fc00180f312fa0c941c883d91ffe0994792827f0786406a079c325002e068c92a8fc304fd00660a68015064a0344012853d032a03e400c815701e6184485786030c0e18440b840f3864a1e1c02e909f02e5006600a832501f23e7c29e82d3058e1acc79d85f50a4e41a485e862702e61944303860300323fac04b838b238a03ca0a6c015064a009429e86150c361e1c85785ad029a0d640bf822b04f63d541de83450b9a1a3c8538bb11b5e0eec7a3427b82de0c946838173068a418a0bfc53d002a009430a87870b5a05341a983590d5e0c9430d90af1ed20e3c1c985c7077e0f141de83451e4a05fc7a3922104220c9485b8bbc8437033c0668c6282ff418c115414d864a186c85786151eaa0ef42b98f1b0d65005613d80d1004a053400a843f0886187c31087710202055c29e86b3063a063c1a980a5043604b41068f79110900560a6853d004a034413d80150c221dc4303860b0c2a04040ab86b3063a05fc0b386d9025604b4772913f041617a46b591bf09da3bfa0bfc10102ae0e3c1c9817f2471005608081570f0e3da402e84850906194c32a864d0d660c740c78353002a086c29b8be9073240bc1f2922c843717a402e877d1ae2104200ac375077e0df405286270baa00a400a8fdc82cf01741cf414d829a181c305861913f209ec06880250a7a059c0ca831d0d5e0d4c10d852b073608340e7913f12fb47d434f4885a27e47d4442452b8c32181c305827b004a14ac2f2820d039e44fc2eb894d12fa1b522f2c00f000e027a295c77d0bc9086e13d91d30c16186430880250a7a0f641c783930852109429584ed06ee301c792821b10c114ae052852900522cb4658921a82cf180c30386190c220c9c0c780f90d66149c8348fcf02e6194432580191316028c00b8c0680330e3c21484250031053613d8c55029a10fc21889f901a2009429e852b032a484c18e86af06a6474c6988edd01ba03f407790e3236a47240b3926b04b2094c861920b041606fc8514edda3a6029490981570db204ac096828521c646d48ed8fbb1dba082c00d912b1dc93eee8618fbb227d430e86191bca1c7029444250c3a05a44e2753d2050a8934c60528861a06222122f2d13f0416175c442452b8a7a0574193818f01f219c435981570a4e05cc883852b0bca2dcc09a45e5864e17920a6cc5513f209ec06880250a7a34c42ed90c3032a0c74357814d014a0f7c5f4877d227e082c2eb88610da905363c390e307be3a9c5f48ff3000e00f40a68156a1c73da492e8f8721c62fa41cd83e507ce485c2ff50e38efa44fc10585d723e1430e3c38327031e03e40b986b31f131a747c450898b7615e2698c9f90c4d31564fc844307b20e3c313834d177b40c492549f984f60344012853d0c42185430d8787177a31540ca831d0d5e27e41ef870523ba49224fcc8cd24ba02949258ab9236a34c48e48af3205a059c692846113f1315630a86210f0e186c193818f01f21acc0ab817300ba13d429b8ec6977b185401286210b5a1e1c30d827b071e171c1df8345177a3d1c8188c549e2b14bc37386e91d1a1d4c6a5c17d018e151262ac0a524952ef619380f91a950d160d183448bab489c2ba85d5223d266e24284830caa263601d838893170c9c29290431f121c12442c885190a032467845d997d20e7a1a6c40d1e290d1617c8265177909ee1ac83450c161844068853d0d660ca40ca852701f205cc10d827a868b0d6401282d3058e430a10cc2190bb103461a280d10a7a0d341928611215e180c3038afb209646ca1a6c3250c2242bc301860706b21acc78d904b0a4e148c1a6469fa31e1b540678c848baf175c4c584af1319175e25c84b313350ef62bc821318a90d1601280d10a7a0ef41a2818b0a76054c81786710d663cec2fa8e9909ae189c906869f0bad) (ReplayFast.packedGroup 6 0x3b9c78f406d8ae62f7488f8c41189e0ebc1d48c331832107c0368624a23f067c75c8c411f9a2efc5fc81e905de1a3417e81ff0b1e43ac4c78c5f0c86259279fc67d18c115ce09d82f705fa06bc1528ea1172e06bc6208bbf17f207a427984f918c212ac2478ec7040a15ca728c5670cd538be19c830d0a163c540b54769889e130c24040558686083c130876920f6058c79f9131003601548ab42eb85f20bac13f4d3b9a7638bc69683ed1a4d38be1f883f31c5d34ee7288d3b07de38f288bc0f904fd350e1638d42a2230c3466e4b1b8cc62c6a73bc1eb16290b0e19f82c31ced442632083d6a20f32ac0ed81f31bfd43fe1ac820c9bd3449c3a9478d8f1a07a40f681d71bd143e625a9040a1e3142414cc725096a3f5a11ec23d053143a65d58ba308be2ee2872c301045111ae23580009beb37d413f50e38442344286fc57f006207b46c850c3a186437c73e86771c49437e33986811c59430e7158e830cf639ea814d0291c8d364e22f8d92a17b0c041778228a16f1504855c7350ead1cfe39f834ea14f17cc80150a3a1ee0a92770cee10a811a9619685f50d491cee8a6873b08d1427e07d91a2a113147c35785f51da5420e35787489d2b3a54836507f865e05ca835c25f056a199414b4db79b6e07846535069867e0a92831c7530f162e7282ac4370a89364e2308d929bf707b40eb8dfaa0a70bcc1134f3386823cca823c3411d69410e28d85330ab1407610f8d3aa01346c43c94b4980622d22753c52f06763a9a50ec2c714393ef67ca835085cb066c0ce82e49f2b022c7de46fd810a2baa2c2c0331f290a762c286fc85330a7414c4ffb8ca6265a7f5c4831fda12127eec03106e13f3e11081e91e453df62db8f7c9f9b2fe43428c4e9a6330e43428bee9a1734c46858c3e9d470c6c7518b229f77078c0fb8bc29dd32c741478ee89d1715547454f9f86020bdc773879e9f1330bc33d8be49edb30ac339867f185e153460e4f3582862e22793c15115f13bfe34785b9054219b20a0c14116413bd611b89549dd32c5457c830105ee09140f18951846e254276ecf7920d61df2714ce2917ea19fc5f34eb98d221a3c844454d8d1e1532750c68f22113a6658283af161115362db854c9d2306dc2b18e8f985210b45b24e8b86b219c224fc49f0cd53a06348868f22c938a63428681187911d623a86569c2b1a3c8744daf9b5e30141d28c1c9beb11e432b4daf87520ebc5fe4d7397f219ec6304d318cf619e45f34bdb978619ec5ed4d0b8d0a19e45fb4c5d8cf631720fdc05103f601ca672c2211a1516d62cb8afa8b5316a42da82068adb14bc2b64cdd856e452a663c3df1de92d262c58b488dfb08840f586fc99830a343fa4cb1807a329601b8156835b09c41398d9280570fcc01581ad1f81318e110876698ab000470a82771afd309e0ec8cae984713dc2748480977b13bc2ac4b358bca2cd25b9cb7303ea07ac6e04b73994a07a46604b558a3a12025a4cf2706e5073e02881ce965b0c7c87c4aff86461a9257dc51709863a424fcc3251845265e13082c71d7109961328b54931712fc2a3497d86461abc35449758b8a189a2f3c5e71d0117e62fc864f0d552216184916c90c314b425a85428f2f14847474783859a3ba2360c2cd0d811e061699076823b03c408e46d9816644aa34ac26b2309183630690aa8c0741547b645d7a2522bfa2eac525208515ce086897483070d740c1456d8a122d22295c343208d13d602e900886f30c341bc44f183da075c6fa44d782c245fa236c58f15f510ae24e816688530cdc19a8a1a883b067c92d4411998e0e9466e440b85023a1413f43d786321a5a1ddc52f11cd0e4e17382a886f33a840b5427b8efa082a0e6c0ef0db103ce285850711910346297852d126900662cb838c802b006400a853d01a2073407c83270c06181c30886b30a4e054c83481731f9e19443258e2901e6024c84e827e81e7181c30886b30c06149c7e780f9064e05cc78d801701e6028a0e6c18f01a30064303860b0c3218543088015095a034429e827b06f2073426386b3119a0e6c16883d71dca44fc10583ba839b034429e81cd03290de61ef86030c0e0ca43b892410a46309c1bc84151e36005c857809e839b005400c839305a21abc303860b0c2a12b4068820d039a44fc91583ba879302b48e5427b81a214f40ca80190c16186430a8611002a034435783c9099a09ea1ebc2d1063a09840a3827e84f70b4418e84ad028e3e341eb820d1fd644fc8df85470ea621ac13d89aa87af02940b8846c87931abc00c860b0c2a005406883c887270b4418e833f028e04fc1c943c9918e0b4418e84ad028e04fc1a98393041a3fac89f83bb91ce257c0569120872709841548f35050509ee3748af3010a0c9411682f916e105365b88af305f23a2a012c3390f01006600a81530032083400a80d102a600642568025029a10c421f84430a8e1d443a98e8d04f61abc0c78393098e0eec3c1877d227e239c297895f078b02b483f43bb8f161ba43be88c7227e265c4a6439384f6063c1a986af063a053430f8443087e10c400a81470a7a03440a98019095a009426b83bb1b5e0e4a1ddc39907890e4e46385470ea61e2c374913f048e239c8788997015a24ea13dc015029a187c221843f0a7a03440ca86b30ce21dc4293920d09ad053600a813f028e))) (q (q (ReplayFast.packedGroup 6 0x197c55f86431895060e0158c37175e162c01884eb0d1a13e42c9871f18963e1439786c3202a06aa036c04300821a44346806d00022ff4018858b03da1844614859d03e6060c2b090df0eca0fac7688eef0bfe3f740d5859308ba4054615418383062ff20f9c00103da2ff4018821d0e9a3bbc3b281830ac101b60a7806c837300cc17e84f900f23d8a036c041008601b41d280cf0372184458a41b995ea07b4018857f0d221a342ce856121be1d941f58ed11dde3f743b381ab043a17fc2c98645163101b60a7806c828300cc0fd40438056010418082ef0452010c5d18c0d044227a46048e8b1b5d010e27584fd081e00ac02181410b3206e40f98f6d03e61a4434783ed074a034c40f8627177215e42d88673177507ce18082ef04521a443478baf184208841f687d917f6189a0dcc4eb09fa103c18082ef04521a44347859b0af206e45d78c2104420fb43ec41b9833e167c2d081f317960fb440f41418056010c27584fd081e0c041778229037205042cf85a103e608ec1f689e304422eec77f8b9a847730bc77f8bca83e70e946d7854d185d06e6020830105de08a40158baf184208841f689e3030b0e8c7458c36828313ac27e840f06020bbc1148141074a060e6d783ad02aa2c120a0c58301a600041f689e304b21a342e08d910eca00bc7688b7906d609f422e865a81a7160c018822108f5010e3468c2517663114018858b03da0e9402180d31b961d947688eef1fba06ac22e826f0cb5034e2cf85a101a63bfc5ea4043988a1a44347859918a6010c2cd85a10af2067c5ea40439766162c0188dcb0eca3b447778fdd0c8a06aa015c0410d220c0427e868f05de13ac015819f0b5e07f477f85790c363dc42c886150c4208a420780430282060c0c28c5301a63a2c33a8c38830b06145dc8bbb1d1619d45d541858442250c4f181eb07da0fcc5828f731675060e60b8c131d1619d4602414189d613f4207818317fa30340888f7302820fc459b418389d613f4207868f0d22067c2bc857b1dfe060c6128c2b185e18bc6148001032e0d742e785a30d6e1dac37d8fc118c62cec0f58f731609060e1d383a3030630e40aa8b1083070fb40a08e8b1611050617784eb09f205247b9848902e60504110814b84462caa0a0c2fd05de0a1c346887713d627c479889be80870104310861501ad00ae02086150c4216b474581410c363dc418082f7048a16b42e6857b05de08a427584fd1f72103c27c848100ce014c2ec80a91ee6052c01580011d1e060c5e5402b80562edc5ec8c51008630440eb83ed128900ae27c84eb090200ac11b818321d22ecc5d183ed145d00ae5ea8bc7165e0e8c015418383ae08dc4aa84bd12b1052e60e80cd167d019e18082f7048a0bbc11481110296019c0c18c1d074e2c220c1c3ab07462c12033c183030a08840338ef517a9061627c84eb09022e6c87482371455060e27c84eb0902250c4f2806721d1052e18082ef04522edc73b8b15187630a402183b112850506745830105de0bdc100861b048a08a40a58b15187630a402183b10fae05020a5c18300022f2c0a58c248307033c57c8af51622052e11b82210f9e05062e48e8082232ff4036c0cf1601019e0eb81eb15f1010e5db822118a101060218c4102a60102021c04318c213cc17b82fd09f212b40338c1900da2e5c255848f0efa2f74157829315020ea41d58c4f1bae2c82036c0671832010403683ab028101b60218c610cf2313c2d686910d1e01b4412857880db163c33a8c5e80cf010c03385ad00da3182033c04318c2019c036c679189d019e02086910d1e16442bc922d104a3ee421f820118660ec4590404380821a3c2a685b70bd22e5c0338c4f1dfe38543358bdd091a0134021806d059a3ee2036c28b188201045df8c190b16060c0a28b8e8087010477f8bdd177e075c0338c4f0a9a31042db86910d1e010c59083ab076230646198591087e48b2021c04100ce313c2a68c410b6e2efc17784eb05fa13e41008fb91ee2052460c848118be2e3c1438d930085019e0208067029e2c82033c5e9172e01042a68c41177e008c0f98045076a019c36687231dfe3a845ee828b037101060208bf900da385463086770cfa317c6fa8c4080db2fe434782ef0d1a0bf46278fcd0d0235cc6208c5f0cda44942b38478808301b45908041189e04440cf8eb9177e2fe4011868118be165c60c83ad0b2631643be812d172e011414e40418222067c75c85bb00822fe45df806d164207bc01182f705fa163c2c88c5f18321624381872d17323104783842b0551044617b82fd054e17a4152404185ee0bf4020805f00ba0a92020c05f00823a84630404180ba2fe45df806d164207bc5ee80411ce21c34147839b172e2f740208bbf0046065c18084f305ee01645ba8185018a30cc20f8c5b049a08ec3f488fd142e044405586be80db014c5fc806d0ae63b9c3bc8bbf03d20bbc275868d05fa13e46fa8c5f0502127c2af81ff029625ac2448f2e893f1a3c17b82fd054e0a942d5849e9beb1a3c177868d05fa37d2773cbbf0d1e1a341378273228a317a3bcc57300da0bbc347868d05fa1de46fac58f1bea45123bcce1518c22fe433b8c5e8c4b258415b896288f33d7423c827e8ae701b43bc8d73189d01b60368c411e7e2fe2036c57317ba067c75c830105ee01b40ff858d1f16) (ReplayFast.packedGroup 6 0x30e202fc0510056017c3428b9e80bf008c02380510056010402f806717c2035c5f980d3175a2cca06bcbe1060213f417784eb0c3218445f28bef0452103c11083ed13c5034e0f68bf301ae167430f80d317dd035e5f980d70b3a36f2033c5bd15fa08347cf80cf17c9017e3428050808f00ac0288023008e18fc7144047833e011c5f38bf507523ae42cb8be0808f1a140cf8bab187a16040238daf180a3ae420f80310842164c61d8b69187216742e78f610eea3bbc7e74047833e1a4434785970af216e4685402380a216f4015804106020bbc17e8fbb02720824023814100be019c011817f15ea2c2458c83a91602165c742861f174a09fc5768b1115ca08bc0a4417f860213f417784f309d60bf427c83b5075a2eac61e8c050b2e3a1430f8ba504fe2e1c61c822f167a052613882251279019e5f383b515f9017e57c83b51799008e17e82ef0c7e0a042de82091f760bdc0118af504e6019c2f482a515e20a344b0402385fa0bbc31f82811f760ed45d5802300de162402f86fb0bd21c8c1b68b92808f014401581390d1a010417782fd1a1638a40238e8504fe3d6a023c0470d0a2c245d58bcd180a168406980cf1a62187c60e404797ce2e7c57e8bc317c21684023824101a62fcc3088d30827300ac028813b05ee0bf41528ea11a15044634784eb0d1a13e432c865b0b2e120a075c65b1eb6120a037cbe704e630f202fc2fd05ee0a9c5f38bcd00be30fa033cb1d15ea2bf417b82fd15f20a9c02fc1d900dd0146028802b00821a4418084fd0d1e0bbc275868d01d605fc8a2805f0c42186c114813900ce04440a4818507a2103c0c1800117ca09cc6154183830606bc1d38be104e6304a0d7c68d131e250c321822118a5060e5d18bb3074e0fb44c4414986020bbc1148965127a05241d3818304423ee45d141839f72303209cd21d21dd04460338afd15ea060c5da8b1880cf019c57e81e915e9019e0f581f5173d017e020802b02721724346868f02fe451409c85910b1a159c30a862109d613f4207830105de08a427c848100ce1e7c02f85d9016607cc0fd81af0372055c0f48fc30296251c4a28365022107ee57a80cf000107ce033877d025a3de20dccbe717c20eac57e41af86020bbc11484f909d612040d78b7318722fbc6068ec118a506be3468221137a250c80a81e917e905fe17782fd21d604e6740857102fd03ae028802b09e60bdc17e84f9027605440a180eb00663b5c1528e150956375a075c2fd00560bbc13f8041060213f427584f9044e186c0a580eb02722e0c24181af0b1e06144de89c106ca30146098463170106be27c84eb09061a3417e82ef04fe1a3c32f81af030b06145cf8bb904ea2de20d7c7d11d0106165c5827304ee2df209cc4eb09f213cc27e8d5906020bbc11382fd005609fc020868d029603ac5c189f1137e21dc241917913d503ae310841481b72b1c45f8a6122f22b02036c925109a24148bc892280a300ac02082ef05fa2fac0d7806d22e608140288185037209fc5d78b89005a07a418082ef05fa13e409d815100d62e5406d8c3701aa006c09c8b43044e087c0d389bd0e02033436d8c2101d6155c25c89c2827301d461b8b89175e065c03c8b6d00923e5c60481390806031c61041b9828606ba0c2c1af175e06e45f5406d835e2ebc5f581e900da06140dc8964830b06140d7406d835e2ebc5f5818500da06e61388f34830b0bbc17e90ce80db2ebc5f581e90d1e0bdc17e806d181206140dc8bd117d60bdc17e8c4d054e01ba0c2c2f705fa3e7c3be8c21074630dc24e8edc80db2ebc036893d0442087c0c241af961a06bc0678c20835f083417b82fd035e3e7c0f982a6835f08345f58f7903e62f44626828f041a2ebc5f581e906020bdc0d78619189209144a841f38d1e0bdc17e81b98bd216dc152866c830b2d0c3bb8c44805700ac02083590aae19c20aac68f0d1a165c23a41419d320ecc1da8c1c8057053c015413989d613e474d404389fa13cc27584f9046a4192015c043005601040a0813902aa060e57a822116210556020802b0086050409c80cf029348646124139827205540008b0503da008c3a686fb0e4605245e5819f1d72165c7b6415582820554216862682ab04e4036814102aa2bd40f681850efa16ec02f8182830b2ba418082f7040e090c2ef8af883071dfc772879f09e613e4150829f059219c42aa84aa82ab13cc27c83b303f2250c103862700be1df42dd860b1dca3a2c150829f0955052e0aa814b17650556110821f168d05260238e90828301b4348868f0d1a16543bb85ff0c221074103813902822c140648b3a82830c0417b82450292078c0a0414995f22e6c5ec9209165d05060a0814915ea03245954149843e033c5724141928624ec1d98237162904e60a08c2080db0c0417782270eee4392021c02b00da30846048043027205060678b0c82730c041778227043a2ebc2c5803102822f440eb8f230e061cb40aa8149186e2e241d18138808700ac0368c09184201040c2802b00da010c02081831d162ebc0f58b0d03ae2f440a48b8900a2067c604830105ee13ac27c8c37090611844f2821f049e2d0c5158611037209220c1c02b00da30245d7858b0062010c02086910d1e13ac34684f91d1630dc0c185ff07d62e8439786c3035609bc32c8c4b0902117c137868f0d1a)) (q (ReplayFast.packedGroup 6 0x21a40c780fb130a468c12d894a8347083c3b741a18e7e150a0cfc7e3043e067c3f181a1034642bc11586ef065a0cac0428803080620640d687a48807200c04282570f5a1fbc0d6c51515e61bc43ca87248347067c3f1881b03460b9c19985db0bea17dc12b87ef0fd60c3c28886990f2a1b241a782b1057a06b43f342a78d1a46520d1c5db0bea17dc0d182570fd5068e00181a103460a9c182832b0f5a095c3f7836b81162baa153c0230806095c3f7830f0a22097434c87c30f2a172c364890f22e5067e0cf881b0fc6087e0c782a6833f1f8c1b5819f043e17dc23cc60b01a5087e0d09141044e0b9c10f436b84ba0cac1b5830f0612117c3e5880105a606b21b5c1a10656089c04e90af0bb6117c23d821f068611e415881ad06d511e6836871d105a21043c5847888f7061c3de44798a22467a23ac51306f1117e19690fc885702b43944423802a040a20ec14523cd1056189861288070cdc3f84401895e40ca1eac4b316890f460428eea846318fc118436da01a15621b5c2bd056e1fd21abc44d027107de16281f6835b068c0d64355861e3a7434b43218f2a1b2466e4307861e0af474a872485933b24430429fa21e0d3a117c115045d019e25d806684eb14cc261855884e714242a1423181ba2bea006c00d1036096c3f1421f833e0684600414b8a4e41fa006c00d06821f8c12987f0802f133c0a04013888e3c4a006c2730026087c3f1856b0aee1a3432c800d002e008c0c7809f0296176c2ba8ae7088e1e841188c2b019a2d32139c013043e1f8c011818f0ad615dc346865909fa003400b809f0f56052c0448575169a111c78c8274843f004c177868d03460b440d6c27f0202474a009c1a10346004c191829e802706b40d0801303460d5418341ad8592087c18e87df0ad615dc32c8273063a1f44190879d06ae41e47158de301ba06b210fc21f05910c1e182815d060e00a210fc3570642087c183822321c50c1e0068017013d0b260d081a3053f0db4182427584ea2004322883284eb190c32087f8849f0b246db42419b62078c6ec42318c861eaa10fc0031d56087c118824f048108c60cf82308483067c0d087c104a630043e1421f86420c740cf821f06aa09d43c682410f361f143e58643102909d6006801300e6005c04f83d5028604ec0c9818b053e093c120879b0f961f1c3e487b107a22bcc19d852f018e3ea210fc21f06aa45ca10fc40106420c741838275019a000410f81930316100a13ac00d002e027c100819f034601c485181930276050c1e882750f5220ec1b5881484eb10e43d3882304ea20521e8c19f0002344c68c8d0107a233e2200c321001a005c04f831d060e067c0d1843108020d5409d81432146064c0c584151a1a345468e8d0307a233ea20ac19f0806087c0448db51b82366414687a288071f7c3ee856d0f65100630e82d522e50f461388cc086db0034009801702ba027c014436b8ffa190c41d42c983d6075c65942a7863e00340d08017084642ba14fc19f034641a214ec023198d0a3e28d8b31089217cc7fb4277888a3bda13ac7f70c86208a139c7d10c861f7a127c259033e068412e82550faa1f3c1a08c0084831f04044879a84370acc8d241f98ca61c2a0fbc1bd1ae105c60b8821b190603246774123841e1bbc0fc81f70682048c107831d20f60d6c30885d7212a00520fcc341063a0d6c358810283ef083c18e822683eb3de4823416f82de07e40fb81f5194507e60b78dbf03f2326a0b7c1e9197d048e18e82fd0d1a1a3c140812321ca164c32b831d05fa09fc1a083010246089c898835b01ea0902091c31d05fa09fc1408691060213f434784eb06820d6c091816f01ae029412482431e7a10042cb8619081d048e18e82fd04fe037414080230d1e1a340c781430202195c875859317da048c0a5894b128e3ff442c42418602439411386110bad08ee0078007014108be25890c683f72b8c0bd41f384c20b1c14141ed8a26022c1bc41cb842e179a0dcc4b30872151a0d7c58f1da906ae2968066830b14bc1e24105865e149c082903883070f7c19785270bfa2e9c04e8e2716ce3afa0bfc5fd1c01055610782268293083c04880b3010505062208ef68273143c072873a81a7083c58f8eb480df17445fd40678a0a150a002ca25000a2bca028c51506f23a8c04285db15dd010e29792050a81010601d834d071a165c355402b806e014c1e0839f1f0606d41c4402385fa0bdc015802300ce01042f482a50db90106020806f00560144033802301a6010c0a8842d02720ecc7c441398b7a081417e82f7054e3ba457e40d388420102021cbcb07663c9a020c06f00ce008c02885bd00560104180868f05ee081412180d30272010c5ae823902822f62021c68f0086050624d8736827300ac02880671f76257a069c30105ee090c2de82051f76034c0aa8bdb12be08d40218b610c320e945b240d780723e6a069c0d30d023172069cbf50ce62fda033c02b00a2019c011406f805601442de806f041a048c4c8406f82a2008a033c5bd05ee0bf42dd842b1dba05441064047806e0e1a011c05100561a44011819f008e342c7be8e2880bf3e2c15481ca808f011c011819f00a200ac02f8bab17ce30140f88eb900ce1d942b08c3b083e10b460e80c716d1019e5d5803117ce07c42c08eef0ece06ac03785930442) (ReplayFast.packedGroup 6 0x7ea35ec25f056a29ca0bac4c70a3a1daa082c175020a20fa277c06b0d8201a400d4105820a1eba10fd03717d10416082821f097620d21e1c12b013204dc0a540998126026400d41058786087c33b86bd01f6052c0428187095a12fc25a88210f7214bc38588291db6468c27787db04a604143f6470b86ba0d7c283843707ea42ac2a246bd896a20da33bc38f097e209a1e1c5090d16087c1b0835f031e19dc35e815b0a5e1d143a8870b0a8a10e439683c28e1714bc28487368cef061c0c786770a5e1a2c284815b0d861bd41af83610e8a1d44385876f8a5e142419c8d4a8e8312d425d88308e5b1afc406470b8976204233bc4bb0f6d0f0e21b880e820f113c290872d0ca61dc408381090eee12221cac1b507be1a3c0118013072a167a10fc175107e1c2c28288350e16141c41783c30f5e19dc10f88428e171ebc0c7870b10391cb6293844f0ca6041c26284848e170f0c3d7870b0e5a0ac415b82c110161f341308187025a1efc5b79035015a1fca385c7af0e161cb616e852f0d791c2e15e880487870f0c41c4703856e0af440484f30ff51c0619a81a08cef19dc2a046fd86c20d7c0ad852f1f2119de33b86bd830e1efa33bc52f0d790f0e3d783c30a8305d441f43c3878620bc1e1852d0cee10dc28386fd01f601041ae836106be051c2a08c0317fe3e3a37ec50706ba0d7c380814a8cef210c0c787030a5a1bf43458677101e10dc1b0835f030e15043da875102b61d1233bc52d06c209cc16e87510ea61cf43c584910cee4792381c18f108605d44158175102e1a2c0c387bb020614c43a082bd0ffd1bf60ba85090a2220aa35ec15b06be0d8434585090d7a1d4c13943c3831e05d441f881d07860b8617088348787427c12d87e485c314b41ae83610a0a019c37e82dd0ea619dc90f42dd86c20d7c2a182e10ea20b7c16e8744859314241648724871b0e3466342e186c20d7c0d082e105c63e421c6c4530b9d010619785270082052c01e83c3071a16541314701810a42dc1fa46fd86c2124476681aa82eb05d438546f986ba0d7c7de43b7944a14547a043ad83161efa118c78b0dd228941188d0882eb1cb441386fd0e0220bc396851902ea15543568023075a1dac41a84bd0e06210a1d6c1750d5a064441c84b710861ebc1db883882eb14d459884d10a6a2cc4265872d0df214d4598817502a2054c1d68fdb016e0e7c76385b723b6430a1d6c3df087a146429a876f1dd63d1c1d6860f14891dbe21e876f071600ec23981708edf15a42b385910b2e19ac86143b78a2a0eda3b5c3df0832113c0b1816107361d1e2d5801b0702120a37cc3df089214642f986ad22c24904351803b0ebd0ede0ac830f0d160d741b0835f067214c437c87470e8a1af439886e70dea0edc57980bd02f91da61c484fc8ecb1ab42ac47018e021cb441384350a251d361c38385000e2f8a3a0c15b06c20d7c28890190e75050628d81408e6b0df482841398c8a04e2396c72d0dfb06343df46b586ea1ad431f8c311846176c37e8f1887f31cd41fc473f8c7e1a642ed8c308a270d741af8bcf0a263e52396c72d0a3613540a0c6ad02811cee187906c8e5b210c39681910e160ce4345815b06c20d7c3d785150e8a1af437386f5238602fc0be472d8a621cb239bc30f0d16056c1b0835f0e8a1c6c3c4906d0d06430237cc15b06c20d7c27186f90de205f4060816a8e5b0e3c41c471f87c616aa385c19310391c0e1ae83610c8214347968af689270d8408a84930e821be463d44958cca0cec08a84948e0306443d746dd863a3d0a368c5c9041909066fd824089d74784567439d95b22b8446a917914e904161ef832f09d604140ae851f0d1a14042b085b10396114c2bc85d11d2e0e72366cecb08291b0e1af83610d791afe1ba84d301f61e5c2c184510d6f0e442cf46b58a3a41e468480dd0f262d2c75b468180b23b1a338cabd1305197e29789328cb3151c2a2852f097624ca31bc5f70e21174e1788eac80df164c2e98578801b00340374055801a0152132c00d04c90ef600683bc8c5f003478d45ff801a47ea2fcc00d1ae917ae00690608bcf003431b423f801a08fa2efc00d2201175e0068c068ba3003436845cf801a40922dcc00d1ffd16c60068bd28b5f003460745ab801a3b7a2d1c00d2099167e00690568b3b0034825459b801a3c5a2bcc00d0af1006e006801a8b1301347cc4583802613dc76d419f8a4645aa02dc05b03c207ac6a4400d801a08740cf43ad9c8e40a472e83ad19b515fe0ec8dfe8af738946f581dd1b85079e8838cab1b72079c6f0447d8a123f5c5ce43cf8872262a1c1c47d07060f3a2bbc1bf016e091a2bacad30c26235a2b9c84d20e224922b8c0d500921ad22b6c267202115ae2b383888ac311446634263865e098a2afc32d02a9153615e81a0852b0c2414a449f8686127a009c51d00250a3e356828e83f3131c0fc422f867608ba287c57d1ed509d628b8274802f145c00b44fd8a2e1da2279c3291ff513ae29185f88987163c7ae430185e60c02159c5eb1d510a56159829489670c9c605449fa252413a1decc0707790fde17883f6893b16347aa447b865a43ea1cec571073911b62c6846c86030c047bd440384d218f210fc68d234106b628389990a0a26840d6909f00fe25f472f8986835b142c435407f8a1214144cf807f0a16))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2415e888503421c8425d871915961eb621b86588f571eac32c843723b224b23d5c91f121a24cc3a9875d0f161b2457b888512720cdc22f89028f532f2484f87a796ee19842cb838f07111de6184918a825704ac3bc4571812215c23cdc5050f351e9613382a68f47024400d47a18a12141c569479d8a0a141c494479b8a0e2b2a3cbc25712051de6090801a8eeb0cac88b477180a2117c3b8433f867e46b23b8c79b00a20f8439b85f506463f248b3473f83160f8239bc0510d5e0f82396c2eb1fc20a12394c18f07c11c0e4d1825913f91a8e69680bf1abd0f8602883e10a363f6435687030be6429c351844909da14d438286470e3f444c7a3470380a20f847ec8703014a1ab428d8535088a15640a891828e0706441f0401180220e7a1f0c3e115b91ad61f2859a8c8f0f7c31985de8b0740ec00985830bca1c7a1f0cab107c21e5a1fcc4bb13e90f8602883f91562117c04e85f30a461c14171808504ae0f847178900885702b481a43f995621e5c1fc86b50e0610ac21b86468e07117c028442b86c210ac12b8a311202022c71743f9959a141c21b818701a224d42a28729015a1d740548a3d0d92083c305824906862a3c66e830904ba29c41fc89a48d6b43343b846778db2006a2b8c097003510ae446842b10a50d8628585071185014656f836100a2064c381405186c2064c1b087750d6a2ac412e867711a626942b8860b230e1cb402882b7151d1cb65668a8f056e07b235ac19106c119de0c6836087c322c412b888c86c30d841f0867713fa063c4688103229229ba33bc36107c2063c0c580d10e7e27fc21884370872234c8389041095a2b3456186b50ced0f8656e872d06c20c7c3bc8123031603441f084370e6d1de6396877906c11e6e4d2825514791de60c58935147a234c0c28ad70de91cb60c783618e5a06541b087038f2e2ac21b0cadd15620d8439681a301a214243818545086e2b32381c50906561d4c3c5919f0bb62f5a1fcc32b041e03e486582d321c23a7c132827e86c30fe43bc872d0e06095c51d89010a1214bc8ec8a31086e15143a9875d0f161b248f2873b0c7e0ac481183608e071cb45578a231236061437a8e8d0f161d44557891b0a5e142438191b70a891cb60c38775219a1cb43cbc25b13fd1cb64ed88b1225e1cb23bcc9b704ae276a3bacab10ee3095c51e476b862605aa3adc1851d1a1d44297850720a91d162688381090d1d062e484ef20b11cfe284818b01a215143a986e911a630b44ff4737841e0c7c05a8acc87c314241f083ad0a890f8628488531db20f82396d0a1153d1c0e0bb909f0e051c5e28485451d921d2a381ca55173a2a9a37ec4d30d690536374814c8df310e481f46ed86320d72365c52f0d9606121dcc36307711b0e3478efc8ae30ce449a435f86be0e2a047c08f0ae1001604780048d77023c78740df811e037a34dc08f0d7519de3208ad48c8f095c518454195de3fcc77545138a1a191c34d44c59ed2114c2e844918b0a028c7a88dcc88671cfc34b44179c5e02fc066872887f3096c8f143e18e4a22721d6ceaf0ea50d863928a0a86bf002c22d435d9f8e3b2403342e38bea14ec346815f174e148c8b083df087e490431985971e0a026c1de839107150b862d8824885bf1a942fa90930c96175c1de85c30c45060e38d87510f120d3c139868323c9027629385fd174e0f7c0c1809d234611fc20b42dd86460b0e35782d10dd5048e168812282b316e4313410588aa15e2047c2c3075a207404784c505c1023e161815f0a820b7c346851f011e20bc17188390a72113c28083e1020a12b425f88271ece343c2db859a820b0d7416f8105075a207418685410a1605641b0835f1f220b742a142e386ba0b7c08283ad103a0c342a0850b02b20d841af84b510c23e4416ec2dd0eba0b8c15b86ec86bb023c41782df0d1a0b0c0af81b506b9023e2a0808f06ba0fe4219849087f304141d685131039023e16f83ad103a04142a0850b011e1dc440282bd05ba12d425f849110710b7e42183f905be20ba1fcc8430586057c1ca83f889c70e3c01144c5a136095c3f942c385861efa249c75d0d9244421d6c2c307590fe641c835d020a1504285815906c20d7c34584b51f210ede262843b0d690b7e08285410a1610dc37c42c38586150429781050a1605641b0835f10861a2c18d83b709c61c5c36186fd01ba1bc43c98753095a05ac68486990a8a0214862863f0eb6176c218882f1fe220d2161c1050a82142c16186fd05be14bc2a187530dd205ac17183f885870b0c33b854089230e3c41343f9817e2d621bcc59707090b0e1bc82c305c315043a0881d05c220e2161c5410a5e0de4082850b0e821bf41719033021a150c3a8873d06c220e424984910cc620d4405872d058620121bcc5410a5e041428583f90e6e204c18683390e060d3c1bc871b0e423a3438c817d0182151239bc3f90a8214bc25a8493020a142c37e82e305be21843ae86ed8d922074405916d0dd90fe62a0852f107212d4249880b07f21bb6279880487f30414189854107f212d441c43f98646150429781050a161bf42a1904105c61d4c3f28b590dd202b40b587f3010a05521aec5410a5a20e2047c1050a82142c1ae835f0bb617d43f2808f062e0fe437643b7820a05641b0835f076d1cb6082836102711c2e18681150a62) (ReplayFast.packedGroup 6 0x2fa43f386110c2a16622ffc5ff0c3643fa369c7df0122063c35787cf0a7a1b4c019807122de008c64f807d02621f9e29b8be903e211542eb46d38122063c3ef83530f9e1b4c3f387e88da7327c0ab91a917621b4a3f4c02301221abc3e7831f0a7a048411d853708461fa47a48f45072e07c23f4cc9f23511f9e2e581888fbf1f3c0b8813b0fbe0e6411586110b72199c10f411da3762ae445d86590ea61ba456b811c8fbf327c115861b040915b664f8202825f04bc2b646e3828615b421544038cce100a2ffc31f031e04b40ab80391e9916a63118af302d60c4c53b457f840e16a4772457b81d612120f8c52901423d2437141ef8bfe257a0edc00103de32ec0ed8de683df07bc6134019806e00620f2c57b0afe07940f88db88aff15fc6f047dd80ae013c10547d1831602420fac42d03e91f3e1ac80908e270e5c28045ff8d96239a27cc5ff09f2238c46e8b9d11c917fe4ac895d173a253a27cc52f1dc2061220bc417191e032467a44dd99c6030c6b74417818602fc63a41e3995e078c669439789f24634182428788aa463484685788263172410240a7876a0ea46624091812214f40ca80a702620e5c143841708720e3c54d441789ba02443898287082d0e5e26e8091014e0a1c1c785ff072e105e55688b7082e2ada3e0c4bb1559137626e80a683f3147c0fc47b58f9a1742099c133025e10aa3bac10122651cb60a880148bff424c352864b01611376192853d002a1acc0a1814f0e59017602e8f7e850f024429e8195014e0a1c098c131089e0c9408084c71ece16dc33687071e410a1e048853d050e065225cc33512250a5626e8066850f433414a830d014e0a1c098877505c612e2098c1310bfe1ed23bac50b04ae1f042fb87752386021411547758de21e543ba47c1861a12e612e82570f821f3c21b86131d9612e23e7ccdd14250a1e14a80a70e3a1c8437487191d1203743da828705c61f043e284bb0a8d1f161c786a08f6b0c943d5c261058e09fa143c2950e3a1ba474480dd0a16470c04280a7064a1eac2fb8705216627e4093828702a644943d347ab852a1c743748e89179e1c8438c878b0f821eac1c791cc8973151c25c8a2d0f7a257a3d5c54708c647945694295812214f414a81948cc7212c0c28882852b024484d82948c47215c0c288928b9f148c3174429897e22f220bcfc509764022209c50b082d0e06284850b116906c61c0809b0825047653b8adb229a235a053c38f012214f40ca87b50122029c0d8802302be06d43f340a7a19a06c405384310a8e1d74364842102621eac2148884814f1ed408e87b5098e029a0d8d0cd0f8904762fa851f065a1aac327864901630e641de40a78f6a113c048853d0d663d9c1cc839b014e04c433380b1085a0ef42dc85ab0c46440c8a740a787360e642278f670cc6008c0af81b5219a06c4383866d0c7204743e78629014e02c42e785ab00d6121c01d9182814f14dc053842f05ce0bcc5bd8c228f9f327c21680a705ce0bcc114860f16f6121c0a1814504151efe21b84ea8f6b1f3c1c787d105c6196c866843f012214f435987b50f661fa43ef47b58a7a1acc32d87dd0fd60af43da86450f7d1fae32d8a6d0fd6095c50747eb8c82036c3f4c4391cc91f7625f84bb0fb91f46048853d032a0e3c04887d123821f9e1cb85470ea61ba45528a5b082a22da3e8d0cd01221f1435085470eba1b243a986e90f821eac8a687d111251f1625f87c48fcb14f435942bb886e1b2a14ac257112506c621482950f5606c40f682570576257a0d8ca33151206c44cc42959126228443588a9036306c414a47e3957622f420a8a5e8fbf2a5c4558a4f22f22a623eec25714551f6e12a89808fb310dc49047d7806e36ca3eac51f07ca0f9c2cd85ab09091f4619b88848f9f14f404881948f9b058489147cb85ce089a3e4c9271d4e2a123e3cfc302ad1f1654d87c384ae28b23e0caad0f7f095c51c442b8856025400d47bd85a636a23ddc339110903de195801b0ae203dc0b947b98c4244fa3dbc26b20211ed671581531ce51ece7b28a590c82294a3cbc79717911e9e2738c568f471e9c5e447979fda1982215c42b003511a632084688eeb28e457b8a428c7b1154255442b9e8a37521cbc4392445025e107809685b300d40a5410788aa18f204bc32b21910246215817701221424283879b020e2b4a048c42b02ee073407c8097089e131c2908b770212266c04883970035025e21581cd0eea061c0bb87970a5e2a9421b85450ea23a340c28a270f461d4c3c58aad012e2adc7e382d90f651dd63da842b0eea095c12e895e8eeb03e416987752046098485f91db1ede341c88d47b58856061c0bb87970a5e1ed432c8543086e12ec56547b5885607343d181870f2e0ce429787511d1a1ece0be80a9041e182c8708247093e3de23d8c60b2269025e0a481cd01f2052c04b87a98736006a3cbc91f0f2e247c0e687a304ba239a3d1c20f1d3e1ea487087a28f5f04b46a147a985a601a4810442b88561ea428285090f362b6c556825702fe28e2215c7a908551eae12b8a108edf1e243c98e8d0e321dba215c1870f5614bc2158a5b155a019c3a887531d1a1e2c0c28b9d144e117c55b442ba3b2061c3d583390a5e1ec43d78a6d142212ec21547b1830e1eac29783390f5e29b403387530f162bdc22f8a768f5f)) (q (ReplayFast.packedGroup 6 0x10848c040b5816a02440c5838f063e015c19f8043193e0d6421881330262053c1ad83c720a504ce352908f0b1e0d4a098c417010a063c098813303ce12744034133918e125c25f84990ea6151429789268263231c0f740438122063c0c5805722ce0bcc18f80432002089a058cce3019234fa021c091031e14f402b916705ee0bcc17882d50a6e0c7c19f80b5008604ec0a1815100d201c40359011193e006c1cc83e701062fa409883bd174a115425587070d4a121c0f840438122015c8b3923f1762024416a818f00ae020420b86d10a6e062c1c7843122ce0ccc17b831f067e08b410591a90b7a171405083bd07ce1154280850302661a9484483970c7e19643a887530eaa3a3437486c5016212ac25686870d120acc36580430522198c50a914d140d0ace20b808510ae1dac48640b1810210c4086813f01621372099c0850122063c0c5853d00ae459c17b82d5063e0cfc0f88497098e04cc0868f7f056612fc6ad8a2d015a249a1cbc6a502de18c21acc62b0c5216341c7835387321732143c3f31691093e2e48578816b10b405a80570122093c3078b2c849f02d402b8617029e020205ac091063e015c19f80570122093c05a831f029e0d6c179838f0736436c03940b5883e02d2127c09105aa181c88d40b580ae02066b480cf018e323a02bc091063e020410780b500ad036e16a820a80af02440408341041e0c7c1168057059604b436180db0b72093a02bc091010208b429e8287049e1abc30885f1208e015c0c7824f02460d04107831f0166138c182863506a614a41c784c70b562dec2434353863e048c1078341072e1592143c09116ae020206dc1c901b5093e107831f045108b600183cb0bb62ce20b7c68d0a3e106208ec58d045502061c780910d5e04740b78431012202040da831f0a7a0d64211861f031643b412780570f7105be04886af045a10e40488081023a06d429b831f06b2062c239818f132205bc30d86150456169c7a6422d8a7a0244040811d036a108c1ac818b045a093a135c5691d650476040811d028602441ac818b063e1e7c0298073006608ac11382eb0d5e17dc30d878d237e093e1dd807f049d047604080910a7a0d643578423023a10c4135879f0f7109ae03f818b0776093e2a287530f16093c809895d0d962392127c94f0d96237208ec53d084602443578081023a10dc21c899104d618542d6908b0f3e17342758a5d0b1e190c127426b86b21e7c89f411d81220d64040811d045b1e7c0ed411d82e214f421180910d5e020403f822d0c2a16b4845878717d23da47dc85cd16fe163c244818f0316047432c8ec909f108b604886af010201fc1ac81c50a7a108c0e187d10776151434287530daa1e2c26384f88427026c1cd842a838b35440618cba8387334c0618d60836b062c87341338d42231c24b80b1897e1f22040c091063e02c4040804f03163ce47a9822681b719a41554081816202441a987cf063e14f4040844f031e062c26386d108460e3c06d812d0805036e8d78473098e113c011817520020e241e580db026e435c0998486810302c4048831f0102062c8794081871e02c404883530f9e0c7c0c7818b20020f2c3688081025a070c3ee820b1e3a43b40e282128103024429e831f0f9e0d4c058818f031640041e586af084614a429b8473004602040da84ad0d42484c32c84970ea21d4c746878b093609ac0458a32810304ac86b80810e25084e36185b88387186c2e28213045906d636891af0846036c14383970b8a1f7478e40db8a6e12ac1cd91a7161d02c606d80710046070c06d80b100d601a421581610369070e06d80b10122070c03884c7063e04ec227818f00d6050c24184e51fd5120e0358f810cce19a42dc8f4c8387036c05887cf098e070a159c7070b8a3d3a0e1c44f00e201ac09d8143193e04c41c48483090e1e9c0c4c5b70e0d04ce0888fac806b00dc01a848281b702c404883530f9e0c7c0c481c30bee1b448b8813301b6199c33482130af208b415980950c2a131c0ab905d0b55070e0c4843f01221f3c0588189038605c404a84c70256055c1cd85aa831302c43e781890da204b422784c7080714dc25583990cce0ef20c4c38f0f9e0624201449b830a24e4809890c88071f3c04881c302e2063c87f823b014218542e2807d0bb1070e00390ff24a6080a058c1c3087e02c2135c8910e4a22020e1c0b101221f3c18f853d0386063c135806b0c3e3d32109c2f904260aa4333857884d71abc31086d10846196c10581c5077a115420141c381621f3c64f862104090626310818881b70aac1548267038610aa058c09101621f3c135815102e2021426681470316063c25686af0bee23346e784970872036a24bc5470ea21d4c74686e90b5109ae058809106a61f3c18f853d031e054409f817104d61abc24b44998ada1ba43f14497899a008c24c8497093607c4154917505f2186c114456d8f161ba45798fde84d713340118091031e1f3c29e86af0932125c64f91a903e102c63e785990bee45c41158095025609ac05880690dc502c629e80910bee45c411580950256063c35786d102ae108c058865b0216199c34a426b8bee45c404a812b0ada01a40a1842b193e4044098826b0161166604886af06a61f3c29e87df031e1b4c2ff803300e245bc7a480231f56084403e86dd0cb6) (ReplayFast.packedGroup 6 0x177e3a9878b156e2ab47e288b68ae30734193852501f205cc1cd8098809f0f7c21f85370d1a0ca42b885f30a4645849209119002a1f3401d864b0bbe013c03c801a8eeb02442d483e08eb3142428588548d2f12ec47a4267887e099a2d4c91f008623a2241c43f1e8d09ce297903316b2150c1398752876f0e3c8e04303872a0c0c0ba40a3814601f421142738dd205a2108c18314210556192815504e5060e108818305a20c7428483b707d221843a9818f09050ede04882110306240c29782d1063a142434983b7031e16a4436831b0d2e12d425f805113621dd44d98437207a184a34bc31b020214bc28485430ea21d4c74686e90f162dc4309869704c226cc31f917b0f2116a648183b70b520b44838863f2169188e29790408b53063c481852f0a121a4c27888890b5221842a180510eea482a2d4c18f0ea23a3431143b78a5e0edc4da835d0636063c43643b78a5e0c641ae84f1145e063c445903f208210e425a83b714690b9625a8050830702441088903144e060c17280911e010b9625a82e507c2198431f876f23c90b9625a852f061e0d741f4879e83070844187852f0672060c7468e8702fa0d74284815b0d16150c1e3875305620adc374878b05ca05a48f2863f11260c9c07c8ff9143505a602485a902d1084604882111206290c297818f0eb2420c4be84b509760fa44458a2f0e2626d23acc18f21061abc3dc852f0a861d44746831d0eb20cfc1f48c7b14351e462979041136e31ec4d642118422290c3c884b514791e460fc84bb1471084604887a51206290c51382110f220bdc30387b88f23141428384db07c212543c88a9502ee1e7a3c8c60709e6284a108ca27067214bc2a1875d0d921f3c3e487590bea286c10887908eb314bc3ac47cf867240cc19480f907c204543d58a1a8f4b1e94513479191261e444af47c9a222224a3dcc50b0a0a222a3d2c0431df11e7e12d89b48f230b041cb4787858e04b433485bb05550ede4498a39076e28b23b8c1151d4d1d664dc904111251d1e187835c8ae30ca43544091812215c40c58a268c7715bc8a34091812215c40c58a5a84db18ec1364745811602244df4735913e41044e246a58ea606aa048c57103160a4475d83e90a1621843a9809104aa261a048c32502ca0b4c0488ab70d4a17d485447178dd2289406e82848e2b19945494713886e40fa352c53b02be0b8c35246d5856e291a303c3290da90dfe30383df0806175c2cf837f22191c2e25a84bb11951b8e5668665151119ee73a8e1f0cf639b236ec5230c8e44622b8c2570ae2284236ac653223115c612b85711c320fa40c382e305ee1b4e43087530dd2224c5e78a328ae3095c70c83e90da612d41928b450ea61d743649111148615c450d46d3830e224a368c4b507c11ad612d88788d5712fc25d8ac08d4b148c19486a922c2446400a86470d2b00cc7af46898ea60f52343c8d7208a281226bc30f09ad198e2578aca8c9f14743a345fb9d1a3922208c0a7082104d6005800702690c161988304814f17ec05385ea8bf70e8c1d783b1199110462088cd0883b05140a991910839017e02f82a484c717ec32782628cb30bcc17c82cd05490f2e28f8649079518d61de85d712e9099e1b18f4681e3099c0788fe884bf25a412f8976833b0af40ce4211858e1bbc6e7824b042203ba318c3651c0903be07780fd003518a616d857883e30ca417882f305061a740f842db87ca1d6214bc29705b607ea239c2b708e5185e22684b10271067616089688337066c0ce871488d31134234460186ca34aa2ffc517090917e690a8f0d0c5917c6107831f217517b634686b51e0917ae7188e4f0756334a2eec32d0bf62f5a2dec20f06861e922d4c0d50009169e32182bd053d166e284919e8b33182c24f41c1838220f224cc3230a3e3b4c35385ed0bc2192424c859a8ae309842b841eb83d6377a2b8c78b0dd22c9226ec21509b90b660de832f162e091c275821705b115b619a8339122115866f485468a5302e43d844f98b2a165c57f44f1886e1c5a275c6092209137e3058bf089bb0d0c7a144d7861628121a9c353116d12662eb84988567141c15944b9811a48ca24dca430e9626e2241c091112508e62418239046e353224cc5c30c550c5e47d831710ad125e045808d10d9122628f8734890737e411a8d6285bf110c16f447386761c2a211c15d2331101607f8744835712bc0d543c382420f0a201c68f0ac10fee19c84b887d3010c3b841f7868607da14fc30d053d07ee19c81fa80ab0c9402a43cb865a17d43554337866e0ce448143c78a120c3c0d043978a160c340d04359865216743534353862e278217bc50b0a0e222216cc5f90b36184413142b38e2e1d2c2ee84df0f210a468058a2684330fa410c42278bd6052a109c03305b107d629b816f1fa507c67f1859c83df3f8c2bc41b580e2172c06d41558ea602463c58090829b0c6c1ae4133972239a2098c52f06b902d6278800081233f940a6405796a2083c0df815517ae15c426b85b8808702d402181310122015c18f833f03e904c602b804301220c7c79980b5067e3de205ac0910086015c18f915c808702d40218057012217dc0a78b2c816b010c048831f0fa217dc67380570086105c040860107f6101429b87cd0425010e1c786a1016a02440c5805700860e3c0da818f2002))) (q (q (ReplayFast.packedGroup 6 0xbe41a0828b06762d6405490d285171e2c438828b1a110b8601f82e111ca096447c42e1807e018c117810101ce09cc16882e1050a18fc838885687031d4c37482ce85c300fc47d428b8c7e1c5a139c10100c20e0446c852f05c2150c3a987570f161cc4139831909e241041eb8699115a217c31f85db1af22cd445591370b7e10e41dc42738a5e150c3a9878b08ba09bc3e9887304e6342419d863f24020b1c38b422f81ce0a2c0c78ab7045e14bc28485430ea61e2c031828b01ce27841eb863f029e408a1dbcc7b14fd0d4e82088d6851708bc297828b119a150c3a986e90d0d0d1e077827e85c322d482089de851708bc29788cd0a861d4c3c580e700c60b841a382d1063a433c466833b16b202a4145834105f2434a1a3c2d1063a14bc46685430ea61e2c18b904107ae18fc37b864111490c5e297877485c30b8482083d70c8222ba170c9d91f8a21ca141c9190dda23ba132c261219d08be031803f11b20c741688341028609fc17c826121a63de45e240e781ce08bc07c8063049b053c1428655021212cc019826481cf039c297825d04b6252c3a38946845f0d2c0d6c03f1e01068631f828481cf0d2c07341198972480c47940b9886e0aca03fc6971259018e05c82d100c601fc0fc8119076e0464031807f03f2097425d825b128d046605c82d1058e054c031807f023207e40d08a7f067606b20f5c04f215906b6556850516b2005414141a1807e02e4163811905620fec12e852f035a0684185894c823302e416880e7807e236203fc0b905a200fc031813d02a60b1c15883e10cde039c25a88d900fe097418b8a7e81cf00543a440bd8676045424a84db206501fe03f896f045e260203fc52d035a0ce481981a1022a02f2031c0b905a214f401f81950ee605140a980630212148403f84b500a2113c1c78395133501fe05c82d10a7a1acc03f815303d5018e05c82d100fe1f3c01f80b9056209bc16882c7049a123429e86b3032a05940a2813d02a631046718d8f1b4e011406a802101ce1b5c0318119188e14dc1708503237641d43d28fda85c30cec29e86b316b20a0e0618ce2849b014425a824d0a12141456d424d8a5a23642a187510ea63a343c58c7b049a29e453e91091391093619c83c70f6901fe05c82d10a7a00fc0ca8773028a04f40a982c705620b8403f824d021212d40288bc900760e3c1ca8796849b397c141407f877601fc0b2826f19c6363c6d38543008a035401087510eba039c74686c90dae09340318119188e0cec0618b5885c302e416887e4850712ec4c0424d849a25bc63d88e0849b23648368c7b017b0c2c49f40b9817a14f401f80b9049a03e486c8194849b02f429e803f0172093400a86eb032a052c5c284b30ca2192c17882f90b62498a126c0b91f1902f605e803f0a7a0654359860b049a0be41fb82f11dd9093625991830842105a05ec53d007e02e405e40ef84c23d640e080ee847f43ac2e641c182c6137205ec0150dd502e61938ef0807f061c82d824d16be428405286d9047e1e0485c813b007e165c16982eb0c7e04fc84d80b90382062c1a380bd0c9a0b82126d0a121723ec4142818b21363ec485c80b9068e0d4c2ef82eb1ef2093205ec3e10a5a14f435986d1050635bc05e8ce2850723342ce854283831a3419481c104c204941638f591ba23d5c10a81c901de0a0a0e0c52905a60ca485c8ee303820be4141435387c214b436892130a861d4c3dc86e904ba0d4c55247b98eba1b243a986e90f721f42393c5050356113439347d1928224fc88888588f9f096412e87c9897627623dcd04504b6217a3dac9d104b225e23d6c9e122122ab2113c10d1635004e1ef8012816702cc05b82268f4b14dc1ef87b48def0984140440f8a3a2d54611840f08a2167a317c6f70ea5187e0df820a8c0b12cc052430189ce3fba124c4eb064e0c0412182490c0a3cf432a911c83d707ac671459d8ea616741b042178c3e1864317821704910c0617c922906011c4e19485f32232148c328864b0b62072c31385c50c5d0b1616291588bbf195432685b08b3b1d4c374850b205a2bcc5024227844e42742594283868e057c7d0859d05050e5e0e48f9c86c31e2c46b83d710fd03d607a801a862f04546d240d187d20c5c1cb8211012201440c7897d06c203442ef83c505761bd44f691271185177e47b88530e2624aa18bc397062e177a3baca050eea21fa18bc09104221d6c18b8043031e16a218bc18f2106010c34b87530dd20c5a34bc5070f59177e10885df072e010c34b818f0f3f232429783c50dea1ba482289f28d2f0c0c0c7897d0d2e010c29783c50dea1ba412986870eeb05344fd4697808614bc1e286f50dd21a1c46786ed10fd177e1cb8211012224b402185df0606094c34b45df831e177c021830310ae23ec32fd0712082190432f45df92fa24e21cbc39707c116a649c88fb225e215a2b8cab7116e44bc4f04397872e08443ad85a90ae20fa4108825113e516a62b885a9072e177c1084273863609ca2efc1f915460aec55245a98ae208441cb90ad00860f2425d825313b10e5e04885a882ab0e5c158815485131ba43c58af305122c8a2b8c3e10eea08442ef804f0ae20c0c1f4879f0d570e3c355479f919a14bc2a182510ea621fc502901713f51e4625d89fa8bbf1dd4181804f0a5e15c42ef80671559) (ReplayFast.packedGroup 6 0x13c1a5810907c214b407c807f00c6001400a8101007e23e44238509061e039c25a91c70e0223b2084c11900c60054027807f089e131c169834b020214f429081090cc205cc4cd86550c9a16c43598bf0823300fc027853d0d7103e6027834b007e3c0a027c0051d8a013c03f80510a160594002803f01730e04430404f802a03e4181803f002a001408781f90172063c48e902b009d02e642a884f023202e2087c847031e23ba07cc0150606059400a81f9000a00fc2d4892c81c71e243c98e8d0d8e038a05ec6e90179038e0bd80bd9d1a1a2c0ad817d033605a2024c9c90166276a002c07f002a0404031800501ce012439480e310c214242838fd5096a02f454386bf08722a0a071c0e3067200140248729002a040403180e705a601fc29787510ea63a343c58c7b02fa02a43378d9704920bc45e0863f23ca096c4e840e3800a012439480150202018c073818f00fe038c07784db0a1229f40d0849481df218439440e3800a012439480150202018c073818f0ea23a341db4049802a0014084810100c6148416984c7089e05cc1c7899a800b00fc29e86b900fe435403f804900a20014430404980fe4354002852f0a8a0054271824c800b0014031807f0a5e1d443a98e8d0dd21e2c024805118f6038c07784b5240103be03f80ef01f1038e16980e281f301fc00a831d0d0e0f5c31f8997208a22a2024c7530dd2001403f804901df14243434049802a113c26387530f161ba403f81010d0e1d2c1eb863f08ee4114464400580fe0b84002804910c20142024c07f05c214bc00285430a8a005408084bf13d210dc89989f2800b018c169807f0a5e1d44746800500a20124071c261068606f43608f59054a46ac00d810d042a038c0bc404998f6274a002c07f00c609bc00a822f140a11744e987530dd21d44746852f067605ec0be87e110fe0124087800481cf0c9c1698f8c816712d405e407f802a194c03182d32169013e2788916802b00fc00a804f016603e4193806305a63e3408d803f01660054027807f00c60c9c07c82d31f1a0cd412d91d080ff005401f806300fe0b143ce407f81661a3403180ef00fe1ca4296803f002a24bc02785430eba1b2448980e711f503be169832704c21b040e08f5921ba006a03fc0b300c6013c00a803f045e03bc03f811b84b623b2077c1cd05a603e40a5832702e61aa4389809902a2188430f407f91f6039c390871900fd039e1858cdc809f0054059803f031e247a020ca7f067604542008aac802b02cc00a872900c6010428485050f3641d416284b5017a2a3436085988083013c12d80b300c6063c00a87290a5e47cc2a187511d1a1cf463d82d314fe039c5564015809e096c031801501660b0c0c780410166063c29e86b309be4702020c52f0a861d4c3c587ad156d00560598063031e03bc0f5818f14fe063c16981cd01f2005425691c105ba172c038804102ae0f6408681ac802b0cec16980f920662d6408680a909d60bec293860b0aee00540f88213042e180a027c04f044e14bc139404f8166018c027872903e6046c0e585050a0e27ac162c43f0e25072e19c9035206602a40868115058a274a027c1cb0a0a141c02789ea839702cc3c8822701de018c81a80a909d60bec4e982f90be61c4c2e7861903950be64f980b300c61e441139035015213ac17d872d05f10bee29390030bc20d6217cc0b301f201043c88227067240cc086806305a6055c03889fb13d20adc31842c3831e2aaa0b9c1cd01f20c9c83a852502e6024c04c812b05850b760a583c301320b0e034815684e727ec50284d706b9089e059811b831e2782059c03f04e623ec139811b044e0b7405941f3896a0fe208dc273044e21fc297850b0a861d7436487530dd21d4474682dd0652046c4f08e871d120094249810d01ba0ac40f989d2823714bc28585430ea61ba43a88e8d05ba12344f090351d0e3a248e1849300920354013807702361b7c3f0869a84e709cc113803f04b60b0a077c329058e1a340778f8c85870b7448f427384e6096c11382dd116d09ce209827283e709841a181f31a860e5c1524273844e0b743e08622845f0d0c1614227845e089c139852f208223342a1875311ae0d8432088ce858706f450e4273862e089e01f8857007e089c0fbc8cd11ea07dc3c986c7059d089e32f893883ef211c7e288f881cf09840fb822716dd02ce3e48413097621e2031c06301ce1a341948273058603e40a7827f05e20be4869821301650b0e0738329007e0b0c780427384c20b1c1a34265896a0e3c028424d82ea1f120d6c4311d4d039e03182650202093407341a1896a1ca2073c2650202039c29e81a104e614bc0d6831d05a20a1413f863f05fa12d402882fb02ea0e3c21487bf207d0bee28484f107ae41c43c987190a8a10e40ba838f117109ce0d082650202039c01f8f0105a20a1431f84b5097e01441c785728343099408080e704e606b418e82d1034209fc17d84b500a20e541c784bf05c2278c4f3887513960d4419d8f1485c31424285887c84e7039c01f84b5097e01441c788f084cb039c117c6ab05c90686168831d04ca018a073c063045e0404126822f01ce018c01f827305c214bc0d0835314090a2e0ba8050834314bc08082d10a12150c3a9878b051606841eb428b8a5e14242a1875302020c74168827f04c2)) (q (ReplayFast.packedGroup 6 0x25f43578323109a22e407d811f811a43640a98d3e8213010428280490d5e25f40528109087215840a584390a0a14bc29f87530ac2001445088c90c8a023408f414ba4061804427410992fa1abc27c838481271414072809281f7221c0c086ca81b748fc06d40ef81de088c67240efa03a376a051ce051c3611946c040938a5e18bc2a1404181de27840d08005008203ec08484ad012614bc0b48507011a10dc2a287530e6612d40bc83e0812704240d0804101f603bc0498049122e023421b84b5097e0acc1f08915123a122434680a3029504260d0804101f600140b48507011a10dc2a387530e66042426381798cc22f24088836307ea0f6c211410982d2141c0bc82bb086e0234159804101de024c0d0800507c202cc0be810914b105f653f8a27025203ec0a582cd037a0b647b9820282f30124077891e808303bc3e08169000a01240778093215a0104815838f0a861d4c5568437011a296c32284e106ca2a6a08fc36509c101060778093215a01240b48005023e247c15d8041144e1e0c094c259130d047e856811f0a861d4c38783e115362ab40948a5a82d303bc0498aa48253191470e411f8a5a14bc48d404180822ac2077c11f01de14bc283812902d24152094c25b02f1047e12d809313e503be12d811e815314b425a854c812702a44f081a102ba03bc1ca8005009202a4815809302522aac3e0854281df00140d080a9012604a41f081b902fa1afc54c850901dd05f600280a9012604a41f08aab10c104a63a9878b14b6404c55b4099887e1312049c049034202a4815809300ce2ab435f83cf1535024e02481a1015205f481587511d1a0f140ae8a2701260e5400281a1015201240be902b0ea23a341e28a2701260cbc88c85f30a4a05741ef843f03e217541bb8dac8127429c1f080b314fe066c07d80f10296026404982590252261c16684ef0a55066e1f084b5065e446431f85f30a4a2ab4133872682fb012448f80a98342096c054819b0d7e0f3c4f440a984b6012447d852f04e6096c0cd804911f60ce429781a102ba0cbc0f9871b1d1a05f405486dd0a6e0f840d589fa83e714bc3dd800500ce27020f8c3df03e9066e12d80490eba1b2447d825b0672066a0f5d0630355072e1bf84c51489070619e8a26835b10fc88a41a180923c020cdc88502f1047e02488fa81e3047c0784119956e2a6c08c8ab0830712fc52e417b91d6241c897890a81bf037c397404f82c6013a0bac175158505e600289c682d30ce40b4416f81ca29420b4c75d0d92221208dc04910ad013e28e850107c6193a024c18b00920f8484d804f13c2095c4dc404f8236057c027804907c214e40938f810b6e0e6c0b4909b030e05bc82286f10f2a05e42b88257093505e612d8aa482df094c4494169889e131c3ea816e82370124027815f072a1cfa024c1870091042629690f1156d012608480490236056e21b89f282370124084843704b63af2024c11b0092042429681398a1600144f989c70d9a151208dc87f009314b481f818b00910426027811b02b605a42188439031605e409c85f3021227a20bcc6fd13aa428412b89b08273057c09c89e682e7281437e89e882d3062c0ad850b0a5a15143ae86c9023600144e3848d13c2444412e8257110a274c4a689b90666049458981bd00fe196431c866b0c1209120adc87f0237062c296811b21f210e4027825b02be22ac09cc53b08061adc084411b8a5a40fc024411985121a22084c4d30b05013e0c3804e81f34534374875309760a5409c40b9a0c621f2027c04f031602e40848aac8173426c05c804f01f2062c4ec904923e64102084c9fb04a228e207cc04f04b627ea05cc04f0172062c45740b98d6a013e02780b901f2062c14840f9a136001407c86e90ea606ac39f40b99df2013c1a580b9000a06ac3a986e901f345345b189c68173426c1f0407f859a407a027c18b10fe012612d88b6807f00ec848400584de0014048804900fe09bc00280d1012200fc0248759017100fe024826f000a024403f804f0a0e142c01f804904de00140488607109d013e1378049000a0244027807f831e23fa027c26f000a034425a826f000a024402480d10a5a0e042a1404984de001406884b5009e01241378005030603e4284825304ae277a027c26f000a034425a804e80c71bcc839404f84de063c0248005030603e412982e0809309bc002818304a600fc027826f09e60014068848d0306095c024404fa10600fe137800501a214b4048807f00c600fc474804e807f09bc002809101a214b401f807f00c6063c42888470dda2152031c06300fe09bc00280d1091a060c08482e501f1042612b8aaa80c709bc03f834b00c60b0c466407f821201fc1378005012223fa084c26f000a024403f803f1d8501fe03f826f000a034424686d104de00140c1825301f2141403f826f000a060c12b89d881f309bc00283c90305039e08a88a880ff063c03f897d242501fe1378063800a060c068803f031e123438583c8809f0a0c48e403f82ca09bc00280d10a5a1234048804f007e24bc820826f000a02440fb403f84de0014068803f0305013e285816504de0014068848d0122018c137800501a212340c1804f04de00140c1816512fa1d6c3cf4063925e0e045a2404f8a161b441e4403f8a16005625a83c8800b001412d804e800b) (ReplayFast.packedGroup 6 0x61c00ac015120602a4049801510ae005402083e90a121a4c25a82c910c203440a6890c815301041f48093002a215c49c80a9125a25f40d040a98bea142c296843704ae022c2a2891f0ea642243578aff0dd224cc31f816d095e1384486836505be249a049c165002a095c7624015812601041f4801504220b24521401580820fa40498015030a3a343a881b90eb60104054850910c102a65698ac70bee004a049c015012602a40589089008102c64498413144d02a60208093002a0fa484481851d1a1d4412b88b7096a2d12049c015012601040c0818f07d203ec1088a33144e141c04ec3090151024e0c28e8d0e361d6c00a80410302063c79d8a670f762a9200ac015012602740aa8892813b005404988cd0792027446683c9030a1bd437488cf208a27ec0219030813b12bc0bd4093802a066c0be80512376024c1088a4303d628e2049c75b0cc60f2200ac53d002a25f40ca809d002b04c402083e9002a084405880931471005602083e924260052098c17d0a5e1e6c81885430eba1b241e481308343095c48f4131842204c40c78a26812712bc049419ba3b201020c1c6e90d49060684f8040813b0274020417d808601020a5c509029505ee1f48040829b05343a94179810a18da0b4c1ad0c8d04ae0b488d281db04ac076801a82eb0ba41c941738cca29fa0b4c6651151056e00988be82ab084451c9179148502f605e871c829714b414c40d1921a052c29680d0829b0b447e8414b923e24e4486833702a904c619b8884823f0b1c02a404f809e193a08dc43f06fd043e286846882133be414840498a760122053c4ad014d03ee19c81c081f30c8c86c40e182c216f206dc2111419034613780d081b30364136406d806e0f043af846f00a616bc2cb8cc70711019e19690ba80af0cac02b404982be0e32022c437207a0d42020c067008201140c7804911f614bc098404580da038406d804500ce27a421d817281c301141d0802301c201b414540e181b60104022806707aa1d4c4be82891409036e0338041031e0d2c0248005021e21bc297806d05c221f4164901310f61e4c38c8543097e0e3c43a406d92fa0102033c0670a5e01b407080db04ca4102070c067008203e4070818f0a5e13c446440e1808a01b422380f90632134c28484330f261c64349886101c103e6020818f11ae036e0368041008a1abc2218498816323243ad889280db019c2978045000a01b40589045207e410437884370f2a036c56380f91d4a060a07cc023096a05d206dc045016201b4033852f008240fc82090450dce3a340c2843706461abc4be851f0d4e3b4c51486490b4612d48ae825907322652058c0670a5e1be4036c0670a5e0104022818f000a01b434980b1113213c445c82c901c102c6036850900ce14bc020818f000a03e43a9878b0e4a2282036c0670082063c024806d117a0c8c357897d014a22e428380fb0296457412c913880db01040c7806d11ae010416a804506461abc28f86a71da619242d185c50b760812036c041031e036c020818f000a01b412c885c80db10e4022851f00820c8c35786a70c7e063c4be80a500ce12fc2a380b10ea21d5474686c5030a01b442d40db84b221a205cd2610001019e03380b901b601040c780490eb2042408d87250f261b1c822411b8172012449c41098082063c08d40db808201140c78049000a2124485817b087e1bf205cc04500ce010419186af0a3e1a9c76986490b4602e42dd81b4817301040c7804912fa480c05280670d5e05a468881a511cd019e0248927000a0124020818f121a12fc05c80db0eb2019c49c40db80820b54022818f00920c8c357897d0a3e0d6c052920308723b4c69f8d3702a2187406d40b9897e00140248041031e243408487590171019e39280670f250426020818f00921abc4be80a5240610e468881a5108a0eec81f40678082063c02487590d8e1c6403380f988721512070c30300a102e6486893911ce190c39285bf057e3eda033c4d9059d011602289fb008a0104070811f031e14bc002810900ce03e405c411f8082063c020897d01c2141402280a509760534058811e829b010405883c9042104e621b903c826321fc0ad8138823f14bc28285430ea61ba48a683c910d9042629789c5029a21ba049c31301250386020818f0092011400288eb01f2211a036c2bf23a90116020818f008a01040248005126601b446790450de21e545368ea515b501b64be852f119e40fc21b8aca808b01040c7804500da0c440708b9d0f261b1c822813102350386022806d01f2235a036c049000a01b418c813110921904838406d800a242c29784bb0e690116020818f00da011425d811f062201044be80a50d5e141404983c90162222424b810881631abc19190d902a6053c058404580da047c020897d014a1abc1d085050092480c5a78b530976191469f84cd01f2213c3cc8853028e054c09f81510a5a11343938cfd1a46341463a8f9106d2038415f804507ba1aea08fc04112fa029435783230a0a012400281690a5e12ec82083c91136047c1084169814a001490189070213110c21b8d3680db01040c784bb009200140848169200e01b4297904106ba22f20b4c1090a0a10e42b0811b0a5e05a423e88d682d300143768734821314140208049021225f4052814b2082158429787d88297)))) (q (q (q (ReplayFast.packedGroup 6 0x712091c21304b606e2087c123021d0236167808d0361072604e80ae838f0724143819b057e147417881c6832b040c0ca42bf813a0afa178c31b013a184c8aa81c085db15a472841858d26015a059c51907be02ca046c08d01120612174c5ad204d0b96786925685c30b743b442df8b4a122a16ec4fd007a2bea16cc5170831093e2e2824e85a3036c12b81c0859f022c046887e8207063408182c485931af40fa42c583160342081d09b02050b0e8b787c6857f07040cd81f722f2072215dcf11194a0e1a159c66512f50a9e7038e1307de3472152c2c7171903de321830f0e7607ec07b871c853305cc5584297a42a08aa14ac43d0a321c7c57742918bca3712145c5191e8d0a26224862c849b00a417f82ed0006176c59441ab85fa09fa092c25504b201042f880f281ef13647f340eda29206aa057c0f703290016002809d04990016068809d01ee0014158819501da0d0c0de81251626456432c8269015e40143a085b0850f027409c42838b22165431642738cde1acc0488daa84db0f4c794419d844a0a1a002c0050339097e002825e84cf00143814265800a29a2131c005073909460029168849b00148c44249800a256a117c005147d089e00284c08447001450c4217800a229a10ac0051491084e0028a7a842300145484205800a24c20fcc005151507de0028aa883eb001451b41f3800a2b620f8c00513f907ae0028adc8393001455941c7800a2a820e2c005138507060028a56837300144e741b5800a28020d8c00513dd06ae00289dc834b00144fb41a3800a25a20d0c005134d066e00288b2830b00144624183800a26a20c0c005133905fe002886682fb0014447417b800a28ea0bbc00515a105b60028ae082cb0014562415f899e121a083c65b020d057603c916e82b7003c1f3838282ab3c4401e8540829b1a3c34885788297052c42c808d10c5052e0448c148293001449b40bd800a2352012c3390a2a0c3401281fb017a1c6a099c71b004904c609881328273064407b413382662e44710867d1cf104c631f874f172239ac3418e22824700144a440a78822029c09185eb074e38ea091c3b321e903de02180f6821f00147d389dc81db095c15e80da812f071406380cf18fd010e0c7804280af015c4cf864312cd015e320864512d5010e0c8800502461acc087820f00261ca40a481a30086182c8c487a314d2196c71582d7012e15dc07682f100ae0912091c45f021d046612b80d0821f0344081c005210d004e00981910139004e0c8801281c318e4304866a816714d42804013802602cc0c3818f000a292448481150a62199452b9189052d02ce0028013031e295c002801301c23a4a009c18f002602cc0d180f781a2096c079c005140502ce0598643000a03440598315030e420415e8ff50a222b42070c043002503460028ab4816f06f48ad40b3800a02cc8528ab481670014009845f15c102c62588af71e56043a054c00514e902760028102812714341834091800a44f2009c191002601060028a408027095c00940158d5a429a009c0050322063c55a40058026005400290cd002a001400981230151005604e8013008217c400a809114ee024c058409d802a004c020809114b6104c866890c802b024400a88a081230244049c4b502f502460488093016605ec5a287511d1a010405b80b1152631ec04e40b7816605ec5a2875d0d920b2455b8779152502ce0bd852d002a22a446b85090a861d443ae8e8d0d9231ec3bc8ec48163004c1f4831f075a2d12049c09300260244020817b063e02c42858313168a1d4c3748eaf0ed602140098711002a17dc2ba40b182f6005416488d68123024400980410a1605ec5a287530dd21dac042855e8123024400a817b01661d443ae80b11d1a1b24454877918f622dc0c58856816705ec2968041002a150c0dc80f30bfa056a058c0b100820054009825d10d617748c383cb0b6102c60208015211222da048c091016205ec06882c915b502c600a88cf11ae07ac0bd40a9802a3c0204ec18b1271024e00a80130a7a4262024c3df1f95011631f86f6802b00540098041030e05ec022892d030205dc0bf8933121a07ac49c4045802a05ec29680130082061c1078507086e15143a9878b031e247c04889390b36176c02286ef121901160a5817a802b004c02081a3008a141c020817b00261e843cd8263002a02cc5444015802a0102022c0130082083c0bd80450122010c0248093022a3a9c21b86a104ba299c3de899881272a4c526830f0ede1a642ed86ee80930114024817a80870cac0ae80428123004c22f804080930ce404e404580820cac0ae8013008a010e3058042808b05ec0c78aa514fe10dc3b84043841e0d0c3618eb5039216e411440158292149c107832b02ba0d0c07086c3054e03dc2d881c7016e174a009c17b016214b404880490126005429d804302be290c44980410a1201140098a3281230054049804105c6010c17b86d3144d01260bd8093008600540488a3901a2224a009c43f0bee046c00981b12216008c0244043802a062c12b8015012204c402083e903d6010c0548693012622dc55685f700260462098c0a904ae00540c58041002a0b8c55b40a984ae02a2068c183229902a604980a88163062c00a40a980820fa429680150122062c45b9245154a142c09c876a8127) (ReplayFast.packedGroup 6 0x7f4069401f821e007c0a8809302a2043c26585530aaa1a0404040938996054c13d4065864a053200fc065003e054c0a3828480cb043c0c884cb09a2007c0a884ad00860384049806502a6330c0f48ca6812725b407083e10232397c7ec89a106ae21140498868823326041ab885e81c3038408c812302f219144c041799fb2397a091c96304b63f6449e411981c2097412c81190c8a3f644dd411984b209747ec89d8803f007c087c0430391007e0a8804309a206442a9855502a604fc0a3801f021e046432e91db1fb215542a98179014a460a08ccf710ef5043e4d783491fb2196c8ed83251ee218b40cf85b905d608b4792401f8996134400f810f064a3e32087c65d1f3a1df4155401f935e0d0c00f865d0cb63dc47ce862d055209a42d1401f8686350c00f898281c3015c12e87b2816f14d46e28f0880ff02dc03f80e116dd03b6120825704ba2562021c18d008601040c581188087063404e81390316043c8cb8043219a048c0d880ed04b60cd42d3887e81db03b40cd410f8316433408742ef92e6097453c427d8a2e3b3c82882ef04fa130a177c44b05dd0bc61188cbc85df132406d420591c6081412e8918840b064c10242e38c7e2bec02b42df8a2e3faa164ce45046239a2120c7db144102d612080b502d208c46f881d71b910b161d085c0844f0e8411342bf87420dc2089c3ab02250a761d4811280cb01940894297886a044a148c4bd02250a261d38112850f0e94089427986ce044a139c3b1022509b625b811284c70ed4089425f8766044a0b4c3af0225013e263804e81ef0af407b40998c16026200ac01502d109567d58296829b0b1c37b402b829a00aa128c04b05bd05e60bc809c83570bbc0d5424b8b2209b201ec03d07120e2c238829c81c714540714249861e3a8c1a788890e3a144483e41179b0e045c67c42318746044a090c1a522f221fa027c44f00ba3dfc090804e84470e6c30682190175085e0b080b2842b128c2538408842710b48374211818e31e20bfc17f23fd032e64880cd18c9023663680cb249e02340898191097a0222065c0cb0aaa460a065cc6d011b027409c808c818b44ec06280cb19d507ce64880c718ed07c60f8894504b625fa0f8c25904ba275a053c0a707b2044a0f5c3f1212d077628d809c838f19043218a6c837b17bc2cf814d233506a669080cd1c2d05fe06780c91a31031606280c118d105e619486ad0d5105ae1538d1707da34620b2c365022705fc0898a9a826712c428a831b0c823f1c226878f0f261ce4363846702d60d8c1e8411f8a661ab42658b3082271f0c12d89e903520594493811302f23f6445f8a610672169c563411382ca044c0d4892702ca008c08f8a8502663f645634133867204cc0b29111056e1c748e782311581067e2fb828882d33f6422485f309da1ab40cf851b0a6a05a20d6c43d052a1d841488b6a835306340b241a3835239ec0d18e82835306a4339867f1ce906a673e86751cd9068e33c8e72826705940c68ac302fe2a6c4938179117e04cc2398a84826705fc54d8257145a05fc54d8ac3124e05e445f825d13220b3409982bd14c209840de90f716dd04ce54d833904ae28b40d18e8d0265068e621915f1c9105fe0c9816482f306440b2403f870a0e2c01f8b3082ef139c5de41498a660db2072c0e50e89049e65a848f1929022616788c1011227aa092c1a302fe0d5c0c0411787e60fc46c14113832222fa06cc0d9060903a61c485b5070d03460ee81a9044a1bfc3b6850e816f0d0c05b40638a3a05342bc859f1e0a1522010c02100c604940b64063831e02f404e80a900c63a943c986c7082a2bcc0bc817680c7008412a80408043060c04e818f004202a405e806302ee105437887950d5e3a940b64063831e062c0d68021031e027405e80a906260344020818b02920c7c074811301e2045c0b68515024e092c8768faf0bb60e5434c80630e6d049e125842a822f1abc01041138042063c04e86af04c503a62fb917081a30b541078091162e1b040de91a90ba102460c781b88043063c18f833f037100160d68005042e062c04e8215042609442d38042800b027402180050c8602a2002c1b900861a4c359809d000a06b40e381f108ba049c1f0866f012238b409e8145029e054c16b82731b2a33a473a81d5022e044c01084b70dc21b3c77980e90a2a0d5406841278a72049c0f541f18d26027413141eb9f02113c135841d1eba38aa0e3c6930a060d540e341b9831606b605e814904220274054906b0d7a07ac0f980431d4a1e4c363830306a205da0c3c323067d041e8a68eb10a25036e3569042815f15a42e64067825a199c1348f81020d010e0b680af013a061c19685f5008606b435790890be22bfc033863f05e60d6c15881b901b609540d1825f04f2060206dc2230592036a0dcc17f04aa05f20d6c16d015e061c22f8248830f03cc12c81828273063c09c40af82da02bc0dc90a1030e17cc29182e30a76040c8b08483035a40bc2f28dc5193e419a0dcc16d015e25f40e440af850e06e416982d5015d05ee0bd825303e106e60b682870392063c162808d014a027407c86af1a460afc12981b9056a0712162c16d050e11ec0e442bf84460ad406d41b382a206ca143c18b02060f8400982c5017a062c128800503da05da0e0c44700e2458a0d8c1c104b6)) (q (ReplayFast.packedGroup 6 0xbc00b800d029e375c01c80c71ad500e60a7801f1aa900be0108015071e0f8401780390882012c0a781a900c203346eb86851a8101866eb86851cb5012e6398cd9019234d201cc021002a0e3c1f08441003e00e4063802f1ca900e600a838f07c200bc01080150882007c6b68e55002e033469e402f856609740b94017802e006603c80210322005400c809f0a3217dc2418fb904250066010801f175211040c8809b0b0a186c14a401780420054220838f07c2064400f804302ba3d2c02d8f79007600e416b8017005e0acc02580cf1c6e368472a80191b15012e00f8c9919c2324c666801988c20062017c3e104ba11ac6508299019e049c0eb8ca88033010c0408014802f00647a5823b014a161400b8f1d0c361bba00ccf79005d002e0108431001a006400580151ef200bc11680790a2e133c7e18141002e14d41c8842d084e012c0af85ff06f6467422883bc809718cc02581590921012e2e3861b228a0d141de8604805f133c1ba8391014e101c20785c70a6a0f7c2018062803310c40bf80cf019a3de463381df005d002e21880cd019e0064005817f0042146400f8c6f17521d8430d868518e1002e010801508620034021801f0322002c03c804b00b202ea005cf5f01ae1794005855d02ad012e00c8519086200542fb8483077e1dfa00cc0c70862007c01081910096018400c815d00fe1ec40764019802a10c40258061003e010c0668d1b0276050c67f8cf7003202061778933022a0e3c1f0401988c2118c68b80191a3d01fe6a981431a8e11842318d4f0032355a030c0210322007c0218015001a05fc02dd17d047601e42ae82c2809700bc12e82b914fd00be4c382b712f5009e1cc81bc801b0034010801f002a009c063869f00b6170c046809705ae09bc0a281f3027a01840218f79077e01fc6628199046a012c04086d71de61b6c230802f1f2e1c8c3a1872b044e0afc055855b037619942c3820519b209f466b408d8d0619f466b870719b1020600f869f004e04f40a282d700c20a6c0f9405b818e009c0e18f7900fe078c2d081b70e461d8c162858100010036006801f0d3d003602d8027190e00343428096801b003402dc05b004e3de403f80810c2a322c123823712bd0036158805b004e05c46438f7900fe1684021801f004200540c8813d028a029c03082d7001a1ab40468c890afa0b143b187230b123234056c38f0cdd02362ed861100a2322c123823712a6236c4ae80fb04910036315862d02ee0a0c1a6800d0c9a17fa02dcf7900b501fe63e80c7195d01861088c96804f00843d880610186009a030c0610aaa0202028c40d0159009e030869f019e02040138d610cfe19e46b281891acd009e7df86151a9a08e40f0895e802b00540208021004e014403f829700a616b473f8eeb03e2047405783bc80ff01440a7802701220054010804103223ee40298dd70b5a403c77585cd017a163c2c6811d1a0e02e4070887f1a663624072808880a3009c04880150042007c028924f00fe05c47dc86810b5a02f42e68eeb023a023203fc0c902263ee46924051819e033463782311f7231aa013c091002a007c7bc805102e210b4013807f019e31bc0b48c7080ff34b463682631a5d009e020801f019a03246688caf03c6335466981990d0a05fc09e814505ae325c065826f009a035401385630e123bcc151869a80a33de404880150042064400f8043029e014c039878d006e02fc028807f019a3574351829d1ac101460298073006e439c2168eeb0152052c0288297133102fe06380bf00a102a610787cb048902462228020802b008422280150042064402180a9200202947a5803b0122007c0538f7708f2008400f8015032202a40488f4b0076029c2c68806815300540488021003e1464054803b090610f45d480ad8c36029a054c0150042007c02180590a32024403c8f53003610f401187a5042e11642298681073e029c2b3835e812300cc8424015802a00cc7d14015804201040c8801f0086024406380c3088a2c0c5828015047602a40538cc50f62236c0568ec70b5a02f40768165143e09744ab40bd9ee213f2054c23b00763eac05080b700fa0b6200ac0c3018e111458185350a323f6c323902f175200547bc88db19ae046c30a80ad01da078c320895c8123008400f8091019e11146af811304c635747dc8d608123008400f8c85088a320c118816919023ee4643407f99da33c414e8cf280a33494697829d1a5901060c98021821e024404e810f0042063c0a380bd023205b483880f2803f007c002c4d5099a004c05e801f09aa0274054801f09aa134c2668013000a0f8402180510082097430b818112661e0c83581f880a30274168804104ae05f430b81f48083066c30b81f6800b007c266801309a61354010800502f60274020825300fd0016028801f099a004c26a809d0042134c002807f834a01fc43f4051803e1354266802100a2099c16a80f8800b096400f84cd0026135404e84d3095a00143c1814703420614092407f8c2e071200fc07f098e034c04e801f0042048c165818f028e099409f812120e202f209fc1b504a604fc11741478d5e061a09fc0f902d9048609081c48247034c048801e80ff054c00f80d3027e0084079801304a601040dc825900fe060a08cc0a90c8605b2069c193003d004e00987288127) (ReplayFast.packedGroup 6 0x2d4084862b0c16374c3838f4f050a015a05ac12f0276032c06d80cf016a07442c9863d0cad02d62ed8003013e0e64097813b0196005402980230266050c06d802701a604c4252866d07ce1edc00d907700d6434405a811c81a7034c1648169050e3902099c12f0276176c2ca80031f0600ae8a885b7005504be0658027025e0e3c3bb8133010204e4063844f004604fe2b281708273032c90a8ff31962008c10a4133819e186c07c80eb0bf1025e04b813305120bc2099ccb904e63812097c0cb014e186c1c7805a80df196c3d9808c804f0e3c09e8145029e032c00a812f0102029c06d80cf004e031c8a8844f01de3a842bd85b70c9a01bc7824027814e020406792151df60ff4013412f8196053c067861b0c1e03e407582e500b504a6052807b0ddd049e2db91db026100a64c08aa70572005453c402180520082092c28b0041048e16f802082433cdc01040b7816e008208fc141004103860708020823b0b8c010411b8266008208cc1ad0041045608f8020807f00fc01040e981d2008206dc0db0041043e17080208213052401040b38166008207ec277004103ee202802081f309d401040f3851e0082078c4fd004103be57d802081db2dac01040eb96620082072cba90041035e5778020819f14cc01040cb89960082064c5350041031e28b802081871ab401040bd8d620082057c43d004102b62ac80208157155c010409f8aa2008203fc54b004101e628c802080c30a4454e405f8aaa0082025ceeb0041012676380071e1500a628d8764802b00842228079000e04b401080290092053c0358143006e00cc775804b00c21ab400a8261050a1eac173832500be3e1c3bf40679c7634e404f8e66802b012403c806b006600840c9853700ce005411583990b710186025807900920084019806b0326186c1158014809701e40248037004200cc0a1806b029e00a40c9809d099614dc09685590292146c025866900c217342c6807f244a3bac1a1860b1d6a196c06180ab015a39346a2809f1bc502b614881c715b501fe78f81ce80c3015c3bd81ce80af196c06581e500ad012603c80290042064c2658537025a01245d485590292146c0258061015a3d6c65882cd0542032c0f38056809300a401084cb0a6e1544011807f015e020405380490a0248542128626815f00842658537025a01fc25586670046154403c80070052064c30a861b0d5a093416d81af0092159412782e5015e0384163912d241d02be057869e80ff01e40038009005200840c984cb020613dc22a807f0c2a186c5f482230732128405d8579049e1ebc2c7859101c2023604680af019e337a03fc4f7004201e400380090052064c04e84cb020604b4053807f094232c405e8be90176029c35680c71f260952063c34309f6008c198823d20be0aba05ec0a700760286216817080f30e6c06382c7025a01e401084cb0142115c00d817708aa02f403f814301921eaa03fc2c704c200842658177025a01fc2508175081501e601084cb018e1e1c16382610142115c00d80290a6e04b4039815700f2029c11f80c9894205d203cc2c702aa3a1415d80790ce22dac7ed8784818f008426580a102ee1ab4050845700360084265817708aa13dc0c980c70c2a2fa424f80bd0c3601e491240c78052028422b801b0042132c0638541012a12840c9865b002a0b3409840c7805202841c38021099600a425080a7029e196c09840a18736031c050816302c2006a063c021099614dc09684ab0cce00a40c98ba90ab20e1c0568143018e0322069ce591c6a0a7472940c9825e0322065ce7b1ce605a473240c98732166431685b90211031e01084cb03262ea429b855900520e1c0568143025e04b41cd80730956199c1cc85c90b320ef408440c38cb6390c7398d3f1b1e119404440ad80c2029a050c021099614dc09684ab0cce0e641cd8029032602742a88023009212941c383e507ce15e400d80a1039a04bc0a1807f0b1e1634127811d017e03840574029804203c41cd80230052006c0b183e705b100a60108029004602b48a986690a2e04b4265844f0a6e03fc16e80351e6e03ac0ab85ed059a39bc0404029a2a60084265844f0736145c20d8023094a058c2d58f37168200a2057c0af011902fe0778d3b13e502f630a861b0432093a057c2730462332a040c081015e307c1318b02815f09cc0b48b0a8103020458340ad8096132c2998101089e1214152806d1e6d02760c8809d027102ae73082311c95027e1f9822513e5025e7018e0f022632ea046c08d1c6900c60188372811b335c0898e528103306c12f8c3480ff155c0534063854e07ac0b5406180c23c3402d40618a2e14840ca405b80b6390c72b828919c5016e02d8e3904e6333a02dc2310226336a028c2e71f19012e04e851709ce04b427284cb095607742a78519058e0aec02580a7035e055c0c981cd01fa0b1c130859905020c94084404b813a153c2a881dd0a2e132c09684e709ca12ac28c82c704c2050c13f8325050a06bc7c3862c80731a54028402f8186031c66c40199e0a47e200bce0f019a346a00ac00d02522784006c25b04ba2532005c00b015a0052005c021002a005c00584410019002e01080150882005c0c8801f008604ec09e8f790016076c1c783e10566012c00c805a801b04ec0064017804200541c78441003e))) (q (q (ReplayFast.packedGroup 6 0x1a0c34f405f819e087c255822302090176065839b049a008c0168017013a12a425291eb07ce05c434f8085014a0b0c148805d0d06024c23a888a807f024401f40318dc604ac018817280af09843be84f51305013e03c84828023035c059803b071615a42b3801108b500f6064803c806b00d46f68113195d00d61188273195900767368e43050e395a003c62b0003007400380010c36027c055805f0046020405392150eee11bc09f401d8156005a003c77d00021a7430d807f013e02ac02f85db0046014c3eb839f1b8a074c8ed863b0006001c7b4801d029e32da00ed1df2109001e280803502420f9c07a40018c3602ac02f80070ace1654053805300020e7a004cd27050e34e2003c6110186186c04f80ab00be0024003801d0ef9002602f80ab013e186c0618611000e1f5c01680ab00be014c061809f073e0ba40048f690902053c0934009801202a4019809d1e95002602182f521cd001e05392151b661ddc7d9810f0012001c7b4877d073e0ba40548043017500c61fd81ec805b00b4018804d806e014c1e0807280630244000c0cb002e000404e8031024a45bc0144031805a0e3c0074029845602fa00ec02d1ef20e3c00a4001805a04ec0a7814300a60e3c00a80731ef2007401980010052345c6be8d9b1b76379406a8197009a00c46a780770d361c240278e09083e0304701404f83ae0942018c02d071e0004014814f0276366c00a8f791bca123402181431afa00c41498e0b17c22f7c8f5809f1c1900c60268dbb032e035402980730066345c00e836f0dbe1b9434d870d00ee353c873842d046638242d281ba805301040a1802d019602d41c78015091a0a4401482c1056e25ca000c031071e08c4029802d00e600cc00a8f790196050c05a813b013a012c04880170002013c6bb8d7b022e0a340ec8970809f08c42308271009e344c0ce8df6809f07644c9897310ca022c1468d0080630e3c1188053005a01cc01980151ef2032c0a180b50276053c04e804b0122005c0008de71a32018c6bf8d9d1c26065c2c5804d08c2089446080311692021c06f400f8012003c039402d805a01c400a806900d6053c0a1809d008601040678115015e00fc00b8023009e0e2c2d7875f04d60a140d984570602006c03d809501b2092c3bf8348809f005c092802d8122032c0a1807100d603a405a8015029e02740218041005a013c02b802b1c2206246b54057816a01847078d8500ae2a740b788ac80c302d4030856d01b60172027c0cb028601c403580e9016a00b400a814f013a010c02080db009e018411881690ada019c02ec29100b9019e00b80cb016a00ac6e780a51a520a44044404f819601c406d814300d603a405a802d002e0054034813b029e02740218041009e07340158dcf003602943bf8c9f05d6020c2168067050e349c6f78dc71c7a034471f406780ce3762027c65b009e1ecc2b680570146017656488c10b4e298a02bc2bd0da9013e0698e1b1b1a368c0ff8ddd1bfa09c41468a46807f0104013402d80e20fac023806b03aa005c04e80cb052e00fc10081ff045a00040cb802d04f20594027821d217a2c9c115876722fa45bc0ae807b00fa04a437d80750452090c085832d00ae35446bf813b011e367202bc0571abe37cc6c28271046a282202bc67d0d06196c7328e63013e1292027c071013a005c0ea806b07d6011c14b803f040200b40b28015014a02e403189cd00820adc4ec402d87d6380c0168d2504560b3a016ce33000208840cb917d22de057409480751aba042c6c1802d034e04ec37d808f1b3d00fe038803f002a0bd43058dd2807f005c313402b8056009c00b80cb009e00fc7869247013e00ec382404f809e16b401585cd002a005c02b86ef1762083c64f4057802e16b401585cd013a073400a804f05a6080c64f81bf024a02949078676809f16b401585cd05a6032c06d81cd004e033c0358069049a006c1f3814302760a140d786570f4e18ca015c5c90b1e16b400a80cb04d600ac0a2813d23ee48440848615093a13fc4d7402b802a17247bc858f157a406c68385c9019604dc084861508da09144d74027802e032c07c80db004e1854015805701de013c3268591089e031c06785ad0c51013e02b80ef004e032c06d802b018e113c067857b022201740d9804f049a3e942b2803b02e1015e01380cb01b600ac07f83031f4900ae06580cf016a03c409b810109863dfa013c0cb004e02d40a180a6804f009c06580db0b2e02b402b813b00a616bc01540ad8196033c09e8f7f0b6e1c1c1638f5a80af009c23f8597002e015c32682eb0732175c0f74057889e032c013847f02ae033c096820d1ef244fc254810d01b6031c0218111009e015c1be803b0102159406288df0c4a033407b898680af032c23f844f071e048a013c30301de03c4067839b071e16ac011815b021d005e065812f028604cc05a813b01b6009c02085db013a033c1cc80570c36183c05680eb021213a428181af00a60f342ec8285002a057408e8017019a0af415a8a79020e228a066c2b5057a29f200bc01718aa03341188d16823b04745328a4b14b229ac14b82b70522383a08ec139023a291c1b58894827329443d99143112d04768cf830f0641015e065812f028604cc05a838f00ad02d6227812080af00541cc812f0276050c06580db004e) (ReplayFast.packedGroup 5 0x3844d5829f10d5003e00080710b960b34106400b8012000402080030016172c038820d05a60ce4298809d00220c3c0e381fb053e039a004c04300020104001809d0886005400480710b96070410682b1059a0b4c006866f00220c3c00740118e2a2a4c10d8a76801f0fec018834f005e17ec38d400d87f6215c49c85a71219002612e804311ce0104001809d04ba002c006845d0a620ce44d5886b0b4e0024158802480130ce422e830d1356169c071896d1a120c94022400780860104001825704ba003400588e70672257c4d589a10b4e02c44b680dd03560152001c01500820f82000c091003e00540088003029e006c053800101ca03f4063874c8003007c001814f002a0044020801b0102029c3be80c300fe008c00090b101ae16541fe86110812081c2178059073e15bc00c835f01f602644d740018002013a001c041002a0024003877d0006012410480370ad60ab2001c01f0012001c06480150efa004403c870516b60f7c07285db0bc6186c00180230416179c0368130800f002400a801f002203240258021004e029c156856f0ace16cc17480070c69002600f8011002a005c015877d0012003c6eb8029012e00d4139823103b23272007c77d0f19002600f802b002200540258017019200841f0801304da00a40538009003a003c7ba82ad00a6052c0008131024e16ac859863a8053012c6eb805b000200a2015c01f002200547dc804d010200ac079804d005a3ee41f0802304da04c433d8e8500fe055c0b3856f07be0062015c01f009a3ee400a874d0192010c010803302623a1423781570246059c09a863b00a2015a00bc02b002d00ce2f482ed19620e22015c01f1f7201340408015005600b62f482ed007a055a015c01f1f7235aa00bc015003e004400b80279bae006e3408170802f029c7ba8d6a8023007c00a80130022005c03c85e51b8a0464072803901d9004600a80130022005e11d839f1d8e159c4c680a702ba00cc05b40118086005403c85f7012a026c06480fd004600440b0801b00a6016404086151f69004609283df019200440e58cc6802b033c1c7802b007e01e40118015002e00ec1ff80950f9a1ea200bc03f015e005c06b401580560e3c01f80af019e032c07580bd004e00b403c8017013a005438280cf01d602f40579113007617949238fdb1f6a15fc4d7403f80560e3c01f83791e1a032c00a838504d6011c90a8fab009e02ac0d1404f8142189a015c0cb005a02441c7805b013e024400b804f0196036c081803f071e005407e8041005a029c011802b0c2a0e641cd865b00de093404683fb01c2095c2e4805d00be128c09e8565012e)) (q (ReplayFast.packedGroup 2 0x2740008009116d00060008041000a047c55b40098002010422180030dfa046c55640078002001408f80430002027412e800711ce01c42e5800f041a0b4c00640078002002c1588da900160ac4004825d013a001a005c00904ba0274005800f00220b1c003c00710d5004612e80410016003c19c8009013a) (q (ReplayFast.packedGroup 1 0x247c00280070082000c0048001013a49145528af30dce1bc4746879518f629fc8978d091d4a278431f806514b50026020809d000e22da002c0070082) (ReplayFast.packedGroup 0 0x218041000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28879 : (runProg 6 (evenMask 217) (s28879,get4 s28879 0) p28879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h63 h64 h76 h80 h82 h99 h103 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28879 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4462,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1035,Z5501,Z1035,Z1035⟩,⟨Z1962,Z6542,Z1962,Z1962⟩,⟨(R (R Z2810 u39 39) u56 56),Z7625,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z5102,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u82 82),Z5666,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2183,Z6738,Z2183,Z2183⟩,⟨(R u60 Z3067 60),Z7846,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z501 76),Z5229,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6924,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3493⟩,⟨⟨(R u80 Z758 80),Z5366,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1756,Z6196,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z7241,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4567,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),Z5535,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6608,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u120 Z2883 120),Z7720,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5126 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1395,Z5720,Z1395,Z1395⟩,⟨(R u99 Z2229 99),(R Z6799 u82 82),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3198⟩,⟨⟨(R u76 Z542 76),Z5268,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1529 93),(R Z6028 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6990,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5402 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z6362 u82 82),Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z7375,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4138⟩⟩,⟨⟨⟨Z88,(R (R Z4730 u63 63) u127 127),Z88,Z88⟩,⟨Z1193,(R (R Z5580 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u103 Z2061 103),(R Z6652 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z2958 60),Z7751,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z357 8),Z5158,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u60 Z1431 60),(R (R Z5773 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2264 u12 12),Z6834,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3327⟩,⟨⟨(R u76 Z599 76),Z5316,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1581 93),Z6078,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),Z7025,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3724⟩,⟨⟨Z969,Z5436,Z969,Z969⟩,⟨(R u99 Z1848 99),Z6406,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2651 u56 56),(R Z7517 u82 82),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4254⟩⟩,⟨⟨⟨Z141,Z5078,Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R Z6712 u64 64),Z2151,Z2151⟩,⟨(R Z2998 u124 124),(R Z7811 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z469,Z5197,Z469,Z469⟩,⟨(R u29 Z1475 29),(R (R Z5868 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6867,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3425⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5340,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z7146,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3767⟩,⟨⟨(R u24 Z995 24),(R (R Z5463 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1905 109),Z6496,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2762 120),(R (R Z7556 u64 64) u82 82),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R (R Z4365 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1039 u82 82),Z5514,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1967,Z6548,Z1967,Z1967⟩,⟨(R u120 Z2820 120),Z7693,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z261 8),Z5106,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1359 u82 82),(R (R Z5679 u63 63) u127 127),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2187,Z6743,Z2187,Z2187⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z505,Z5242,Z505,Z505⟩,⟨(R u29 Z1501 29),Z6004,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z6951 u82 82),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3500⟩,⟨⟨(R u80 Z806 80),Z5373,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1761 u97 97),Z6212,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2531 49),Z7269,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4599,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1143 u82 82) u88 88),Z5542,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6616,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7730,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z300,(R (R Z5137 u63 63) u127 127),Z300,Z300⟩,⟨Z1409,Z5733,Z1409,Z1409⟩,⟨(R u99 Z2235 99),(R Z6804 u82 82),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3208⟩,⟨⟨(R u76 Z546 76),Z5278,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1533 93),(R Z6046 u82 82),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2381,Z6995,Z2381,Z2381⟩,Z3633⟩,⟨⟨Z906,(R (R Z5411 u63 63) u127 127),Z906,Z906⟩,⟨Z1832,(R Z6374 u82 82),Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z7390,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5060,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z5593,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2070 120),Z6660,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2978,Z7761,Z2978,Z2978⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5164 u63 63) u127 127),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1444,Z5800,Z1444,Z1444⟩,⟨Z2273,Z6842,Z2273,Z2273⟩,Z3339⟩,⟨⟨(R u76 Z605 76),Z5322,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1604 u127 127),Z6086,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7082 u82 82),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3738⟩,⟨⟨Z980,Z5443,Z980,Z980⟩,⟨(R u99 Z1852 99),Z6418,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u120 Z2667 120),(R Z7525 u82 82),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4294⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5086,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1293 93),Z5633,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6720,Z2159,Z2159⟩,⟨Z3045,Z7820,Z3045,Z3045⟩⟩,⟨⟨(R Z481 u12 12),Z5208,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1485 93),Z5960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z6883 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨(R Z694 u16 16),Z5347,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1730,Z6144,Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R Z7151 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩,⟨⟨(R u24 Z1000 24),(R (R Z5472 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1917 109),Z6510,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z7582,Z2769,Z2769⟩,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z6556,Z1972,Z1972⟩,⟨(R u120 Z2868 120),Z7706,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z281,Z5113,Z281,Z281⟩,⟨Z1370,(R (R Z5701 u63 63) u127 127),Z1370,Z1370⟩,⟨(R Z2210 u35 35),Z6756,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z525,Z5249,Z525,Z525⟩,⟨(R u29 Z1505 29),Z6012,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),(R (R Z6958 u64 64) u82 82),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z5381 u63 63) u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6254,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2551 113),Z7285,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1147 u82 82) u88 88),Z5553,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z2030,(R Z6626 u64 64),Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),Z5142,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1413,(R (R Z5742 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z6811,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u120 Z3310 120)⟩,⟨⟨Z557,Z5293,Z557,Z557⟩,⟨Z1552,Z6058,Z1552,Z1552⟩,⟨(R u45 Z2395 45),Z7011,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3656⟩,⟨⟨Z941,Z5421,Z941,Z941⟩,⟨Z1836,(R Z6382 u82 82),Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R Z7494 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),Z5599,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),Z6676,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z7798,Z2990,Z2990⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5178,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u76 Z1451 76),(R (R Z5810 u63 63) u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u76 Z2281 76),Z6856,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5328,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u80 Z1638 80),(R Z6098 u64 64),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2477 80),Z7120,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3758⟩,⟨⟨Z986,Z5452,Z986,Z986⟩,⟨Z1858,Z6428,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z7542 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4318⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5090,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1321,(R (R Z5642 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨(R (R Z3050 u124 124) u127 127),Z7830,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),Z5212,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z5968,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6894,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨(R u80 Z712 80),Z5354,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1736,Z6154,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z7161,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3817⟩,⟨⟨Z1004,Z5479,Z1004,Z1004⟩,⟨Z1940,Z6518,Z1940,Z1940⟩,⟨(R u120 Z2773 120),Z7591,(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),Z5527,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1976,(R Z6568 u64 64),Z1976,Z1976⟩,⟨(R u120 Z2874 120),Z7712,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z291,Z5117,Z291,Z291⟩,⟨Z1388,Z5715,Z1388,Z1388⟩,⟨(R u99 Z2220 99),Z6777,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z534 u12 12),Z5261,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),Z6020,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6984,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5389 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6350 u82 82),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2574 u82 82),(R Z7315 u82 82),(R Z2574 u82 82),(R Z2574 u82 82)⟩,Z4121⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4691 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),(R (R Z5571 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2048 8),Z6636,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2934 113),(R Z7747 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z346 103),Z5148,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u60 Z1422 60),Z5754,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2253,Z6829,Z2253,Z2253⟩,Z3319⟩,⟨⟨(R u76 Z593 76),(R (R Z5312 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),Z6070,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z7016,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3710⟩,⟨⟨Z960,(R (R Z5430 u63 63) u127 127),Z960,Z960⟩,⟨Z1844,(R Z6392 u82 82),Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R (R Z7500 u64 64) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4231⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5073,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5606,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 Z2128 109),(R Z6688 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),Z7805,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z5193,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),(R (R Z5846 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6861,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3413⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5333,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1651 80),(R Z6114 u82 82),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2482,Z7126,Z2482,Z2482⟩,Z3762⟩,⟨⟨Z991,Z5457,Z991,Z991⟩,⟨Z1870,Z6436,Z1870,Z1870⟩,⟨Z2731,(R Z7546 u82 82),Z2731,Z2731⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5095,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5656,Z1330,Z1330⟩,⟨Z2178,Z6732,Z2178,Z2178⟩,⟨(R u60 Z3060 60),Z7840,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z497 76),Z5220,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6909,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩,⟨⟨(R Z746 u16 16),Z5361,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1751,(R Z6180 u82 82),Z1751,Z1751⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7207 u82 82),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3823⟩,⟨⟨(R u24 Z1008 24),Z5492,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1949,(R Z6532 u64 64),Z1949,Z1949⟩,⟨Z2777,Z7608,Z2777,Z2777⟩,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4466 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z5502 u63 63) u127 127),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1963,Z6543,Z1963,Z1963⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7689,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z244,Z5103,Z244,Z244⟩,⟨Z1356,Z5670,Z1356,Z1356⟩,⟨Z2184,Z6740,Z2184,Z2184⟩,⟨(R u60 Z3068 60),(R Z7852 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z502,(R (R Z5234 u63 63) u127 127),Z502,Z502⟩,⟨(R u93 Z1498 93),Z5998,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6927,Z2329,Z2329⟩,Z3495⟩,⟨⟨(R u80 Z759 80),Z5368,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1758,Z6202,Z1758,Z1758⟩,⟨(R u49 Z2528 49),Z7249,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1111 24),Z5536,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2013 103),Z6610,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2887 120),Z7721,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z296 u72 72),Z5127,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,Z5723,Z1406,Z1406⟩,⟨(R u99 Z2230 99),(R Z6800 u82 82),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3205⟩,⟨⟨(R u76 Z543 76),Z5270,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1530 93),Z6030,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R Z6991 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,(R Z6364 u82 82),Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z7380,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4731 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),(R (R Z5586 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6654,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u60 Z2959 60),(R Z7753 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5159,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1440,(R (R Z5778 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2269,Z6836,Z2269,Z2269⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5317,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7029,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3726⟩,⟨⟨Z970,Z5438,Z970,Z970⟩,⟨(R u99 Z1849 99),Z6408,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u120 Z2660 120),(R (R Z7521 u64 64) u82 82),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4258⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5079,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u93 Z1286 93),Z5618,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,Z6713,Z2152,Z2152⟩,⟨Z2999,Z7815,Z2999,Z2999⟩⟩,⟨⟨Z476,Z5201,Z476,Z476⟩,⟨(R u29 Z1476 29),Z5954,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R Z6868 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5341,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z7148,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3793⟩,⟨⟨(R u24 Z996 24),Z5464,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1906 109),Z6502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2763 120),(R (R Z7565 u64 64) u82 82),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4511 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u88 88),Z5515,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1968,Z6550,Z1968,Z1968⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7695,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u8 Z262 8),Z5108,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1360,Z5688,Z1360,Z1360⟩,⟨Z2188,Z6744,Z2188,Z2188⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z510,Z5245,Z510,Z510⟩,⟨(R u29 Z1502 29),Z6006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z6952 u82 82),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3503⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5375,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1762 u97 97),Z6224,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2532 49),Z7270,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4603,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1144 u82 82) u88 88),Z5544,(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6620,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7731 u64 64),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u8 Z302 8),Z5138,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1410,Z5736,Z1410,Z1410⟩,⟨Z2238,(R (R Z6805 u64 64) u82 82),Z2238,Z2238⟩,Z3209⟩,⟨⟨(R u76 Z547 76),Z5279,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1534 93),(R Z6048 u82 82),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R Z7000 u64 64),Z2382,Z2382⟩,Z3637⟩,⟨⟨Z907,(R (R Z5417 u63 63) u127 127),Z907,Z907⟩,⟨Z1833,(R Z6376 u82 82),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z7397 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5061,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),Z5596,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2073 120),Z6664,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2979,(R Z7762 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z366 8),Z5172,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u76 Z1445 76),(R (R Z5801 u63 63) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2275 76),Z6845,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3341⟩,⟨⟨(R u76 Z606 76),Z5325,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨(R u80 Z2471 80),(R Z7087 u82 82),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3739⟩,⟨⟨Z983,Z5444,Z983,Z983⟩,⟨(R u99 Z1853 99),Z6420,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u120 Z2673 120),(R Z7539 u82 82),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4306⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5087 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1299 93),Z5636,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,Z6721,Z2164,Z2164⟩,⟨(R (R Z3046 u124 124) u127 127),Z7821,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z5209,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5962,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6890,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩,⟨⟨(R Z695 u16 16),Z5350,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1733,Z6146,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z7152,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3810⟩,⟨⟨(R u24 Z1001 24),Z5474,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨Z2770,(R Z7587 u64 64),Z2770,Z2770⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z5523,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,Z6560,Z1973,Z1973⟩,⟨(R u120 Z2869 120),Z7707,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z282,(R (R Z5114 u63 63) u127 127),Z282,Z282⟩,⟨Z1380,(R (R Z5707 u63 63) u127 127),Z1380,Z1380⟩,⟨(R Z2211 u35 35),Z6762,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3158⟩,⟨⟨Z528,(R (R Z5257 u63 63) u127 127),Z528,Z528⟩,⟨(R u29 Z1506 29),Z6014,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6963,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5383,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6268,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2553 113),(R Z7291 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z5558 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2041,(R Z6628 u64 64),Z2041,Z2041⟩,⟨(R u113 Z2927 113),Z7743,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),Z5143,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1414,Z5745,Z1414,Z1414⟩,⟨Z2247,Z6815,Z2247,Z2247⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z558,(R (R Z5297 u63 63) u127 127),Z558,Z558⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z7013,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3672⟩,⟨⟨Z957,Z5422,Z957,Z957⟩,⟨Z1837,(R Z6384 u82 82),Z1837,Z1837⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7495 u82 82),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z4194⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5067,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5601,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2116 109),Z6680,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z7800,Z2991,Z2991⟩⟩,⟨⟨Z406,(R (R Z5182 u63 63) u127 127),Z406,Z406⟩,⟨(R u76 Z1453 76),(R (R Z5816 u63 63) u127 127),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u76 Z2283 76),Z6857,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3359⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z5329,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u80 Z1642 80),(R Z6099 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2479 80),Z7121,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3759⟩,⟨⟨Z988,(R (R Z5453 u63 63) u127 127),Z988,Z988⟩,⟨Z1860,Z6430,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z7543 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4325⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5091,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1322,Z5645,Z1322,Z1322⟩,⟨Z2174,Z6729,Z2174,Z2174⟩,⟨(R u60 Z3054 60),(R Z7831 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z491,Z5213,Z491,Z491⟩,⟨(R u93 Z1490 93),(R Z5974 u82 82),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6895,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩,⟨⟨Z722,Z5356,Z722,Z722⟩,⟨Z1737,Z6156,Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z7165,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3818⟩,⟨⟨Z1005,(R (R Z5480 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1943,Z6520,Z1943,Z1943⟩,⟨(R u120 Z2774 120),Z7605,(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4550 u63 63) u127 127),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1091,(R (R Z5531 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6602,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u120 Z2877 120),Z7715,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z292,Z5118,Z292,Z292⟩,⟨Z1390,(R (R Z5716 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u99 Z2223 99),(R Z6795 u82 82),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3183⟩,⟨⟨(R Z536 u12 12),Z5262,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),Z6022,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6985,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5397,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z6352 u82 82),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2575,Z7343,Z2575,Z2575⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4702,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z5572,Z1167,Z1167⟩,⟨(R u103 Z2057 103),Z6640,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2939 113),Z7748,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z347 u72 72),Z5150,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1424,Z5759,Z1424,Z1424⟩,⟨(R u60 Z2254 60),Z6831,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5313,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1565 29),Z6072,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7017,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3715⟩,⟨⟨Z962,Z5432,Z962,Z962⟩,⟨(R u99 Z1845 99),(R Z6396 u82 82),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7512 u82 82),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5074,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5607 u63 63) u127 127),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2133 u97 97),(R Z6700 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2995 u124 124),Z7806,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z455,Z5194,Z455,Z455⟩,⟨(R u29 Z1469 29),(R (R Z5852 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R Z6862 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5335,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1654 u88 88),Z6118,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3763⟩,⟨⟨Z992,Z5458,Z992,Z992⟩,⟨Z1871,Z6444,Z1871,Z1871⟩,⟨Z2734,(R Z7547 u82 82),Z2734,Z2734⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5096,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z5658,Z1337,Z1337⟩,⟨Z2179,(R Z6734 u82 82),Z2179,Z2179⟩,⟨(R u60 Z3061 60),(R Z7841 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5221 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1494 93),Z5986,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6912,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨(R Z747 u16 16),(R (R Z5362 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1752,Z6190,Z1752,Z1752⟩,⟨Z2522,Z7219,Z2522,Z2522⟩,Z3825⟩,⟨⟨Z1023,(R (R Z5493 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1954,Z6538,Z1954,Z1954⟩,⟨Z2778,Z7612,Z2778,Z2778⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4467 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1037 u82 82) u88 88),(R (R Z5508 u63 63) u127 127),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1965,Z6544,Z1965,Z1965⟩,⟨(R u120 Z2817 120),Z7690,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z247,Z5104,Z247,Z247⟩,⟨(R Z1357 u82 82),(R (R Z5671 u63 63) u127 127),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2185,Z6741,Z2185,Z2185⟩,(R u60 Z3072 60)⟩,⟨⟨Z503,Z5237,Z503,Z503⟩,⟨(R u93 Z1499 93),Z6000,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z6931 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨Z776,Z5371,Z776,Z776⟩,⟨(R Z1759 u97 97),Z6206,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2529 49),Z7265,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4586 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5537,Z1114,Z1114⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6612,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7722 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z297 u72 72),Z5131,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1407,(R (R Z5724 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u99 Z2232 99),(R Z6801 u82 82),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3206⟩,⟨⟨(R u76 Z544 76),Z5275,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6993,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3620⟩,⟨⟨Z894,(R (R Z5407 u63 63) u127 127),Z894,Z894⟩,⟨Z1830,(R Z6370 u82 82),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z7381,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5057,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5588,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6656,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u60 Z2962 60),Z7756,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z360 8),Z5160,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1441,(R (R Z5782 u63 63) u127 127),Z1441,Z1441⟩,⟨Z2270,Z6840,Z2270,Z2270⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5318,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1591 93),Z6082,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7035 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z971,Z5441,Z971,Z971⟩,⟨(R u99 Z1850 99),Z6410,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u120 Z2661 120),(R Z7523 u82 82),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4262⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5081,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1287 93),Z5623,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6714,Z2156,Z2156⟩,⟨(R u60 Z3009 60),(R Z7816 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z478,Z5206,Z478,Z478⟩,⟨(R u29 Z1483 29),Z5956,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R Z6873 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3428⟩,⟨⟨Z671,Z5342,Z671,Z671⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z7149,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3794⟩,⟨⟨Z998,Z5466,Z998,Z998⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6504,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2764 120),Z7578,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1041 u82 82) u88 88),Z5516,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,⟨(R u103 Z2829 103),(R Z7696 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u8 Z263 8),Z5109,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1368,Z5691,Z1368,Z1368⟩,⟨Z2189,Z6746,Z2189,Z2189⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z512,(R (R Z5246 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1503 29),Z6008,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),(R Z6954 u82 82),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5376,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1763 u97 97),Z6226,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2549 113),Z7275,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4618 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R (R Z5550 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6622,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7732 u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u8 Z308 8),Z5139,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1411,(R (R Z5737 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2242,Z6808,Z2242,Z2242⟩,(R u120 Z3304 120)⟩,⟨⟨(R u76 Z548 76),(R (R Z5284 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1535 93),Z6050,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z7009,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3639⟩,⟨⟨Z908,Z5419,Z908,Z908⟩,⟨Z1834,(R Z6378 u82 82),Z1834,Z1834⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7490 u82 82),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5063,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,(R (R Z5597 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z6668,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z7767 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5176,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u76 Z1447 76),(R (R Z5806 u63 63) u127 127),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u76 Z2277 76),Z6846,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3351⟩,⟨⟨(R u76 Z607 76),(R (R Z5326 u63 63) u127 127),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u24 Z1617 24),Z6092,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2473,Z7099,Z2473,Z2473⟩,Z3741⟩,⟨⟨Z984,Z5447,Z984,Z984⟩,⟨(R u99 Z1854 99),Z6424,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2678 u124 124),(R Z7540 u82 82),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5088,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1304,(R (R Z5637 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2165,Z6723,Z2165,Z2165⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7822 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z486 76),Z5210,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1487 93),Z5964,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6891,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3455⟩,⟨⟨Z696,(R (R Z5351 u63 63) u127 127),Z696,Z696⟩,⟨Z1734,Z6148,Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z7156,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3813⟩,⟨⟨(R u24 Z1002 24),Z5475,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1936,Z6514,Z1936,Z1936⟩,⟨(R u120 Z2771 120),Z7589,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5525,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z6562,Z1974,Z1974⟩,⟨(R u120 Z2871 120),Z7709,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z283,Z5115,Z283,Z283⟩,⟨Z1382,Z5708,Z1382,Z1382⟩,⟨Z2212,Z6766,Z2212,Z2212⟩,(R Z3179 u64 64)⟩,⟨⟨Z531,Z5258,Z531,Z531⟩,⟨(R u29 Z1507 29),Z6016,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6966,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3589⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5384,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u99 Z1799 99),Z6272,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2554 113),(R Z7292 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4671 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1154 24),Z5566,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u8 Z2043 8),Z6630,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2928 113),Z7745,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z344 103),Z5146,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u60 Z1417 60),(R (R Z5746 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z6816,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3317⟩,⟨⟨Z564,(R (R Z5302 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1554 29),Z6062,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7014,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3675⟩,⟨⟨Z958,Z5424,Z958,Z958⟩,⟨Z1838,(R Z6386 u82 82),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z7496 u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5071,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5602,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2121 109),Z6682,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z7801,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5186 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1456 76),(R (R Z5842 u63 63) u127 127),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u76 Z2286 76),Z6859,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3395⟩,⟨⟨(R u76 Z611 76),Z5330,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u80 Z1644 80),Z6102,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2480 80),Z7122,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3760⟩,⟨⟨Z989,Z5454,Z989,Z989⟩,⟨Z1863,Z6432,Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R Z7544 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4326⟩⟩,⟨⟨⟨Z194,Z5092,Z194,Z194⟩,⟨Z1323,(R (R Z5646 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2176,(R Z6730 u64 64),Z2176,Z2176⟩,⟨(R u60 Z3055 60),(R Z7832 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z495,Z5215,Z495,Z495⟩,⟨(R u93 Z1491 93),(R Z5976 u82 82),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R Z6900 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩,⟨⟨Z724,Z5357,Z724,Z724⟩,⟨Z1749,(R Z6168 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z7171 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3820⟩,⟨⟨(R u24 Z1006 24),Z5488,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1946,Z6524,Z1946,Z1946⟩,⟨(R u120 Z2775 120),Z7606,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4551 u63 63) u127 127),Z35,Z35⟩,⟨Z1095,Z5532,Z1095,Z1095⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6604,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u120 Z2878 120),Z7716,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z293,Z5121,Z293,Z293⟩,⟨Z1391,Z5718,Z1391,Z1391⟩,⟨(R u99 Z2224 99),(R Z6796 u82 82),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3195⟩,⟨⟨(R u76 Z539 76),Z5266,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6987,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5398,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z6358 u82 82),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2576 49),Z7345,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4706 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,(R (R Z5576 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u103 Z2058 103),Z6644,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,Z7749,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z354 8),Z5155,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u60 Z1426 60),(R (R Z5760 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z6832,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5314,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1567 29),Z6074,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z7020,Z2435,Z2435⟩,Z3716⟩,⟨⟨Z967,Z5433,Z967,Z967⟩,⟨(R u99 Z1846 99),(R (R Z6398 u64 64) u82 82),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2628,(R Z7514 u82 82),Z2628,Z2628⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5075,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5608,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2136,Z6704,Z2136,Z2136⟩,⟨(R Z2996 u124 124),(R Z7807 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z459,Z5195,Z459,Z459⟩,⟨(R u29 Z1471 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5338,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6120,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z7129,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3764⟩,⟨⟨Z993,Z5459,Z993,Z993⟩,⟨(R u45 Z1880 45),(R Z6448 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2754,(R Z7549 u82 82),Z2754,Z2754⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5100,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,Z5661,Z1349,Z1349⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨(R u60 Z3062 60),(R Z7842 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z499 76),Z5223,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),Z5988,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z6916 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨(R Z748 u16 16),Z5363,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1753,Z6192,Z1753,Z1753⟩,⟨(R u49 Z2523 49),Z7238,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3830⟩,⟨⟨Z1024,Z5494,Z1024,Z1024⟩,⟨Z1956,Z6540,Z1956,Z1956⟩,⟨Z2780,Z7615,Z2780,Z2780⟩,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4474,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1038 u82 82) u88 88),Z5509,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7692,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u8 Z249 8),Z5105,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1358 u82 82),Z5678,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2186,Z6742,Z2186,Z2186⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z504,Z5238,Z504,Z504⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z6948 u82 82),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5372 u63 63) u127 127),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1760 u97 97),Z6208,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2530 49),Z7267,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4587 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1142 u82 82) u88 88),(R (R Z5541 u63 63) u127 127),(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6614,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7725,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z299 u72 72),Z5133,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1408,Z5732,Z1408,Z1408⟩,⟨(R u99 Z2233 99),(R Z6803 u82 82),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3207⟩,⟨⟨(R u76 Z545 76),(R (R Z5276 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1532 93),Z6038,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6994,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3632⟩,⟨⟨Z904,Z5410,Z904,Z904⟩,⟨Z1831,(R Z6372 u82 82),Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z7382 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5058,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z5589,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2068 120),Z6658,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2965,(R Z7758 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5163,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u76 Z1442 76),(R (R Z5788 u63 63) u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2272 76),Z6841,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z5320,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u93 Z1593 93),Z6084,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7042,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3735⟩,⟨⟨Z979,(R (R Z5442 u63 63) u127 127),Z979,Z979⟩,⟨(R u99 Z1851 99),Z6412,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u120 Z2666 120),(R Z7524 u82 82),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4266⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5083,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z6718,Z2157,Z2157⟩,⟨Z3041,Z7818,Z3041,Z3041⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5207 u63 63) u127 127),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6876,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨(R Z693 u16 16),Z5345,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1725,Z6142,Z1725,Z1725⟩,⟨(R u113 Z2506 113),Z7150,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3799⟩,⟨⟨Z999,Z5471,Z999,Z999⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6508,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z7580,Z2768,Z2768⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z5519,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z6554,Z1971,Z1971⟩,⟨(R u120 Z2867 120),Z7705,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z267,Z5110,Z267,Z267⟩,⟨Z1369,(R (R Z5697 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2199,(R Z6747 u64 64),Z2199,Z2199⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z524,Z5247,Z524,Z524⟩,⟨(R u29 Z1504 29),Z6010,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R Z6957 u82 82),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3506⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5380,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6232 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2550 113),(R Z7277 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4619 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1146 u82 82),Z5552,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u103 Z2027 103),Z6624,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),Z7741,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z5141,Z340,Z340⟩,⟨Z1412,Z5738,Z1412,Z1412⟩,⟨Z2243,Z6810,Z2243,Z2243⟩,(R u120 Z3305 120)⟩,⟨⟨Z554,Z5292,Z554,Z554⟩,⟨(R u93 Z1536 93),Z6052,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z7010,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨Z936,Z5420,Z936,Z936⟩,⟨Z1835,(R Z6380 u82 82),Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R Z7493 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5064,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1202 24),Z5598,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),(R Z6672 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7797,Z2989,Z2989⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5177 u63 63) u127 127),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1450,Z5809,Z1450,Z1450⟩,⟨Z2279,(R Z6847 u64 64),Z2279,Z2279⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5327,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6097 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2476 80),Z7118,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3756⟩,⟨⟨Z985,Z5449,Z985,Z985⟩,⟨Z1857,Z6426,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z7541 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4314⟩⟩,⟨⟨⟨Z183,Z5089,Z183,Z183⟩,⟨Z1307,Z5638,Z1307,Z1307⟩,⟨Z2170,Z6724,Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),Z7825,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z488 76),Z5211,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z5966,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6893,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨(R u80 Z708 80),Z5352,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1735,Z6150,Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z7157 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3816⟩,⟨⟨Z1003,Z5476,Z1003,Z1003⟩,⟨Z1937,Z6516,Z1937,Z1937⟩,⟨(R u120 Z2772 120),Z7590,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4535,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5526,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z6564,Z1975,Z1975⟩,⟨(R u120 Z2872 120),Z7710,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z290,Z5116,Z290,Z290⟩,⟨Z1383,Z5710,Z1383,Z1383⟩,⟨(R u99 Z2217 99),Z6771,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3181 u64 64)⟩,⟨⟨Z532,Z5259,Z532,Z532⟩,⟨(R u29 Z1508 29),Z6018,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6982,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5388,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u99 Z1800 99),(R Z6292 u64 64),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2556 113),(R Z7312 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4687,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z5567,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u8 Z2045 8),Z6632,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2933 113),Z7746,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z5147 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1420 60),(R (R Z5752 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),(R Z6817 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5306 u63 63) u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),Z6064,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7015 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3708⟩,⟨⟨Z959,Z5425,Z959,Z959⟩,⟨(R Z1840 u35 35),(R Z6388 u82 82),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7498 u82 82),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5072 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5603,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2122 109),Z6684,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R Z7802 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5192 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1461 u124 124),Z5845,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2289 u124 124),Z6860,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3412⟩,⟨⟨(R u76 Z615 76),Z5331,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u80 Z1648 80),Z6106,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2481 80),Z7125,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3761⟩,⟨⟨(R u24 Z990 24),Z5455,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1864,Z6434,Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R (R Z7545 u64 64) u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5093,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5652 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2177,Z6731,Z2177,Z2177⟩,⟨(R u60 Z3056 60),Z7835,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z496 76),Z5216,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6906,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩,⟨⟨(R Z745 u16 16),Z5358,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1750,(R Z6178 u82 82),Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z7180,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3821⟩,⟨⟨(R u24 Z1007 24),Z5489,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1948,Z6528,Z1948,Z1948⟩,⟨(R u120 Z2776 120),Z7607,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4554,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),Z5533,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6606,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u120 Z2880 120),(R Z7717 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z294 u72 72),Z5125,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,Z5719,Z1394,Z1394⟩,⟨Z2225,(R Z6798 u82 82),Z2225,Z2225⟩,Z3196⟩,⟨⟨(R u76 Z541 76),(R (R Z5267 u63 63) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6989,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5401,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6360 u82 82),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2577 49),Z7354,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4134⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4707 u63 63) u127 127),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1191,Z5579,Z1191,Z1191⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6648,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2946,Z7750,Z2946,Z2946⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5156 u63 63) u127 127),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u60 Z1428 60),Z5772,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),Z6833,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3325⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z5315,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u93 Z1580 93),Z6076,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u64 64),(R Z7021 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3719⟩,⟨⟨Z968,Z5434,Z968,Z968⟩,⟨(R u99 Z1847 99),(R (R Z6400 u64 64) u82 82),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u60 Z2648 60),(R Z7516 u82 82),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5077,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u29 Z1255 29),Z5615,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R Z6708 u64 64),Z2150,Z2150⟩,⟨Z2997,Z7810,Z2997,Z2997⟩⟩,⟨⟨Z465,Z5196,Z465,Z465⟩,⟨(R u29 Z1472 29),(R (R Z5862 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6866,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5339 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z7145,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3765⟩,⟨⟨(R u24 Z994 24),Z5462,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6494,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2757 u56 56),(R (R Z7551 u64 64) u82 82),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5101 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u82 82),(R (R Z5662 u63 63) u127 127),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2182,Z6737,Z2182,Z2182⟩,⟨(R u60 Z3066 60),Z7844,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z500 76),Z5224,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6921,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩,⟨⟨(R u80 Z755 80),Z5364,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1755,Z6194,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z7240,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3854⟩,⟨⟨Z1025,(R (R Z5498 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1957,Z6541,Z1957,Z1957⟩,⟨Z2785,(R Z7622 u64 64),Z2785,Z2785⟩,Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28879 ok28879)

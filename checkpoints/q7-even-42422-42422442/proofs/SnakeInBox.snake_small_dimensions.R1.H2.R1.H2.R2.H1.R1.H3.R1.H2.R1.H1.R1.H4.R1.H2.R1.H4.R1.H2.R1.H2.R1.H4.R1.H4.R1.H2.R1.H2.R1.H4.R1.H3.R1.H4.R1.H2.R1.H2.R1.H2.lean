import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s26828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 828759092217905179) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 936830093333495828) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205138888510980100) (lf 112155286855696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 8264952088618760306734) (lf 12953460909) (lf 12953460909)) (node (lf 16040845455) (lf 5460866824533992112136) (lf 16040845455) (lf 16040845455)) (node (lf 13577299093589848621104) (lf 7305703376888051138596) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 5704425491) (lf 918839882200670272) (lf 5704425491) (lf 5704425491)) (node (lf 3825655861) (lf 1144014369366638646) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 8781587002582412951560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 1062946276331290672) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 1008900880973791248) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1130494775330652172) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 6125057700878335901710) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 1071971067906293840) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 9298059819944828796958) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211803272) (lf 1130512370469748792) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8389500973) (lf 6789149499130388987926) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797105876965343236) (lf 819741998096760862) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 9371810776238875213870) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 7674512142180183867400) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 7969876235535350530084) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532435) (lf 109956800512067) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 9371864829330008408128) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 5534689831825006821388) (lf 778333) (lf 778333)) (node (lf 1040449) (lf 7969930289725995352120) (lf 1040449) (lf 1040449))) (node (node (lf 125906229502117) (lf 1135006070465789968) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 792714901499109396) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 7674674275065304383502) (lf 942187) (lf 942187)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 91277957880799342247591950) (lf 7084333445201925619756) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 1130533261996294212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 9076626829067826954262) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 864785697394393132) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 8264961099116549947444) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 6493992579054663139336) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114783927) (lf 9076861023945032040484) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825377289) (lf 123158389325908) (lf 3825377289) (lf 3825377289)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 738667311682322444) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 7969930296323065118788) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 918844280247222288) (lf 127005875364007) (lf 127005875364007)) (node (lf 47833655336967) (lf 828744798566572054) (lf 47833655336967) (lf 47833655336967)) (node (lf 8929278100447367282850) (lf 6493929535256949604372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 9371810775139363586092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 1130538760359821392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909417) (lf 9076734915458884042774) (lf 909417) (lf 909417))) (node (node (lf 44533509398537) (lf 900818886352986164) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 9372080995515052818484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 828737105206640648) (lf 119311441748119) (lf 119311441748119)) (node (lf 16376332472) (lf 8707691961886615994416) (lf 16376332472) (lf 16376332472))) (node (node (lf 1810573) (lf 1144052852273938499) (lf 1810573) (lf 1810573)) (node (lf 4362592287) (lf 137999849668635) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 7969885229540465754124) (lf 1810637) (lf 1810637)) (node (lf 3440913) (lf 8707800060372300988486) (lf 3440913) (lf 3440913))) (node (node (lf 101166882275464) (lf 1144037459110920208) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 1130500274499485732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820014244) (lf 6789194534027151147028) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 7527091324072197799966) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 1130512369932877872) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1062930883168501780) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 117660831105040) (lf 1138699) (lf 1138699)) (node (lf 7717953587) (lf 7379517380278345973806) (lf 7717953587) (lf 7717953587)) (node (lf 1071978771065159822) (lf 7231754255613330292744) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443662515) (lf 8707655926492527198244) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 963875879145463872) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953526455) (lf 9371954895824997842998) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 8781623031379431981064) (lf 48934106603593) (lf 48934106603593)) (node (lf 115457101795695841518534718) (lf 9076861030542101807152) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 918829986595848208) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 1130517865075179532) (lf 4362543153) (lf 4362543153)) (node (lf 6510288977) (lf 7305649321597894688782) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 9076861048134287851600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 9298077834343338311710) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 138001058168888) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 7231916392896497319958) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835717) (lf 918821190502998046) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 9298059828740921819182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 8781316786604770230280) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513980596) (lf 7969885242734605287460) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819742003734659206) (lf 1135017065582231619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 1144019866924777536) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 6493929530858903093260) (lf 778315) (lf 778315)) (node (lf 8389402689) (lf 972878681561825336) (lf 8389402689) (lf 8389402689))) (node (node (lf 56628540203047) (lf 918834384642424848) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 1130504671472320532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 7305793436785970806798) (lf 1990885) (lf 1990885)) (lf 3522863))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510351) (lf 8264952087519248678956) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1130517868967493702) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 882787997316579350) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 878301994572759086) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 9298023803242437673012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 7969741112153366380552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421687) (lf 8707655927592038826022) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261038683465875464) (lf 139646433132611) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559213) (lf 9298167931624653324364) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 6789194529629104635916) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 9076734940747651481668) (lf 3211529) (lf 3211529))) (node (node (lf 11208532105) (lf 1135017065582231568) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 1130512368188047382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 675621314945531924) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 89620801110032) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365777) (lf 9371864818334892130348) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966988999) (lf 1130537661385048152) (lf 14966988999) (lf 14966988999)) (node (lf 909361) (lf 1071939182069088278) (lf 909361) (lf 909361))) (node (node (lf 10035389090457605734408) (lf 1008905283517022260) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135801968418983) (lf 8265006136212335362102) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 882780300735184904) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007723) (lf 7969876242132420296752) (lf 1007723) (lf 1007723))) (node (node (lf 10551960965571011592206) (lf 819741997224149008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 1130494775062216712) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 9076861010750892507148) (lf 8523620447) (lf 8523620447)) (node (lf 3358995) (lf 8707836089169320017990) (lf 3358995) (lf 3358995))) (node (node (lf 7181033515) (lf 8264916051025648255006) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 137999715991588) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 7969822183543728963604) (lf 7047274567) (lf 7047274567)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 7379562407478526738462) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 1062946276330831899) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 6493992586751244533782) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 138549404860432) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 9297978763947629002798) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 6493893499862860808200) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 7231952429390097743908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 1135012670153392192) (lf 5838659603) (lf 5838659603)) (node (lf 1515701) (lf 7896107289032050409536) (lf 1515701) (lf 1515701)) (node (lf 53332287332425) (lf 1098953083654569992) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678910) (lf 882806689014251576) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773348923200854310916) (lf 1135002771930857488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 1130511268139532302) (lf 12953559217) (lf 12953559217)) (node (lf 123709890961617) (lf 6789149494732342476814) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 1108004263508639832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 1144001175227105310) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1130537659237564472) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 8707655918795945803798) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25839664226315) (lf 1008895937332641822) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716973740181) (lf 1008901980485746734) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 7231799291609604079624) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386258998) (lf 8707800041680603316260) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 963870386419851398) (lf 112155823800387) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 9298167925027583557696) (lf 2056371) (lf 2056371)) (node (lf 679963) (lf 8707538819708075819020) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 1107986671322595384) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 1144014369366392848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 137998642249748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 7674737325460087685134) (lf 1990887) (lf 1990887)) (lf 3506485))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 8264961094718503436332) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1130534361642156102) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 7674737329858134196246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26939175854093) (lf 900815587818102830) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424645268) (lf 918833285667848244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 7305703361494888349704) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896665) (lf 8781587019075087368230) (lf 16577896665) (lf 16577896665))) (node (node (lf 1261056277933621256) (lf 1135024762163740739) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548469) (lf 1144031961552699476) (lf 1548469) (lf 1548469)) (node (lf 8389402717) (lf 9002803818478277361676) (lf 8389402717) (lf 8389402717)) (node (lf 3490059) (lf 9002983993249698086980) (lf 3490059) (lf 3490059))) (node (node (lf 12416589989) (lf 1144026463994478608) (lf 12416589989) (lf 12416589989)) (node (lf 127008023060679) (lf 1130522263792844822) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 6789140490831622602772) (lf 7852564517) (lf 7852564517)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 100060054863888) (lf 11208351879) (lf 11208351879)) (node (lf 3288719377) (lf 8265105209906579554348) (lf 3288719377) (lf 3288719377)) (node (lf 14966988943) (lf 138005084799080) (lf 14966988943) (lf 14966988943)) (node (lf 7315726385) (lf 6789149506826970382372) (lf 7315726385) (lf 7315726385))) (node (node (lf 10134659219) (lf 900819985864613942) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9298059833138968330294) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 7674737322161552801800) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056427) (lf 891809490222497840) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 963857187447488528) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 1130512367248523272) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 7231799294908138962958) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 1098987168515031110) (lf 3424537) (lf 3424537))) (node (node (lf 11745452171) (lf 6715398556030482104350) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1130512369261789222) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 7969876226739257507860) (lf 7449927719) (lf 7449927719)) (lf 3391821)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 9298023791147809767454) (lf 130304007577741) (lf 130304007577741)) (node (lf 972891882211819716) (lf 1130537658700693552) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9224444023324234301610) (lf 738672809240461334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582155) (lf 783713201077731358) (lf 24740152582155) (lf 24740152582155)) (node (lf 1482805) (lf 864786791604420654) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 6493920521460625080328) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 828752498369429540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 1144019866924638272) (lf 5838921751) (lf 5838921751)) (node (lf 516139) (lf 918839882737614912) (lf 516139) (lf 516139)) (node (lf 15101272279) (lf 6051171644292049518604) (lf 15101272279) (lf 15101272279)) (node (lf 1040509) (lf 7969885253729721565240) (lf 1040509) (lf 1040509))) (node (node (lf 15369347237) (lf 918833285130780688) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 1130534357884059662) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 7674638246268285353998) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375405) (lf 1108015258624950376) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 9298167906335885885470) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 936856482887630916) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 7674674279463350894614) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961448981879765196810) (lf 1134993975838007326) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702322573461) (lf 9371909855430677545006) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 675614717875765256) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 972867686445547556) (lf 16577880279) (lf 16577880279))) (node (node (lf 5972877333) (lf 1135019269370642508) (lf 5972877333) (lf 5972877333)) (node (lf 4362575925) (lf 1144024264971288648) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 7231862344203410636812) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 891820485338775620) (lf 3318163) (lf 3318163))) (node (node (lf 12282290311) (lf 963875879145439248) (lf 12282290311) (lf 12282290311)) (node (lf 8412634141899923931268) (lf 1130538756333289492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 9076734911060837531662) (lf 1925315) (lf 1925315)) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 864785692092792876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 138002668781648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 7969930271034297679894) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398543) (lf 1135002774548742190) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508519) (lf 1144013269855010868) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 7231952413996934955016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16510779608) (lf 7231952435987167510576) (lf 16510779608) (lf 16510779608))) (node (node (lf 1220749) (lf 1144037461594194016) (lf 1220749) (lf 1220749)) (node (lf 2072765) (lf 9298167937122211463254) (lf 2072765) (lf 2072765)) (node (lf 15101305037) (lf 7305793435686459179020) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 1107993268392362052) (lf 3211535) (lf 3211535))) (node (node (lf 828759099600830600) (lf 1008923970718318608) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 1130537656955863062) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 7969732111551181389844) (lf 15906676901) (lf 15906676901)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 109962102112272) (lf 13356032135) (lf 13356032135)) (node (lf 4362477585) (lf 9371954890327439704108) (lf 4362477585) (lf 4362477585)) (node (lf 16040681615) (lf 1130537662861443182) (lf 16040681615) (lf 16040681615)) (node (lf 860241) (lf 7969741127546529169444) (lf 860241) (lf 860241))) (node (node (lf 14161207443) (lf 1135007169977540662) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9298077847537477845046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 9076689871766028861448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664527037) (lf 8781587024572645507120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1581215) (lf 783720896249823248) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 1130533257969762312) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 675618016410648590) (lf 1827031) (lf 1827031)) (node (lf 3408159) (lf 8707836094666878156880) (lf 3408159) (lf 3408159))) (node (node (lf 59926403964965) (lf 9297942726354516951070) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 1130533259983028262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7674737328758622568468) (lf 16577847527) (lf 16577847527)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 90671650296583557193433100) (lf 9371756724247253647390) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135164195684672269221896) (lf 828759096714264624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 8707800032884510294036) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 112163272884240) (lf 13490004103) (lf 13490004103)) (node (lf 105564995961004) (lf 9297969756748374245422) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978771065159878) (lf 5534653800828964536328) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986913395) (lf 7674638258362913259556) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 105564055699520) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 8265105215404137693238) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 9076734907762302648328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 1071953475720249392) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1144008871808172048) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1130500272888872972) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 6493992582353198022670) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 1098992666073170000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 9371846796239801221150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1130517868027969592) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7305658333195195957270) (lf 7315497005) (lf 7315497005))) (node (node (lf 11610988683) (lf 864780749256523806) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864341) (lf 900815588623450158) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 7969660047360073564168) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 882795693897973796) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985488007) (lf 963880277192015907) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 963875879145603136) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 6051198665889813790732) (lf 761939) (lf 761939)) (node (lf 8523620417) (lf 936849884542795832) (lf 8523620417) (lf 8523620417))) (node (node (lf 8412526040113556504708) (lf 1144013269854748688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 792714906532446228) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 828740403741523982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1130534361507938372) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 7305793441184017317910) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460757) (lf 7379562419573154644020) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 7674584199774221926408) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 9076870031144286797860) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972860937) (lf 138549404860500) (lf 5972860937) (lf 5972860937)) (node (lf 8389107757) (lf 1135019264605585484) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 8781388846397831544844) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 936856481612562500) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 109956800512016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 828744803063103510) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 6789077440436839301140) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 9371846803936382615596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415751) (lf 138003205652568) (lf 14027415751) (lf 14027415751)) (node (lf 7449944145) (lf 972859989864153110) (lf 7449944145) (lf 7449944145))) (node (node (lf 10035244958226898321416) (lf 918833290969448500) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 7379562420672666271798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 7305793433487435923464) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056315) (lf 8781478938181588418608) (lf 2056315) (lf 2056315))) (node (node (lf 120958896734348) (lf 1144052856904466556) (lf 120958896734348) (lf 120958896734348)) (node (lf 8523358271) (lf 1130481580922486792) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 891789699013197836) (lf 2072797) (lf 2072797)) (node (lf 3457297) (lf 9002947965552190685254) (lf 3457297) (lf 3457297))) (node (node (lf 101166882259080) (lf 1144052852273938448) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852103) (lf 1130517866685792292) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7969786154746709934100) (lf 1892455) (lf 1892455)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 8264961087021922041886) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013063) (lf 1130517867491098672) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976939) (lf 1107966880113295380) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 123156241842192) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 7527091332868290822190) (lf 7717969971) (lf 7717969971)) (node (lf 1071978771065127054) (lf 7305541231908302716936) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880275) (lf 8781442902787499622436) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 9372080996614564446262) (lf 1515703) (lf 1515703)) (node (lf 5973401685) (lf 9076770936559321677832) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388959) (lf 7305793459875714990136) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1400995) (lf 95663149137936) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 137998105378828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 7674584203072756809742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 1062968266563846232) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9371864810638310735902) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130533261190987832) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 7674638250666331865110) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758734477) (lf 86867056287774) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 8265060175009817395246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 9076464691784659927048) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 891802893152731172) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 1135017070347386952) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 8265105220901695832128) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 6789077436038792790028) (lf 1007711) (lf 1007711)) (node (lf 794689) (lf 8707836081472738623544) (lf 794689) (lf 794689))) (node (node (lf 10846928735012479320070) (lf 963870381587218448) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 1130511268542185492) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 7674728318260832927758) (lf 1876163) (lf 1876163)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3309943) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221931) (lf 9297969755648862617644) (lf 131403519221931) (lf 131403519221931)) (node (lf 121510062301381) (lf 1130522267014070342) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 8707745990788493377558) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745353871) (lf 864786796906020910) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 9371810779537410097204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 747672311913824264) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 8707691956389057855526) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261056275651919880) (lf 1008923975214694486) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581245) (lf 9371954907919625748556) (lf 1581245) (lf 1581245)) (node (lf 1126021967398977738) (lf 7674638245168773726220) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3293449) (lf 972885278631592004) (lf 3293449) (lf 3293449))) (node (node (lf 12416589991) (lf 1144024264971190288) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504384708614) (lf 936831194120192022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 9002686729286012026900) (lf 7047258149) (lf 7047258149)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 86865915133968) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 1008900880974118956) (lf 3288719405) (lf 3288719405)) (node (lf 16040730823) (lf 1130538760896692312) (lf 16040730823) (lf 16040730823)) (node (lf 7449747505) (lf 1107967979624923158) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 1135006073083625524) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 9298023804341949300790) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 8707745983091911983112) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 882802290967740464) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399830) (lf 864777994168942608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 1130500272620437512) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 6051207674188580175886) (lf 6510338079) (lf 6510338079)) (node (lf 3391763) (lf 9002983994349209714758) (lf 3391763) (lf 3391763))) (node (node (lf 11745468587) (lf 9297933719155262193694) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 1130500274633703462) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 8707691946493453205524) (lf 7047274535) (lf 7047274535)) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 7527136360068471586846) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1130533260654116912) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 6789140491931134230550) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 138546787147792) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 9371765740242601426990) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 7674485120582419595272) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 7305739405685070168100) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 1135012667535679552) (lf 3691241495) (lf 3691241495)) (node (lf 1581241) (lf 8265042170506912530496) (lf 1581241) (lf 1581241)) (node (lf 6510288981) (lf 1107960283043528712) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443547838) (lf 8707746009480191049784) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10773348927598900822020) (lf 1144009971319816208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 1130517865209397262) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 7969741115451901263886) (lf 15101305049) (lf 15101305049)) (node (lf 3260711) (lf 8781713147352444665944) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 8265105202209998159902) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 1130538758749208632) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 8781442895090918227990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603766799) (lf 1008893184392585246) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025331) (lf 1144009971320127534) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 8781587017975575740452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 963882476215304259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 9371954901322555981888) (lf 2056363) (lf 2056363)) (node (lf 614427) (lf 6125057699778824273932) (lf 614427) (lf 614427)) (node (lf 3195139) (lf 9076861034940148318264) (lf 3195139) (lf 3195139))) (node (node (lf 12282355879) (lf 900825483422728208) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 1130533258775068692) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 7969885230639977381902) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 9297978762848117375020) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 1130537660177088582) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 7969885235038023893014) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 963877534318641198) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 7674638242969750470664) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896633) (lf 972868785957175334) (lf 16577896633) (lf 16577896633))) (node (node (lf 253979) (lf 1135030262339436640) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 1135030259721961556) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 7969822179145682452492) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9076770969544670511172) (lf 3195149) (lf 3195149))) (node (node (lf 11879620745) (lf 123151745450000) (lf 11879620745) (lf 11879620745)) (node (lf 15503909063) (lf 137998776467478) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 7231862348601457147924) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 107214597963792) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605713) (lf 9298122878036193493036) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730767) (lf 138005219033192) (lf 16040730767) (lf 16040730767)) (node (lf 893009) (lf 7231871364596804927524) (lf 893009) (lf 893009))) (node (node (lf 12013707411) (lf 100061195821110) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9371846809433940754486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 7969885227341442498568) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 7969930285327948841008) (lf 2072701) (lf 2072701))) (node (node (lf 14966579351) (lf 1008893184392282128) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1130517864806744072) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 7305586271203111387150) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 1107994367903989830) (lf 3490073) (lf 3490073))) (node (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1130517866820010022) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 882786897804951572) (lf 7986798663) (lf 7986798663)) (lf 3440973)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 9371810767442782191646) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 1107982273275625499) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 8781388851895389683734) (lf 1941613) (lf 1941613))) (node (node (lf 42332338626571) (lf 878297595452440606) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579237) (lf 7896071250339426730030) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 6789068426640514777096) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798452) (lf 9076626836764408348708) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47830836371475) (lf 1144021520621748288) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007679) (lf 7896125303430559924288) (lf 1007679) (lf 1007679)) (node (lf 14564384969) (lf 6493893502061884063756) (lf 14564384969) (lf 14564384969)) (node (lf 8523849825) (lf 891813888269008952) (lf 8523849825) (lf 8523849825))) (node (node (lf 12148056197) (lf 98961684070416) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 1130537656418992142) (lf 614467) (lf 614467)) (node (lf 843877) (lf 7969786151448175050766) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 9076870070726705397868) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458639373) (lf 1130517868833275972) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413930401964) (lf 7969822184643240591382) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9961448981879765196806) (lf 1135014319085289502) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103916265447573) (lf 9298167915131978907694) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 8707538817509052563464) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 1062939679261524004) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825393673) (lf 1144026463994478659) (lf 3825393673) (lf 3825393673)) (node (lf 4362575917) (lf 9371909869724328706120) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 7305649320498383061004) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 8707755023276515573828) (lf 3326211) (lf 3326211))) (node (node (lf 15503646887) (lf 1008911876090232848) (lf 15503646887) (lf 15503646887)) (node (lf 1026930679425286276) (lf 747680004065943574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 972855591817641998) (lf 1925283) (lf 1925283)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 7896071249239915102252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1130533262801600592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909421) (lf 936831192845123606) (lf 909421) (lf 909421))) (node (node (lf 26939175837705) (lf 1135002771931029550) (lf 26939175837705) (lf 26939175837705)) (node (lf 30239992635415) (lf 9371909858729212428340) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 7305739390291907379208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510779576) (lf 7305739412282139934768) (lf 16510779576) (lf 16510779576))) (node (node (lf 1548437) (lf 1144037459110920259) (lf 1548437) (lf 1548437)) (node (lf 1564735) (lf 9371954913417183887446) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 7969876222341210996748) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 9076861041537218084932) (lf 3244303) (lf 3244303))) (node (node (lf 101166882275492) (lf 1135024762163740688) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 1130538756467507222) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 738671709728833556) (lf 16443547845) (lf 16443547845)) (lf 3227973))) (node (node (node (lf 1122313) (lf 109955995164688) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 16040845511) (lf 1130538762373087342) (lf 16040845511) (lf 16040845511)) (node (lf 860209) (lf 747687705076613156) (lf 860209) (lf 860209))) (node (node (lf 14161436819) (lf 900825489529700416) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 9371864823832450269238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 7969930263337716285448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548161054703836) (lf 972874283515314224) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843359) (lf 864785690750451728) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 1130534357481406472) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 8707538820807587446798) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 8781623070961850581072) (lf 3440927) (lf 3440927))) (node (node (lf 59926403964941) (lf 7084360459103108497438) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333810761) (lf 1130534359494672422) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 7969885233938512265236) (lf 16040911047) (lf 16040911047)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 7084369466302363254814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 1130504673351368752) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 972858890352525332) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13490004101) (lf 10939432976) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 9371756733043346669614) (lf 1466419) (lf 1466419)) (node (lf 999913480043151502) (lf 6493884492663606050824) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577896691) (lf 7969786163542802956324) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 105558753960000) (lf 12147925139) (lf 12147925139)) (node (lf 4362543157) (lf 9298122883533751631926) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 972852293282758664) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8781713125362212110384) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 864786790262095888) (lf 417827) (lf 417827)) (node (lf 9371810785588483047582) (lf 1130504670935449612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843297) (lf 6789140487533087719438) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1107999865462128720) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 7896125284738862252062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 1130522266074546232) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 747680008495218710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988677) (lf 864777994370547742) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 7896107279136445759534) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 666607518621007880) (lf 15101206733) (lf 15101206733)) (node (lf 16980549813) (lf 8781532974780047196196) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532423) (lf 963880277192015939) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 1008911876090396736) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 6493920523659648335884) (lf 761883) (lf 761883)) (node (lf 1024097) (lf 8707800052675719594040) (lf 1024097) (lf 1024097))) (node (node (lf 1368103) (lf 864791188308672528) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1130500273425743892) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 8707691943194918322190) (lf 1892581) (lf 1892581)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 9371729710346070769708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323595) (lf 1130537660042870852) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 7674728322658879438870) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938911367) (lf 1008913530458210348) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 7896071253637961613364) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 8707601867903835865096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 6789194543922755797030) (lf 16577781943) (lf 16577781943))) (node (node (lf 5973155861) (lf 138546787287107) (lf 5973155861) (lf 5973155861)) (node (lf 11658900736126696718380) (lf 1144026463994544204) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1728715) (lf 9002749775282748817420) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 8707800059272789360708) (lf 3547567) (lf 3547567))) (node (node (lf 11879637157) (lf 963880277192015888) (lf 11879637157) (lf 11879637157)) (node (lf 12027664485213765386246) (lf 1130504671606538262) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 7674521155976508391444) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 918828887621337132) (lf 1450033) (lf 1450033)) (node (lf 16040730827) (lf 1130533263338471512) (lf 16040730827) (lf 16040730827)) (node (lf 7449944113) (lf 8707836062781040951318) (lf 7449944113) (lf 7449944113))) (node (node (lf 10035389090457605750796) (lf 98966985932852) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107859607) (lf 864791189650931766) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7674728314962298044424) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 7305793455477668479024) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 774706000279355408) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 1130484879457419272) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 972854492306014220) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 9076734941847163109446) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 6420241643651337650206) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 90166933094427) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 8707655917696434176020) (lf 7449944167) (lf 7449944167)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 9297978755151535980574) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 1130522265537675312) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288176133265261412394) (lf 9076861015148939018260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 80396297311661228071944203) (lf 123151745310736) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 7896026214343152943150) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770662473870) (lf 7674476113383164837896) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880243) (lf 9002803831672416895012) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 1008911876090257472) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 7527172407557188288576) (lf 12953526453) (lf 12953526453)) (node (lf 6510288983) (lf 1062924286098735112) (lf 6510288983) (lf 6510288983)) (node (lf 140204310388927) (lf 7674728341350577111096) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1466531) (lf 963865983540641808) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 1130537656284774412) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 738668411193950222) (lf 15101321433) (lf 15101321433)) (node (lf 3162407) (lf 1071975465952804952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 1008893184392724510) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 1071957873766367259) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 7969786155846221561878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025196665124454420) (lf 9298077843139431333934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 7969930278730879074340) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 1144024264971190339) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 9298122889031309770816) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 7231799293808627335180) (lf 778267) (lf 778267)) (node (lf 1729451534465105984) (lf 9076770962947600744504) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 10847144912193109418018) (lf 1008906378532012048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943860034904130) (lf 1130512368053829652) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 7969876223440722624526) (lf 1876131) (lf 1876131)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3342711) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 138001997692998) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 8781532967083465801750) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 864786790463569966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 8265042163909842763828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 6789194527430081380360) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 7969876236634862157862) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261056277933637652) (lf 1008923970718318659) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980123837) (lf 9372081008709192351820) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 7969786150348663422988) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8707836088069808390212) (lf 3326217) (lf 3326217))) (node (node (lf 11879637129) (lf 112155823800336) (lf 11879637129) (lf 11879637129)) (node (lf 14430052551) (lf 1130517865746268182) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 6125057704176870785044) (lf 7852630117) (lf 7852630117)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 94568939094032) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622097) (lf 1135001672419541036) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027382927) (lf 138004547862632) (lf 14027382927) (lf 14027382927)) (node (lf 893033) (lf 9076861016248450646038) (lf 893033) (lf 893033))) (node (node (lf 1543675923) (lf 864791194952532022) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 9371810780636921724982) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 8781532959386884407304) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 8707746005082144538672) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399822) (lf 900806791724777488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 1130504670667014152) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 6124994650483552600078) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 9076770970644182138950) (lf 3375385) (lf 3375385))) (node (node (lf 11611234443) (lf 9371720695450234617886) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 1130504672680280102) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 7305793440084505690132) (lf 7986864231) (lf 7986864231)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 864777995511398430) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 1071953475719790619) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 7305649325995941199894) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820592747806859) (lf 139648916504592) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308953267) (lf 7379562416274619760686) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 7969633025762309292040) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415253) (lf 7674674287159932289060) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838725143) (lf 1135014321366990912) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 9298059838636526469184) (lf 499763) (lf 499763)) (node (lf 5973385289) (lf 9003074032256896827400) (lf 5973385289) (lf 5973385289)) (node (lf 1148555359906676926) (lf 9076680890955053170744) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12148121765) (lf 819754091852234768) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 1130522263255973902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 747675610448707598) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 9076861052532334362712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 34637904994319) (lf 9298122870339612098590) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 1130512371275055172) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 9002803823975835500566) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961376916589078724614) (lf 1008913529518686238) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 99517816152213) (lf 8265105211006091182126) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 7674521149379438624776) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086115580952630) (lf 9002947946860493013028) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1543675913) (lf 1008918473160097859) (lf 1543675913) (lf 1543675913)) (node (lf 1126004373065187498) (lf 9372081002112122585152) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 6493992581253686394892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847))) (node (node (lf 11745419399) (lf 918839882200645648) (lf 11745419399) (lf 11745419399)) (node (lf 1026932878649893058) (lf 1130534358286712852) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892515) (lf 891790798524825614) (lf 1892515) (lf 1892515)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 7379562415175108132908) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 1130538759688732742) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 891795196571336726) (lf 17114718383) (lf 17114718383))) (node (node (lf 26939175854089) (lf 1008901984982138926) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 9298077846437966217268) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 7969786148149640167432) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577667257) (lf 8781623047872106397734) (lf 16577667257) (lf 16577667257))) (node (node (lf 221203) (lf 1135030259721961539) (lf 221203) (lf 221203)) (node (lf 1548461) (lf 1144037459110920276) (lf 1548461) (lf 1548461)) (node (lf 8389369941) (lf 828739304229896204) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 1062957271447568452) (lf 3244301) (lf 3244301))) (node (node (lf 12416491657) (lf 138546787287056) (lf 12416491657) (lf 12416491657)) (node (lf 14430036103) (lf 1130533258909286422) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 7305649324896429572116) (lf 16443613413) (lf 16443613413)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 105564055535632) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 9371909854331165917228) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 1130534364192292972) (lf 16040681671) (lf 16040681671)) (node (lf 892977) (lf 7305658340891777351716) (lf 892977) (lf 892977))) (node (node (lf 14161191059) (lf 1008906383028650038) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 7896125297933001785398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 891787499989942280) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566573) (lf 936845486496284720) (lf 8389566573) (lf 8389566573))) (node (node (lf 12819095695) (lf 1134993975837704208) (lf 12819095695) (lf 12819095695)) (node (lf 12953575583) (lf 1130522262853320712) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 7674521152677973508110) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 9076861042636729712710) (lf 3522841) (lf 3522841))) (node (node (lf 8633859947400709554314) (lf 7527055295275178770462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 1130522264866586662) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 8781532965983954173972) (lf 7986798631) (lf 7986798631)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 7896107270340352737310) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 1130538758212337712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792478797) (lf 9076536757075279380502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740152582149) (lf 810737553727979550) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987412517) (lf 8265006131814288850990) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 7231790284410349322248) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 7305793448880598712356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447049751) (lf 918844286085726280) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 8265060184905422045248) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 7674485122781442850828) (lf 15101272265) (lf 15101272265)) (node (lf 8523849793) (lf 8707755016679445807160) (lf 8523849793) (lf 8523849793))) (node (node (lf 15369412773) (lf 963869282075574288) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 675621316220600340) (lf 680003) (lf 680003)) (node (lf 942181) (lf 7231952417295469838350) (lf 942181) (lf 942181)) (node (lf 3457325) (lf 9076897092324469669996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 9372080983420424912926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 1130522266879852612) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 828744801788035094) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448981879698046982) (lf 1144003926154002462) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 9371954891426951331886) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8781325793804024987656) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 1071946878650482724) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972877321) (lf 117653516222531) (lf 5972877321) (lf 5972877321)) (node (lf 8389140541) (lf 9298167929425630068808) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 7674584201973245181964) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 15503515783) (lf 1135012667535654928) (lf 15503515783) (lf 15503515783)) (node (lf 1026932878448541828) (lf 1130494776001740822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 8781623034677966864398) (lf 1990851) (lf 1990851)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 8265006130714777223212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1130534362313244752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 8707800033984021921814) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361882121) (lf 864790095440904244) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 9298167918430513791028) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 7674674271766769500168) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306548920) (lf 7674674293757002055728) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1810581) (lf 1144037463741677664) (lf 1810581) (lf 1810581)) (node (lf 4362592311) (lf 9372081014206750490710) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 882782499758440460) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 7969930297422576746566) (lf 3375377) (lf 3375377))) (node (node (lf 96768164659336) (lf 1144031961552699408) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166964805) (lf 792723697592205339) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 8781388850795878055956) (lf 16443547813) (lf 16443547813)) (lf 3293509))) (node (node (node (lf 1140924423) (lf 109964249595920) (lf 1140924423) (lf 1140924423)) (node (lf 106114751783085) (lf 7084360467899201519662) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907023) (lf 1130538762775740532) (lf 14966907023) (lf 14966907023)) (node (lf 7047094321) (lf 6789194542823244169252) (lf 7047094321) (lf 7047094321))) (node (node (lf 945853788350218387) (lf 900825483422752832) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 1008906378532257846) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 936823496263729160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 8707836077074692112432) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843393) (lf 94563637493776) (lf 1843393) (lf 1843393)) (node (lf 17114325175) (lf 1130537656016338952) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 9002686725987477143566) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 9076770976141740277840) (lf 3473695) (lf 3473695))) (node (node (lf 59926672416805) (lf 7379508364282998194206) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852041) (lf 1130537658029604902) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 891794097059708948) (lf 16040911015) (lf 16040911015)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 7379517371482252951582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 1130511270421233712) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621353597059760200) (lf 9002983966861419020308) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 109960357789828) (lf 117653516083216) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 7084369475098456277038) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074081079438) (lf 6789032397843495747592) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662547) (lf 792723701350400036) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 963875884313002048) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 9298167919530025418806) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 8707836055084459556872) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800687) (lf 9003074054247129382960) (lf 8523800687) (lf 8523800687))) (node (node (lf 1351843) (lf 900815587817930768) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1130512367516958732) (lf 1581121) (lf 1581121)) (node (lf 6510321753) (lf 7231862345302922264590) (lf 6510321753) (lf 6510321753)) (node (lf 3260709) (lf 8781713142954398154832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 8265060166213724373022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 101163324997688) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639757) (lf 6789194535126662774806) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472325) (lf 900806791725080606) (lf 13758472325) (lf 13758472325)) (node (lf 93089501971846011145191444) (lf 8265042160611307880494) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 8707529810309797806088) (lf 15101206729) (lf 15101206729)) (node (lf 16443547829) (lf 7674737337554715590692) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 963880284506996808) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 1135012667535818816) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 7969660049559096819724) (lf 778323) (lf 778323)) (node (lf 1024065) (lf 8781587028970692018232) (lf 1024065) (lf 1024065))) (node (node (lf 30239724199943) (lf 900819985864507408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 828743699054944276) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8781478919489890746382) (lf 1925349) (lf 1925349)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510375) (lf 7527082324569524437036) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871749) (lf 1130538759554515012) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538450182190) (lf 7969876227838769135638) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671480967) (lf 1135001675037114412) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 8265006135112823734324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 7305658325498614562824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577650871) (lf 7969786164642314584102) (lf 16577650871) (lf 16577650871))) (node (node (lf 5973155849) (lf 139648916504660) (lf 5973155849) (lf 5973155849)) (node (lf 12953559221) (lf 9371909871923351961676) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 9076536751577721241612) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 9002947964452679057476) (lf 3178761) (lf 3178761))) (node (node (lf 12416508069) (lf 1008916274136809488) (lf 12416508069) (lf 12416508069)) (node (lf 12027736542807803314182) (lf 1130511268676403222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 7969669061156398088212) (lf 7852597349) (lf 7852597349)) (lf 3277117))) (node (node (node (lf 9597689991) (lf 3277185) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 8265060173910305767468) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415695) (lf 1130534362850115672) (lf 14027415695) (lf 14027415695)) (node (lf 909393) (lf 1062931982680129558) (lf 909393) (lf 909393))) (node (node (lf 10035389090457605750792) (lf 963869287243235380) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802102669463) (lf 7896071254737473241142) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 7674728336952530599984) (lf 1040507) (lf 1040507))) (node (node (lf 10551816850382935736334) (lf 783713199668314128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1107962482066784268) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 972886378143219782) (lf 3522833) (lf 3522833))) (node (node (lf 3154485291) (lf 7527046288075924013086) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 90168208719908) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7674674278363839266836) (lf 7986815079) (lf 7986815079)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 9371765731446508404766) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 138000521297968) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 6125057705276382412822) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 123158389325840) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 7969624018563054534664) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9076590807967389319204) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 1008913531800387648) (lf 3691175955) (lf 3691175955)) (node (lf 12953526453) (lf 900825484228100160) (lf 12953526453) (lf 12953526453)) (node (lf 5973401673) (lf 1071931485487693832) (lf 5973401673) (lf 5973401673)) (node (lf 1148555360443678942) (lf 7969876246530466807864) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 1008901980485435408) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 1130500273023090702) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 8781388847497343172622) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 1098997064119681112) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 1134993975838146590) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663115) (lf 1130534360702631992) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 792716004769005590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 1008893184392323102) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9371864819434403758126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 6789077433839769534472) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390070) (lf 936838889426518052) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 963870385950048390) (lf 1144024269602144328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 9371909865326282195008) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 7969669056758351577100) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 1062950674377801784) (lf 3162371) (lf 3162371))) (node (node (lf 10847144907794593103878) (lf 1135007169977434128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 1130522263658627092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 882783599270068238) (lf 1925351) (lf 1925351)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 7527091331768779194412) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1130533262130511942) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 9076680872263355498518) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 900815593925050414) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 7231916385199915925512) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 7969885243834116915238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1261056277933637640) (lf 1135024764781297750) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058221) (lf 1135024762163740756) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 8707655913298387664908) (lf 6510321741) (lf 6510321741)) (node (lf 3358987) (lf 8781623064364780814404) (lf 3358987) (lf 3358987))) (node (node (lf 12416508041) (lf 1135019264605519888) (lf 12416508041) (lf 12416508041)) (node (lf 13490512007) (lf 972859991139221526) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 6493992585651732906004) (lf 7852564549) (lf 7852564549)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 98966985670672) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 1144008871808499756) (lf 4362477615) (lf 4362477615)) (node (lf 16040845521) (lf 138004682096744) (lf 16040845521) (lf 16040845521)) (node (lf 7315726417) (lf 6494001601647080685604) (lf 7315726417) (lf 7315726417))) (node (node (lf 82814444134824463330082835) (lf 900819991971561526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322647) (lf 8265042165009354391606) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 9076680864566774104072) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 7969885249331675054128) (lf 2056435) (lf 2056435))) (node (node (lf 10671546511) (lf 918821190502694928) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 1130511267736879112) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 6789077437138304417806) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 1062958370959196230) (lf 3408153) (lf 3408153))) (node (node (lf 15772000427) (lf 6641611579735509680158) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 1130511269750145062) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 7674728321559367811092) (lf 7449927751) (lf 7449927751)) (lf 3539273)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 7896071241543333707806) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013001) (lf 1130534360165761072) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 7674584207470803320854) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 139646432993296) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7527136368864564609070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 5534689829625983565832) (lf 53331750395921) (lf 53331750395921)) (node (lf 64329148440629) (lf 7969822192339821985828) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691175943) (lf 1144019869408149568) (lf 3691175943) (lf 3691175943)) (node (lf 499755) (lf 9371846814931498893376) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 9076861008551869251592) (lf 6510288969) (lf 6510288969)) (node (lf 9408965512754617893054) (lf 7674737348549831868472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611185285) (lf 864790088797028368) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 137998239596558) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 6789194530728616263694) (lf 15101272273) (lf 15101272273)) (node (lf 3326247) (lf 1071986461069115496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 9371909846634584522782) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 936856480001851419) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 7305739397988488773654) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961448974183116652550) (lf 1134996726899245086) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 9298122879135705120814) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771729391762) (lf 7969669054559328321544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114783987) (lf 9076734923155465437220) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825393685) (lf 1135019264605519939) (lf 3825393685) (lf 3825393685)) (node (lf 1548349) (lf 9371864833728054919240) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 6789140486433576091660) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 7969885260326791331908) (lf 3293443) (lf 3293443))) (node (node (lf 15503581351) (lf 105558753935376) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 1130537656821645332) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990891) (lf 7969930266636251168782) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 7527136367765052981292) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1130522267685158992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 8707754997987748134934) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898505) (lf 1008913530592428078) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 9371864822732938641460) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 792708308187611144) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443449529) (lf 9076861025044543668262) (lf 16443449529) (lf 16443449529))) (node (node (lf 221195) (lf 1135030264486920288) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 1144052852273938516) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 8707691942095406694412) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 1098986069003403332) (lf 3162383) (lf 3162383))) (node (node (lf 12416589961) (lf 139646433132560) (lf 12416589961) (lf 12416589961)) (node (lf 8486466154191170060422) (lf 1130534358420930582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 7674584206371291693076) (lf 15906676933) (lf 15906676933)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 105557613084688) (lf 13355901063) (lf 13355901063)) (node (lf 3288702993) (lf 9298167914032467279916) (lf 3288702993) (lf 3288702993)) (node (lf 13624729743) (lf 1130537662727225452) (lf 13624729743) (lf 13624729743)) (node (lf 7315529777) (lf 7674593222366639472676) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 8707754990291166740488) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 8707800048277673082928) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552427150) (lf 1144001175226662928) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114341567) (lf 137997836943368) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 7969669057857863204878) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 972891875701358672) (lf 3359007) (lf 3359007))) (node (node (lf 1417261) (lf 8264925058224903012382) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 137999850209318) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 9076680871163843870740) (lf 6912794663) (lf 6912794663)) (lf 3490125)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 8265042151815214858270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882211819656) (lf 1130511270958104632) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8389501005) (lf 6494001593950499291158) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217707533) (lf 819744752982736926) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 9298023799943902789678) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 7305577260705321746440) (lf 5436416017) (lf 5436416017)) (node (lf 16980549875) (lf 7674728330355460833316) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488019) (lf 109962102210632) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 9298077853035035983936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687688) (lf 7969633027961332547596) (lf 123159866687688) (lf 123159866687688)) (node (lf 1040481) (lf 9076689898154307928120) (lf 1040481) (lf 1040481))) (node (node (lf 15369281669) (lf 1008905279020367888) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 1130494775867523092) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 7305739393590442262542) (lf 942183) (lf 942183)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 6715398563727063498796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 138001863475268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 8707691947592964833302) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96217938911371) (lf 1144001175226966046) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 9372080992216517935150) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 9076473698983914684424) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783959) (lf 1107975676206317604) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155863) (lf 123151745450051) (lf 5973155863) (lf 5973155863)) (node (lf 4094074925) (lf 9371954905720602493000) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 7969732107153134878732) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360903) (lf 1144019866924613648) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1130500273559961622) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 9076861011850404134926) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 9298023798844391161900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1130537660848177232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 8781587010278994346006) (lf 7449976881) (lf 7449976881))) (node (node (lf 44533509398541) (lf 900818892459933748) (lf 44533509398541) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 9371954894725486215220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 7969822176946659196936) (lf 135804250415315) (lf 135804250415315)) (node (lf 16510550200) (lf 828759095439196208) (lf 16510550200) (lf 16510550200))) (node (node (lf 1548429) (lf 1144052854756982908) (lf 1548429) (lf 1548429)) (node (lf 4362592303) (lf 9372081019704308629600) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 9076680866765797359628) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 936857581124190278) (lf 3408145) (lf 3408145))) (node (node (lf 101166211170440) (lf 1135030259721961488) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 792723702625468452) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 747678908983590932) (lf 15369543845) (lf 15369543845)) (lf 3342661))) (node (node (node (lf 4899086345) (lf 112161125400592) (lf 4899086345) (lf 4899086345)) (node (lf 12953460911) (lf 7527082325669036064814) (lf 12953460911) (lf 12953460911)) (node (lf 16040648847) (lf 5239505895649074839560) (lf 16040648847) (lf 16040648847)) (node (lf 663601) (lf 7231916400593078714404) (lf 663601) (lf 663601))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1135007169977679926) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 8707800026287440527368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054572732) (lf 8781623053369664536624) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15033958558) (lf 963864884028997648) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 1130538755527983112) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 9076473702282449567758) (lf 2089183) (lf 2089183)) (node (lf 3490079) (lf 1062963868517335120) (lf 3490079) (lf 3490079))) (node (node (lf 59926672416781) (lf 8264952079822667284510) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 1130538757541249062) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 7969930269934786052116) (lf 16577781959) (lf 16577781959)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p26828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ab40a291059bae440e0208086a1eb019487a50bb80ca42ec83051018d8e13fa87fc39f077543663ec885300ca436287ec32504b143ee01f8086a1f30b5c0d850f78a8a13e2877c45507790aee1cf804921dd0ac615d82b1066943d685b90b520c3060c83050f380b24172878c39905ba425486390b5a16a1f9a877c455077143b6276854aa1d705bc09650e98af2152a85dd0bb0f2d439e2f7905aa08b41143cb50e5888e152a871c05920b5438635b85c0a1bf016485b42ed8d120cd2174c2e905da0cd286ec1411bae05bc83b50338f922132412c853104a168a3eec1351c2d1be631a86390df240ca39cc7390fb9436e026906ca1b31f8c82e50d78306015c830c5f520c143563078638a1a70e5c01883b0a1a3132c169812ea19f17dc827505383e60cd235ad0530fb11ac635a859f0d61433601890a6a197060c2fa82dd0361432609d8e16a18f060c2fb81b0a18b216440d858aa18700b482750c182de362a85fc231035d42f63f390b5035d42ee3e487e920b942e60a38e94a16f0e642f984cd07913ea626b86830d65085e005801b1f51082e10b820b066902c60588008a16b205c3ca50b38b6e195a272c5c50c0d138627284e10a9542c68558606a15f181c856d05b215740ec41550a9846606ba853c3970b9e12ec1d850a58e9a41163e487e920b50f161cc83c48a030e84204904489ff13fc29f8500a1471a142ed85c0897b12f41d850a180d6021a84fc5db208d42761cf8fa8a1370b74806509987b2101c30385c91d3d425e017802b1a7942562f984d70791424e0b99076a123205c3a542fb8bfe01b41eb42f985f20ca417d508f807e41a2818c181206140360c1900ca11b04bc0078086a1171e44844c8470eb5421e2de85b109d20f5a842c00f001604a2841c00b025540362f5806103610b4635f86c102590b36168832305993f562bc83cd09f10cf61c08fd482630cf419c833b149504b60988017025918fe360900c8c7710a424245a78c7e169c31d485d90ba1e7641f879ca10317a4303507f83ce090a83ec5df034541ee17882e703b541e61bc82f2a0ef03c409550758b4a169c32b4f7b9ef63ddc32c8f78a0e71f2441950718bae3f12837c8510fc2416a836c0f1021141ae04780cca0d3023c0564ef99f820cd434682969def3bdc77c86591de940fe18f903f10a9419e0c481c38c02070a832c39f0ab20ef23e2c31f0faa1f12430c2e310c21ede42787b6a0c70e7c2ef83bc9083214c4205035a06a195a0f6c18b03da009a827c059209d418616c81b0a0bf00642e0505d8bee416e1cc83c690870e6403283c88f0f1e1c41d8842a0b306242fe85c0a0af03e427084b6a0ab15d4242505390a61d22828c7a91055413e1cc83c7209b02043f088510e8d412e1ff83e516e1216e42d87fd909e1ff2824c0cd0909411e1cf8415208b01141dd50438b821bbc345854aa08301341dd503f90be1ef21d7c397075d40f61cc83c2a07721443f041918302064281cc069010d1a1e3778686a06f0e5c2e483f1075d40d60f58334a067083419a46878d0e152a818c29f0b9600e40c9502f8b920fd430347158b060e0c38a502d892e0392366c6ed0af61b34389502b82a60d9c089816aa0530ddc37686b70e251c0637683770aee1c4c2fc834d0ab61c043078006a04f15dc812c6ed06ee1c52811c56f02a604540b4902189b6407e39f877aa03b1c6451d501ba0362ccc38c8b30a0371c843938b5ea033157c3805017885a1bc42bf86490e2a0cac30c40078dd61bfc38086850baa1702001c007000610dc0505015809a0eda39ac0090e6a1cca809c6ed0d6e1c4c29f86908ee3213c3b8501187021c5a807c5cb03213fc61d08ff0a01b0df4388500b8d661674303424982de4014098812b06f2092407b80f9066a11dc23e83910a9640262ae817e852b0a5419a500582de40140665007809a0422802c01d0255400e428882aa00303c409747178dda1c5a7fec39f1ff93ffe2d985a51ffb0ef425183ba9ff7175c22983b4908b175c22983bc8e731ce44224ff988c611a4277854a9fef1e144164ff58bbe013c1dc4ff382de04a400e80cc8f0b214c3c24ff189d2102c1eb4fef81e60cd27f6c0f11fd7012c3c5c2c502111cf639e878a9fd3152c19381629fcb156421484a508b13f662368fe48eef3f643bb4fe78dda1c527f2c46b04bd3f8e37681c30bfa180438b4fe18312070a7efc0f102513f763928a9e9fb7032c12f4fd990be20627ebc1eb04bd3f56376857f0caa1c527e9c1890c06070a3aac8470ea93f4637587009013214c3ec480390be200a3cdc8590f35201e41088088e7f1cfc4034fcf901220843dd4fcd8fba205c3c44fcb86261b7a388c6ed0e213f263038fc78fb2214c416498784f209bc4c34fc58c1e18da503c1eb04b520f61b78a068e831d0441e4fc3862a0b8a7e0c18b031a0cd27dfc1eb044910ae215854a9f570d747d547658e821d8c07247438e861d927dec195069e087a7ddc2ab1f731f343d6c8590f593ede1d183a50a953ed625784da9f6718841034fb1895a152a7d7c4b70a953eb61a78195044d3eae14382e29f53176c1dd48238f061ea6428878c8e8b1d143d447318e62208c2d147a5907e1e927d3c07b03c11e8642f87a090af216442b4fa58f963e8e42f87768eff20843bf4fa1869e08827cfc42d0905) (q (ReplayFast.packedGroup 6 0x3abc75383bb1d5a0fa43cb90038bd243048019080a21b022c05e50f99d5e43be33d8e82a08b3abc75383bb1d5a0fa43cb813f0fc243c474a85c71d6e1b4c75a42bb8bae0aea3f0c1830bd20e64840882b10a21e343f0911703610eee7538eaf208a0f641ef8e9f016201141cf8eaf0776175c3368eb0a08b3abc86e90451d4d42660789098a1cb0a6408447978f2e39da86ec0b11d5e171c2e48eb5213e3a7a3cbc0b1226241021e3c7c90f2d0ec675783e90bd20f1c2fc83b0a1a30dfc0bf50c183060e643c687e1036243441e4509985e204ba828c041207141162f490aea08307347414faf88521172661c045108b019c04348338bd241123fdc03b205e3f1c25e47dda0c209368288606849310a424140b199863abc05883f91d3e0e7c2008ead07da3a9c1ec91311d062f8c3fd87dd009a40541dd85a90b4a176c75a88330996139c2748eb71c2e179c12686830d66212441d8793201a0922419cfaf0a3d1f766618eaf01620fe474f839f08023ab41f68ea707b21f74274807707ae17ec1d847dd8fba330a3fdccc31d5e02c41fc8e9f073e100475683ed1d4e0f643fd804d0776169488d8e1709d244ea3fdd11f19851d2e42c87fa8163330c84c8e7700ae3abc84c8e770bd641041d08833099602c47568cc321de375c8608e1709de13dc27a80771d6e402c1698fdf21ba3a7c3a58844a1bb3abc817874b9062205c3a5914ea133443484c44bd872e172425e50419066132c0588ead19863abc753841f073217a402c83c90fce205c41881431bae420481785c31d3e249e1cf9040908b01347578be30c0e13942e18eb1077a2114872483381623ab48988e8319863abc84c90dd21f23adc2f3911901e2249c03b81cb200239dc169818300ae06c43cb87c910664502493d1191d5e43e475b85e721ba42640588ead19863a9c20f8059216e13343f38927102e0c2c4189001205e181c0058e9f0b860eea88cccc3016244b475650f9a1ba426466182e721de375c800805100ee01bc7538d8b228e4532877c0b11d5a050c66150dd9c2e43060588ead027a330a85cc399227942660588ead2172330a84ac42d0c691cce343854b01f212da1e3ceaf0c0e13942e38eb11d6a428c30783b18cc23aca058d1311d06330c75783c70162132c27384e91d6e385c02a813b1d2a09348058248849b0b7412440b1a2623a0c661824d0162015c124c1cb1ced02c612683c722623a0c6618eaf17c643bc70b80772182437475b85e7212a375c01680810492362c36b8eb50b8e181c41588510f1a02c430185fb1cee3acc080c183047606ba058d0951bae01dc1d083d7039639dc0c18eaf080e426474f882d10560e5c2e4885310a21f64399878d076206bc08080b0a12b01dc757900105a60b9473b8183212a06c2860c3c721de385c03b83a11d5e1d343a590c10f92205c73b88330f2a060c2f581b105a604bc00786072132170c2e483bb1d3d43ce1cb83b0a1df093475790c11cee17ac86e8eb7213642563cb87c91066425430350dd8daa0932864c4750a954306886824d99863a54126805100aa014c70b90dd1b15093674a911d078e01dc1269151198509361e383a122623a0c6618eaf0e9a43043e4805100ae015402988331cee385c6c58603049a0f5c0e18eb70bce4262860c3c7074244c47418eaf0e9a1d2c3e4881710661e54864807721823adc2f39061213239dc30183d6a1833abc2ff912b213217942f58eb3223239da84bc183036116760c185eb21f10f1e6618eaf1d4e0e642f480590b3a0f1c2659153079142562e39144878f3a9c6618059212a385c8aa8e7722920f1c6618059025a43cc3f38817106243bc84b90c0a1e743cc66150ef9d5e42042e48e9f009243ba1e3ceaf0bd20e6416983c7218d45268a48ea6a2ab3a9c2ce910da262072c7415095a21a3adc753859d198601641cc8eaf212a454e3f38817106244d48a2c6d71d69446612781c2a17b060c873823b2179443675386d50b39212e2f490a4878f1e5c3e483c68b3b3a5466180591d5e17a41cc81df228a132c1e487e70fc2205c428883110961d1c88c8e1709d601d475b81412102375c2ce86b302b20b4c84b910ca28b077c74a8cc300b2447403a91450f921d348a8c1411bae41dc8a7c16f1b1645360ac90979a7a425c8a5c0cf01010f1e3f483c6838701d40c482f1038543be1cf8eaf0bd2420427285c321de3ac28a4ccc300b2451e3a687c9228b1fa475791438bd2416a805c5eb030606c43cb87c9106621348055141a05e181c74f85c71d6a0b04803513f8186009a89ec4cf079142a60c190a8a27701dc1eb4faf8ab20f5c00b84290aea3eba89cc5eb217d43268648cc2a26f036c04050c5a18a1fea89ac5c7210144ce2f490aca26319ec757512f84220cd2876c1591a7941ce839874ca023195480844f389e643b2414c7970b461f24414512d8286375a23ec47d0a9544ae1d0807709ee0f5a894c06d010d122e214854a890f121c2a0848aa24f173c261869ca24b21443ab47dd8fba375a88fd11f1d29448e0b7812aa2430114043511f8282375a3dec85f0f7a0c7a88ece1722373a5488cc13b198542fe0c190bea22f04641e45115a01205fc889c5750b3144460bd812ca21f0b5c863510da1823f7a884d109010d40ce35990330f2d442e36382f8a213010409b8dd6a20f) (ReplayFast.packedGroup 6 0x3a74069808b086e1a143ed87550141350e04480692072011401f800f02560594097837b00821d5c4298ff50b02122429d84291a8636346c7c6631b1d350e82080d31a82198c6a1504180d20b4c7e489c120820c2c74884371a6d410617e82f50646058a7e4cfc92032034c0459041046b08d475583f11d3941061eb88530bc63a9c02e9097204f1e4484480b4a03335041f88d38a02b0fec1f78ea2a02303c48498027085e1222807c30b0259401602e91389ff717ac0d74ff58bf60f5a7f9ce9907ca3a4a7f8cd8d07ca36227f1cfd31d3e19f475b83db05763a8a7e9ce8107ca3a1a7e4cd8d07e2361a753ce7b07e239ca5f3ce8707e239fa5f2c67d0cd63af2491cbe30e7742d470b4685886e40da269c6e10d0a1b7a11ac3e507b63a8a117c05f1d5906167538be2816f0e640858e871b1a2f945f38ebf1a82376c02f85f3011600cc82d87e50fd2422405b80b5045e08d40b2812b01d61cec0c2892309a605ac3bc8751066e058a7d9c5d707713eae17881c30caa3aee36786850dc13ade33e86771d753ad60a28dda9d6714fc2a284849d6310dc01b85c91f9240da757c0b7211606ba42cc8591d520f9475c4ead97c617dc1188ea78fd20f1c0d748518a6e214274fce810cfa3aaa433c5750c75217e6ed83e51ba921661fd83e31d55214e30183d690a314ec24246f98baa1be2399cfb70e65213e037908c8fbb17ac3ee45ef8bde42f2424c04f20c520fe0378ff2907701bc802483783123f8a41ac3431f6508a61cf8228904f01d484c482187d244d240bc057217d20561cf90a290270194878481180ca443a3fbc181201d1c06380902682cf054c0b3416d82a605b237bc6e50ded064e0c08192875b0e5c1d647d585fe3eaa0b5c15302d505a60a981688357060c0d543c987320f220d7c183035d06b60c181ac8e131b9c38443cb87320f2a25ec3f509791e063ea87808eeb1f543ba47678faa1d9a397c8210e5d1f2641087f68ee720843b9473b8f921cea3a6c7c90e991cde40b87368fcf205c3f347f5907e1fd23b1c83f0ec51fb642787ec8ed721643b5475190b21d423a7c8590e9d1fc642c87f08f7f217c3df40ef90be03ba046c85f01191ece42f87b2868b20ec1a2480f9076219a406c83b10911d4e429875280132144004460d906e18323e3c8350c19168e41385a28a6b205429a47c3902214d23e0c8130a691efe40685348ed7203c29a43458f8e0d1218fc7c3063d1da63e0831e8ea31efc18f40ef8ed203ba3a7c76b01dd02363a7808c8e5f1d4404640098e5e002239bc73700111cee39d80089d2b16dc31b4e8380be439a73bc077210d385e03290c685f70e8417d4dd787d6437a6c5c18720f934f61d2905697c7019482e47fb8dd640623ecc39f20291e5e1cf8ffa8f1b01dc7f846918dde1a420fac18b03e91c3e376870e8e271bb438941a3830e068a1dbc39f076d0ef61cf83bc8c331bc430c46ff8dd61bfa37ec6eb0df91bee37586fa87af0e841eb4297831a0a5a25bc3a5096d1c0e375870287730e7c1dc43b5873e0ed23adc57f20211d5e2ff912a8d9b0df436647158dda1c521e1c0791fa50eee1cf8ff4858717ac4234229889e0ee2058c32f06560bd2044c0891d4e3abc16180651cee02c40e690ee836317a41cc90b107850226058822900d20e840d881cf1d2a0eec2078ead028a375c07881890082009c0448eaf08123a7c2e483d9079a426483b8eb702ca05bc2f38d8b0c0e20ac42887570f1a1d6c820478d9d5e02c411481b1039e3a541dd840f1d5a05146eb8069079a426475b85e707b2102474f85c921260e8407881890082009c2178607105a214c3ec8be30002429c3cb475b816a034487643bb816208a40e78e950c060e8403483d709d2441a0d8ceaf01621d6c2048e9f081e3ab41ec8e770bd608a43fd902f1bae20ac07888510f1a3abc2f58183016208a403483cd077604ac0d8816f00ba362a3adce770eb63a5475783a1016208a40348d3d1d5a13a41eb85fb1d66075c3328e829a7b3abc2f580b1045201a470b8e9f07ea1fec882475b9cee0e84058822900d234f417d83d71d6e17ec759875b1b16021c00791229c2f02c40eb8eb11d0534f611484e91d5a3abc73b85eb016201a4043804500823a7c6eb884787ea1fea3adc0b1045201a402e823b20c21e44423875b010e003c01f812b1a7a059488647979d6a0574399424d8bd6060c12681b0877702c42048e9f081e3ab41ec83cd1d5e17ac16980b1045201a409780f10ff6375a114c0b11c2e1e5c03590a11d2a04dc6eb910321423a5470b813f1d5a02c41ec840f0776018c753422384460c941144eb181623abc3388eb10bae1402850c0b1039e1e5e3cb90f903ae02c23cbce171cee01843cb83d91d2a02c473b8061058601b4884479787763ab470b813f1d2912f601d84bc8777385c1dd80b105860ec475b90dd1d5e1e5c822c5e7049a426a3cbc0b1039e39da1ddceaf01620b0c1d88eb70bce437470b8e950fba39dc058840f026e375c02090a08763103c1d084e705f50bbe3078634858702c41dd8ead21f20b0c6eb814503ae3a52161c0b1208a385c0348eaf1d4e0eec75683e90f2e17a45f1804101e2445c2e385c91d6a3a7c1cf810905820b0c74a90f521823adc428882b05de3f041d842ef85de05c40945117a08a385c07880b100d2))) (q (ReplayFast.packedGroup 6 0x43940c944618f6a0b8a22dc45b0a76118225ec5f700ca08cc0c2425784ae17f47f044b58d9e12d434680fc8177018c85c40058d3e1702001c0030eb20222001c003039e001205bc2110123184c04840058112362405b83d9000a02ec20a867f00be19f46c08e7e8177362405a8e87000a0efc05b8419000602ec0448eb71d723a6409f8e190bfa0e7c0c485d70c1e170474c8eb9097a051436e8ddb0d42436a25eceb9104e3ad205dc005077e121a002c0b7000a103c0018089039a3a7a002c003039e022400286791d5502e60f985c0800b02dc042800300d610246c48089000a34fc33e8e84800b00140448679143900161d081890112001406c8d191d0e39fc05d80b91d1e179c42381591b9d02ee8088e8b1b9e179442340058c060e84044800508ea11ec05c867917d23a6475a86dd02ba1cca05cc6031f5500160c490111b0a02243ed8fe1025e04b4115837f04be00740b2817303d6122421480ad1b1a12f43eb91250176001405c4d8d9cfe199475247db85e21f6c2f285e71d851f6e33187da9b1307340014a1d943a3a626c2ceb51d3136062f485c9215d351e2d786349a8716040bb4d418c2e024604881f49a7f3aac2078eb89a7740240b14d39886a40da69bc5590b3134ce21484569a47156c37d485f80c2167225ec4bd10bd2a961aa8162943b04fc70c485f8d0a348a3f2c5c920891f6e6ee88471d49000e0448003016a19fe33f8e86800702dc1ec81d7000602d473d8e9920ba3aac0eb8e99081e04fc75c40038112000c3acc6791b191d56415859ba0762f8a001c0890006350a019c68b096d000e0eb80b7010602141ec8003006602d45f48eab1cf63a6402f8be30bde3a9c49187e91d7a0b4c16c83c7025e04b475f81af003a03dc07c85f9045621442c0863b0a9602b430a820b0706195a05ac679011100ce00181d7016e020c1ec840f081200cc7388e991d2201742e480b501e204bc11ac2d3049902d674c85eb1d2d00ce04486791d7205140ac8dda801302b40b0848a800702dc044800307b219e47558e7b1a82017404580d317c6248c3f282d3211204b40b280b48007075c05b808307b202242078409046a000c0789077025e05941698a1d0012034c42f8d32801319e473d8d4100ba022c01b80b50eb242244048791075e166c84b400380062a947388e9905863742001c3971cf2376469f8eb90306017401980d301161a143eb87db00121d540014aa5828a37346918ddb0bd63ac211ace911d4205146e980f120ee04bc0b282d304692876820843710bf01746a088598b92093211acea31ce634e402e85eb212e034c0459026816f022442c80b7039a363433e8d82816f022405b823510b2287402d806b10a6073c0e68aa510be39f409f8e871d0a17a487d905b1a6a1f8c81d880910561a1473f909f1d1a2f9e2e38606954b217c7404685806e1a1250ec1cd1c2927162e790f290bf03645f3485990b2363442f8d830cfa02224d3d097216a0f22438c1190791217e42c8d8d016e08d40448d6b1b02217c6c481d720ba361242cc9a7046a02dc044885910e203644e2487197ce383a42cc9a7016e351c0eb8235016e02245f38d37007e021c00a8be700b6121c5528a1d0b0205dc242837f070618540ac865710b2178c2fc905b0fd20f1c438881110263a6a50eca1d0232056442c892310e321c4738485990b23a4a552c165022a02cc6c78aa49a6f034c6998d3b20ba34da6c7c27f04f605fc43380ac9a8f02246a1c6791c312f965f289c58cf23a1a4d3c06d1fea08d405b80891c36269c0eb8d42934f01b47fa8e1b00b60bec17c90fb010e01144d380d31a66350469c8d47202a34da4d3c9c50232269a6a1c06d010e00fc68c8be7938a046408a89a712da16041bd8176846b08d40448ff11b1a217e0368ff51b1d216609b8dd4846b217c035885310b2022411a80450a3e3f241db4871826e373242fc871011239d405b8d4310be075c02d8fd31d5e022c7f18be69d5f3a9c06c8eae9d4f17ac2fb8eaa9ceb39d41f28e7a90bf02244388859046a427c02280b7010e3a9c42f8be69f93163431d485f9fe6350c0ac885e9d4f3fcc6a182d701a640647e4851f02f63a9c4b450199fe6217e09b885e9f93005c084815b051a0b22753c11513552f9e6a083e51a7521c604480b710b201b47fa83d70bc6386c02d88710b4a075c87d904717ce406406c808b1d4e3abe1188eae90e30bec0368ff507ae178c70d82f921f6021c8818029008a3a9c80c80d3011621c40768ddb07e2374a70dce190cc6386a42cc08910b23f24756c0452251385670c867d1c21383e707805d1c2a3ab4708505d85ae248a74bce911ba23a644238e96a0af10a422c50158b921f727e4d0151d420fc475c4e9d8bae3eba70ec58302ed361e2bb85989a8738641f28e1490e301746a188711c260b7474d4d4380ba21c416b82d91c3921c60c18871212e1cdc3ca4d1981b2034c69a40b7a07200fc0228029001e01a4044812f05a6350c05b8d8d1b1234646c386850fae1ea470b8d810cfa07346c140b79a8602240349039008a00fc007812b02ca04bc1698fc900823a744918d330b02214431d80b69a6703640698d35039a34ca05bc06905a63f24491805f138241040e682f1016e17a482d87e5211202d4045867d1a69410669984371ce53a760148eab1a76) (q (ReplayFast.packedGroup 6 0x1f862d487e09a2f0cac1104cc78a521102656c2870f79209e0268fb28fc316dc31a47db836609623a9c09f016609a40b6902d00c71d8c3be405f80be1d4c032806319591d4e02f8cc700c232ca02fc05500ae016471140538bee06ba017c053104e017c68b802f00b234fa017c053104e00bc69f443781e60a5a017cf990bd2017c68b83ed086e00a40188f5b005a38340158d6920b6017c68b8f9907da17a43f38831005e3b042ef8f9917ce1f6a21bc05f1a2e3e641f685e9005e3b04852843684af01c412b443780be345c04087531e12038421b8f888ea7014c02f8d1703a207147998ed7027605047368e0d00de1d4a017cf990b9639c47ba802f00a601bc73680711dae017c68b83ed00b21f82017c05f1a2e3e647388f7507da17a40178053104e11cc8278f8901ba03846b48f09011e094406681591b1e3832738c05308fe209a6e8c2430f4a1da26dfc5770e2534fe23f8f74938b05bc09949a7898627123a9c0f10bee017c68b805700a605bc8918fdf09960b4c4d3459d845620fa21bc82708e6014a114c5df082208a220ac7ab055502862e48606810b17ac81740539ba2017c68b8dbf00a616747ad80311a7e02043a3903b0e921d4c20a80851dae05646b4808b014210dc7c4882708d639c269fcdbf00be345c0678d3e9ba316747ad882700be345c1f983e11ce536363de8799040d16762ce8d3f9ad2056420a47db9f3a0b140d180ab07791e2e83986068b3b3e6420a804d0b3a017c68b8dbf019e022c0158053104e0edc218878b0e9239d4040478b80be345c0158753014116760428ed700be345c7cc85eb1b7e0f6470787470f52014c84b909110621e2c2ce8f328f17021476b85eb082a013416b8e6d0c0e03c42e585c71d821e2c7ce459d810a3b5c02f8d171b7e3e642f58e0f0e8e1ea440b8f09212220c474d8606882b017c68b8e0d1ba2017c68b8e0d1b1a3e647498f0900be345c01680851dae36fc0298415019e035c6b48f890726165c3ed8f5b07f2172469f840b1eea2f8c3f187e90f0a0f1c2ce8ffb04560a0a69fc827095611ac2188f7521b20eba3edc4110fb510567cc80851dae17ac02f8d17082a430c69f4e9b8b9607447604e979f9e136a749c0851dae017c68b802d1b7e014c41380d5200a1e548488081026a050c1ff83ed1cda3e547c48f750bf61e32738cbe31ee902160428f988d131a2414b4dcd8afe1c4a20ac05f1a2e0fb47388f74810b02147ba8dcd082a3c22748c049076d1f0620390fe810b017c68b8dcd1e121f047ad8e91005e00ac7608d691092113c0424e918bd2017c68b83ed1b9a3c246df80d5209d1f062f4805f1a2e0fb46e68f091b7e03543e04e71904e017c7388d169cf712bc29a4e7983ea0cd270ac61703e937367cc88271b7e017c68b8e151b9a39d61ff83ed1ce73e242358f749b9b017c68b8e0f1ad2072c6e68f329ce30ffc2358f889c2b017c68b8dbf00a6385469fcd3f1ee9386e1be87129a7f209c2358d3e9c3303d425b4e158e8e40ec02f8d1707da450a707c02b00a6452a6eec5df009e43fa271c4e309ba152a6c7c05f1a2e04d46c74ddb84763fea413c8271f313766026909c8453012411447c18062413a23ec4410fea1f0223bc47708f937562f890a89ba7174c1d74dd182823cca6e6c14102b238326c7c16f1cd936360a18f9480bf017c7cc429f80760a7c0c9405f80be19ec7844d8980ca17ac2e483df215d36163fe87c29a3300f41ef81931fee42025f4c59b0f05105633e8665082a3e2250ec043010d1d6602182228cff174c0c88fcd21e5021633e8f8880bf2fa4042805f1c1a075c0e98f991e663b042f590311fee1d622cec1f704261fdc76040858cfe36fc02e805f1c1a02147c48a1d03ae3ccc68c8f5b0076074c76085d3053e064c3c187a91f3217ac2ce83df035e39b47ba823b0f1a17ec7cd4d199a32074c7604d1980be38341ec8a1d03ae3ccc84f8f9d054619fc6df805d007217440c987830f523e64890859d00d239b250ec0851f1219fc6df805d00be38347ca8f9907d217ac7ba81d703a63ccc76090310f061ea40d7823b082b11ac7cd408587b23e641f283f11eea3ab47ad405f80be3dd403680851f2a103c881405f8cfe36fc02f8041039a3b5c20a910303ae01a40e98f331cda3e6476088110b961e3c3c2868507ca0f7c7c48f5b213a3e741db82a1089e064c01a8d688d0b0b5c1264415810a3e5420a8f5b1f3219fc6df805f07b23602042c0410cfe36fc3428e6d00d203c40428f7500be021c1ec81cd03a63e6476b8ec10b96400a042c50500d219fc0e680871dae0f64204840d010a3e62342c1d7027e3cca33fcf991b123d6c33f83f107be361233fcd891eb6074c7608f99143a075c79981cd1dae1a1433f80411f12383481887830b3634626c4cf99143a073476b8cc307b210247ba87550eb1361668c8f88943b17ac5f4468580ce021c0e68f991dae28742f58d690eb220b441588090b361a147ba840d1f11287650e8d3f8cf23e2250ec067007e28740434d1988da3dd250ec4731f3617941ec840d1eea28742cd8be9839a3b5a50ec82b0eb1209e3308f9a8fb7113c255475983a63b042e586068cff00fc7588d68810b02147c48f5b1f2a36fc33e8f0900ba17242f581d71e662164423860705ae38344168e6d0f0a03c40e98ec1007a) (ReplayFast.packedGroup 6 0x436e1e684fe8ea70dac3a950d987be436a826c3eb209934662e98d189b030f7c6c04fc38bb63f0a74ec4291d392f2e2b38bcaa19b171c822485b8682216a85fc06f2245376e02b8dda8f8f017485f40ef82aa03ba374c6e90f8d1836374860c8e9f05543a7472f82ae1cba046c157011940862ba90209cf715d473d44338afe10ca6dcc5591b71014e0328052934f0fdc866403b8076269a749c3431d251f0602687c09f6716047d950c78bb2439a83cc2b921b13f262ed90c690a7158c7e4407980f2214a6c5c04f1b150aee1dd82bb043d408e0d990789c3715dc70d5021885212942444fe3867609cc1c54fc3876a15847f14fb386fe032c0bb4fb18bfe13b41eb4e9d9d3a11623f1c28f0fc539ee2ac84a50b313986810816a9b6305b403180e69b5715bc08a816a9a7f3f0c1c5483d86d220f25e5c5071f691f6e1bc87da930f160c1c187128fc7096c12f808f1a7d10ce32786bd0e1d0a9e153838306ee0d6c1c08dab16221f8c2199107162615dc5088a95136602cc2b7816d0efa1d8c4c38db11796190458691171b710a9e1c1837714220d6c1c08a95136602cc6d58b110ade05b43bd87710efa1d8c3bc87ad06fa2b8c08e87e30866441c589857706560c8404b8db9161a058c07f812d1fa20a9c58a85050296037430f85971cb936e621484a508b936c64c38a95142226cc0598bcb01ca2c34247842921e611726d5c7e308660ddc8838b130aee0e0454a8383142226cc059837d15c60d6c19583210226059c3bc877d0f5a1d8c28c82a6979726cc4c3882789320392153cfd1162a2a5450889b30166166424784a5161a261c0728097013e058c52a80ff044e063c0ca8ac306020a1c1a082a68fc70ddc883855d162510ce1bb910716261574219470d8226059a33fc0e50eba1d7c7d187f1198e05b2219c37708661c348838b1308cf15dc21dc6bf0e1d10ce1bb910f161a26cc24c8377221e1c34233838314220d6c1c08a95136602cc588856f02da1df43b1878106fa2b8c08e8153064204b44c38bcb161a039c0728e2b0056025c04f816314aa209c10a8e45011210cc21d8e7b0cfd119e1c1837714220e0454a89b301662c441be8ae3023a441c58985770dda165c096870f0d561f8c6bb902308ce3ec23f1c50b161d1c361bb910f161a186c8838b130aee0e0454a8383142226cc059837d15c60d6c19086ed0c821924386864f130e12643f18b110ade04740b6877d0ef61d8c3d287410ee2039407382450d02025c0b1812d01fe209c6d5847308d6165c6b88d7321b635da6d5c5991cc2141416c814c8fc726cc5868499130e2a5450880b30996446c2a5846508ea11e46d885031b3236e42f9903d0506085484287e303ee02247d98785216236aa88dc8ff11f612c42e085d52232165c36c51198a321662887c377220e2c4c2bb8381152a0e0c1ad84290ab212948878e2320ae43cc3208599130e445c28c8b10a22f28444d980b30ade05b43be87a50486079c0558a54a1e743cc244510f894a1564214857707020e0c376800d00160334244863b1fea3f342cc510d809a388a884c6330ff5441e1c1837721f1441632485c0a1f316140bf50f3a0d601cc24150e18d7a4382878c2c7020a07b24c3c98704de09c44d94987930e2a5270ec3831c3943be18e835d071643b616a823ca1cf011c10e81a2a1cb10a42a5844b0911437e22384530a9543762ea904ea1b717a42e49081006220b44158809207643cc2859062a1b303cc3444ffb80ae3fea863c04d0779430e0349000a183175c22683b4a17b08540ef50b9889a18d2099c06f02651cf62e9873ca1670bdc1e1418580ca06122f7c0650bdd42c601e85d30321417e00d905e830b17dc0c240a98c6a02a431b429f8ba60a7a856d0ad17cd42be2e483aea1531014852c44d07751ce639c9126a1470f640404dd3821e1cd239ec03d1ba61f7c39e8190a143015c04050998ae205b2849c5ff07ad423628e8598a1170c3c1ca50879032162a1e5c5f7079541f61898394a0ef0e2447f50378bae01142099036a0e70e84241485b8206216a4bcc69f0dfd09ae4bc826f04d625ea4bcc97904ea26127f9c04b1fe5413602c904d1bad41be2eb844d21a9418e02c83c8a09f183c82c50458bce181a820c5d7082240de22683b8a05b16bc31e5027887a0fe41d746b5875e1ad4040501987b241ba80ac7b70f9d185637886150a9540460c5818904b13fde0908125004d3fce1628f9a9fe307c412f4fe38bb6376487f8fd3814e058a7e7cf4319fa0f847af485b8aaa1a6437b885b1f553f3627184849f930d6437f4fab895e142c2644e758ac639d27cac33b04ce3e527cec5b70d513e6e2ee81a29f3315e41ea848c84c31afc2bd871284bb0984195825c8eb71afc3ad4f9583ce081a7c4c1b305f111f62a9847c9eeb02c412d4f5b8aee0e047f34f338f4208f2784c4b301f93b5e1a68fd09d871d5c42982f49d830a1c16f4ebf885e025275ec5b121653ade34684369d6b1ef43cc82049d633a941214eaf8afe4092753c6c10e253a963bf87a69d3f17742ec87029d37079c13582069d2718942ab86f69ceb0d647e84e738d4a1bfa738c5d521a9149e29384c8837f06fc83c45a38e6e168a736c60f0baa18d2711c5d721fd06e60dc82f29c1b0d5c2ad86fe9b1f1edc3bd4d6987a6170269fc071004d)))) (q (q (ReplayFast.packedGroup 6 0x19145af51f382f246fc1b891e50166079c13481530dca0d0c8cd811321da0e3c8d751f18ef61dc40a451ef8dee155451651ed9fe6076a8f5c5210ded47a628a83a9098a14bc21f51e783b6078c0358fe0a3cb447c3868b0881c7018c071479f840e36343cf85330f931f2422051e384da09a452e51e1816619fa8efc1a505e947762ec8fc4a3b7067416451ad833a077a0d4c36b02a60ddc1a386e50686079c8cb90250f3219048b38243031e1e8c8d682c8834f06a40d385a2a3b301bc09451d78a0a1b828eac6ed05920cd40ce861721c1474e142828d0f7a0d9457451d1918a230c88244c9895a13228e7c6ed1f82471a8e6c957238d472e0ef807b02953a4e1a18e9310ba18928e4c36506da2c228cbc36b1f461e840b682430aca465a8a6cfa3229a447c58451c78d4e1a8488251c594ee1c6453c50ed8ef21df43a887a521d9470e8cf8abaa37f0dac1b68a3a834306848df8852a2c3028c10c9161004d47062c18fb689931d2c26451bf8d4a0682730c56f1cc146f60f5827b044146ee1b38db0a373019c03582588e2f1bac4c387150b0617e438b51b7819e33328adc373072944be1a78281061a0e540ca830d05020d3c194832b22b50ace375834f0ac6214c73a82c1056644bc0b151b5877a2124024821ea3630dcc13e83948df30d3c88486eb0ac6214c73a862904321be415c81628bfb17f432b46c98afe3f9c38986490d91053e0a7877a834306848d88377070605fa8d8d1b1203546ce07f8148a36306841c681a123620cac194834f032a456a8d8c38f034136662578e608343068419e8d99203545fe7d18166a2fb01d47d94d99861e366289dc3df19e136660d0827d1b3143c614682f2829f1dc40a741a18622068268dc069227507be1d48f40834343c40bf90f103de06540f1917f0342242c487917d032a0d3c68d51518182350a878c1ef1b330d3c1ca4d1ba2a23ef419790f09923324468d80dd1b31334e29b853b091932166488c8501a6334a8d7cd97107e389a8d6c2850ea146ae2bc8482a2fb01a48be517f832a0d3c8bf41ef862207ba8d4c3350a9202528d3c00d0199469625b854aa347190475751058afe10cc8828fe6a3431c644ae519f8e322af28cec74b1f55466e38c8b08a33305bc04a41ef850205fc0f78281231f406c4c386c102ed07be14081ef02fd45ce146918e83df0684140901b1216243c0ca81df069e462c0ca89870d7e07bc8b98e1c83df0654033915103de3eb408281070181465e3208fe6a2a302948a85173a2e64656034812ea32700fc10f5191819609628c7c6c105e94596059911f0c8a45943be518d8c821d928a8c34f02b2028c8a882c6a2b70b1c0ac8fbca2b30f64303506783c6076c035906683430c441c3872712ae254c1a7901b22b20a341be81a1202646328acc38720361c9c8ac8abb06be065413c8b070f0e05fc4c381770d561afc5ac81191a7e2d4c8ad814e9a7f1db43b887b30f9e34fa5a9c50b16a546368b585c10d7606ec17a41b9824606e28acc38722b1462e3608986a31318ac2e0518785ba05228c2c51502a1460e052821e9f6b142c7da42e18f421ecc11f870705c1460608982e2a2ff02940208fbd065e0b1a8bec0671a8545ee2b8902aa2f302ac2b08faea2ef02cc073478786061c9c583469d8f0e1a720bbc583070605da8bacabb14721c345835173851e03c4163515b80f6077a758c6451d6107e67708e7d03f2456a8afc3170715080e8af8202a2e31a944294b498c462d228b1c097013e058c2b08b489f5b1a9c0ce82cc83df1c544c390e103de183c7d6512d8852117c8968ddc8c3307cc30c467f8932154c33f515b980630048b182c6a29b3e8c059914d0a5605b238bcfb7000d066e0cd82c68c87066c1664177a2b605dc38b41e983d2190c12147e386520cbc3f1516f831a45428b6c329058d45ae37881ef066906861a781a10d4e0b228a6c1531f461e848a687bca23f15c488f51698d82373241ac83513d1459e31081e7040945963d28244a29702ac8a547658afe3f9a3a1c7650ef9031e07287430f3d030606380c0a2c70a143de513f86d605b2062c0c9227d02fe06280be9fa7041c7e9516183b601ac0f1515f831e0b1a898c0b306d644c2835ca8f0166282a834d06b001641a28abd1570b82079c46b515d820a041c01340c18182009a8adc1c3106e01c470e50db8a36436a0bbc257106e01d40bb5159867a406a05fc0bf004d13c620f844d083910ae376817702ba3fdc278842a8e731ce401d5157918623142e047d38ee61f4a8aac62114cd404e14886a12025454e22f841108b918662168618a2a30a3c013514f86d63ac28a6c23d05b6059a8a5c56102c51b2e04b81628d931b2c3645149836a031412e40b99f8202e419a514784da09cc5214fd787023f5a88fc0b302d90b3e88f82cea0e70e8c8394fa59f4a0e2a8a2c0490779450600e812e8d171a2c2e0513d8afe1c3a89dc0671c391c5e2c183830e2d194632885c08d931b242e0511b867a0a0a312c625223544e64119096a26315bc0b6512d89463eba895c35501560892386c0b30e19449e0c781daa24b04742b7816aa24707c43ed41c18b821aec0e082f4a23f0cbc113511d8de2184c19a46bb8d761b142e0511b813e081a88bc07b01d1443e0c782850591441e34986f70aaa2d52873c5790911) (q (ReplayFast.packedGroup 6 0x297205fc311017d048e08c81131465047e07f8162820f018c0b340bf81320d443988149051a0de43c4810712a6255c0bf81c1017d041e39881490132047c0bf80bf067a068205fc19b051a048c1bc83510596041c082815d02b202fc811816f02e61f6c1998fb6817f009c05f81f1235106860cd885d051a0d441bc87890381066e1bc8189202205bc878411f8e62052408f80988247048c0df411f851a243c4859023033605fc0d3816f023e448c01341498e62026480d8655034202640d48a770e622cc4583835d04f20cec1818fe30f9605240dc829112ae254c42a825e83730d4415c82b704a607e20a4c73103522cc4583835d034229dc1818fe30f9e1dc43e6879b04f230046028c0302fe0cec4ab895310aa0d4404c833503ca07c43a881b91a92458c07f8107020a02fc0138d97019e33340a4806b05b63b120d4c8550e6202640d4817f0d4e19541978fdb01311a9e398901a84a72d4c2dc82b9031a0d442d385d50ac210ac7e287e302c506a642a873101320684393817f06a2297431082770352094c16582c902ba05648ee8d4f013e44b458e425394ba09dc574890f0f122d4c7708c13066a094c35386a11d92250416c85f9005d06a6485890f06a206a41658107020a28e20d4ca5d04ee1884485890f06a21e243498b5318260cd40f281f1033645247498027164a2c7408285550ac21b2c0d44b538baa18da51cc0bf1fe209748be802692831e242e080b9121623d41398303180922be38e895890bb1c744ae48558e62434404c46438bb218da12fc855065e0a3c12f80c5020e190a42ac35103361e2416582c9020a067406285c1106b06dc12e47998d5a1c220e0c28d0d4e1a840e047898de2414a3b4c64d0ca617023a2c5af0c6d1cc604c834722b51c5e1a98e728127024c70a470d850a363233fcfc10c19035e6428c91019e035c6a5460d8ac639d438b860f0e2914ce68d8086885715841a88fd281330c4404c42d58966152a0cdc351020e066a0ecc62303b1080e3bd87710299076604f867e822f1224243842d1ad102764fb8abd22f62a3a04cc35104061bb404c85631cea02741c187151f82183c38b4099840602640bf918b03b20b5455d835f0132255c10181a1022e05fc4c386ab0e2a0d4437683831f8205dc583864904c243841818b59023234fc5a98f3285ab1c9c0ec42cd86fa3a9a0ecc2030342026408b8a9d050602742998715130e0e0c2c1828314ba242c48786ed06a215840ec8fc50b5217542ec8429059a152c0838105096e030421541d987062cc43108343153a079c3728c111dc2463c764918b04c22ba41b282d705aa38c475a8d8d031e025c0ec90c302c514ce52e8b310c420d0c0f386e506a2169c58e8c11013e3a4c3128d4f0d261e640ac91d30595080e8b8820285a301dc09742038132406a0dcc351012e056410141a98686081c42e86f6834f0dec0dc4117a28e478c54e409d82fe02668b8835102f225041bb839504ca1c346cc81e7013228e4059836b0afe409432082430f4e1dfc89891750d9a2d6204ccd990e1a06841a8894106ee0e5413286ed10aa05e416881a92346026414682c9038a45ca04cc621115e22cc1a186e503ce0d4414c8a0b06ca090c3d187a50e8a1e6c8e1883522ce441c04c809d031e174414282cd03261da451687830f1214cc0aa86950c1a1cdc0d3873100a2045c2f18fdf1fc22eea0d4c1a110aa25043868d9906a20ddc1ca826505a20d0c37281e702a60dac0d487790ea20a1480e41a986d605b42b281a8a03b1c346cc81e706860d444a08377072a09940d0885505a2465c3cc86ed0c42441a168c35106ee1bb47e08179016622d4168901d14150b461a8817906ee1bb47e088b50afe40943898621205209848ea910505a228cc1478fad023212dc0ae81590a9610a42d38a27013e34c2883c2c9066a063c0f282049b33215446b835112820ddc3768fc102f22ac46cc8a8f203b0a348ed86c89b3327dc08983670afe1c4c3558261156a23162b7850b1b311c360d0835112820ddc1ca826510aa05e452189e9234640741b580b3034223143768fc105920cd40ce81e504861e9c364877f0e1a294280ec1a1148627a41b580b305220a34528870d0efa1e9412281a50342290c4f4836b14a21c343bd87710226475c8e88f33833a3eb407f91ca928305e40d091c512822aec51c8b5f04d2079c8df8eb181663ac24a0c179203a0d440bc8855233e46fc0d091c503ce09a41a186e502a647cc1ca89410ef21e6c3a8910f22cd250605991e502ce0a3408582c9038a43c242ac3511e661bb41bb8fc1239a0d440bc8f3306ee441c3768fc1223a21544a051c390ae47ba4a0c8b506ee471a42ac1e706860d441bb839504ca1bb47e086930166465c42a86210dee15544a091c6a23b0d441bb88d7239d441e1a883770dda3f040d088c5238d3cce0bc8f3321db407451c4f33834205e48e291c304d2079c8df80b323ea3ccc5af8eb19d62447a799d1bf03424714349835121da3ccc3bc88570686188438c91069e670d0c05981e704d205b40b385210216188487886f7034a3ccc42a50eda38a0d0c37280b3237e079c134815323ca466c3bc811321da1d4414291f70baa447431b51f7a3f220fc8fb51f98c4238fa8fbc6211b4947d60598179237e079c134837123ca1df43d2824323e6) (ReplayFast.packedGroup 6 0x24619786930132024453c8adf157a28ec5848b5504ee0cfc0f382870602040c8a6841481230cbc189869301321b9c14e82e10d9619142b2829b13d228b4505833f03ce040c18082ab0f561ef45d38c2d20f2183c04883348d972a3c5218ab1013a0cfc08183010ef21eb4155429b853a0b8419783130d2609c43228565116a0e3c14d45658d4e447c18b81e70ef229ac52887ad02060c04155429b945a282c0818301053511c65198a0b060215b2048c09103ea058c006801d02110b8618e828714161a9c54741d986b20c4c37d8e7510a617542b1809906e21b2c13282e114f2257455e8a3b16aa46fc05981d916960846313821085c30d641b886cb04ca1bac7e088530d3e0c4c37d8e750c361754349856301320b8431c85b90c1e184c3088335050a0a4c2418471053b026452489ff053a2a02241c6fb0d8e15e427084ab21e6045c241816300e6469c08444e18a363f2a238c4b70a961594386864509c211c2386c9f715622ad4555836f1b56154c081919d0ef1138637391bf0e1a126427080b30d4e447c6d881e70ef229ac538874b0aa605047d544e193d2138451644718dce46fc23884990e1b299c14e8a2688e33c9c2388da7016627a45168a2709c30cfc0f38553013e1e7a170c6eb1f821a7c2ea80990c4e08442d988b511ae455c35342118dd63f0435d800503761b7c17c8d6901ee084421484e0842304ac28f800b01063e6c0ef41bf83e20264170870d1cea18a40bc890b121e214c2ea856312f217040df837f03d609ec0db9190837f2ccc54e864504e2243c73a88530baa18a4485856312f217045638ae9050e2e8c58e8499055215b459586c30f3a08441e984ff02e20d642b186eb037d084636b851b0f3106fe0908125107e1a2419a81ed0422058c7e48041037e035c36b841d09551e762be890f1cea214c2ea86291216158c4bc85c117460d643758219041a058c83c833502e205d436183d30a0613fc759851b09551c360f8817905c202645638e7510a6175434985630e191dd605281628e1b2e8c58e86291216243c4bc830b0d762c942e0855303761b7c17c85050216049c59581031f5620043ba814b00f642f40f042e183e205e473a8853164a1c34170817912161bac73a88530baa158c34f80ca85c31a7c5998a9d0c8a29740f3828301322b1c574828706d20cfc0a486e7121e186c34982a902060aac14d87ab0f5e1ec436987a105c21ef43ce87730486306c74d80cf230d1c360bc890b0dd639d442985d50ac61a7c1ac809906f6032c5638a5d067e052459986e71216243c30d86eb153a0a0c0f385810c8a1e9c00285c1163a183c309809f182a1c3419a47a7861606ec0f081db0086068a14dcee31bc243748f641f19c2a406c1a5809921da1bec189829b05020e54398835b03e22aec56e8b070ccf02cc1388113060246ba0f8c15301321b948cf81f1233602cc8f28341050e044c18087790ef61d443db82df045a46ba14dc34b0df643b48e2829b16be2aec14ec1e70d4d0a6e1a586fb233e46fc8e281e7068602640f886e504ee43b40a9829b23360a1c3a8877923c90a6e1a586fb233e02640f880b3053a199c31081e706860c4c0a9837116b60a6c3af877901ce04ec0b3429b83ce0d0c372879b0ea20a6c8b3429d8c42079c1a186e502a6374412187a30f4e1e6c42b877f22ce05b414e91ea96b71c64059866116b61a645aa4b5b9d261b1c5ad8da29d271b940a98e9302ce05b4085852105ee1bdc142903e9d271de43be87510f4a0a148ef823c96b72d6c41d81151c7938560bc901a9b331a1c3544d8f8c3e45524bcc35712f1363617f8fa49ad30c2c17a4d4f84f209c454e425185fe09426a5c19903b5097e12f8b069a93087c30785d90c69350e00f8019019934fe18082e2999b0d241408c90995b0d946564c9186ee41f2642c68f09660a5a503c27b03660de45034861881a021a2b6c3690ada1ab408c886098233aec36f4c038b7a009414b4c0186921bea413c271104d1e662558edc8d4f09c4353456d8ada1e625ddc3cd083d07e614382ff03f12e8e1ab91089743061c0c481da96a706643544a3988e6350a4a0c34905021cc242ec5a50cad21561ae8363161107ee0fd87bc8fc74384316c55f0c59094e0ed825303c11f561828b328f130d3437dc37304fe41f2316c62d0d461bea002c55f0ff61bfc313862d00091cc61b886cb860e0e52353c36b1d6119460dd82f88c972e845d187508b030d7c1b68b32865f4724547836915790c660dd81de85b7195412d42b986fa45a215bc1e7151d0aa6180830515d1097e3938ae884ab1c9c54e409384aa024a129c0431f35091e32a8fd6848b091c0584241848a0c6412042518faa40541c5424f86ce4492125c11d0ade0b8c6c7816a83f30e2c7dc82a883e31c6456f41c18d860f4c30241bf9a9246dc6cb41a18c961942065c0cb1f6616047db8769034218e430884890e6606e624683cd095502668b880988353184424641a7802a002c05641a19f661604214848d0a9613bc399419b8ae20dbc0b5415d86de426205fd085207102660ae80bf0132462c80d40bf82ba05fa04cc15d06a205fc05f809906220dfc80d86ed202609844c387150d7a093c128824b0c96387419a828f232a04bc8d6905e82e70d741c5411f812e047a0aec09904fe02fa0a4c27904ee))) (q (q (ReplayFast.packedGroup 6 0x34c12b80b306022a0212bc30113fd034e6958e3d019e19b46578e3f010e175437080d3082e38e212ac641025a094412a820d841a19b433c81231af635d483785d50bb21e7c6b88d7d1ad635cc1508d1884ab282c5818a8f229e44c2128cd911ade368c030866d0cf236946d0906f0f3e36746c08d9e841b365416b8d7884130ddc37687b10afe409438980931df105261888fac81ef065c8c1409d813a02441c182612316082c10481790e2a097c161811901ee0cf46a740f7870638bc33c8a391c550276048838304c2462c04e83550132082c0bc89870dda03dc19a81e503d6353c15482ea813b08240bc81490132024410589870e2a0e0c8c58261013a387412b820d02b6097c16182a90232387c6e08e270daa38bc716866d0bd6211c71890711c510836048918b0e2a027470e82570126261c1c182610dda160c10481790292082c04c83350cce03ec079825f05860aa408c8e1f1b82389c36a8e2f1c5a19b42f58e31108e169c86f8e2884170e0c37683590cfd0276048820902f205241058359130e1aac04c810b23160cdc0ad825f05520cf412886e504aa1c9c1b28a5d158e18840f3828705c61ed43cd8857037e192c8b38525054a0272105c09104160e0c04c898701ee1c5437683350c2e0cf40fa420b802a00741c1918b04c204ba104c09901221bb41c1878706aa3f04306827b02f209944c387150b06462c13086b704120bf40e884791c3a02bc10583550bf21904355825f0586046412882550e4e0d94563828705c61ee43d2824303ca1e9c106447981220e0c130918b01321bb41aa8fc10c1a05e4132898701ee0cd40f282eb82161aac12f82c304a21b9412a872706ca2b1c143834105c61ed43dd8751100e14b429884db0a162c92128cadd15762cc41af833904a108363938ac7164a2c7430f885a841302443c3827b231605dc04c8355041a077c4c386b723161bb41c18fc10332082419a8c032209082e23c820a841b02441068e1d0f0e09ec8c58177130e0e0c13080990dda0d547e0860d03ee05e438a858303a611cc23f84790416097c16181190552384c71b8d2b1c4238f471c803507ca2fa43fb42c396561c9c5ac420b82c2082c2a580fb0ccd0836048878704f6462c0bb898707060264376835501ee0cd410481df0122261c3c3827b0e2a0e0c1aa809901ee1bb419a8209041a082c0b7918b02ee09847e0860d02f2346c8619195001e021c154880105861f5433c873c85870f642358413082e0b0c40082eb0cda3b2c78e8f131b4a01746c042eb9e5e10f478840f785d603da3c3c09102f2446a154c2a90f0e2b1a39ecf2301a6368a161c25f05860aa41818ac68587200439e866d1d963cac6f582c31e251cf674c8f2f1e22080439e48019aae19b46aa47d59e4a19b479147b1803a005c066468b9f6e1a2c2a547af9d5e02423d5d05f004203323d3cfc1066a089c601863123111e7e2bf846b20491e7631786a30df91a3615c809081ef03dc333c68d052d1606143824b86ce092a2b2c355229511c60598db086f70db488f425386d215c408991f102d507e61a6873083e308640b140cb86720aaa048c091070e02643338adf0faa0244333827901322b7c19c895912ba07c41ac88531cea1a4c351869f019611c455e8253174607ac3148b4b0b8212640db837b10aa2c241c581f90fa2063c3b1821f03ba025c88b425396aa214c349827901322b7c19c82530ac911c60658b551cea214c34f86a30d2609e404c8adf067225644ae83870b020e2c3e6879b0f5a1e745d186291696170424c837b16120a1c238437b86161aec0dd81e11dba0dec36f479d9cea186c42986a30d260d642b1895912ba2b7c53c8e9b012e027c0b18b4b01fe001415587a7050e2c222b2c8550aca2c2218cc0af0371032e04c827906320e1c0bf827b1cea214c34f86a30ac61bac4ac80ca8633214c3498e7506b2158c56f8339070e2af4141858104320e2c0b187cd01fe1eb4155828706322c223ccc2dd02d51c366c78b4914ed094e0d9830b04a51bde0938fb28d97060c41481ac8acb0a1c1c585650f99199e390809086f7105c255431990a61a7c35183591cea158c375830b0506085410682190c5205fc0b1837b1f820cd414981090026010418c85c08adb1ae425884f88acb1eb4238c103055510560d390fa81fb15f48a88159096603f4198854a875717fc821432f808640e2170c3330e650a760818faa85371dec3db81b083b30d9c1b78b08837f079c19f875083630a1c1809180813b0d0437b409183e206fc0bf835901220a043988e750c522e8c30d88530baa1a4c2b180990df60c4c4bc907d065646d404e8adf157a28ec3338b08813b0cbc1898099013a27fc5408ac115a615c413880b322ca12640d28fa723750276189832f05c206c42b8809d04e21914353911f22ca076418b87790efe06943d688630e120b6457e8103224e0ab204ec8d511ae2aac558809d0e1a170424c85530ef21b0c3f8874b09c247a455341d98626076476c8313022645ec713877b025a20fc3db8d9705c602cc3558aab156213841d48aa683b32a3c57b82710c8a02cc24c8ee31b2e11cc76e41b1916222d44fb8a0b144e28b42e082710c8a0c0476c8edf0ada11c41e983ab075206c476d40919cea214c1ac85630dd61bec34f81d9012106e62bc81b921cd) (ReplayFast.packedGroup 6 0x20b440483ad05ea307416c90611c2e01746048b8f0002103c274884e800330340008c070bbe1402000c0010086211c8538ba518320b1483643ad8f523014359882d1012217c5df903b0de215242a1853d030e1f5c6068be318120e842ff8757075612ec20685d90bba301c6058c13075a30623ebd03b07622f8c60446b38bd6061c359418583aa074c0e48187105606146078beb180a17ac359cbe718321acc60e87d70da230323ebc5eb17ce30643788085180e139440a8c130bf240dc60b866318151ace2f58be71832181c27285c91826301c25d909f206e303460590f50c17198c60485fb182d06163eb81d5039219ec6148bf70c16313485d81848b9b1bc437781870976170461f85dd007631c20c2c1c90cf62fdc3eb860b189a0614639860b189a07245fb81d51852074c37886ef064e0cb43768187046608c46378b970bf211cc82e892318b22f4c16986cf20fa13ac63184bb187e106483b85c10bb2177463683ad18e112ee37886ef030e0e7c2ef85c0875b173425d84350759182e0e48bf703aa074c37883330a92150c196853d030e0e845138c3f0c1631cc1d583b10b8617642ee819918c631b463884bb214e0eb401b8431086a2e2c62c908f081a09645cb82311545182e0e481d303aa289c61f839707422fdc61486f10dde0cb419881870d5617d416c82f5146617042e185d90bba31b4638803b0d062ec43058c6f0d661b2e118847f172d1ace5fb82d90bea01b40d68793101a1acc2658ff52186103c5e9813f18c5182e119860b0d9528ce5fb82d906660cb42fd825b18de08cc54483d1081e2a3463184d1028a2f4c8618bb0944f0e845fb8c290de20ccc2a486ef0a860cb429e8331030e177c20483ab0b8231cc17a85fb05b2096c63782331511282e3328c4293ff19c45fc49f78ce22f9c63b49e98bd217ac5f849cd8cfa2fca4e1c66518a1270633e8c5c933f267c3328b98933f40ec3d4900517f63a0c5f84981989a30fc1f08b7692bb17242e38c44921f17dc3e38823216116462c884e291af17241ef9080856b0ad421b48d58bd6181a39cc2a30e7108e61b08339050e0e2c11c87ca86a70d4c2ad8e72916b0ddc38948b1822640ac1808202826705bc0994865805644da421c5f7108514fe29f85988937126c25089c090b70cac1ca48578a9a159c8628faa90ab15740b1483787021c423cec3570f39186632686189053019480148078af23f32400c0771d851fde28b8513161d1f8e27487a6861b339c1f88d04846f08dc6c98dbd0466366a11bc237061a3b1a3edc5ff0d9d1f562b4856b0ace28da3e2c79921fd1ef62ed83bc8f7315a42b589768f6b0d846d547b3816644fa06cc0d701aa034406c8c8c870b0e1419a47af8a86152424447ab8af213ea06fc0e101be31fa3d3c07707ad1e8e30185c08f0f1e1c64a80db1a3d120e22a84828587145c1614337866e1e8c0708c9485230a441db47a3866e36da3cfc6910e17339c3858d048f3316941eb478781a203546474751a1ee123239ec01d001e02b2386c3f91e811a463488f4b07c23d9a385c3df19e51a461f683f91e6d1a3602c8d808cff153c2a689cc8ccf01c40f0464b8aa2153459342cf8a2614345a74291809e0b3a147c28f06620a448d2461786a245bc16582c9030e4572306c56108ad070e0e184f88a63169481643b9808a0ee2066c00d00160332296cf5d1eee0fb467d45258bae0ed2241c5d7228911e63bb816a859f0d3c024804d059d0db61eb85b1096d0cde06a80d919f508de11b82311da90c3611d8efe85d716dc0fa42c38a26270a15bc01522810aa629c869084730dac0a98238854310cc2bf82a10c4e405a150c0050fc60c84389428590a639c473a42538baa18e2125c3d30a050846108857f0012267c16689ad02f20c044b982cd135a267c14383770e261aac1bb826104962762108c313042108fe7d1902a84733e8c3d987bd02ce08e416f4211847e084400489e1133e26b41b48287050a25cc180811322f61dec3db89d305be040c0d28fa704a50a161ba8395069a0a8211fc21100121cc41a682a884230c4c00489e102f225cc2b881530502260413f898f03ce0db4322899f067e1b9c1328211135a0a1c18f87c50ea21dfc43287a30e121e6411f4211850209fc004899f02f225cc15b834d06e21bac0a98981131e079c4f0836d067e1b9c447888b0ac6214c73a85d50d3e084431c860f085a184c19a828505260c7c241877f1b562762108c5d504210ade00482a993c20a8638c89de853717547ce8634801300241328091067a08246a7425f86ce0a6a12bc3771b990956183830d052d09466a187ab0b81083603391a7010d02c618581b301621f6a04ec5dd0d51002604e8009012205fc104c34b192107c66c581a30bb2115a099c7b10265048e1aa856303e239d2004c009013a05fa069c7b123b10026140827f0d1a097c3d78017001e009400e8091013a0d2c1bb831301320824130812d0dda3f042bf86490e2620dc0fa90e1066a03ec079820d20d6048c004816301a6158c2b082570b4e1c340598d311486027c5554009801e0074004420d825a094412a820d056e294212fc09106ee3734048809d06960a0413f837706260264346820904c204b43768fc10d6e199c19a81e50f5e1c2c30b8d4103ea003400a8021106e441412a906b0246)) (q (ReplayFast.packedGroup 6 0x1bc42a485430a7a0e8416883ab09d231aa3aac0f100961bc42a485430a7a061c5f88bff07420eac0ce81088cf30fe42e4832d06621aac2f382f50c0e20b441588090f52435c5f88bfd00ee269c01d8bf5173e13a4800453187f2172437786eb0bba14c42f3860710561ea486b8a3a8a63177437885490dde150c29e86eb030e14c41d083ab147114c662a81470da2312a162c6f10a92150c29e8c47186a0e841d541858142061433c89c3058a017c52180f110b214c43aa85c7028e31a23aac3ed11aa20c40a390911052383c0378b948a6300040f0875509761bac2e285c7171a31dc10984550a611d5605081850cf2270c42c83ed0eaa2352524c143173d0b162ef86ef0dd61aa41628a43828e05045d749c3830a19e41f680590bbe028437786eb1386290c5fe8a3b8d520b1451d4a438976178c8564a3b82822e7a4e1c679030a12ec050805f138617e436884bb0bc628ec1f68a4302822eda51dc3ed0976178c0788ddd082228ec62e8c5f0bde171c5c9806f105128ee1f6859b10562f9c3318c789387061433c83ed0976178c05089c3147631f4521c75517cd28ee2ef86ef0dd628e635482c5146705045dc49c387da42ea33cc185000207840508b6913863774208867916e5270e00084bb16ea0fa487a8b7f0bf21f945bd4185800206144e18b70830b00040f081850141270e2ef839f0de215242a1853d030e0eac36f84071bb921660a38bf4830b12ec321818517e2313c02b85c50cb231442fc8c550fba1f5e1ec8ddc835705045d641858976177c1cf86f10a92150c29e8187075617ec0c28c7b0cb200ba0c2c4bb0bf60e9c0c28c7517f6171402b87dd08021a143eb81411769061632c814718ca1f5c0a08bb2814300040f08c290c8619b4615405f80021bbc19686ed06620bcc02f8b6d17da30a45e285eb030a30cc0d58859183e02844388c210bfe04f436784e7184921c62f5805710561ea481d88711c2d21660008b6d185206ac02b86f10a92150c29e8187073e177c1d58c21226612ec2fc8c2f0a86061c1cf853d0de215242ef83ab1842013c0008b6d1852270c42c8c30938720843318c25184619648208c2a90b304f43688c2483570fe41f68c1f184217fc25d41858002017c5b68bed178a30a484d87a9105606140d583d907f2377460f41aba19a30c47f98135175106160d5805f185208540c2866f18551ace1fc8606830b06ac02f8c2917da2f1484d878f101200045b68215042630ac5c28389030a0fb43598c20830b1aac0c286b38d661964617438980561714813405f8356017c1c48859144d248e2358c6e90b306ac02f88590c860e2432c892290b3017c0d588590711248e09d8bd490b3270c32185e700ae41843d4882b02762f5c5ea84e50cde0fe41f686b31791190e37886eb0c851ace2fd84bb0d651a166258c3d18ce17ec25d438980022ddc5b48b670d0a1f945bd85fb16e20e2440947e58de21bac32c8b790c8708543214685a1361ea441580010de21bbc0c384bb16de1f9446b83f116e22dcc1d085c10bb22de432c832f88d62dea02fc331065a0bcc00086ef0dda017c1978b7716d22d9c5bf85eb10be17fc3d484bb0d9e20ac5b784e7205e2dd2197c9c3065e17fc491432f80ae0e8437886ef0dda061c25d85c10b8617741978a270d0a1b3c27388588d0b1a145ed48598bd6015c3428607178e2f645e888591059289e09d8bd290b320244d3432f8dde1bb41978c73187e1b3c1fb84e718c50cbe37786ed08020fe46238c3d05af139c367405f86620cb41798001065e12ec02f898105ae0fb41fc8c3485af00041c48b7080bf017c5138a3316ee2da45b782d710b128ce09d8a278dde1bb45e98bdb17922f1c4f486cf09960f2485588d6938704ec5de432f80020cbc2fc8b7f124704ec5ed4815a076450a1d6cddd13010e261ec800116ee0f7c6ee8b6e865f00041978bd30cc22f5a197c32f02762dea197c66102762dda0d5c00103c106165f68bc51842204c61940018de215242a1853d030e07240e981d5000206ac19781850712248c1d085ff075612ec2ec881508d60eb240ac815187a0fc462b43ad875a0fd460386711881248e1c48331065a0bcc37785430dda151c27d86cf0bf2248c4e18c0892470fa41d6cc0d0cca319a1c4c3d90762377451383df0cf6301a0c2c32f035600041ec85430a8e061428183891bba248c1d64a278cf63022491c3d9109f165c28f438987b237741c4481587ea0fec61d47d78bbe1f02359c46b18750cbe021832f00010eb61d683e507e230d21d6cc4907be30ea1c4c38907be0fa461e438998960fd461a432f87b240e20d5c00103560f6419741ab83a6303c0ea8c29071207245fb81d518522f4c16b832d0666074c021800107b20cc4179884504b2303c5cb8231064e0e54543418580da00041ec8a1c800300040c281ab1899061600081850392166c5fb41ab800206143d481d5185207245fb81d3181e1acc5e986ef0dda1f5c5cb823100ba1f1c0d590610bc60b4c1d68c728faf07240e981d50002303c1d081850f5230a45fb86f10a92150c29e818708fe31bc2f88233035a1f5c16c83ab18e51f5e6378c0f0bb21b2e32f8c6c8d67018440882d71baa31340d586cb18dd103e2ff83ad89ee1b3a000c1c903a607540c2867b0f520cb41988beb180a17ac42f8bbf0d66) (ReplayFast.packedGroup 6 0x84c418909100624284070882d1012429c02b895d21a612e4260803b215e0e5c43288411ff608b46ea90050bd6425c0c182fd0b42109410a822f0c3618743dd869b050e03f484d814d0eda0234077873481fb023c7fd805f03a2028407582fd0bd6015c84b83651062424401890a1050e09a413683330a920c9c196853d0dd6061c0d882e3021604641898a5f122a2864596819701fa0892117c7730e5e374c0a64215884a1f24374421392ba2352075c5eb00ae060c60385c902ae30643038031072e20b44188809212242bc01d8081174a012c15e810901d61cd404d81591705055e37786eb057e0272050c08f00be074425d80a102ae17ec3308c1682af055c6049135183206162ef86ef0dd60afc35441578976015c415903b02ae305c2fd91431811055e6ed8b8f105640ec2ef839f0bd6015c84b82d31ff608ac37885490a8614f40c3883f177e426c08c8c1d20c60eac60440a180ae023c6ea80a11382028404784bb00ae017c2fc8157109621940c282130ce2433410a822f218e19f45c4422f8cfa316a10ac5df0de21bac15f819518ee2e3422a863c8427023c02b80a12266055a0c2c67d18c1055e25d85fb0cfa3122050c4bb009e3ffa047c05f17ee00045bb81d106660c9c188808f17a6055c0c28c3f009e362c0508c4d07d60f9c6318c59035f08a48208224830b2ddc02b83a707e60fdc4c08c5918c61b5436b8c7318e20b742fa8683212e1e4c40686af0e0e248a0abc31100022ddc02b81d1181e1bc4377818702ae061461f803101021d243a388090f52375463781af189a0e842fd85c10b8617641d78c6d086a11ac62c41af902604f463986d518c5061660784bb1b160284626881318e617e40d7415781b62e2c09a80dd82b22ec2047c05f06160c445fb800116ee07446078333065a023c61f803102ae084c10a822f2142035406e8b97030a096a117c3a100022ddc02b86f10dde061c3a4874710121ea46ea8c6f0bf617042e6819f0ea908561f983f718b2318c274878d05a2169400781a28427000402f81d106162ddc188808f02ae0e8460786f10dde061c0cc85c10bf606be3348c6e81bb035406e415796ee30fc0188bf7181e31344c085f702ae06bc5cb87c701aa1e5484890a0835f00c4867818581c211cc62c415797ee303c25e8c6e811f2fdc199832d0976362c0508c4d011e1b542fc8c6304b631bc1f585ef01bb20fc5cb408f97ee0284626804f00ae303c199832718e6023c5c582250056036c8268c63208231641f38865045e1d1c5cb903b1086132c875408f8142313425d85e3009e0e7c02b8c0f030e023c1148c631bae1fa41e38817035e16745cb408f981e316407083e7045e2e5c037808f004e03c45d8802d219d028625d8c0f0bf631bc0508b8b043a1b2a050c4bb0bf631bc6078333064e025c11290a9010b19ac62c405f80020cb4198805f014202140ab81e117ee0a8c17a80dd189a06146ee8407071106161d082a318e60b6437885490dde14f43768187187e06140cc8215042609ec2e08c6d08be2e2c2fd843d151631bc3228afa830b167c0788ff30dba13a416840dd814202145fb815700be00040f082a318e6435c3ca909105b20cc419682f500ae0efc06e8c3f130200c40c286790282132c0968bb102de2e5c06787de81bb02140ab805f014200040f08bf7054631cc86b8795077e424402b84bb0c0a0b2c1098b8b005619e406e80cf18b211cc5cb42cb8db63fcc2cf42a3854630fc3eb82a3187e12ec2fc8c6f0a8614c40c3853d0de215241cf83ab189a1b0c35d82cb0b3f05045d842cb8bde2e5c03780f113890a8e15186d107110a8e00083a705960a8c3218c6c85970f643ab8980854731c42e78531064e0cc42cf82a3059603c43ed87df82b22e2a3edc031087a0ebc3ef874d028e383c6318b9709d642fa151c61b18e20e9c2a4853d0346012c0238bb11716117c15184c3087a2b422cfc031042609ec5c5843d075e1f7c3a681471c1e318c5cb84eb107514c602b80010dde1bb42d285dd033e177c0ce8c71187e167c62689810bee1f6c84b82d30a621b3a2cfcc3f18e2015c37786ed0eae13dc1ec86cf05a61f6c84b859f0e721d523edc78f101200ec3aad06d176119e60008081075b0f641d6453189d60e260a38c62858b24ac38c892e830b1cec4214157810a00045bb40858142017c00081e1030a055c5b48b6f1b122dc4042805d16c61f9411ac47f16f502160008d8916e217ac37786ed010a20ac3d49061212e2dfc169840e810b00046c48b7100ee17242f5808516ea13a411a8b7f0fba0f643f28ff516f508d68ac875682af061400081e1046a01646c082c482ab05540ab8b6103061cda162c3ed0bd20e24126c3ed00b244ca11ac18500020784050805f030e09345f78c3500ae08d486b87a9105614c41ff8c3b08d6310c32c82c48a6317ac1c4c4e5058b190c6204235986a1bbc3768c47058a13dc2ff87570b861b3c1ec8234849b00040f085c907f20934404882d0c0e23542f289e90c862fec5fc846b0cde2fca126c05f014214c433c83f9071228cc1268bfd00762e7a126c3f90b921bbc3768057049a0b4c0a08a43175a13ac3ed43898b9200c41fc83af0862017c05085310cf21bc43758187009603c43aa8057028e09341698109033a065431e8859189e05641c48b8690b3))))) (q (q (q (ReplayFast.packedGroup 6 0x236338866508d631d2027cc2920da290a01dc08f00be01bc0c3803b0bba02ec0e38c2102762f240a08fed175900ee047805f038e07140c3803b009e180c05d84bb0b86067c0ce808d0cde303c61f8bd301c200c421a80550d69023683680a1011a027433b8c07183a30645d286830e7102868368a43013b19bc614404f8076186c04e808f00de017c0e381c51842313460489f7105a20240a3814118962eb40278c35006234e2027c5490a7a21246ee815922a500ee047806f00be071c1998549030e00ec1cf804f0bbe12ec05d81bb037a308409d8bc902822eb40788fdf02b2401c8cc86168077028404e808f00be071c0e280d50bb2067c0ce8c2b1882304c63b89f7105a202401d813b176641b45ea40d5814201bc02f81c5030e02ec33e8c0881771bc437783a10f450286037805f0de21bbc0c38c4d18da0e8430185d90b81027602f81c5013a01bc02f81c50de215242a1853d030e028433e85e71812307460983a10bb20eaa050c06f00be07143778c0f189a31b433583a10bb2413c637409d8cee19bc607408f80de017c0e280010de21bbc0c38b7716d62dc41d086030b8217643388b7880df017c000806f16ee071433d8b6a811b13ac046408588223772037c3bf000201bc1d6805f038a01bc60781c7185201641df86f10dde02741cf85df20b231bc05087e90e9a023c0158b8b071208a404240a1813a12ec2f190e2813b017c03781c7185201641df8c3f0062023c3a3903b00b2416c1e285f3099631cc0468a26811f017c0e28c0f038e30a433c80db028203745c5406f80be071437886ef0bd20fb4037839f0bbe416412686f10dd61394047809d0cca317485c8c74813b1bc43758c132172302a047c67d0cc6305a037c05f038e0714037867b180901be02c8d8100de31140a0813b17563fb45e3408d8dde1bb430082f10d9d01be1f685e900b242b202fc00100be0744047806f17d62da40468bef07f202745f880bb105a202405040bb8b924202050c06f011e00045b4808d17de0fe402f81d117d602745f890d917ea1b5c5fe80a1106102761fc809d17ea1b5c5fe86d517fe433441688311012028684880a0813b0e8437885490a8614f40c3809d17fe0eac2ec89fe813b0fe42e480310dde1bac2f39045108e20b45cf8809057a429c04e8bfc814300c401d8b9f00960af408480f1177a01540ac808101b62e02046c06f00be07445f5808f011a2fc425d85fb01410236037805f03a22fac04789cd00de017c04781d117d600045b4808d17ea0fb41df84bb0bc60ccc19680d5005600b45c08b9f089e3f245fe8821105640ec8318dd70176132c5ff8bbd0bf20b9c12d8133133d0356037805f011e07445f5800116d202345fa80d501b62e040ac8a4881ab01bc02f808f03a22fac0008b69011a2fd425d904d17fe17e4050c66517f5023633e8bf3082242944ff406f811e017c0e88001011a0c4406a8b7100de2dbc050904b07d22dcc0778b7481430234000808f014220ac06a8b7100ca2052037c08d0002017c0e88b6b011e028441587a9200a2d8c06a8b7100ca37545bd810f0bf22dfc84d8b6700de40ec41688090b920f7c85b882916ea03c436b8b6501fa2df2087c001097636045b740d5811a000402f81d116d6023c050882b0f5240145b1847f0002023c2f5808d00be07445b580a110561ea48028b6301aa0b4c37786ed16f637540308b67021e103c5bf410f80be043c35581570db1043e046800100be07445b5808f014220ac3d4900516c617ac06a82d30daa2dfc84d8b6709d243aa07ec3df007503560d68e17046608d45b840a1811a00040508b6f0bbe017c0e88b6b011e17ac37886eb01aa13945bc867d0c6a11345b940d5811a00040508b6f00be07445b5808f07b20352075cb7307f62dd206ac67d0ce22dcc8528b788143000402f81d1011a2dac04785eb0b92235c3038b7107e219941978b72811b023c04680a107da015c41940a1811a1ea4415879521221e3c404808f00be074405080eb01aa03f425d40d581aa03ae0758157021e301c60689a71831043e4ae88d508020fe4332868481d7123c087818501d5043e2f581551bba043c2028c0882ab4564852410f9bba10143388c4e8143023c02f81d1014212ec07e831101dd03f607e867d0c1503f66058c490bf6199462e40a180be02343ca90910f1e202404781d10142035606a83ff07f230ea06ac0d5180e19f461d40d580ae00c485780810932302c624866501aa03f462e40a180be1b5c04687a91056023c2f581d112ba1acc6038c3508d6282a046c057011e017c0e8808d07fe10041fc83ed01420c440878c0701de302a087d0051baa043c0778c3508d6310a077c0ef1b15043e62e8c4901fb11fc5c940ef809e0ccc19381ae81d717142e38c7718be42a462940a1981a3754342408d80be055c02b805f03a2023c05080eb1baa40142f5909705a63fec115821301de023463c8b9b08fe314c41f887117b103be02b805f03a2023c05080eb105637548028c43172211fc2cd8c34811b015c02f81d1011e0284075821310624244432882d101220bc4ae8ffb045a40142f5909706ca060c17e86e3072e00c485790d3007612e485390a102aa09b4134808d104a0a2c34186950d2e03bc2138735021e1d3c23040ef845e0d1418f408d80be074404780a101d6) (q (ReplayFast.packedGroup 6 0x35c06c80df1926036c68e445788ae32d471c81411b89115e22b8ca10276379a22bc137026a337222ac1ab19c510f6319912a88771b942aa876a800f001c3894435a32a003c81c44278aea13fc27e846b0a721662212c56b0f650e8e7d583a31b55103e1e687aa878b1afc34f821b0789030e0f580a301863afa1e2c57b0e1d094e2b18e7510a60e3412943b3894e444a1d6c3a90a2a37c21d5c5770ab61c4c0038fe6874b045446243a38ffa1dea10dc64f0c920b02107c20f04360cd21d0c00911150e7e7598fd4871b0d5c4bc879d1fa218a416040078bf23f44307800687131b0470d43738c1e17ec16040a78766029c22c434586621bac1938001058e1aa2199c56b08f2162a150c04909060ef42ed87028027004c150400580260012197c0130ed1068600981a0822f004c08b431f80264412183c01322a10bd6009916085e7004c36440c580260312060c013018102e600980b885d3004c35d42cf80263fda0f6c01303d90b160098700800f004c00342c180261702013c013004d0afe1a382be857b15ec21d427d808a0eda12ac2550c42187c523425595aa188c5254233810e01040b140eb81d60ffc2008c56830300fc8944155808a40e2087c00f210502de2898a6e813b06042e9803d0b45004e009810f013a02dc0aa41858aee1c3a05bc013021e02dc04e8184833f01fc074416d869a41f205bc34d00261bec05b40dd8666095206ac3e507fe338a009c01301ba165c06a40fd8ac60a8a012cfa50f6900861a586fa803715ac2c540138036043c04e80128037004c07e85970042164c15e4013803616e42d58013059e0e7c1d185b30742009442884570c6e0d642428575021e195c37d8154804b004c16785b90b560e8c1cf84810c1a08cc31b401b859e05b4009c2cf01fa00940cf801b00261474043827d058a127c160427d90fa220c24882c084ab0004110419f833e00962dc85b3046615d408785370cae055437585b90b5600942de8373069a3b5c31c81eb04fa0cd412a8394859f03f42cb82ce82db0e8c1cf85610156116207ec3a1073e05b407e841901aa043c04e80d5059f067c237823282db035438f810e81fb035408780fd125e027604e817902d90a360a08dc6845f09e4073416d813a160c119816c845b0c2c7c4416d8e4a08b2099c34721150276174856b045e15fc87c8377059a22d413086ab013a0dac0998873111240ac089850d1cc23e8c2919086813b15fc87c88b50d560cf41bb8261059a08bc174856b013a234c4648fa30a1a04541b388190b16148c7304133845e15ac37680b306d605b47d18819026608cc146858b0e4a0b3a174c58502fe0d2c2c286fb016e0ba204ec37705720cf404e422d8e562452010c57f0742006c1d1802104590ba639288ba85af125424d42c187420e7c1608fcf07be0b2e1f68ce485830e841cf8f3501423d7a159c38304c10a362a8854f1271085608188b0835b1ddc2c540b7816e2e8c0d680210b7207d41ac86eb0b56009400985bd22e2068c14b833506260e3c16041ad90a639d405b817906b21cc418383710dd6158c1198ba30026009401085b903ea0cd4146810902c611440d685ab03460e841cf81df08360ba436f85790a3d06b61d080250036004c1cf8087039a1064368851b0359048e1b58470816f39d42b183590dd616e42d580250b7a18e4091821502c602dc10e82b30e620a5c19a838d058316cc8f342b39cea0d642b18163043a0afc1c682b2857f45b41ca42159cea16e42d586390246214c1ac8159004a004c0848feb05820852091c0250026048c1c786f902110af637691c0854704240b142038f6a0454101428b86ee0982126c35902c508d62af871684671bac2b18fb6845f0e8400d83a30042123c2bf822d867a4122114c55b2225085642d821e81ab0e841cf80d50427129c20c40d581fa03540be88fe81ab03f40e880d50dd61c9c49541d18aea07162ae8598837b1aa437041b18ae613ea0d7c823206103f600983d90036021c1cf83a102ae03f20d6c12b05f10556395815482af1a441f5840107ee3ce207ec15707420e7c07e81ab87ba0fa4674419f830a46844ab41858e3e1c944b14157873e0e8438541558e3e246a099c5611f6d043e004888e81fb338c077c3f519e903862288219015903561d183a501a903762ba907281ab165405dc58f0a9502861fc913a813b232444d824f04c2234a047c7f5087d02362d285af0c710216307885d0c6901be36184f880bf2d04027c727162d00ee17986ef0dda17fc16b400186660cb4198800100be07140e3803b07b2013c3018079097602140468b7707e60fdc62c806f18c502361ec80790c060ccc196833107f20fd41f88b7500de2dca042c3d900f2180c199832d06622dbc61f83ff080230ec61e806f9fb21f8c27390b2809f00ec037800116e231341ff840107f231246258085186900ee046803b00de013c624805f038a302462686f10dde1bac3388665189e31442ec8635209e128c43e408d809e01bc047805f038a302406d8b87038e30840ac81aa809f061c02f80bb0bb200ec0e2804f181e304c605865908d6305a027c18700be02ec0ce819f0bb2180c01d808f038e013c04e808d00be071c047803b030e02ec2ec8603033e06740278a2718510276611813b1799013e0278c590ce2316a027c78d009e) (ReplayFast.packedGroup 6 0x129412442f39c6e39042668e3a85db036c31c86350d3e38320d4c60f03510ba6152869d03250b3e2ea861101b5004600884bc800f004400342c5802211d2160c01106e5086e008821a84a700441c642518022094a127c0110789086600883aa83ff004434540138022004a002c011000907f6008832e834300440d041178022045a0c6c011063d062e00883068313004417a418780220bca062c0110189030600880c082b7004417440fd80220b3a06fc0110589036e00882c0804f0044013406180c2432a00fc2ed0dfd006609c81451c4d004600f801900220d5406d817f08f207fa00fc15b003200442dd85ad0316061c00f8fa11f7a02ac31a40918672093a00cc0df0122006427240df81be006619e801881bf0e840488460803313ec10c84eb012213ec0fe852309d60e4404885bb0b6a16b400c85bf031a061c06f801f069e0b2407e84790d2603fc7ef8251073e0d9422888751222228c48180b30aaa062408983a31ada35bc48382d90d7e35fa228c5bf0b5a16ec2da82510e4e224445b80b308a1148e27d809107421c94395891089f70a041c844eb89d60e44048835509f613941d042198122086227dc6ed06fa3f02275c091071211860be8218872302441c8828308c205f400484e58e4a1c7c4af446188c20a0a228c303022635ba1c8c283012222441c884e508a22252272c71b02fa222a230c34b08a109ce69e854a812309cc230838f10ea056c445817f07060242260c199237912f61a68004897716dc31c44b986b21bf2097c00f001604ba24dc3cd220112066f4813519bd0b1e2a082c6868b1bbc1a2420f8002083a053c561014d0606206818083570fac0d540a187e2028223fc3492361037619380dc88fb00045f042f5814a0bd218ac31521dd045e2bc811685231494148434386861892179c37d05e511d61a68377000f001c81242578d56095a228c18b031a1bb41bb8334875b0e0419a439f91b21c9c4654219875a086206fc39f12221c9406f890a873f1c9c3958311003e254a0fec1fd11d9093e1b08d8d049d0b1e2a2847509f107fe0ff83a084e7056c13982c700120d6423c81fe858f056c0bf827381b60e3c23041ff8e561c7c48b41fb8ad61d4a0afc3cd073d056e1a9801e82631094059874281fb06340c3834f058d037e188801e804715ac815401197420c4400880db00462e8443a86d3003e222c0bf898701231c8c44a402397420c4400f801101b621d444588530e522242008cba101b60c4400f817f0122230448580df0022214c48840118622237400f890b02fe004401189030212040c28986990e36381c48b86d5130d037e18886d30dae261c48b80df0e36244206fc8dd0022008c230890302120dfc0818513119609a46f140919742036c188801f02fe037c36989870e56024206fc0df1742036c188801f02fe0c2c17e8853026203f423c838302be056c13981fb03fb1c9c47b41fb8b7616b431b80db03fe061c1ae828707161f2c0fd81fc84e71ca447541fd8e52231a0fdc1fd08a20a945ef8bdd1a6a07ec744415b91d2230c139826111ea00640118187025e252c08c8dc11c220a9471a40fd90a62e84188801f01fa214c394872312bd03f6457895281bf2e8406d8311003e05fc0ad847902b203f406f89590e52257a23cc6ed07063f020fec1fd1e0d11466e78d2504023792126c563049907fe0ff827904ea21b20ffc87504ee230207ec011004603f20fec1fd040207fc74641fd9a8a07f46a843ad8e4e1c844af421992221c6448b419f9ff21d4200fc17d003d036e1898ba0803f036c0cf801f08a20eb4159821912850eb622880db0a3215cc0cf801f0032008c80489430b321c744a383890d7e04a41d6870e88a3067c48140db833e036c48142298d5a036206dc01f02f61c9c06d42198e3a251a06dc8eb01b6244445b8891129e0ce41b087b51f461f2c237419f8432004401181090b5a16fc00f86a9003205ec0cf84511222228c34c822908f2372c09585190d8e0c2c36e44798312042c08a89070616442a114c8a30032008c094822911d9114600c8023060a1c9c45b88910e42257c1c4812911ee044c5ce8451067a2362228c26d04710eb623584fe8453044c6e542198206067e46e801f0e4e23aa00fc01f0a3a004400c80870312061c42986d703bd007e230835b1cea214c1ac82290ab6004400c8023021205ec0be8163012e120c0cf83ad114621d4081801f04e2232c1bc812911da044c33d8dc8803f21d40088019003e39ec1d980ad010e23ec10c807f19310eb6349835b06720eb44348103060a09e41c587cd0f5a032c143889f07121c8445e43ad8d26156c88980970c3611441d9810308f221fc1d6887888f30c1419c835b08de0c14081835b0f9a1f3c3d6877101960a1c23888ef123a0de413c91e1119d11c603f9184833f22144818305067209e41c587d10ec615d41d98599123e123c0cf446f84f20e2a114c22902f6227423788e7022a15bc01180190256054c2ad86eb002216fc247858f11ca042425b84af0a162f3c2a5842306b239d40b1861b088a025c23e88e288df004401181090ab615cc2cc80110032007c47283591cea05f40b188dd0906114443788e3015a086413c84a711be021c03f83a9199d118637583591f81037e391871d12a5036e4758305122103661438d3e81af))) (q (q (ReplayFast.packedGroup 6 0xcbc392833d16b90cbe16082670e4a0cba1cbc42501660dac0f3877d0f4a468c121432f946a2adc5ae842501660dac13883770efa1e946668a7303ce4634121431b82260cca15fc32b032b06547de8159057d0b06133871f0011099e160898d04ce25fc1cb89b907360cbc2ae831507310b061cb89b9065e0e64393838108ea276a133c39713720cbc1cc838913560e744ce82ff050e0ce41ae826707161f343cd87ad0582276c37281bf02a60c6a160c33910a639d4349861b05560b047ca439d872e26e48b8839b8e4e276a1ccc9dd072e1c844dc439782fa0cba0c6c57f03190cbe4ec832f0e5626e2197c39713ba0cbc04789da872f1c7c4ec432f8e4a276212fc25f20550c7e00784b6831b1c4c35b818c863705ec4b843158866094a154c1eb04f610f2127c5db0769086e12782a904350b1636186b901b502461e68429094646aa00dc09100360c7a160c09701fe093200dc01b0582161c28b851312420c542b486e70a0a1c8c162817911560dbc1e2810b0226126c47943158a26143449e42c58a262412160c01b0582144c4a442c180361c9416080ad8afe158c375801310a639d421982530d3e1a8c167824f0a9612dc00e800f01ea02b412642c192c22514283872b0629061e1c1818a8037006c38f83a0811f158c162401b830e024400d808f05820c54392894d0516243218ac9510516244a160c0910e4e1cac4aa408f830e006c4b080910e4a256a00dc091072e0e744298693011e256c4a4854d098a1d2c40d82c11232225c2508179003622fa160c0910e56256a047c091011e0c54395894c811f023c048839b06361534160894d065e243218dc8531cea175412788530d260e741cb839b098a1d2c40d820b012225341cc831a862b214c18a8e74873724c449e8905065f15ec197439990a639d42ea84a1049e221a18dc01b1159023e0488397073a0e6c2188e7510a6186c34982c106360c544a6808f12790c6e21882c101220e5c1ce839b12b62524047c4c5092a023c3ff43158baa093a160c091058224fc2a98934858315342a78930830f061c1de82c1062a04541cc42c1877a061c160831b073305e4455431b830e0ef418ac72b12090b8e18a82e285830e641ce856709b2202c3c0815309f605ac18d82c10a9e15440cd8905129224c44a2857f065d0b162bf82c4877b061c048893e85430d642b182a1049a01347e483bd0bae12e21d5c6d70dfd061e0c383a181220c7a0c3c71f030d0e460228e22848b01b43cc8500830f09140c383910742024439288b287431c94048872702f224321c8c8b9012225540bc872b1225061e1c88187117e1cac0bc8918830f15342b38397073a0e644298e7504161a4c2ea84c50ff2200c26c8119030e22821c8c09112b6082c459424581220e741cd81530ade0454122880b0e7e1e040b5831b0f86153418fc009111902460be843b063e0244484846111fa14240bd88a507560e8448c8391122510ee048817d12090c7e28c831e880743ec881824c869f0f54043431f812205f41a7831f1232100c482410786ca044c05981068807024423088fd10ee01fc28a817b08060cf445287ef119a1d9c1389176869f05f40488573091e13ac69b8900863f0244230817d11fa39ec480831f092621da18fc17d012221dc0be80911cf62404373846111fa0e741cd817b114a054c2b8831f08061fac3df855312090c7e048846111fa145448242ed83be0e4c0ee42c1873a0e641a7422fa03e1362048c17b045e02442308e7b0e421c9c49d82ed126d08be282817b08c208bc45384fb0a322492117c4790a0a05ec13c857508c2127c03f840309a21fac3f780971f461d9c11780af0876156421484a51fca36e4810831f1d3a3ab41608b730d0e1c9c40388530a6110ee04888a90a320d8421d447989ca024444084a50ab2361c2828519110e13ec23c4107820e039a29ac7d91d222152201c397073201fc201453192a213ec45c4523876e0ed4005879889a301fc1cb839901d2100c3f6876081231c8426884eb0e4e024429189610aee0b3447c836102260cf446d889300fe02cc083822e8a4702442758397073a0e6c4298e750d26186c2988523129114c626881650862118417645238aa610fc3f987fd0a2a1312176c359043215dc73a88530baa1bac2ae84330d3e0bb41278253059e152c25b801701ea0f5c0b1906903510246393855d09a21184496892906b2214c1c682191fa2175447888d104de45c412788e101222492275c46109d513ee2b78245203e1ed2275c491093221ea268c17b09a20d6439088bf043222641378e75071a228442985d50aba11841c383970866093c7e18253115a04b414181191c511396390889684330e0410c44d18e4e22e225ec55b0b3111e60bd886a869f0d3c40284d888eb0d6410c43ab8ae20dbc6d5850b075510ee6d58932874315bc0a9839d0736142c21d83a088c31474228c55d07650f160a9839d073614d43c0816a87571dec39f824487432014122439f8a3a0eca1c8c56f048a202c3c0835904320d6c6d5438d86fa0862122c39d0732045426c40b183660c2c1bc80b1048a098a1b9c19520cd0d3e1cd839d0ed50d0e2528866818f027c0f38269018e0d0a197c377069a157c003431f894a18ea183c4d1099a38da17ac2f5167e1c945a042f58e3e1c6459e42498aea) (ReplayFast.packedGroup 6 0x1b0c1ce40a585ae01bc145839b06920eb41ca832b010a02940ac83bd1de63c846ff8337026e021c0348e58877b161428b82f4810b0d3c11280850c6a16dc08b43ad862601ba1cec6150cad0e6e140806e81a714e41e6840f1faa214436380d2871f0b1436f43638f620334084434f844a176410f43298a8e321419a431b881e0d3c3d54315a072078215ec40107ea339210dc513063501be03780f30e561c7c4df826106520af435f821a81e71cac39289bc81471cac051406f80de2e8c2c2872b05c6028a037c06f0e5603cc8b880a281e7161417140a38e3e1c9459a406fa1f21cac250871f056615e42c28725166a158c157825307a601bc05180a50a06436c2a284b309560304242406f85661c9459a856304a60f4c15083550b0a058c02a806f0a36440c25580fd162d01be1598725166a158c12982a1165203cc03781ec84371e7410d831485230ed42ed829086bf3774111431f8e3e275a18bcddd1c46089a184c6ed03d60eb20b8c5650ac202ac214817085c70acc0bf42cb81662a5a157c5630d86094a156c9d5139e0ea44e442a38a26275a144c6310c56036a10cc1eb04f6087a0b8c459221a117207ecfcf01420b2c79a40a3814603f204ac53909660a8a037c16f012a02940b88121024e15f41aa83cd0ada0a5c8b5828902c6086429c853d00de40d2144d007008210720f6c3d30d8613fa092c5b10b4a1aa204ac125024207b404a42198afa0d542468cd3085e058c07ec0a501f90256090835501fa042405181630a7602520fcc1eb04f603da0f7c041049907a608480270146093207bc35501ed03ce590858501e62c5a0d0c0a309f5056e2a6815a82db01b4430415b8a9e2d12079c4ab01e504c638f810d8e4a28f2079c51103dd038e38f872513c5026e2d484ba80ab005c0058108801b109405980e2800f001c083801b02fa01541a682670df607e4104809a800f041c00d800d04ce05f4004826500aa09fc003824d012e0e6c08684a10261001e00d81070ac60e3c003400d803600343c481068197158c0d0400d803605f402a8267001a0ddc1b8809b801212843ea839b09263e8c40c809b0a9a144c2c5409b8e3e2d4200ec71f0a262d42006c159003605f4083809b02b6158c1a686eb22e23b5c31688530c4e00740849007001a415c0fa84a3066a147c34483090195007600e80f31cf1056e133801b02fa026c0838563000e0154004839b073a056c0fd810c82b71c7c5a3410d8e3e2ae204dc01b0136041a065c15b0dbd026e140816c800f0d342bf800680ab05e400dc09b00360ef4083855b04ce09e41a9801300a9026e00d83bd020e099c1ac855b0dd60d4c429869f158a2c8c2ba84a508520e7c2a58b111f8612dc24f8fe500fe040c00b80f521f6328200dc267020e0ef4156801b06b2086413c855b06a601560bd831f073e1c8456d8b5116760ce4182810307161f4c238401b80360ab408380ad0e422d1a00dc2ad0e42041c1de82ad04ce0d7c2ad83590dfe1a4c7e8861b09320d4c05682e315722b6c5a883390aa605ec51b80b3078a025c04f809b049a29d407f82530bc60c141c587cb0f9a1f447d187a10f5a1fc43b187b302ce07a406582af01ce14a402a810d0512006c21f42ad9636099c08383bd055a141c50b831714b6027c1b18499067a2cbc23c80af0aea156c37588531cea1a8c34f808d0c720b3c0fe81a90a96122425b84a7071b005c1eb431786ae086459785710ab60d4c1298ac50ca62c8c5038ae7020622c4282851507662c42156c267020e0ef41af8a9b0a0e2c6c50b80b306d612642ad8359071a2cbc2b8837b0c8a1a9c23c8db10ef21df43bf8317063a025c03e87ad0f4a1d044318fd10dfe0d4c12682410e12186c3498ac501fe1a0415582ad0b9601fc3ee438d8ab62c6c50b8359071a10ec573450782f60ef227dc0a5004d0686283838106b21bac8b884fb10a639d434f86a3011a068405c863f20f20a5c39e824c89f70d64429862d000a1a7c27d45078f3a094c4bc84fb83421af441b44eb8ac60c52272c6b7034107ce13181f30c710536081814c840f027c311820689b318bc31480da877b099c00483bd07431cac1d043bd82fe082c083436384ee0d8a1becb5320cd0d8e13c8a5a86bf09c413c8a9a865f16a474a42e386c60d7a160c7250011041e083826709b22cb413c810709b22cb41608ab7067a0df2160c107065e28d413384d9165a0b04171837d8e422d72171c0b306c213941be8b050606044c0c2c2e302ce1aac3be8fa3030a1e943e58641077913960598dbf0d560b8c1c48b0485c70d84181811302ce1df43bd8fa30f4a1edc3e582e289b305f416042958dde0a5218fc36306c228da04ec31f21fd006e00d809c89a3006c39b44c580361cd2083c727020d12e603f8db0893736e47118fe489271ecc8158a8c887b36e421e8fe4820f0b040be810688f31d0c0ae443d819a388a083c32f0582041c38c833d165d041e1338a170aba2a6c38c8b2f0aee0e24573843b1636041c58884a92119041e138807f093e041a21dc2710932041c03f839f16210f1605980e50eba1d7c7d187f1198e1eca197c17b05830b04197435f86be2ae2160c72505821cac59643bda2be090a1d0c71f165d0e7638f8a74858305e4160817e87371c7c51b43998e4a2d72160c2c1065f002413342c18582)) (q (ReplayFast.packedGroup 6 0x1c7c0108b47066e2d1442991710d262b5c4e88103094207a2086c72b02190a76182833907150436010801d021a0a74105856310a60e8438b8693092a1c7c1b4429d804204340ba8585050200748c5872515d604641b189870d5614342b3854f0b1620644018fb5164d04360bc801d803a043404788530d26153c0108367142e12542b3850d0b1645c440d89fb053a28521b3c01d021a023c73a88530baa186c1ac86ed0a9e00842b583670c72184c307849506ea143408a858b0666206440d835b10061fc438883350d56136c2978441012e093431f907886eb45c431f8ac5164602dc5734367803a13ac086c01d0a9e0084086817506ae143408a84950e4a0ccc1b5833d153d0d8e24b80f2821b00842c28363021a143424a8725199a169c19482b9025a283408c8e651cba12ac20b840b0822399c65d8e570d1a392a1b1c54f0042125439280070a1a0454199836b06ce0ae419e8a9086af1c9450c41758e4a2cb2086c72514690076010810d0ac6214c34980070e3e007438b849506d100760ba8021021a001c429869306b200743ea854f0b16206440d8fa30e9645c41b1854f1b560dac37d8356853b1d2c14e4369965201bc565436394060a74518435795660a74542401d8a1a0072086c3570b0a0a041a5813100420d2408a850d0a9e0ccc1b5836f0df604321abc49701c50d2638f83988677046408a8a048657040c57f426b832a09aa0fac09303ea0adc70e42c5823204544b4412186760ce4526406f820607a2010c06f058a0dfc2c2802100e20c643758fb30dee04844298e7506b21a8c352869f011a1a2405c431985660a02167c4f709d21b620a6c30102990b162c2817f0043008403742a38e3e0b120fdc61901b506f62c2871f06c506e638f8982816f15ac195406f80de0a2c05b81b90e3e2aba0dcc0b70b0a07ec38f8ab3092a144c0388993148a027c3118277037a039473a8853015e02342ea869f059e43540dc41fb816e056e38f810d8e4a2afa05bc06f051602dc38f815a816f01bc145871f00de02dc4e884a1168a144c0d68356816f0a8c037871f021a01c40ba80b7013e07ec2c281791cea214c3118a31011a1a7c2898251059e06f43078319104d02de0388175016e06b41a442a38e3e05d408686eb00e201bc2b181791cea214c8b887b9011a1a4c34f831f0546268c2bc858b059e040c40d84c90a95043638f810d066d0d5e0bc8a2a821b01c438f806f01c60d5c0bc810c86c70b0453d435783f61c9453d434982f227b219bc72516990cae28982148653187c31189ea85af187c3118a5285870d5c1b1420784ee081a0cac2790329045e33b811683470da40d142818146406a125c071000d0916204824484731024756419f8af2067a114c5db1b31087617f823883d3143442b4189843a06220d1c119045101be395806e82eb125c1cd406f8b0a05fc03782b3092a068a037d0f900de0acc051406f8e5601bc159871f154101be73a88530baa0d642b1806f04161bac2be8585050618e438b842d0c1e184c0f481b90a9605bc0ba83290d8e436c3fb84ab1f3e1374779826904d5089638f8aca83df1c7c57641e98e3e29820e1c71f165106f62a7875f0ec61fc440f84410a52162a0d1c71f1641065e30f8a7a832b09c413b8a4081ef034c89440478346012c023824c81a700fc0f740bf83aa178204ac1db143a0782038c071180201ba042c3c3017e1eaa038c0d300de0c4c042828102f21ec4066912f012a01c40f440d3851601ba05fc3c3038502963b787710e962074293858a812b02940714085810a01bc1a482810e620c4c270851b055e06f2042c08500de02945d1828b01c502162c284ab00de0d24140873105160c4c1ca832b06ea02140cb8579017e021c1ea88511d66121c19b8502810b01bc140834906260e54195858501ee0654052828b06ea1ee41ad82d7095619fc161858b10323e8c15d816b0216034c2bc8085012a0894157824a873b06840ac8f08844b0214112862904a10aee38f897684430eec15d8220873712544e84053a16a014a00fc6eb1cea158c00f84d8832f065c8c9437d80aa440a1b9c44f04450d8e35c8362837b1b7c1b981bc85eb161417a41bd8dbe1b840de85dd20cd0d8e36186d309b21bf2038c07100ce078218ac5a51a8d0c3e77b81171efe19947c341178cbe19c47c040a580de029415784e100de02941cd856304a6214c34f82af1cea1e745d1917102f20a2c1a4858509560c3c36b847f072a0cac31485630dd603dc08b87b1041a199c0f441178af2201c1e981170a8a17f418a8502861f01bc05282af1f9506b62b581ad084906f626981bc858b1c9458542bf8ac202ac8bc8e2320ad0296052806f061e0e6c15f813282c31c9438f8b56814b01bc0528281085215e42b2856106920c4c1ca832b065a03dc16a810881a7056422b40a580de0d2437d857901a601bc1a486fb05ae161425580a500de0e6c0bc83490e6220fc1068363075a115a0afcdff19f604d472c40a580de0d2437d85790b0a029425580d38a360f342b6839b00de0eb428d83490e6213841be86e0814b01bc1a486fb014a146c16b806f05160e6c1a483ad072a0cac196808502c20564403842d01a6121c83a8ebd058a1aa436d40d389d20f5487d8456814b01bc0bc85790516300405283cd02be034c2438eb3066f) (ReplayFast.packedGroup 6 0x29613d81e0814715d42a54099801a026204dc6210c3e2992049c09b096d02460068009131d023e006800880df10dc1c24047801a00244dd4023885243a200fc275130500760f5801e80270f1c84b401184f209d44be400d8e56003400882250e5602b4008800d0469004600e802300260044023800d069a1bec0494047801a1c7c5014023811e004e008800d02ee0a3438a865501250046008834d0df6008c0068013008e1c7c2508ad90a9a144c0d64047811e0042011c00d00221c7c04789a2802300340bb8ccd001a05dc023800d02ee008c0088271072d011e19e8012804700343928a4a8023003439289a0801b008c00680a303d21cac38f89bf09420d644298e75000a1a4c0e1806f0206144c00d80a50022011c0f7830108e2054458b807b014d011e1858127030d004687c800d8046003400881e9174605e4079800d0022008c0f48ba30372144c2a68299008e053c1a680b70df6030451f84a10359004600688530d26008c14c81f7008e02440f4801102f2030407184a10e3e283c51883010206144c03780a5000e11c436184e1041d038e006829903ee011c01181e901820d3437d83130122128438f80e30a9a144c05b81ad1525038e13b871f02a6008c0b98b01084a0dac0b4828706021de43308c27037d0306008831302f20dc436281bb050235a417680690526034c81c80c10255029e28d816081230a6400681f7008e214c349834d0046053408181e900220c4c0bc86fb057602dc38f89b113260dc436281bb06d609847e5828103be099c28d80690805003601180e303d205e4098856b001a06f412585651282143407f88b105450036011831302f204c4071834b0df6056c212877b0ee21df43d2836b016607a42b0829903ee079c1348169047a19040d2818f091e162424e82f508520244053834903e204540ef807b001a047c0a5418f80460c4c0bc813106961bec0ad836b01c609a4212877d0f4a02cc0f3823d034a05a419f87790f3615ac091807b03be063c32d82048373008c38f8a6e82e7008c38f8ab2829f008c0dc414d80460c7a072c2ff02e503668bd8113029d008e056833d0e5603941048585029a0c6400d850d0ace261c355918b004615843928aeb004204641b284ad1d2e0362104c72b1fb9053687c80e582f23334047833d05160ae40968007051e1614160831301ca27e450689eb03ce0464180850d067e2f045e18cad0eda053451740e584120994147858505820a2c15c80070ace15fc75788b50c821aac072816904be2a420b4c42501660dac1d040e584be294a031c0e500c605a2147c33d0e4a023c145826712ea26441b581151b561dec2bf82b90f6e22d44d786ab01b105ce19c8172844b08940f44235803a08d2146c72514010a0617b82f9064606ec00242618a9a0e8a11ac725159108962088224844f3a44113421b86f23dd200fc355003d041628282bc81f703ec08240a58a9a029201cc03905d103061a6862d0ff6189c060420f8e3e288a0facecd1e96217c72340b9852e02e20d5c6211699067652b861f14bd065e2bc83ad1f31055e0cb8a68803b45c414c801d02ae0cf4051415786a20a6437d801c81df1e7c1b18157035603ba0c5c3e71ecd05861e884f0829316a42d286ce803b062c0498013003a45c40a4813122e2038c1b581150a1a05842a684a1066505d61468cb6829345c4011856106ee404c265814880431bb42bf848a803b00748b88106803b05d400e8021002501c6134907e80430a2c038802106d615ac0ce80e30f6602cc0de877d03ce09a43d282430c82024417a849d0971067611a802082eb00740498021046a0a2c09840f38e3e27b200ec0930e5600748b88174803b008420882350e5609843258725164e0d6c3668aeb06ae086c25080f28027067400987251505004e00e819d0e3e004c542401d83ea0e1c0ce8093003a29fa0fac19d0e5629f20cec18b22e2056c011828b06ee158480981498dda15fc214818d0a9638640a4418b812643e2082c68f052d024e08280930e5616140bc820b132e0b0456441878d8e19420bbc58501c61c7c1608ae0820b024c39581790449030628d838e8127024c0608ccd082d030620b8093068e160c1c186ed05160b340bb8715031a19240fa8149033a0bb47f791950082061a049c4170b060e0c376858504160c6414080930182008a049c20b0126008a060c351085610a42b080ab0aca152c082828f018212dc0c585a90d420b4431d8ffd08be083c18882c88127160c21486ed0ac2152c1a88383051e0cd415b8e1d01261c5215bc0f9056e0bac25b42b18562077a20bc17903d21046051855f0e2e028a140d18b0501103e19784b6804b0d84012430d861a0af620782bd0729103e1f783fb07fa33a2205ccfd0a5a0fa4678430d861a33ea204c07702550ef609a8e02844f149411343ad8a9612c40fe43a19d4a41fa11fc7cb0a5608fa1cdc3051f760a72023c3590ac63a7c023439988c613ca113c849044d0e567a18f7707ee33f21bac6530c060da6236825c86c71e7c0ab8454821b146435f842708cd008e0f4810d06d20dd41b1839502f20e64011877b0e7e044c2bf88b50d562f2c3928b4287331c9451443958e561c9458f43758e4a2be21b4c2b903d10ba62e882e886cf046408a8a0886c7008408343378e7a069c09541e9821a)))) (q (q (ReplayFast.packedGroup 6 0x52c82b406382f610a42528575091243cc21e405f809e06b400e805f01461bac075405f809e06b400e8e7b02f6284402f8653003a013c38c8b15000b0d64002405f8a8e12b42b88505085212942ba8561049212241df84e3015e001c0ae8115045d00760bb804f02fa2c3400e861b0c3e39d458a401d809e05f44d98b0d02f6284403a8e7510a61a4c2ea807b162e01bc1b7801d00be45ec08987790ef603e434f87ad0f6e2c3c08182870602068c0fe82ab05be006c19f81a514aa0704082401d809e05f458689b302f6284403a807b162e214c037837900c605740578085050a194c00e40859cea214c2ea83790366281c0f9406382f605f40278b0d136601d4429807b00de2c5c24c8a1100c6190404280af140e295404f827708f10216027817d161a01d40bd89b310a601ec03780630c8205f4027817b142201ec58b836f0e0e2c3c1d2801b00fb1b1c05840638efe218c027817d136605ec508807b162e0dbc2b88e7510a6175438486ab0d3e07f403180af0161018e24c804f0366281c185822d043629540858265013e018a037c04f14222c5c2b8869306b21bac24c8a9504e202cc1b5864506f61a9c23c81f10ef21df43bf81e5012e01f41a980f90d3e1d2c3d2874110c60934587810300de090434087090aa63eac169900a80f7013c0424075809e05f44d98b0d093205ec5088b150aae05ac54a82710e3202cc1b583c5162e031c04b85750dda0a9c03a8a551fce1c4c3be83550c821d8c3d2885501ce090c120807b03ca069419a83890d6e0ad41588eb682d7013c0be816b067a2c5a0b5c17d009e03ae38c8b14810b0a9c23a404f82ee03ac39087271682013c2b98519097a272c252808502d503ae075817682cf15cc28c81c480eb02cc1b5913102ce041c089807481f30d4c07c404f96762ce40b98b41009e05f40c24173830a05ec1a98a23159e080c0be8b1682d705ec5114085810a2cda0b4c5390a7d011e1da8525008d054e14781531bde0ffc6f9415387f20fcc700413385d6349a042c133011e1c9c0b287211682021419e8aa88267023c24c827906c20e1c2ad83530e4202b45678339060a0a7401287cb0f9a1f3c00d8fa30f361fc43b8851910a639d40a986930c36040c1cd8133063a042c10381ed04a6298a099c16b02ce14a42908441012e033c8d9824c825338f433e8e3881d702b4075833d0e4e2aa2075c17b010b0e2402f808502d21c9c4e440858e4e288203ac6cd00bf017c571817d03c1017e02f872715e1017e056872115e5011e3518d228047073c0238bbb004500e625f803880470b940e7804700be03f405b84ef00ea082c8428085076e1584011408581d6316463183fd16ed01d60e7805f016e0b940bd90851cf60eda02fc2e500ea011c0d2810b010a05ec08581a505ca011c03a808502520adc189805e8253021441e82b706220c4c094872115c504a617e812905be1eec3db877f0f9e066c4b68a2113fa28441a0823c82530a1c07cc7211585021617e820b037606140f081d903361dec18887b71d8205ca03ac04705ca0acc2bd8075025203e43ad8084808f0b9409983c3067a04cc0e780790842011c17283b31cf604bc83287bd0317052436c404785ca023c0c3812d0e4205e402341338266073c20f818b02ef023c0bb418b85ca4442099c1cf01f902461ad835d06ca07a4048813281fb03f413f818b052e33ca17ac6691cd10a06140836715e90bb6780865d1e05028e2ac842901450bae17581430272320a175cd21027a3202080c5f102010b4616887270e42278a00cc0191b8204fc6f042e99a9a349409c8d2885a326f438c89be859b05ec10542c984e209e454c42c1a1f61d6215ec3550ee9082e047820a857720fc06b420b82f20c640bc820583d2082c10242b78ae6156c88c42a38e4228f214bc27f07ca341213fc0fd03160fec1f18cf483170ffc1fe818a81fb102c296840107d63d7a06ac3071e3d028613f80fd0142035214ac4e7080e424a147cc9d19420fc4652428d89c60db2140c3670226289213fc0fd04fe0fcc1ed8cf484ff33a41f38f3884db12cc08442698a321afc130c3110dbd097e7668f4f047636b2125cd09199208ec64a423f8a4a0d7a101c50b040508f61ae830308dd08d607d854a843b044c072823f0439080e18281030405026e04d8a6c812309fc0be8090844b16943a242118ab234ca107c36b01660e8489841ab9cb63c8c09b8e0082eb06ac0ba8147028a325a0d5ccaf1c76050c6e1415782ae188c0d542098652279c3108a28840b023c390818683e309c40914117822e0c3c335867d1f2d0036006821083b300340ec41ef801a26b20f4c00d1375079e006872c83c3003457741c3801a274a0dfc00d145906f60068b248377003450f41b9801a25ca0d6c00d1625063e00689de830f00344f04185801a2cfa0bbc00d138d05ce0068acc82d30c0c089836104da02cc0c241618d5603ca0adcddf1c4a04e4769415396721c84587414f86f20d540f5829504f6281c0d9830b1a9607f20a6c1eb1a923efa0a5c7d9009a126a098c67b1e9504ae2538078824f1c6450c411f8e322cb206dc6ef0de2036a071c0e301e504162ad825281e70e046df40e389ca3d6a060c06d07ad02de1868105016e0e541f98f4a816f0ffc3864009801a002400689bb0e4e277a053c26f1321) (q (ReplayFast.packedGroup 6 0x36d2030c17f033636ba02fc0591aca358c0bf8d5c80b301646ad81851ac101660cd81c51ab1015e03c807480630ec4076402d805a066c0bf8f58805b3e440c28f52805706b400d4023816a33040118e1100c204f474240239d0e00c4011802d105620c43d4802b00ad00b60188023016a33040308e8502ea016423e91590b8e17147468e8909e2113407e844708a60224399847b17c9008e05a8cc100c23a140ba85e90bd63a0473784050046078a015c0b5198200b401581011b9d015e848803100b202d466080611d0a05d402b8e6f016a33040308e850286051c6e78e7d01e2401c01184a900bd015e05a8cc100c23a140ba805702863fec84b90a31b9e08ac16980f1200e056404c84a9057500c602c8431016a33040308e8502ea39fc0f080310b9240bc7e381e880b302d466080611d0a05d402c8e7f083a01dc0f0902f108e20ac6e787a901ae39bc02b909701020b4c7ef815902de34d40678d8281af02d466080611d0a05d406b807705ca0f3480041e1816a018405b8cc11d0a05d420e85e50415016605a8cc100c23a1402c8fc90286373a02cc0b5198201847428e8d0b8e016406bc1471cf9016602c8e8100ee02d466080611d0a05d420280231cde015c2f5915910561ea484b814305a6373c7ef816f02b2035c0edc17b0011016605a8cc100c23a140ba80590bd2076c8ac410182b234d205ace87016a081c0308e85081a3a040f08e7d028a373c08084cd099e083c747907b1c2104060308e85040e3a1c2098e7f081a3a042f4902f040e3a1c2068e810bd2040441541e18436373c103840d1d0207841078207081a3a040e78e6f00ca3a1c2f481e50fce20c42098e7f00c240bc742420f80c23a1426584cf041d086e1038e87081a3a042f484131cfe01844238e8483c3081c2068e8103c20b4c74385e9039e39bc032873b03c9083e8618e1083c3018474284cd099e0784747420780c23a141038e8103363a1a103c06d00c23a1474381c5224239fa0d8c169036107861738e1083b74064415406180c2055628e8062820340ec0f040ed80f20be2030ce8708fa018466081a503b205ac7408e7f011203b47088e770fc611ac69e85a508d211b487283b481db01847438cc102d602240ec8e7f034a3a0423e80ed0886112c271884e81db3a1c0308cc103b239fc3ec820680c3076c73e8061039e39ba030c0ed09963a1c2f581db1cfa1b5436b8e8f1d1a1a0c0308e8709d23a040c281551cfd03b674380ed1d02061473f804504523a1c0768e81030a39fc84f8e8d0bd6076c73e820f1c2e1e4c4068fa90201083e0ed8e7d05ba040636a8e8e81db060c107846b1d1611b46c1823b00ba0404107806d21f634d42368d8301161e3c3c89089017a05940b691030052043c6e784c501da3842107c1db1cfa3a1c04481bb032a39fc740909f039e0ec47468e6f1d1e1a0c1228e870bd6132c27480619c22018416e903283b73a1c0ed80890376065473f8e810a02175c3378e8883b73a1c0ed8e7f030a086c74041db82aa384417e820f00d6076a114d0391c21086e17e806d041e38443c6860303b5083e09b91031b9d082e2358e8a840f04d46e742059a223e0c0cb8f7083fb283c38c8a0c81ab0bcc06a8f1909ae3cb206ac4cf01a9047e0fe8721023d07f65ae8727165d06fe0be8008815b02b450a817d037d02b60fe80ad0e4228c2101c5fb0f4d07fe7318e4703b232da0fec727145d07ce0ca81851e8d07c675c8eab02fe3a8a0f7ceeb1de205fc77d41ed9dd2066c77241e987b20eba0f2c3d9079107861ec903c803b0fdc00e41d987f200720e2c3f50039070e24f801c83830fcc00e41bb87e200720dcc3fd003906b6287801c834b0fb400e41a387d600720cdc3e90039065e1f3801c832b0f9400e418f87c600720c3c3e1003906161ef801c82ff0f7400e417987b600720bbc3c1003905d6200801c82d70ffc00e415f87f60072075ce91047d028605080ea82030174080410d86720e6a077c0db03fd037e00d80df020d01be056806f0aba03bc1cf801c81df01bc2bd85190aba166415984670712057c35f83d9021a0b1c0b5846b210a08a481c80ee82e7265c39389a082e30fbc00e416b80de146435f86d882bf09a4031415d9bca00bc77e8ec91e023bb42fa884682a7145400e411780363b5c083407f80fe0072085c117061e042c17640fd89de13d486f40f981fa03e2085c30f0cc619bc78240fd814205d207cc17501d7120409c813d1935031e0af80c70272050c65a40c99a1232a409c8cbc818f37fc6e2813d194102de05b8421003902c6248801c814304dc09f813b194502460a9801c811f023c33d82f4811f38cc3308e2e810300c42e483f90f160202042c5d7208d01ee20f80fd003901d620d80a1003901c6077801c80c7023c004405f81320022006c3a90039002600482b900c5002603180090d56261c0bf806304ae002603181ef001a02440378267001205e40dc83a50385002602f800880df0a2c171406380be063c38c818680bf45c4006c00d02fe0034004800d0409013e0648196803b05dc0be804f136606b400e8561094a05ec5088e7b00be2c5c19e82a7004205c454a81950eca36fc52a864109be083c003405f809e06b400e817b142212944d9856106de017c54a80b306f61df43d280630c8201c452a80ab0aca) (ReplayFast.packedGroup 6 0x6cc061812d009e06dc08281b506aa015c05581a1017613040718159096903160ac80f88177184419e81490c69015e03185490a8a01f40db810504f60d540f582191f7e0d3c0e486110c6a015c22380bb016d030e031804f00fa06dc08281b504f607e41aa81eb0a321ae406180db01f603147df834f05124252062c06300fa013c28c81b70186036c35c8355018a04a40318519014a120c03840db836e06d413d83550002036c10c80dd0bae0cc41ce84f700e103ee031857306aa15742a582d504da068442a40c3836a07e41aa81c9010e08648de848300c60f34109404f80c6013c28c857300fa06d413d81f903d6157406280c3004e12cc27e84f91ff20cb47ec40f3894e018a062c16700c5013e03180f300fa06dc08281b5036607e40be817b003604b4027851d010e0a5c084405781f61592027c063009e03cc03e81b703663042027c07d06aa07ac0e781c7043246f40558057018a013c05b40c580c6120c095807080af018c113851d0b2e015a052c0630aba0e62041c1150676283438e8a0e80fb018c05280c500fa159404184a704f60d540f5822100e20536235836881070744031407d84f607e405280c506aa07ac03e8159043e0d3c03d80b70186249c1e78083004d01f603184a700c609ec05280c500fa0d540f58159043e3efc8528071094a05341b440a580c6165c05240fb80c607ac07d80ab1fc90296031817b029e1464096817d00361474062807d014a1b54079810985a2049c084807f022a32d2084c1c305a103ee031851d06aa089c02680ab062d031603180230a3a018c13d81f9004601f40be835503d605ec4228087207209640368381018a159411085970a32006c07ac2d1024e070c08a80d59c8a39440c28e5a818b005c0fc81088047018c03e835500460bf40fc827b051e2114043825d002e01b43298343029a0d540c484d30251020e031800101ea028c424402380c615740fc802300d20ecc043404f890621248de402381aa07e4061831b096609b4013856501060edc03183550aba159442a80d5029e09ec0fc81f70a8a151c07d84b3073a03140368083009e008c0cc80610cf6056c0f8818b121e3d9c6fe81391ca9062e6f98e4902723d2a06ac06303f215d42ae80d502da1662094c4c103f503560a781eb04f604a40fc807d06aa03540ea8219237a02ac12382ef1cda062a123c06304ba21142538483083104a61c082da81ab018c0fc817d029e01f413d828b00c6006c0bd812d01aa15d42ae824704ba0d0c0a4864d0ca6008c07784650252046408a829d86761c9c506428f88a2018a03ec07d045a03dc03182a9020a0a8403e828f0aba0d541d580a4852f165c031428f816e09ec1ba407d85520a84147807100c60a74082829700f90a7603180d30aba0e7c422429780c6194c082428f80c6041470686d10ca61812116c46100c5049e1168126850f070c0588008844f018c28e822680e310740384277873e018a05dc0630aba111405d42499fca018a0bec17d00c507f60ba8ef0837b04640fe407d84f620d2002c00502f606f2002c9b7038609dc056857106de01fc1248123015e2a64056836f0ae226dc0de8719164e01f48108653000901f613b81f71632027c074875d050a3e8c8158dab15ca01f4591424980fe36c210ec719164d029e13c80a683b72c7c3908b4c837f02240af81711d45061e7a88f6b030a3e3a0b0c047001a37d43308df280130a5c0ed896f001205844e88389049226a20b0c161133245c41474161837e26d40b0872113a105860ed896f136a0a1c4e7818700120e2403789a904ce08742c0816113110a1e004829d13a20e244d4828702fa26d214ec71d052f06fc4da4187936a0c140c3428f8e3a273a143c009049205ec4b7424984921c9c4e74249801211d41c08989043b09bc10e8187a2e226620aec1351a5d02fe13e80be804715741d980198aba09240a981ad000e09f40f0806d01ee440c04390fb057a010c42a8023064e0a1c7fc84630b4e006417484f3039e061c04d815c850f0a1c0b881c51de90a1e773815f1dd50926147806d050e0d54124428f84fa0782145c45110890a1e77d866d0cc23bf477f82850b4d08ce87d823284ff1c9c585410d850e04320f6c1ed04fe3dbc0bc8f7e84ff06ec0c28f6083db3d5479d81951e89078e13f81e303da066c79d427f9e9a3e2c0c28f68824701fc09142699ff21e9a12dc3250642096c239814684af0c8468b4253821e40e2124d10321f62152009c2dd0025019603283ca83d30ef40f44245942e044c573424382d63e2a120cca5032a327a11fc241047e07040dd8ce084833c3466e81d91e4508fe66c816b1e2108be72d81c11c91004e35885f500262132116c7270545049e0938a1a84533dfc0e08d0c843706ec0ec8cfe841f083c10d819b034a341a10dccf702ea3da2107cd0d1f16068c7b7420b85ae2be43108a4e840f07bc6838ceb038a34320f7c1ef1e9a05d47aa41ef83b200747c541ed83c63d520f4cf791ec21f8c72e41e59e463c340c28f1683c707140bf8f6e83c307bc0f68185038a3bba0c3c20102b9051e19090fc82030de40f591b881fb01fc067c153019d03b668981c519dd035e67681c51a1d033e0068ce6816b068c6ac4099830e3582040cc89191605fc647406180c236b46d981851b7501860308da9038a))) (q (q (ReplayFast.packedGroup 6 0x1b6a0c7c2170db500ee0ad81550a4601e43ab82950016388c05d8331065a00ea0bcc457193a06ec652417580da01e404a4171837605e472a413582b6055409a416b84ba03520afccb71962071465c4145850609ac0614143822a06f2076c0ed00ad04d66ee81df021e04b4178909d0db503b60768457026a05040cb8e3681db015c0768457026e32e40ca8cb280af015c0a18dfd032e3802024ce910476053c024844921fe16a4139414380ae0a8c0b58df8827b111c292407380e605c209cc409025a0a4c400411784b208bc0ec816b1c8903b666e8cdb032a338204dc1e5013605e40dd8f1a81373c440ca8f0a805f026c01780ed19ee33fc0ca8d0c81db03b40b581971edd03b67bf81a51ec1026e0178297041d00be01783a7040e0a5c017821b045100e606d81291a6500be0178c6d0072062409481d10852036c27180ba807300bc636809b08c600e412785230342029436c4039813600e403f82971e9a04f40d68e4b0552099a04dc09b005e3d5204dc039005e026c2918f7f0372090c07784e28137148c29d8039005e0f4c14487e30fb2382409a8e6680733434017c09b19d603b4683815f19fe00bc68a8129049d00be0768d0702be33fc5bc8039005e04a40528522807303b4683815f19fe1a0c09483bb198a03b468387d90072329a076c15b16f202ec291409b82d6026c08b813901da148a09cc16b02ea0efc26e8139052e316c05141398fb20ed42d2829703d1045e0b581751ef211ac3308f9281db0a5c62d80bb82f6028c02490ff0b5216941c684b6813705ac0f782971e8901ce0398195037637b2039cdfd02f237ca02bc241194100b604d8057005a091c0dd81951e7d00b60218057052e00b47b6405780ae01cc13e40578136010c11a829700ae33e40b58f648137010c7c88f730136344c0cb82971f09026e04d8f7300863e441c88f5902f20a5c123409b81363e14339802e8137010c14b8f90808714140d68043013603b47b9818f005a02ec7c240ed8a0a066c0e2815f1e7e3d9405dc045206e021c03484ff020e037408b409b813633e40cd8d128137068c0ba8f72808706b4021807f02ea050c00e813d04ce39ac7058f591bb20b3a021c269008602ec076404384d2054c036823921f6021c881804305560ac40a282a703ae04e4160802f04920a340df81c70402026a146c46b051904e61348505047201b488182b102720ad4277816705661bac06e854b08c6042215ace6b038a393a159c23900da440c87d808701c60af412485a6854f0a9c0e28f308563382c0e28df68557359c0e28d5e84d314140d68fcb003503b60768b7f05560ed43ec85a5195604e41348cbe85570aac7c281751a050aae0af81b91a2502ee09483d5017509a607d8268855303ec7fc42a79e2a04fc0a28e4f20a237da151c1a5032a328211dc0db1d2107f60fe823a85431bac2a5428d85460a3415042a385460a3478042a3851a19a47cb42a18cf61984782428d8cb619d43368f02851729643908a6e83fb0a2c0d181fc851733440cd8cd68513053c08441f383e60a240dd81791ee10a2679e81951ead05c60b88e0084bb06547244259996a32c40dd8cb883e73e0c0f98f62848f3d947c281851e9108ee77d8cd5034a3bba11acd0b1f2206947b641f984d60a0c0f0417f82fe07e2061c0c31dd63bec00e8cd6844f394c72381851cc505c66fc81851bdd05860b88160844321140da421984f209bc4b34211843238120bfc2111e5205fc7884211877e061410841f983f23c6a0fdced31f1a08ec6dd41f99e16071478c41eb850e3dea0b8c17102be07aa0b8c1f9031e05c479c41f983f23d0a0edc1fb03b5087e6fd8df1030a381210cc21902fe07146fe42199be6066c6f6421381b6059c08442119e1e066c78541fb8e4e1c6459041f982fe3d7a0f5c1610336071479a416182c23d0479b81951e9505860b08f5d030a3dda0b0c17903763d9a031c16100c5074610880628033006403141b18362018a06fc0df00c505a60b480628393415403140a38146018a023c04700c5071e15b8062838712f40314105820a018a0a5c14b00c5070629a8062836f361c03141b58686018a0d9c3b300c506862c8806283332154031418ba042018a0c4ce7b00c505ee6dc806282cf15cc031415b8a32018a0a7c57500c504ae0bd80628253129403141098b32018a07dc59500c503be2c9806281c7157403140dd8ab6018a06dc55900c5030e0618ee903b23352061c175038a333a03ec58d00c501ce031807304720d0a039c063094a01f403980ab0177030c05d80db1a0606ec68940db83b207047c240c380c610a425285590186036c0718f8518e606e406e8f9081c7018c21484a50ab205d40b58f7d18c2037627187c481b7018c06184a51a06344c0af8d0b0a321f12061c063085212942ac800f0186340c6898b7f02be028c1468d0a8187018c21484a50ab2030c7c28c73014606e41468f908187018c21484a50ab205d40b58f7d18c20a3405140bb9eb233bc0b58f488157018c422803f04723f9203ec07d1ee63d940dd816b1e7e330c67c407d80fa065402b8185108a01147a4407d9f0a065c0bc8d1319863d6202bc195034a340a027c06300fa06dc0d9855d009e030c02b80ab0d9e05242db857501dd02ae03183550aba1bb42bb82350611015e031817b00fa) (ReplayFast.packedGroup 6 0x6040e7814d00b203dc14d4059844609ac00c40278872009a018c0310e420872029c0c1002901462d386eb0126152a01ec05300c900de0228532806b0004094807a802b01d414b8007800e06b4038812b04a600d410f8227002a04dc189817e802b01c40958253044e00d410f801504ca00dc01dc1150232281413c82c4806f01c4185817f0dbe04dc113803b05e2025201ac015000e01c482881ad044e0454095910300ce0184132817d02b2017c06882c512d6086413a810112c9005603a8077000201c40be801b00ba074c0d68071220601ac82881d702fe00f401a801510be07d40c28ece806b394c0c28e46802b01c40eb817f20a200f48818015008200d402c80e10cda078a01ac79500e2440c033806100d6014404580351e6e3b3c01b81830222134201ac08b0f2242243c78785030a3b3475081830b9600d42628191023607dc05e822b03f100f6038910300d607c47b38f4b1cc63b4c2e9803d10221e3c3c281930532015202ec17d003600040388077035a075c0e981cd02fe020c03e8253207205bc097806105a601746f881851bf501760428f371d523b3c14f85eb00ba44e2042c1850bd205dc7508ecd035e425a041c0711ece3ae47a582111da60a7c09b87831cc61ea481c8e1705a604ba03ec07d030a37ec09b8e5280fb391c09b8df080ef01d414b81e080eb00040b0407386760912031c17d00af08b402b800100c6006c0b380e30211018e00084cb00c602dc291807a80c7000413e816105f6030413081250db1015e0008009025605f40ed82b900de04b414080df01e60cf403f81ad196e08346bb80570e4e0b2c50940578012123c58f8a29014e2ab42b78122809b013433a867b1ccd0136718866d1c5d00ce13687aa802f3ec400b80328097269408e896a809345c44d1800913ae040c031404381c63fa201dc1ad00a201a47238e531b02398a01cc0e30fa21f3c3b1877101d2054404b809f01fe2a944f2403196ae1c9c594402d8086342a014c14f0a95009e175813302ba323a010c53b0211002e00081c280070624000c0010dae214c09581550006009c0058e2300020a5c016815b0062045c36a807d01de00a401c8021057e0892010c3d7057e005c19784b70042012a01cc3150fc20f5c00b84b700961bb4864913c806303040188314805b00040ad900e80530c4c000400b82aa056c14b800b07ae16942d78225062a02a406d905702960af2013c003004e0a5c0aa80751c4601343cb813d0906056c03e800f057a103c7f4402780060a5c000815502b6021408380ed06160c4c06a8115023204ac14e4003805200b401c800102aa075c14b86d702b6041c076802706220c2c0ea8223000601140f981ed01aa01cc22d86f504aa04641954003800205540eb81d504460c4401382970dae056c422800302f609f40f6803b04a900e60168029007100ee0f982a500e500e601f800102aa075c14b86d702b6041c0768087108a0c4c0ea81b504fa069c05f812b01ea095c0c6402d80021b540aa8029005a0a5c0ad8075005e03bc01c81070cda19cc7af8c5909ae396c0248fae80730554017829702aa000403a87d900ae377436b8287011219d43368ef5040a33f41c982a500fe0c440b94029852e00040aa815b0052075c0368ff5021500a60aa802f0ce60554017829700021b5c0148039007601fc3368f431f061bd4156403b8cda33f2014c155005e056c14b8523017619b462c402780020554188837c80030a5c013803b02aa056c0148075047e01e40008117026e04ec0bc81590491000673b8d3d03be0004051403180da3fd4055818a8053009c014806d00ce06d2014c15521f600ec01380db20ad009e14b80270062026c01d817d02aa056c01486d105f608fc09d812b10a6006c08a8287015a020c67240298052055404d802702b605f401d8079006204ac11f813b05f20a04058801b19ca045400680ac805305540ad809b00f2009c17c803102fa01b47fa913d005203dc03b40299f6601b47fa807900360a1c8818175010e04640d581d3050600a404481f70b9606443c187a9201a19847684083801a05ac509407780360464041801a8097027408f4027813605540ad8297040603bc013832d0f5e05bc09c402782aa026c0a78e771a7a152c21780ed02aa026c14b815b040601dc03c803b047e077c013809102820a1c67e86611a01009e078804b004d00c601d8155021e0a5c0aa809b02b601b47fa8031076204d403c81711c7206ec71e4171a27a05540b881bb1c4a39ac73482d90e0e2c040068afa82e3396c3308e5e826b05540ad809b00763924087806d1fea393414b86631c89043e14b811681370a5c087803b02aa01d404d80d5026e01cc09a815506fa45c40be815b0256006c19d82b9013904d60aa803b052e04d408780d500ea026c09b8073008221140e4842306fa45c40be815b0a0a006c08a812b015a12bc0b5800d0aa630e461b8f35098e13546c2416b850228a415c871d145504d60aa828681ab03540b8816b1c85043e01d829700ea03b60ad812b021e055481c403b82aa00ec14b818f04fa1f64076812b0269063e01d8155031e0114110418f831e00ec14b815501da05640a5418f807604d40b781b4813b0454093403b807605540c7803b02b6055429180db07ae3fd42d885a5031602743e08477068a)) (q (ReplayFast.packedGroup 6 0x5f40378005000206240a98003001e356c647800d00c603dc02f400594b200145944013825600040be8037002e001c0098018803b0204010801d0131008605a8d5a803f34bc641801d1a59004e000818902fa004c0018021004e1d5c01f806f0572007c015c073196d009e0008189004e0086009835501c605f4000823300da019c0358015099601bc157812700c600c40a9800d1e6e36b4766802b0079005e000818901c60d5413b80070076004c00b823300da01a400a806f055e008401a830302fd005e00080710076038c13b80010512118c01f86ed002e00a201fc0e304ee00040be85ff020a062402e403b81c609dc0038018807300040be803781e6445201ac72104fd00be03782b90259000e03f8002805b053c0d4402b8166000a012c09f0005008e0748002801309e4001c17d0046000c095896a800705f4012870505a2037413b817d004a1c1416888530d26008c4db80030012154c1b79171132e040c1d1801b02ca001c03289a50d8e0062012c02300060024000817d137e0ae403789a504ce0094071812b025a012c0d98007035a38ec1808997052226dc0068e46804b01bc15c817d0046000c0958073025a00942d380cb050a0a0c0474025857201bc001812b025a008c0be8073001225ec31182670002399428589b6804700b4011872113ad008e0159171005a266c182833900de099c0178011004a008a017c4eb005500b6390802b01ba000c004800122e206cc0038047001a054c7878303060a268c15c899480571c9c4ea838705a21c9c0718001057201bc09589af04ce04b4181850b023238ec13b8006804704ac056401f82fa007a00bc4ed002d008600091008033000436f400b829e002a007c0070002093c37040078002003c003807b02c200641858045000209f487f909d01b616a42d286d9036e1b3a00cc00f0002001c03d8161008a021c03481b0800f003c00080070032075c1898311039e054c01181e1004200aa011c019025209f2010c153003e00040f08021005a00140118a58805b1c84010402b8592262c13789b68043275c13c8b28803f01bc0154019825200040078071008e05f400381ad003601bc0a98030800f05f40078019006a0c44095800f0002006403890c1000e0cf417e804f06160004107801f1cea082200fc20f1cea0b440ab820b00fe036200cc00703ae0c4c0e7812b00322114020803f04b634ea00cc00f000e075c18983110616073c0ea8147003e40dc8de8021008a021c034800101c6058c6ec80330db2000c00c8149077100862278414803f001c0e781d7028e00040078311002a007c043806900aa1eac29c802302c6000c20a401f808200fc0cc4007801e000400f8021041a21141668045000d0086007801f0256000403880cd02520eda00fc129003e003c010839305060004013c01300e100861898001001e007c0fe802100e1007e00f800f03ae0c4c18581cf0252000411b801920ea0ee40f0806104e209bc1188009136e00347664019800201bc06f8007086a40dc01b804d0076006200fc3130002007c0ea81d7005a40dc13e802704d63bec3368efc805b003c000801503c201840fc806f0072034402f90fb02b201a410f84ff0da60b0c0c38031098604c2013c44d06e5007e000800f00e2007c09481cb03fa0086075826a803f003c000807102520eec0ee828300270d540e0400f85fa00040098079003e123c236831306220c2c00d8027004204a423581ad001e00b4000812b005d00e64c28721132500be00d81ad025a00bc08a81fe805f27d44b389f313e227bc03f827900720392016c1fb04be0764125400f8026007c231814f062200040b680c105f6003c2d885a50db203ec35484b70541008600f81290041009e009801f004e04a42914027803e004c03c8313029a075c094833d0002009c06e805c804f000400f801300f20c2c0a681d704f60cf423584630252053c23680271f660dfc3ab826305c21b62013c001025a009c73a8051011a0e32013c107028606b40ff401f829e007c06d80010211007e000801f016e00860098522803f004c000823900da030487d8ff50626053c124801b00160c540d681ea802700040b38013003e0084036816921f600b2010c001002602dc0b3800b062600841278e910fb214940178043059e009c02b404380020b3c06340218002004c109401f82ce004c0008020802704a400f8013014a0c9c0e0401f802613b4094846307aa0c4c03781670002007c0c0802da206010a00fc05d0dd603742794013825211ac236846307a60c2c188831300de059c26580010db21a4c02c80e302561a1c127805d0dd60414351825106b2067c16a81450c1202e4115835b009203fc0ac8013005a0194390801f00b501964cb896b00ea26fa02dc721021a268a016c9a50e4226c2009c48f06160c4418982fd000201fc016815f00ca030c0e5801300b61c1c06b8d0880b72bb40898a1a802701fc390812107161f443e787630ee2039c0a8805b01ae004c3308cca80cb01fc3c3866901ad0126000824f00ba0d64379848f0332025c024807f00ca19a4064404980921c844cb896b134a01d64db857102a60852032c00100fe03a401680c90ec61c1c2f687d10c8e20e4406880f0d62079c090823c80bb0b4402b80fd0061016600086d902520c4418981d703aa) (ReplayFast.packedGroup 4 0x9800500020624004801501ba45c413b80070006002c3908b4515ae054c18281031bd20df466f400b800a005406e8277000600040c4800f000e002c247817d22e21bac0048017001a10540ac812b10a639d406780f9014202b4351863900220cdc7fc8361004600b43ae80af22fd0036000817d000a002400a917101ba09dc0c4800f002e001c00c8d5b1aa60034182872115b1006600a80dd0dd6002c13b817d00020624007800922e2005c00c81ad0066006a00cc003000e05f4000801d191e321c23181ad027e00a400d84ef003d005e00180dd012e00941ac824d00aa08cc067828a802b00240028001031205f42d38063006208b4007800d02a63d34390815680130014000817d067a0024141828f02fa01bc00d84330002062400781ad0006014c66a400580020a3c0008189000a000c0be801b035a003c000812b002a009c15c802f005500560038053002a17fc00c4005800206240be806f025600e4007800502a6008400b80270066169c031800d004a06747a64033800245c406980f7049a40e4019402782fa00140a98003001e000402e82851a1219846824021825600e40be806f000a00040c48153000644540078007082a03140718b751ff201c200bc12b0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26828 : (runProg 6 (evenMask 217) (s26828,get4 s26828 0) p26828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h64 h72 h76 h78 h80 h84 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨Z1838,Z6449,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z7266 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4015 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1238 84),Z5516,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2023 103),Z6714,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2863 56),Z7503,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u12 Z463 12),Z4519,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u12 Z1416 12),(R Z5692 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2240,Z6859,Z2240,Z2240⟩,⟨(R Z3208 u128 128),(R Z7673 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4808 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z6052,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7082,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3467,(R Z7804 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,Z5275,Z1143,Z1143⟩,⟨(R Z1870 u116 116),Z6500,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u56 Z2749 56),Z7321,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z269 u14 14),Z4207,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1322,Z5541,Z1322,Z1322⟩,⟨(R u56 Z2050 56),Z6756,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z2976 124),Z7524,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z551,(R Z4563 u106 106),Z551,Z551⟩,⟨(R u93 Z1484 93),Z5724,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6901,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7705,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z927,(R Z4836 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z7120,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,Z5420,Z1171,Z1171⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,⟨Z2787,Z7351,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z341 103),Z4326,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1349,Z5593,Z1349,Z1349⟩,⟨Z2153,Z6794,Z2153,Z2153⟩,⟨(R u124 Z3032 124),Z7559,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4656 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),Z5788,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R Z6953 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,Z7741,Z3335,Z3335⟩⟩,⟨⟨Z980,(R Z4859 u72 72),Z980,Z980⟩,⟨Z1774,Z6249,Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z7176,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,Z5463,Z1199,Z1199⟩,⟨Z1976,Z6624,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7375,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z372,Z4431,Z372,Z372⟩,⟨Z1382,Z5652,Z1382,Z1382⟩,⟨Z2219,(R Z6833 u116 116),Z2219,Z2219⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z7638,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4731,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1556 29),Z5902,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7002,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3394,Z7771,Z3394,Z3394⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R Z4897 u72 72),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1822,Z6356,Z1822,Z1822⟩,⟨(R Z2574 u116 116),Z7227,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,Z5249,Z1122,Z1122⟩,⟨Z1848,Z6460,Z1848,Z1848⟩,⟨Z2681,(R Z7278 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z194,(R Z4028 u72 72),Z194,Z194⟩,⟨(R u29 Z1261 29),Z5522,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2027 103),Z6721,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2928 113),Z7507,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4531,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 Z1446 124),Z5701,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2244,Z6865,Z2244,Z2244⟩,⟨Z3237,Z7680,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1624 64),Z6072,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2452 64),Z7086,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3495,Z7810,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨Z1147,Z5283,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6512 u116 116),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,Z7333,Z2769,Z2769⟩⟩,⟨⟨Z292,Z4219,Z292,Z292⟩,⟨Z1329,Z5549,Z1329,Z1329⟩,⟨Z2067,Z6760,Z2067,Z2067⟩,⟨(R Z2997 u106 106),Z7532,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z559 u76 76),Z4583,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5737 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6920,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3280 64),(R Z7712 u116 116),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z954,(R Z4840 u72 72),Z954,Z954⟩,⟨Z1723,Z6192,Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z7128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,Z5438,Z1177,Z1177⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,⟨(R u103 Z2827 103),(R Z7356 u116 116),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4376,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨Z2159,Z6811,Z2159,Z2159⟩,⟨Z3038,Z7573,Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4671 u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1528 93),Z5809,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6971,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4866 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z6260,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z7182 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3982 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1204,Z5480,Z1204,Z1204⟩,⟨(R u103 Z2008 103),Z6644,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7384 u116 116),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4450,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨Z2224,(R Z6842 u116 116),Z2224,Z2224⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7645,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4772 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),Z5980,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z7029,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3401,Z7777,Z3401,Z3401⟩⟩,⟨⟨(R u29 Z1057 29),Z5217,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,(R Z6380 u116 116),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z7241,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1131,Z5258,Z1131,Z1131⟩,⟨Z1855,Z6473,Z1855,Z1855⟩,⟨(R u113 Z2713 113),Z7308,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4042 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5530,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),Z6736,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,Z7512,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z516 12),Z4546,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5711,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2253,(R Z6871 u116 116),Z2253,Z2253⟩,⟨(R Z3259 u128 128),(R Z7691 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4824 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1646 80),Z6132,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2472,Z7096,Z2472,Z2472⟩,⟨Z3501,(R Z7821 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z5297 u106 106),Z1154,Z1154⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,⟨Z2779,Z7338,Z2779,Z2779⟩⟩,⟨⟨Z303,Z4234,Z303,Z303⟩,⟨Z1336,(R Z5567 u106 106),Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z6769,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3022 u60 60),Z7541,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4595 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),Z5745,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2308 45),Z6927,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R Z7721 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z960 u20 20),(R Z4848 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R Z6212 u116 116),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z7137,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3569⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1184,Z5449,Z1184,Z1184⟩,⟨Z1966,Z6588,Z1966,Z1966⟩,⟨Z2831,Z7362,Z2831,Z2831⟩⟩,⟨⟨Z356,Z4383,Z356,Z356⟩,⟨Z1359,(R Z5618 u106 106),Z1359,Z1359⟩,⟨Z2199,Z6820,Z2199,Z2199⟩,⟨(R u124 Z3081 124),Z7608,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4687,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5842 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2332 45),Z6979,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3368,Z7751,Z3368,Z3368⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4875 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1799,Z6268,Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z7204,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4003 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1211 56),Z5494,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2012 103),(R Z6664 u116 116),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2853 56),Z7490,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4475,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5670,Z1406,Z1406⟩,⟨Z2231,Z6848,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7654 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4778 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1580 93),Z5996,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z7058,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,(R Z7784 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1082 93),Z5223,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z6416,Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z7250,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,Z5266,Z1137,Z1137⟩,⟨(R Z1865 u116 116),Z6484,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2731,(R Z7314 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z250,Z4199,Z250,Z250⟩,⟨Z1307,(R Z5535 u106 106),Z1307,Z1307⟩,⟨(R u56 Z2046 56),Z6752,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2965,(R Z7516 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z522 12),Z4551,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),(R Z5718 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2274 124),Z6887,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7698,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4829 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),Z7110,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3527,(R Z7835 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5305,Z1160,Z1160⟩,⟨Z1940,Z6539,Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z7345,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z324 u39 39),Z4247,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1343,Z5576,Z1343,Z1343⟩,⟨Z2144,(R Z6773 u116 116),Z2144,Z2144⟩,⟨(R u124 Z3028 124),(R Z7546 u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4616,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1501 29),(R Z5773 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6949,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3326,(R Z7735 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z970 84),(R Z4853 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1761,Z6228,Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z7150,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R Z5457 u106 106),Z1195,Z1195⟩,⟨Z1972,(R Z6608 u116 116),Z1972,Z1972⟩,⟨(R u56 Z2841 56),Z7370,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z363,Z4414,Z363,Z363⟩,⟨Z1369,(R Z5637 u106 106),Z1369,Z1369⟩,⟨Z2211,Z6829,Z2211,Z2211⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z7633,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4706,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5855,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2357 109),Z6992,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3384,(R Z7757 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4889 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1818,Z6284,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z7208,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4010 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1221 56),Z5502,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u103 Z2019 103),Z6692,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7494,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z5678,Z1410,Z1410⟩,⟨Z2236,Z6854,Z2236,Z2236⟩,⟨Z3202,Z7663,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4799 u72 72),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1590 93),Z6012,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7062 u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3462,Z7798,Z3462,Z3462⟩⟩,⟨⟨Z1102,Z5233,Z1102,Z1102⟩,⟨Z1834,Z6432,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z7257,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,Z5246,Z1116,Z1116⟩,⟨Z1840,Z6451,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z7267,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4016 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5519,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2024 103),Z6715,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2895 49),Z7504,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4526 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),Z5693,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2241,Z6861,Z2241,Z2241⟩,⟨Z3209,(R Z7674 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z6056,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z7083,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3488,(R Z7805 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,Z5276,Z1144,Z1144⟩,⟨Z1871,Z6504,Z1871,Z1871⟩,⟨(R u56 Z2750 56),Z7323,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z281 78),Z4210,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1323,(R Z5544 u106 106),Z1323,Z1323⟩,⟨(R u103 Z2057 103),Z6757,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z2983 124),(R Z7525 u116 116),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z555,Z4565,Z555,Z555⟩,⟨(R u93 Z1485 93),(R Z5732 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6903,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3274 64),(R Z7706 u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z934,(R Z4837 u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7122 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z5426,Z1172,Z1172⟩,⟨Z1951,Z6556,Z1951,Z1951⟩,⟨(R u56 Z2791 56),Z7353,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4350,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1352,Z5598,Z1352,Z1352⟩,⟨Z2156,Z6798,Z2156,Z2156⟩,⟨(R u124 Z3033 124),Z7562,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4666 u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),(R Z5800 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6955,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R Z7742 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z988,(R (R Z4861 u72 72) u106 106),Z988,Z988⟩,⟨(R Z1786 u39 39),Z6251,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z7177,Z2522,Z2522⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z5472,Z1200,Z1200⟩,⟨(R u103 Z2004 103),(R Z6632 u116 116),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2846 56),(R Z7377 u116 116),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4434,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1383,Z5653,Z1383,Z1383⟩,⟨Z2220,Z6839,Z2220,Z2220⟩,⟨Z3105,Z7639,Z3105,Z3105⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4732,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1557 29),Z5960,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7003 u116 116),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3395,Z7773,Z3395,Z3395⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R Z4903 u72 72),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1823,Z6372,Z1823,Z1823⟩,⟨Z2575,Z7231,Z2575,Z2575⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,Z5253,Z1124,Z1124⟩,⟨Z1849,Z6464,Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z7281 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4030 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z5523,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2028 103),Z6722,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2933 113),Z7508,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5707,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u12 Z2246 12),Z6867,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3254,Z7688,Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4819 u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),(R Z6080 u116 116),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2457 u16 16),Z7087,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3496,(R Z7818 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5284,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z7335,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z293 78),(R Z4227 u106 106),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1330,Z5554,Z1330,Z1330⟩,⟨(R (R Z2082 u72 72) u120 120),Z6762,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2999,(R Z7533 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z560 u76 76),Z4584,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),Z5738,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z6921,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7713,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4843 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1729,Z6196,Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z7129,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1178,Z5441,Z1178,Z1178⟩,⟨Z1961,Z6576,Z1961,Z1961⟩,⟨Z2828,Z7357,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z346 103),Z4378,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1356,Z5607,Z1356,Z1356⟩,⟨Z2189,(R Z6812 u116 116),Z2189,Z2189⟩,⟨Z3043,Z7583,Z3043,Z3043⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4674,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5810,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6974,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3357,(R Z7748 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4867 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1791 u39 39),Z6263,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z7185,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3983 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1205 56),(R Z5489 u106 106),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2009 103),Z6648,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2850 56),(R Z7386 u116 116),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z406,Z4462,Z406,Z406⟩,⟨Z1402,Z5661,Z1402,Z1402⟩,⟨Z2225,Z6843,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7646 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4773 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z5984,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z7054,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3403,Z7779,Z3403,Z3403⟩⟩,⟨⟨(R u93 Z1070 93),Z5220,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,Z6404,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z7243,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5259,Z1133,Z1133⟩,⟨Z1857,Z6476,Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z7309,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4043 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5531,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z6740,Z2043,Z2043⟩,⟨Z2946,Z7513,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z518 12),Z4547,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5712,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u12 Z2255 12),(R Z6872 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3260 u128 128),Z7692,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4825 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1649 80),Z6140,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2474 80),Z7100,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3503,Z7823,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,Z5298,Z1155,Z1155⟩,⟨Z1931,Z6528,Z1931,Z1931⟩,⟨Z2780,Z7339,Z2780,Z2780⟩⟩,⟨⟨Z308,Z4235,Z308,Z308⟩,⟨Z1337,(R Z5571 u106 106),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z6770,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z7542,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z564,Z4599,Z564,Z564⟩,⟨(R u93 Z1497 93),Z5746,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),Z6946,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,Z7725,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z967 84),(R Z4849 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,Z6216,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z7138,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z5452,Z1187,Z1187⟩,⟨Z1967,Z6592,Z1967,Z1967⟩,⟨(R u103 Z2832 103),Z7363,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,Z4400,Z357,Z357⟩,⟨Z1360,Z5620,Z1360,Z1360⟩,⟨Z2206,Z6821,Z2206,Z2206⟩,⟨(R u124 Z3082 124),(R Z7612 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4702,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5845 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6985,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7752,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4884 u72 72) u106 106),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1808 103),(R Z6272 u116 116),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),Z7205,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4004 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1215,Z5497,Z1215,Z1215⟩,⟨(R u103 Z2013 103),(R Z6668 u116 116),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7491,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4487 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5671,Z1407,Z1407⟩,⟨Z2232,Z6849,Z2232,Z2232⟩,⟨Z3158,Z7660,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z757 80),(R Z4779 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),Z6000,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z7059,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,(R Z7785 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6420,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z7251 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,Z5267,Z1139,Z1139⟩,⟨(R Z1867 u116 116),Z6485,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2734,Z7316,Z2734,Z2734⟩⟩,⟨⟨Z251,Z4200,Z251,Z251⟩,⟨Z1309,Z5536,Z1309,Z1309⟩,⟨(R u56 Z2047 56),Z6753,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2968 u60 60),Z7520,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z525,Z4552,Z525,Z525⟩,⟨(R u29 Z1476 29),Z5719,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2276 124),Z6889,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u64 Z3267 64),(R Z7699 u116 116),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4831 u72 72) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z7111,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z7844,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨Z1942,Z6540,Z1942,Z1942⟩,⟨(R Z2784 u120 120),Z7346,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z325 u39 39),Z4248,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1345,Z5579,Z1345,Z1345⟩,⟨Z2150,Z6774,Z2150,Z2150⟩,⟨(R u124 Z3029 124),(R Z7552 u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4619,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1502 29),Z5778,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6950,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z7736,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z971 84),(R Z4854 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1762 u106 106),Z6241,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2517 113),(R Z7152 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1196,Z5458,Z1196,Z1196⟩,⟨Z1973,Z6612,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7371 u116 116),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z365,Z4415,Z365,Z365⟩,⟨Z1374,Z5642,Z1374,Z1374⟩,⟨Z2212,Z6830,Z2212,Z2212⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z7634,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4707,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1553,Z5856,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6994,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z4892 u72 72),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1819,Z6288,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z7209 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z4011 u72 72),Z141,Z141⟩,⟨(R u84 Z1228 84),Z5508,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2020 103),Z6696,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7495 u116 116),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4514,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z5679,Z1411,Z1411⟩,⟨Z2237,Z6856,Z2237,Z2237⟩,⟨(R Z3205 u128 128),(R Z7667 u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4802 u72 72),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1591 93),Z6016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z7063,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3463,Z7799,Z3463,Z3463⟩⟩,⟨⟨Z1105,Z5236,Z1105,Z1105⟩,⟨Z1835,Z6436,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z7258,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1117,Z5247,Z1117,Z1117⟩,⟨Z1845,Z6452,Z1845,Z1845⟩,⟨(R Z2626 u116 116),(R Z7272 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4022 u72 72) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,Z5520,Z1254,Z1254⟩,⟨(R u103 Z2025 103),Z6719,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2921 113),Z7505,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4527 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1425 12),Z5696,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2242,(R Z6863 u116 116),Z2242,Z2242⟩,⟨Z3211,Z7678,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4815 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z6060,Z1604,Z1604⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,⟨Z3489,(R Z7806 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,Z5279,Z1145,Z1145⟩,⟨(R u45 Z1879 45),Z6508,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,(R Z7326 u116 116),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z290 78),Z4211,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1327,Z5545,Z1327,Z1327⟩,⟨(R u103 Z2058 103),(R Z6758 u116 116),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z2985 124),Z7527,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z556,Z4567,Z556,Z556⟩,⟨(R u93 Z1486 93),(R Z5733 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6905,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7707,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z936,(R Z4838 u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z7123,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,Z5430,Z1173,Z1173⟩,⟨Z1953,Z6560,Z1953,Z1953⟩,⟨(R u56 Z2796 56),Z7354,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z343,Z4352,Z343,Z343⟩,⟨Z1353,Z5602,Z1353,Z1353⟩,⟨Z2157,Z6801,Z2157,Z2157⟩,⟨(R u124 Z3034 124),Z7567,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4667 u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1526 u14 14),(R Z5801 u106 106),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u109 Z2322 109),Z6956,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z7743,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4862 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1787 u39 39),Z6252,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z7180,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R Z5474 u106 106),Z1201,Z1201⟩,⟨(R u103 Z2006 103),Z6636,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2847 56),Z7378,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4442 u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1394,(R Z5656 u106 106),Z1394,Z1394⟩,⟨Z2222,Z6840,Z2222,Z2222⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7643,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,(R Z4769 u72 72),Z724,Z724⟩,⟨(R u29 Z1564 29),Z5964,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z7016 u116 116),Z2382,Z2382⟩,⟨Z3397,Z7774,Z3397,Z3397⟩⟩,⟨⟨Z1042,Z5208,Z1042,Z1042⟩,⟨Z1824,(R Z6377 u116 116),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z7233,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨Z1851,Z6468,Z1851,Z1851⟩,⟨Z2705,Z7285,Z2705,Z2705⟩⟩,⟨⟨Z218,(R Z4031 u72 72),Z218,Z218⟩,⟨(R u93 Z1281 93),Z5526,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2029 103),Z6723,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2934 113),Z7509,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4535,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1450 84),Z5708,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2249 12),(R Z6869 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3255,Z7689,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),Z6092,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2468 80),(R Z7089 u116 116),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3498,(R Z7819 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R Z5293 u106 106),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6517,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,Z7336,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),Z4231,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1332,Z5557,Z1332,Z1332⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨Z3018,Z7539,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4587,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),Z5741,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z6922,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z7716,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4844 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1733,Z6200,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z7130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,Z5442,Z1180,Z1180⟩,⟨Z1962,(R Z6580 u116 116),Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z7358,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4379,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1357,Z5612,Z1357,Z1357⟩,⟨Z2197,Z6818,Z2197,Z2197⟩,⟨Z3044,Z7590,Z3044,Z3044⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4675,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1530 93),Z5816,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z6975,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z7749,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4869 u72 72) u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z1796 103),Z6264,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z7202,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3990 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1209,(R Z5492 u106 106),Z1209,Z1209⟩,⟨(R u103 Z2010 103),(R Z6656 u116 116),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7390,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4470,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨Z2229,Z6844,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7647,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4774 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),Z5988,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z7055,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3432,Z7780,Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1076 93),Z5221,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6408,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z7248,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R Z5261 u106 106),Z1134,Z1134⟩,⟨Z1859,Z6477,Z1859,Z1859⟩,⟨(R u113 Z2719 113),Z7311,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4046 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),Z5532,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),Z6741,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2952,Z7514,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z519 12),Z4548,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),Z5715,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2257 12),Z6875,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3261 u128 128),Z7695,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4826 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u128 128),Z6144,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2476 80),(R Z7101 u116 116),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3505,Z7825,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1156,Z5301,Z1156,Z1156⟩,⟨Z1936,Z6536,Z1936,Z1936⟩,⟨(R Z2781 u120 120),Z7340,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z322 u39 39),Z4236,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨(R u109 Z2128 109),Z6771,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3024 u60 60),Z7543,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4603,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5752,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2312 45),Z6947,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z7733,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z968 84),(R Z4850 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1759 u106 106),Z6220,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2514 113),(R Z7139 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z5454,Z1190,Z1190⟩,⟨Z1969,Z6596,Z1969,Z1969⟩,⟨(R u103 Z2833 103),(R Z7364 u116 116),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z359,Z4402,Z359,Z359⟩,⟨Z1362,Z5623,Z1362,Z1362⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨(R u124 Z3088 124),Z7614,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4703,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5846 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2335 45),(R Z6986 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,(R Z7754 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4887 u72 72) u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1809 103),Z6276,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z7206,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1216 56),Z5498,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2015 103),Z6676,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7492,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5674,Z1408,Z1408⟩,⟨Z2233,(R Z6850 u116 116),Z2233,Z2233⟩,⟨(R u64 Z3169 64),(R Z7661 u116 116),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4782 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),Z6004,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7060,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3439,Z7789,Z3439,Z3439⟩⟩,⟨⟨Z1091,Z5226,Z1091,Z1091⟩,⟨Z1832,Z6424,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z7253,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5271,Z1140,Z1140⟩,⟨(R Z1868 u116 116),Z6488,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2742,Z7318,Z2742,Z2742⟩⟩,⟨⟨Z259,Z4202,Z259,Z259⟩,⟨Z1316,Z5537,Z1316,Z1316⟩,⟨Z2048,Z6754,Z2048,Z2048⟩,⟨(R Z2970 u60 60),Z7522,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z531,Z4554,Z531,Z531⟩,⟨(R u29 Z1477 29),Z5720,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2285 124),Z6893,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3268 64),Z7700,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4832 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6171,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z7118,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3531,Z7846,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1169,Z5312,Z1169,Z1169⟩,⟨Z1943,Z6544,Z1943,Z1943⟩,⟨Z2785,(R Z7347 u116 116),Z2785,Z2785⟩⟩,⟨⟨(R Z326 u39 39),Z4250,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2151,Z6775,Z2151,Z2151⟩,⟨(R u124 Z3030 124),(R Z7553 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4651 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1504 29),Z5781,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6951,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z7738,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z972 84),(R Z4857 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1763 u106 106),Z6244,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2518 113),Z7154,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,Z5459,Z1197,Z1197⟩,⟨Z1974,Z6616,Z1974,Z1974⟩,⟨(R u56 Z2843 56),Z7372,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z366,Z4426,Z366,Z366⟩,⟨Z1380,Z5645,Z1380,Z1380⟩,⟨Z2217,Z6831,Z2217,Z2217⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7635,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4708,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1554 29),Z5862,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6995 u116 116),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3392,Z7769,Z3392,Z3392⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R Z4893 u72 72),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1820,Z6353,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z7211,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4012 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1229,Z5510,Z1229,Z1229⟩,⟨(R u103 Z2021 103),Z6704,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2859 56),Z7501,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4515,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1413,(R Z5688 u106 106),Z1413,Z1413⟩,⟨Z2238,(R Z6857 u116 116),Z2238,Z2238⟩,⟨(R Z3206 u128 128),Z7668,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4806 u72 72) u106 106),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1592 93),Z6020,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z7065,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z7801,Z3464,Z3464⟩⟩,⟨⟨Z1108,Z5237,Z1108,Z1108⟩,⟨Z1836,Z6440,Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z7259 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,Z5248,Z1119,Z1119⟩,⟨Z1846,Z6456,Z1846,Z1846⟩,⟨(R (R Z2652 u20 20) u60 60),Z7275,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4027 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z5521,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2026 103),Z6720,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2927 113),(R Z7506 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4530,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u84 Z1444 84),Z5700,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2243,Z6864,Z2243,Z2243⟩,⟨(R u64 Z3216 64),Z7679,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6068,Z1606,Z1606⟩,⟨(R u64 Z2447 64),Z7085,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3493,Z7808,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5280,Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R Z6511 u116 116),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2768,Z7332,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z291 78),Z4215,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1328,Z5546,Z1328,Z1328⟩,⟨(R u103 Z2061 103),Z6759,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2987 124),Z7531,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨(R u93 Z1488 93),(R Z5736 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6910,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7708,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z953,(R Z4839 u72 72),Z953,Z953⟩,⟨Z1712,Z6189,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z7124,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1175,Z5434,Z1175,Z1175⟩,⟨Z1956,Z6564,Z1956,Z1956⟩,⟨(R Z2813 u39 39),Z7355,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z4362,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1354,Z5603,Z1354,Z1354⟩,⟨Z2158,Z6809,Z2158,Z2158⟩,⟨(R u124 Z3035 124),Z7571,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4670 u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1527 93),Z5806,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6957,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,Z7745,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4863 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u39 39),Z6256,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z7181,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3890,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,Z5476,Z1203,Z1203⟩,⟨(R u103 Z2007 103),Z6640,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7383 u116 116),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4446,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1396,Z5657,Z1396,Z1396⟩,⟨Z2223,Z6841,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7644,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4770 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),Z5968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R Z7025 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,(R Z7776 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u29 Z1044 29),Z5213,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R Z6379 u116 116),Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z7240,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z5257,Z1128,Z1128⟩,⟨Z1853,(R Z6472 u116 116),Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7307,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4032 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z6724,Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7510,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z515 12),Z4536,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u124 Z1452 124),(R Z5710 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2251 12),(R Z6870 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3258 u128 128),Z7690,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z883,(R Z4821 u72 72),Z883,Z883⟩,⟨(R u80 Z1640 80),Z6124,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2470 80),Z7091,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3500,(R Z7820 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,(R Z5296 u106 106),Z1151,Z1151⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6520,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,(R Z7337 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z300,Z4233,Z300,Z300⟩,⟨Z1333,Z5558,Z1333,Z1333⟩,⟨(R u45 Z2084 45),Z6768,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3021 u60 60),(R Z7540 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4588,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6925,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R Z7718 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z959 u20 20),(R Z4847 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,Z6208,Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z7131 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z5445,Z1181,Z1181⟩,⟨Z1963,Z6584,Z1963,Z1963⟩,⟨(R u103 Z2830 103),Z7360,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z354,Z4382,Z354,Z354⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨Z2198,Z6819,Z2198,Z2198⟩,⟨Z3051,Z7598,Z3051,Z3051⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4686,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5841 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6977,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3361,Z7750,Z3361,Z3361⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4874 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1798 103),Z6267,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),Z7203,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3998 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),(R Z5493 u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2011 103),(R Z6660 u116 116),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2852 56),Z7489,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z429,Z4474,Z429,Z429⟩,⟨Z1405,Z5667,Z1405,Z1405⟩,⟨Z2230,Z6846,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7653,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4775 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z5992,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z7057,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3433,(R Z7782 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1077 93),Z5222,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z6412,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z7249,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z5262,Z1135,Z1135⟩,⟨Z1862,Z6480,Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z7312,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4047 u72 72),Z247,Z247⟩,⟨Z1304,Z5533,Z1304,Z1304⟩,⟨Z2045,Z6748,Z2045,Z2045⟩,⟨Z2956,Z7515,Z2956,Z2956⟩⟩,⟨⟨(R u12 Z520 12),Z4550,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1470 29),Z5716,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),Z6876,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3263,Z7697,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z921 84),(R Z4827 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2479 80),Z7107,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3506,(R Z7833 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,Z5302,Z1158,Z1158⟩,⟨Z1937,Z6537,Z1937,Z1937⟩,⟨(R Z2782 u120 120),Z7344,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4246,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1342,Z5575,Z1342,Z1342⟩,⟨(R Z2133 u106 106),Z6772,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3026 124),Z7544,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4615,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1500,Z5760,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6948,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,Z7734,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4852 u72 72) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1760 u106 106),Z6224,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2515 113),Z7145,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z5455,Z1193,Z1193⟩,⟨Z1971,Z6604,Z1971,Z1971⟩,⟨(R Z2835 u120 120),Z7365,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z360,Z4404,Z360,Z360⟩,⟨Z1368,Z5624,Z1368,Z1368⟩,⟨Z2209,(R Z6823 u116 116),Z2209,Z2209⟩,⟨(R u124 Z3094 124),Z7625,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4704,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5852 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6987,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,(R Z7756 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4888 u72 72) u106 106),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1815,Z6280,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z7207,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4007 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1217 56),Z5501,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2016 103),Z6680,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2856 56),Z7493,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5675,Z1409,Z1409⟩,⟨Z2235,Z6851,Z2235,Z2235⟩,⟨Z3183,Z7662,Z3183,Z3183⟩⟩,⟨⟨(R Z776 u77 77),(R Z4783 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1583 93),(R Z6008 u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z7061,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R Z7797 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z1095,Z5230,Z1095,Z1095⟩,⟨Z1833,(R Z6428 u116 116),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z7255,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,Z5272,Z1142,Z1142⟩,⟨(R Z1869 u116 116),Z6496,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u56 Z2748 56),Z7320,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z263,Z4206,Z263,Z263⟩,⟨Z1321,Z5540,Z1321,Z1321⟩,⟨(R u56 Z2049 56),Z6755,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z2973 124),Z7523,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z550,(R Z4562 u106 106),Z550,Z550⟩,⟨(R u29 Z1483 29),Z5723,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6894,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7703,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u84 Z925 84),(R Z4833 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6184,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z7119,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1170,Z5419,Z1170,Z1170⟩,⟨Z1945,(R Z6548 u116 116),Z1945,Z1945⟩,⟨(R Z2786 u120 120),Z7348,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z340,Z4251,Z340,Z340⟩,⟨Z1348,Z5586,Z1348,Z1348⟩,⟨Z2152,Z6777,Z2152,Z2152⟩,⟨(R u124 Z3031 124),(R Z7555 u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4655 u106 106),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1505 29),Z5782,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6952,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z7739,Z3333,Z3333⟩⟩,⟨⟨Z979,(R Z4858 u72 72),Z979,Z979⟩,⟨Z1765,Z6248,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z7165,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,Z5462,Z1198,Z1198⟩,⟨Z1975,Z6620,Z1975,Z1975⟩,⟨(R u56 Z2844 56),Z7373,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z369,Z4430,Z369,Z369⟩,⟨Z1381,Z5646,Z1381,Z1381⟩,⟨Z2218,Z6832,Z2218,Z2218⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R Z7637 u116 116),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4730,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1555 29),Z5868,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z6999,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,(R Z7770 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R Z4896 u72 72),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1821,Z6355,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z7221 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4014 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z1232 84),Z5512,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2022 103),Z6713,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7502,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨Z1414,(R Z5691 u106 106),Z1414,Z1414⟩,⟨Z2239,Z6858,Z2239,Z2239⟩,⟨(R Z3207 u128 128),Z7669,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4807 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z6024,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7066,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3465,(R Z7803 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z1111,Z5242,Z1111,Z1111⟩,⟨Z1837,Z6444,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z7265,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26828 ok26828)

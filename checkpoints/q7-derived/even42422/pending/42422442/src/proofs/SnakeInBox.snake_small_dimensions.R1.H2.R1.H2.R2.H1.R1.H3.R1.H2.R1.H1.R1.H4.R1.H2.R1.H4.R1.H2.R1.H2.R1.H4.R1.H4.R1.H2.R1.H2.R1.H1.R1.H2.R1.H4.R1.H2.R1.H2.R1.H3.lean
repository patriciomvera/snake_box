import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s38824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 828740400520232974) (lf 57349)) (node (lf 100617059377319) (lf 1008900880973979692) (lf 972878680487821360) (lf 100617059377319)) (node (lf 4362592287) (lf 9297969753449839362088) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 972862741596012564) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7305658333200028598407) (lf 3375413) (lf 9003056024455457079316) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 1080969471201927232) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557845958852) (lf 819750794927980590) (lf 127557845958852) (lf 127557845958852)) (node (lf 16577781959) (lf 118757658394672) (lf 16577781959) (lf 16577781959))) (node (node (lf 3557007381) (lf 3375457) (lf 882796790993436704) (lf 3557007381)) (node (lf 16308953267) (lf 1080950779503951900) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 9298077847537477845046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 8707529810309797806088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269899) (lf 123156241842204) (lf 882795691481890852) (lf 1269899)) (node (lf 3825655849) (lf 8855193846986918133790) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 130852286586990) (lf 14564384981) (lf 14564384981)) (node (lf 1135041811574325428) (lf 1107960283043332104) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1335435) (lf 3195149) (lf 9002686729286012026900) (lf 1335435)) (node (lf 57727112241189) (lf 1008901980485607470) (lf 1099005860212703280) (lf 57727112241189)) (node (lf 35737953509409) (lf 1080956277062484008) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 1071941933532561430) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 738672805482364950) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 1135019267223158860) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 1008901980485697582) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 891820486613844036) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691241495) (lf 3162479) (lf 134148203610144) (lf 3691241495)) (node (lf 103916265447589) (lf 954857684640038940) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007239381) (lf 9298077853035035983936) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856716849) (lf 828737101985218568) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 999886538786652302) (lf 878307491057238046) (lf 9002839860469435924516) (lf 999886538786652302)) (node (lf 864792845495992488) (lf 7822230222052832739358) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810587) (lf 74775045734408) (lf 1810587) (lf 1810587)) (node (lf 974937) (lf 7231862344203410636812) (lf 974937) (lf 974937)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 57728185999369) (lf 1008905283517022260) (lf 7969885260326791331908) (lf 57728185999369)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 130852286480416) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3375437) (lf 1062931982679670806) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1008922871206674499) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 7527136372163099492404) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 1098987171132375110) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 3416479) (lf 108857020432416) (lf 963870386419851398)) (node (lf 30239992635415) (lf 864791188308672540) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 954875276826361932) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175186156) (lf 747672308155727880) (lf 16175186156) (lf 16175186156))) (node (node (lf 1351843) (lf 783718705078321192) (lf 8560262117887677497380) (lf 1351843)) (node (lf 94905178124558540946620442) (lf 918821190637289502) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 9076626823570268815372) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 1071938082557001748) (lf 1543626759)) (node (lf 1044936279962452104) (lf 1135014320695902262) (lf 1071986461069115472) (lf 1044936279962452104)) (node (lf 56630687948871) (lf 8265096202707324796972) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 91269867372582) (lf 7449944167) (lf 7449944167))) (node (node (lf 9530605704) (lf 3424597) (lf 9076770944255903072278) (lf 9530605704)) (node (lf 62126769446959) (lf 1135030262339436640) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 9298113875234985246772) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 1108015258624950299) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825475593) (lf 98966985670684) (lf 1071986461069115424) (lf 3825475593)) (node (lf 100617327796375) (lf 131948912164892) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1135024762163740750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 7231952413996934955016) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229502117) (lf 1135014319756378152) (lf 7231952430489609371686) (lf 125906229502117)) (node (lf 8389140541) (lf 9298167906335885885470) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 1062934733740933134) (lf 6375989279) (lf 6375989279)) (node (lf 16510730430) (lf 828740400520101902) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 1044913185855504398) (lf 90119)) (node (lf 127005875314855) (lf 1135001675037114412) (lf 107757508788272) (lf 127005875314855)) (node (lf 12953575607) (lf 8855256902879259574312) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1098963531162615828) (lf 843877) (lf 843877))) (node (node (lf 11342520453) (lf 3506485) (lf 82466593570838) (lf 11342520453)) (node (lf 90673421238059478307651596) (lf 1135014321366990912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557845942408) (lf 864786791201767470) (lf 127557845942408) (lf 127557845942408)) (node (lf 7584161833) (lf 130852286480432) (lf 7584161833) (lf 7584161833))) (node (node (lf 46731190509573) (lf 3514795) (lf 1044926379994693664) (lf 46731190509573)) (node (lf 31339638579221) (lf 864783491727163420) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 6051207670890045292552) (lf 16040943791) (lf 16040943791))) (node (node (lf 85837127663781805736280084) (lf 131948912074780) (lf 1044925280483147812) (lf 85837127663781805736280084)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 698140414741495816) (lf 778333) (lf 778333)) (node (lf 7986667575) (lf 9076861008551869251592) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 828743699054985236) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1135014320159031342) (lf 882806687403638840) (lf 31338833174537)) (node (lf 96716463925156082222497824) (lf 8265105207707556298792) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 10402267168) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3440961) (lf 738672807629848598) (lf 24740957888517)) (node (lf 26941189349415) (lf 116561319460942) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 9298113871936450363438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 3482023) (lf 101160438923296) (lf 30238650327059)) (node (lf 134702591025301) (lf 1135001672419213340) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 1080969471202017344) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194641) (lf 972852292208558088) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214846493) (lf 107212987547678) (lf 7969876235535350530084) (lf 2214846493)) (node (lf 105565532881064) (lf 7084369466302363254814) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728715) (lf 1071941932593037320) (lf 1728715) (lf 1728715)) (node (lf 7986683961) (lf 6789149493632830849036) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 8707601874500905631764) (lf 10000375941)) (node (lf 101716168335497) (lf 1080962874132160564) (lf 1044942872669454404) (lf 101716168335497)) (node (lf 11953940565911115702338) (lf 8264961094718503436332) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3359055) (lf 828744800177422358) (lf 9961448981879698046982)) (node (lf 131404458746023) (lf 1135023665269669972) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 8265006135112823734324) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873101) (lf 129752774836304) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5972877333) (lf 3539325) (lf 118753162035232) (lf 5972877333)) (node (lf 93694038668630720082395158) (lf 918839882200645660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 8265096220299510841420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395719213236274) (lf 747672310303211528) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1351717) (lf 864783498371137576) (lf 9076770951952484466724) (lf 1351717)) (node (lf 1548443) (lf 9298077834343338311710) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1062934733606715404) (lf 15101305037) (lf 15101305037)) (node (lf 8389566573) (lf 8707754992490189996044) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 7969822183543728963604) (lf 4764917767)) (node (lf 15772000427) (lf 105564055650368) (lf 8781713156148537688168) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 8855401020266358947884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 91269867634726) (lf 7449927751) (lf 7449927751))) (node (node (lf 1163400) (lf 3408215) (lf 828752495148040224) (lf 1163400)) (node (lf 62126769446953) (lf 1135039055815114819) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716473473078771788) (lf 8855446060660679245876) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007368015970476) (lf 1108016360619688046) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330428900450144256008) (lf 105557613084700) (lf 1108019656671526944) (lf 10330428900450144256008)) (node (lf 9076653869361651925158) (lf 1135023662652096540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 8707691939896383438856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412490009117514285188) (lf 878300894926897196) (lf 9002839861568947552294) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 8855211866882985787432) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 81372115107860) (lf 1827031) (lf 1827031)) (node (lf 1024113) (lf 6125057700878335901710) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 6124994653782087483412) (lf 1204357)) (node (lf 8486322024707362447522) (lf 864786796906020910) (lf 1062958370958917680) (lf 8486322024707362447522)) (node (lf 12819292335) (lf 8265006128515753967656) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 747682760361295894) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3424567) (lf 82468741054486) (lf 1138699)) (node (lf 130303739125901) (lf 954875284275494988) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 8855301942174068244526) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 882806692436803640) (lf 15638257833) (lf 15638257833))) (node (node (lf 98966046916740) (lf 3342691) (lf 101158828245024) (lf 98966046916740)) (node (lf 64325255864357) (lf 1008898681950502940) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 8855446061760190873654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 7305586267904576503816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18144022421519) (lf 138551552344092) (lf 1107975676205858852) (lf 18144022421519)) (node (lf 4362543145) (lf 8855211861385427648542) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 74770012135432) (lf 778323) (lf 778323)) (node (lf 16577781975) (lf 9002677717688710758412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 972858889278324756) (lf 2483101701)) (node (lf 26940786647049) (lf 918833290969448500) (lf 8560181064089500958776) (lf 26940786647049)) (node (lf 12953567420) (lf 9298239969427482083368) (lf 12953567420) (lf 12953567420)) (node (lf 1990819) (lf 107760394469408) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121271134789642) (lf 3227973) (lf 8781388851895389683734) (lf 9887797121271134789642)) (node (lf 61026184060943) (lf 123151745400899) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 8855446057362144362542) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1098986071620747332) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 3309943) (lf 1071957873766367264) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 1080959575597105180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 8855392024062220468288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161841) (lf 1098953083653980168) (lf 7584161841) (lf 7584161841))) (node (node (lf 6509830175) (lf 1008893184392585246) (lf 8560181053094384680996) (lf 6509830175)) (node (lf 499739) (lf 9297978755151535980574) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 698139315498287116) (lf 1810525) (lf 1810525)) (node (lf 7852597337) (lf 76971183046668) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 747678907372978196) (lf 13221666949)) (node (lf 128105521160357) (lf 864791188510081078) (lf 9076861041537218084932) (lf 128105521160357)) (node (lf 14295867589) (lf 7822284272944942678060) (lf 14295867589) (lf 14295867589)) (node (lf 15638241445) (lf 891802896575283236) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593105864873598982) (lf 3539279) (lf 882787995705966614) (lf 9961593105864873598982)) (node (lf 1071952929991475342) (lf 1008923977362178134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197523471) (lf 8265060178308352278580) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 1044953871208480856) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3825393673) (lf 107212987154460) (lf 134148203872288) (lf 3825393673)) (node (lf 101717107957927) (lf 1008911876090232860) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 9298122895628379537484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 828737101985349640) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 92369916117032) (lf 9076861023945032040484) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 1134993975838097438) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 85221680873486) (lf 16980353229) (lf 16980353229)) (node (lf 139104597410012) (lf 8707908114877520871436) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 891794095449096212) (lf 11208302727)) (node (lf 1417261) (lf 954868679756505152) (lf 9076897092324469669996) (lf 1417261)) (node (lf 13356277897) (lf 7084360467899201519662) (lf 13356277897) (lf 13356277897)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3539287) (lf 972867685371379744) (lf 10134659219)) (node (lf 11216124835161333661736) (lf 783713199668314140) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839167571) (lf 864791189248278582) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 6051198663690790535176) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573028833030733832) (lf 10939383836) (lf 7305658340891777351716) (lf 10330573028833030733832)) (node (lf 35737953558581) (lf 1080987063388209180) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 9298239993616737894484) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724216359) (lf 878307491996762156) (lf 1098969576328790054) (lf 30239724216359)) (node (lf 12953559213) (lf 8855220874082240544808) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 85222083657748) (lf 6510338081) (lf 6510338081)) (node (lf 925793) (lf 7305649321597894688782) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1204359) (lf 3358987) (lf 675621313334919188) (lf 1204359)) (node (lf 1384489) (lf 918841538044854318) (lf 134148203872304) (lf 1384489)) (node (lf 1564847) (lf 8265060171711282511912) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 85222218137622) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3359035) (lf 1071939182068498454) (lf 11476770955)) (node (lf 130304812884109) (lf 1008918473160097859) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 8855355985369596788782) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145129) (lf 1044936279022436408) (lf 16175145129) (lf 16175145129))) (node (node (lf 954862087049461892) (lf 3309929) (lf 118753161773088) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 819749693805658140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 7822338327135587500096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 9002686722688942260232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86441664369572614550798350) (lf 878296495940796446) (lf 7969822192339821985828) (lf 86441664369572614550798350)) (node (lf 101717107974313) (lf 8855220868584682405918) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608356753915930) (lf 882790748243132424) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 974965) (lf 1044912086343483404) (lf 974965) (lf 974965)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 1098959680723746836) (lf 4630618117)) (node (lf 57727112224777) (lf 954862087988478004) (lf 1107986671322398776) (lf 57727112224777)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 118757658394656) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3211591) (lf 747680006884605974) (lf 11610988677)) (node (lf 91276186993368266130636814) (lf 138546787237955) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 7527091336166825705524) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 1044943975603830854) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 819742003734659206) (lf 3187075) (lf 1044942872669356064) (lf 819742003734659206)) (node (lf 9002857885867424645268) (lf 954862082686615580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 6789140484234552836104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53330676293661) (lf 1134993975838007326) (lf 1062939679261327396) (lf 53330676293661)) (node (lf 1007679) (lf 7896071241543333707806) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 860217) (lf 7231952416195958210572) (lf 860217) (lf 860217)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 891794094777827348) (lf 1006706695)) (node (lf 1044936279962468516) (lf 1008906378532118582) (lf 1098997064119550032) (lf 1044936279962468516)) (node (lf 125908377247941) (lf 9298023798844391161900) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3293521) (lf 1062931982679932950) (lf 11745222791)) (node (lf 35737416622125) (lf 1080987063388209187) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 1080962874132250676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 1071984265065775208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5972959253) (lf 94562496643100) (lf 1098997064119549984) (lf 5972959253)) (node (lf 105015777091735) (lf 1008918473160097820) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1008922871206674510) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679221) (lf 1044909887320358920) (lf 7852679221) (lf 7852679221))) (node (node (lf 99517145063557) (lf 963877533915988008) (lf 91264834207782) (lf 99517145063557)) (node (lf 1548349) (lf 8265105202209998159902) (lf 1548349) (lf 1548349)) (node (lf 6510338127) (lf 882790748645785614) (lf 6510338127) (lf 6510338127)) (node (lf 1139544861982818492) (lf 9002677718788222386190) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 1062930883168305172) (lf 13355835527)) (node (lf 26941055082509) (lf 1008911880586788928) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143173) (lf 8855247898978539700270) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 107762541953072) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 3473755) (lf 1098968476816801824) (lf 14161207443)) (node (lf 12282405043) (lf 86866653331484) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 8855301946572114755638) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 7305577260705321746440) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 221203) (lf 116553870237724) (lf 8707610890496253411364) (lf 221203)) (node (lf 35737953558569) (lf 6420223629252828135454) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 9298240000213807661152) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 1044909887320621064) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811120685952419553314) (lf 954857689941966892) (lf 9076861025044543668262) (lf 88859811120685952419553314)) (node (lf 16980091053) (lf 7822230227550390878248) (lf 16980091053) (lf 16980091053)) (node (lf 6510223393) (lf 828743703551475732) (lf 6510223393) (lf 6510223393)) (node (lf 3187075) (lf 8707601871202370748430) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1044913185855242254) (lf 90117)) (node (lf 96218610196615) (lf 1008913530458210348) (lf 1044936275599491120) (lf 96218610196615)) (node (lf 4228309039) (lf 7084369471799921393704) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 1044920335634071572) (lf 15101313244) (lf 15101313244))) (node (node (lf 1122313) (lf 3391797) (lf 9003074038853966594068) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 1080971125838446656) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118760544960648) (lf 8264961095818015064110) (lf 118760544960648) (lf 118760544960648)) (node (lf 16577781927) (lf 127553751547952) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704491029) (lf 3408225) (lf 891803990382395424) (lf 5704491029)) (node (lf 8929043885775664726162) (lf 1134993975837704220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1008906378532208694) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 8781316786604770230280) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143888187405) (lf 123151745310748) (lf 891802890870849572) (lf 18143888187405)) (node (lf 466999) (lf 9297915704756752678942) (lf 466999) (lf 466999)) (node (lf 15101272279) (lf 698134917183275016) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 8707836055084459556872) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3244301) (lf 738671705165398036) (lf 1597579)) (node (lf 31339370061863) (lf 1008913530592428078) (lf 1071986461069115440) (lf 31339370061863)) (node (lf 4362543153) (lf 8265096200508301541416) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1098963531296833558) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3350935) (lf 6789140491931134230550) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1135019264605519939) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1135002771931119662) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 107762542051396) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838725143) (lf 3244399) (lf 135247849455648) (lf 5838725143)) (node (lf 103916265447573) (lf 963864884028997660) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237781) (lf 954868679756595264) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194665) (lf 882780298318970888) (lf 7584194665) (lf 7584194665))) (node (node (lf 999903581552459926) (lf 918841536971112478) (lf 9076626836764408348708) (lf 999903581552459926)) (node (lf 105565532897460) (lf 8264952079822667284510) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 972862740790706184) (lf 1827027) (lf 1827027)) (node (lf 974905) (lf 738667310071709708) (lf 974905) (lf 974905)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 738671708118220820) (lf 10000343173)) (node (lf 101716168335525) (lf 1008905279020490804) (lf 8560181070686570725444) (lf 101716168335525)) (node (lf 1663171) (lf 8855247897879028072492) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 135247849324571) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3457357) (lf 1071939182068629526) (lf 1171471)) (node (lf 131403384971431) (lf 1008922877850550356) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 864790089736650804) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630630988) (lf 1098987168984891462) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 1044943972181000224) (lf 7896026205551422750854)) (node (lf 65424633258023) (lf 1008906378532012060) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1008918473160114252) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175186152) (lf 6789149491433807593480) (lf 16175186152) (lf 16175186152))) (node (node (lf 1368227) (lf 878297596123529256) (lf 8707836070477622345764) (lf 1368227)) (node (lf 1564861) (lf 7822338308443889827870) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 85221547048972) (lf 6241755165) (lf 6241755165)) (node (lf 1007731) (lf 8560172032700990390284) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 1098959680723877908) (lf 2617368583)) (node (lf 3154485291) (lf 918839888039215168) (lf 1099008059235991632) (lf 3154485291)) (node (lf 12027736550504854511682) (lf 8855392013067104190508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 91267719888934) (lf 7986815079) (lf 7986815079))) (node (node (lf 9530605704) (lf 3490133) (lf 9076861016248450646038) (lf 9530605704)) (node (lf 35737416605737) (lf 1135030259721961539) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716473473078771788) (lf 8265105214304626065460) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007368016167116) (lf 1108015261108060268) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5972959241) (lf 107214463729692) (lf 1099008059235991584) (lf 5972959241)) (node (lf 135801968418967) (lf 138546787237916) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1080987063388209230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 828737103596027912) (lf 7852564533) (lf 7852564533))) (node (node (lf 125905692565637) (lf 783720904101576748) (lf 7969822193439333613606) (lf 125905692565637)) (node (lf 4094074925) (lf 9298239963929923944478) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1071941932995690510) (lf 15101321431) (lf 15101321431)) (node (lf 16510599358) (lf 1044913185855111182) (lf 16510599358) (lf 16510599358))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9003074035555431710734) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1135014320024813612) (lf 1044942872669356080) (lf 100617059360903)) (node (lf 12953575599) (lf 9297978760649094119464) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 85222217744406) (lf 876645) (lf 876645))) (node (node (lf 1122437) (lf 3522869) (lf 828744798566613014) (lf 1122437)) (node (lf 90673421238059478307602444) (lf 112161125417036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 7822284274044454305838) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040680) (lf 130850138996784) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 46732801187861) (lf 3162467) (lf 1062940778772611104) (lf 46732801187861)) (node (lf 29140480991253) (lf 918826688060915740) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 8855392018564662329398) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663781805736280076) (lf 131954482479132) (lf 1062939679261065252) (lf 85837127663781805736280076)) (node (lf 3825639465) (lf 7527046288075924013086) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 85221278220296) (lf 761939) (lf 761939)) (node (lf 13798700558169410289718) (lf 666609712812425228) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1089541) (lf 3424531) (lf 882786895388737556) (lf 1089541)) (node (lf 57728185999399) (lf 864790095440904244) (lf 8560172056890246201400) (lf 57728185999399)) (node (lf 106115624304824) (lf 8855401018067335692328) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 101165472088096) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932933) (lf 3547567) (lf 7969732112650693017622) (lf 42333143932933)) (node (lf 26941189349391) (lf 117653516173379) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 8265105211006091182126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1044942873944719428) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832446984211) (lf 3424627) (lf 972878680487821344) (lf 47832446984211)) (node (lf 134702859460757) (lf 864786790262095900) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 1135012667535769664) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194609) (lf 1044909887320227848) (lf 7584194609) (lf 7584194609))) (node (node (lf 35736342749213) (lf 954849988058832926) (lf 8707745998485074772004) (lf 35736342749213)) (node (lf 516157) (lf 7527091324072197799966) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1098963530357309448) (lf 1728667) (lf 1728667)) (node (lf 958569) (lf 9002758782482003574796) (lf 958569) (lf 958569)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 9002749779680795328532) (lf 11074117765)) (node (lf 128105521160359) (lf 1135006073083625524) (lf 1098986069003206724) (lf 128105521160359)) (node (lf 11953868503918561476612) (lf 8855256905078282829868) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906709733) (lf 90170355744804) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593097067773902854) (lf 3408207) (lf 7969822184643240591382) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 1135023662652096579) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 8855301945472603127860) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 130852286480464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2214780937) (lf 3383707) (lf 127550328799264) (lf 2214780937)) (node (lf 93696104730989123407855638) (lf 105558351282204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 8855392030659290234956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896691) (lf 8560036922513145774088) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078370853) (lf 878307491728326696) (lf 8781695104366632828964) (lf 29140078370853)) (node (lf 1564851) (lf 963857187447881758) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1071941932861472780) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 1044912086343876620) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3522861) (lf 8707691946493453205524) (lf 4765048839)) (node (lf 11745452171) (lf 105558351306816) (lf 9003074085033454960744) (lf 11745452171)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 972868789379727398) (lf 7449927719) (lf 7449927719))) (node (node (lf 1147016) (lf 3424599) (lf 882795691481792544) (lf 1147016)) (node (lf 11215908654132681343016) (lf 1135039060579942512) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513271053890756686) (lf 9298167918430513791028) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298226494919463764140) (lf 8707493781512778776584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028833030750228) (lf 107215269134364) (lf 747687701318516772) (lf 10330573028833030750228)) (node (lf 9076653869361651925142) (lf 1008923970718318620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 8781478916191355863048) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412526037914533249156) (lf 819749701120606252) (lf 8560181054193896308774) (lf 8412526037914533249156)) (node (lf 8389107757) (lf 9297933724652820332584) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 738675560972320788) (lf 14967038111) (lf 14967038111)) (node (lf 1024097) (lf 738668407435853838) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 675621311187435540) (lf 1335429)) (node (lf 8486285992611741450374) (lf 864786790463569966) (lf 127550328799280) (lf 8486285992611741450374)) (node (lf 12819292319) (lf 8855301938875533361192) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 85222217875478) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3473719) (lf 972859988789952534) (lf 1006739467)) (node (lf 103915460010125) (lf 963882476215304259) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 9298023799943902789678) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 891813891691561016) (lf 16175145189) (lf 16175145189))) (node (node (lf 116558232961156) (lf 3178857) (lf 107756703318048) (lf 116558232961156)) (node (lf 64324987297813) (lf 1080956277062172700) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 9298167919530025418806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 675614716265152520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86440483642843358226989070) (lf 756694358199435294) (lf 7231952429390097743908) (lf 86440483642843358226989070)) (node (lf 532537) (lf 9297933719155262193694) (lf 532537) (lf 532537)) (node (lf 1007711) (lf 85221278351368) (lf 1007711) (lf 1007711)) (node (lf 16577781943) (lf 747674506507845644) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 1044916484389994516) (lf 4630585349)) (node (lf 57727649128485) (lf 918833285130903604) (lf 972878680488017976) (lf 57727649128485)) (node (lf 12953567416) (lf 783720898397323308) (lf 12953567416) (lf 12953567416)) (node (lf 8929278100447367282850) (lf 108862053597216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121271134789636) (lf 3293509) (lf 9076536757075279380502) (lf 9887797121271134789636)) (node (lf 25841409253391) (lf 123158389325902) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 9298167915131978907694) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 108862053679174) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488007) (lf 3375481) (lf 1098979471933243424) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 1135002771930857500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 9298113881832055013440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 1107960283042938888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 53330676293663) (lf 1008913529518686238) (lf 9076689887159191650340) (lf 53330676293663)) (node (lf 1007677) (lf 7527136360068471586846) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 698140415009931276) (lf 6510321749) (lf 6510321749)) (node (lf 7852597305) (lf 1044912086343614476) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 9002758786880050085908) (lf 13221798021)) (node (lf 128104447385737) (lf 918841538581725238) (lf 8707908146763358076998) (lf 128104447385737)) (node (lf 15369609413) (lf 7896071249239915102252) (lf 15369609413) (lf 15369609413)) (node (lf 16443613413) (lf 90165322481691) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3178833) (lf 891795194960723990) (lf 10671480971)) (node (lf 1071961176664260750) (lf 1080981571400237142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 8855355988668131672116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 1062968269717995608) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877321) (lf 92369915805724) (lf 135247849717792) (lf 5972877321)) (node (lf 101717107957911) (lf 1080969471201902620) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 8855446073854818779212) (lf 135804250415315) (lf 135804250415315)) (node (lf 1108019665060905138) (lf 882780298319101960) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99517413531813) (lf 107213658636328) (lf 9076870031144286797860) (lf 99517413531813)) (node (lf 1466523) (lf 8265096195010743402526) (lf 1466523) (lf 1466523)) (node (lf 1135030266232471756) (lf 738675560569667598) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139104597409980) (lf 9003074034455920082956) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 9002902902068126203924) (lf 13355786375)) (node (lf 26941055131685) (lf 954870336271843392) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143175) (lf 7527082325669036064814) (lf 15638143175) (lf 15638143175)) (node (lf 16040927463) (lf 1098969578946330662) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3359067) (lf 1044925280483049504) (lf 12013707411)) (node (lf 1466419) (lf 810734797835190300) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 7822284278442500816950) (lf 7718215763) (lf 7718215763)) (node (lf 61030076637231) (lf 666607514862911496) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1269787) (lf 5235040284) (lf 747687703466000420) (lf 1269787)) (node (lf 31339772813353) (lf 1135030259721961500) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288983) (lf 8855446079352376918102) (lf 6510288983) (lf 6510288983)) (node (lf 139104664330421) (lf 891787498379329544) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724199943) (lf 918828892922937388) (lf 8560262118987189125158) (lf 30239724199943)) (node (lf 16980123837) (lf 9297942731852075089960) (lf 16980123837) (lf 16980123837)) (node (lf 6510288977) (lf 81372115238932) (lf 6510288977) (lf 6510288977)) (node (lf 925761) (lf 738668409583337486) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1335431) (lf 3391755) (lf 7969669061156398088212) (lf 1335431)) (node (lf 26940786663461) (lf 95668451000366) (lf 1044953867785797680) (lf 26940786663461)) (node (lf 1564831) (lf 9298077839840896450600) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 972862741730230294) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3391803) (lf 1098960780235374614) (lf 13624254603)) (node (lf 846771849111306380) (lf 1008918479804039244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921869) (lf 9298077843139431333934) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461608) (lf 1062950677531951160) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 116560313360516) (lf 3342697) (lf 127550328537120) (lf 116560313360516)) (node (lf 93091568025198314593222676) (lf 864785690750451740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 7896125303430559924288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913457) (lf 738665108095631368) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572064459407374) (lf 810737553727979550) (lf 8560118002699601379364) (lf 86441664369572064459407374)) (node (lf 106115288719529) (lf 9297942726354516951070) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 891797947497889800) (lf 1827037) (lf 1827037)) (node (lf 7986913385) (lf 1062926485121400844) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 1107966880112705556) (lf 2483200005)) (node (lf 31339370061833) (lf 954862082686738484) (lf 9002983986652628320312) (lf 31339370061833)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 118755510911008) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472325) (lf 3227975) (lf 8560036930209727168534) (lf 13758472325)) (node (lf 91277957943850287122169894) (lf 138551552344142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 1044943973456347206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963857191810515078) (lf 3219847) (lf 1062957271447273504) (lf 963857191810515078)) (node (lf 1499191) (lf 1008905279020367900) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 8855446067257749012544) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 738665111048454152) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6510092321) (lf 1135014319085289502) (lf 1071946878650286116) (lf 6510092321)) (node (lf 417835) (lf 8265006123018195828766) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 85221546786828) (lf 6241820749) (lf 6241820749)) (node (lf 729145) (lf 828739302619283468) (lf 729145) (lf 729145)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 81369229557780) (lf 1543577607)) (node (lf 1044928033423917192) (lf 1008913531129298998) (lf 1062977062656868432) (lf 1044928033423917192)) (node (lf 117111747289221) (lf 8265060173910305767468) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3342673) (lf 1071939182068891670) (lf 11745353871)) (node (lf 62125695688749) (lf 1080987066810892384) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 1135006070466002996) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 1099005862830047336) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825377289) (lf 107213926793244) (lf 1108004263508508704) (lf 3825377289)) (node (lf 101717107859607) (lf 1080976068271767580) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1080980466318344270) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 1062924286098276360) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125906229469349) (lf 1008898686447255592) (lf 972868784883105830) (lf 125906229469349)) (node (lf 4362575925) (lf 8855401012569777553438) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 891797947900542990) (lf 6510338079) (lf 6510338079)) (node (lf 16577847519) (lf 6051207674188580175886) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 1071938082557263892) (lf 11208417415)) (node (lf 59926672416805) (lf 1008911876090257472) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564237449) (lf 9297969756748374245422) (lf 14564237449) (lf 14564237449)) (node (lf 16577847527) (lf 107760394469424) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 1107975676205760544) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 954849988058529820) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9298023804341949300790) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 666607517010395144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 221195) (lf 116561319460892) (lf 8781397866791225835556) (lf 221195)) (node (lf 4362543159) (lf 7084306415907579953182) (lf 4362543159) (lf 4362543159)) (node (lf 729173) (lf 90170356359204) (lf 729173) (lf 729173)) (node (lf 1135041812513849524) (lf 1062924286098538504) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811084653856798556166) (lf 963864889196724268) (lf 882806686598234160) (lf 88859811084653856798556166)) (node (lf 1135012671898681516) (lf 7896017203845363302440) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106389051217826615441096736) (lf 882790749048438804) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195139) (lf 8781388847497343172622) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 1062927584633159694) (lf 286725)) (node (lf 127005338443943) (lf 1080958479508570156) (lf 1062950674377408560) (lf 127005338443943)) (node (lf 4228309023) (lf 7896026211044618059816) (lf 4228309023) (lf 4228309023)) (node (lf 15101313240) (lf 1062934734143586324) (lf 15101313240) (lf 15101313240))) (node (node (lf 1188972292462395396) (lf 3424565) (lf 9076861015148939018260) (lf 1188972292462395396)) (node (lf 90673421238059478307651620) (lf 1135012670153392192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556637982856) (lf 9297978763947629002798) (lf 127556637982856) (lf 127556637982856)) (node (lf 15503777959) (lf 129752774836272) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704425477) (lf 3440993) (lf 91264834125856) (lf 5704425477)) (node (lf 1482805) (lf 774711497837576220) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1080963973643878454) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192058031) (lf 9002677715489687502856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85835946946058649289785356) (lf 123158389325852) (lf 90165322580004) (lf 85835946946058649289785356)) (node (lf 35737953542185) (lf 6420241643651337650206) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272277) (lf 698136016694919176) (lf 15101272277) (lf 15101272277)) (node (lf 7986896951) (lf 8781713103371979554824) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1335443) (lf 3162383) (lf 747678904554356756) (lf 1335443)) (node (lf 26940786663433) (lf 1135002774548742190) (lf 1099008059235991600) (lf 26940786663433)) (node (lf 4362543137) (lf 8855392010868080934952) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 90170355646496) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888523) (lf 3375425) (lf 7231862349700968775702) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 1135019269370642508) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 8265096203806836424750) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 107760394567748) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838659591) (lf 3309935) (lf 882806686598234144) (lf 5838659591)) (node (lf 101716973625493) (lf 1008900880973791260) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 963875879145553984) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 891787497707929608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459918) (lf 89620801503262) (lf 7305793448880598712356) (lf 999903581552459918)) (node (lf 101717040857256) (lf 8855247890182446678046) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827019) (lf 1044920334828765192) (lf 1827019) (lf 1827019)) (node (lf 7986815065) (lf 8707601870102859120652) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 7969732111551181389844) (lf 11074084997)) (node (lf 92919941079177) (lf 1008913530995081268) (lf 9002902928456405270596) (lf 92919941079177)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 135250333057056) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 3490125) (lf 1098960780235505686) (lf 43432789794827)) (node (lf 131403384971407) (lf 1080980466318344259) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 7822284277342989189172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 1107994370387132486) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2214780949) (lf 3473789) (lf 1062958370958917664) (lf 2214780949)) (node (lf 34638307581975) (lf 1080963973643681820) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1080976068271784012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175169768) (lf 7231871349203642138632) (lf 16175169768) (lf 16175169768))) (node (node (lf 1400995) (lf 810740302842593320) (lf 8781623046772594769956) (lf 1400995)) (node (lf 1548467) (lf 8265060166213724373022) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 972862741059141644) (lf 8389369885) (lf 8389369885)) (node (lf 1007723) (lf 8707745985290935238668) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 7231952420594004721684) (lf 4764852231)) (node (lf 11745468587) (lf 918839882200670272) (lf 1108015258624950352) (lf 11745468587)) (node (lf 12027664488512300269574) (lf 9298113870836938735660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 9530605704) (lf 3539285) (lf 747687700647411744) (lf 9530605704)) (node (lf 62125695672361) (lf 1135030264486920288) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513262256791076940) (lf 8855401024664405458996) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 9298240007368016167084) (lf 1108015258960576620) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5973155873) (lf 100066497314844) (lf 1108015258624950304) (lf 5973155873)) (node (lf 135801968320663) (lf 1008922871206674460) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1135030259721961550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 7969822176946659196936) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641602578041397330052) (lf 878297596391964716) (lf 8560118003799113007142) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 7527046293573482151976) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 698140415546802196) (lf 1843423) (lf 1843423)) (node (lf 15973728446) (lf 1062927584633028622) (lf 15973728446) (lf 15973728446))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 9076861011850404134926) (lf 1106053)) (node (lf 127005875364007) (lf 810743601377476654) (lf 1062957271447273520) (lf 127005875364007)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 82471626735638) (lf 827459) (lf 827459))) (node (node (lf 11342520453) (lf 3359031) (lf 882787994900365334) (lf 11342520453)) (node (lf 95119232770189) (lf 112163272900684) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214667) (lf 7896071250339426730030) (lf 5302214667) (lf 5302214667)) (node (lf 16175145191) (lf 134150821412912) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283283) (lf 3195235) (lf 1098969576328445984) (lf 117110136283283)) (node (lf 64324987412517) (lf 92364211552284) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 8265105215404137693238) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 675614714117668872) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85837127663780156267462668) (lf 138549404860444) (lf 1071946878650023972) (lf 85837127663780156267462668)) (node (lf 3825639465) (lf 7822194193255813709854) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 738675560167014408) (lf 761931) (lf 761931)) (node (lf 16577880279) (lf 6789068428839538032652) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 3375385) (lf 891794094777696276) (lf 872488965)) (node (lf 57727112241161) (lf 864790088998453300) (lf 8707746009480191049784) (lf 57727112241161)) (node (lf 106115624304824) (lf 8855446054063609479208) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 101163324604448) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3178821) (lf 8560027923010472411158) (lf 42334217805837)) (node (lf 26941189316623) (lf 117660831105102) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 8855401021365870575662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1062957274601717828) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447049751) (lf 3506547) (lf 1044936275599491104) (lf 47832447049751)) (node (lf 134702322458773) (lf 918829986595848220) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 7896161332227578953792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 1062924286098145288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 53328528793629) (lf 963857187447791646) (lf 891802891542118436) (lf 53328528793629)) (node (lf 499763) (lf 8264961087021922041886) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1107970729612066824) (lf 1663131) (lf 1663131)) (node (lf 958553) (lf 828739301008605196) (lf 958553) (lf 958553)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 6789149498030877360148) (lf 13221601413)) (node (lf 128104447402121) (lf 1135006070465912884) (lf 8707908145663846449220) (lf 128104447402121)) (node (lf 11953940561512599404548) (lf 9297978762848117375020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105863866925062) (lf 3440975) (lf 8560117995003019984918) (lf 9961593105863866925062)) (node (lf 855780147877691534) (lf 1135023667417153620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523106831) (lf 9298023803242437673012) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 134150821412944) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825475607) (lf 89620801110044) (lf 129749620490272) (lf 3825475607)) (node (lf 93696104703966975552176150) (lf 954868679756480540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 8265105227498765598796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 8707610875103090622472) (lf 16443662547) (lf 16443662547))) (node (node (lf 88253503491431971867082756) (lf 918826693899681832) (lf 9003056033251550101540) (lf 88253503491431971867082756)) (node (lf 1564843) (lf 1008893184392675358) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1098963530625744908) (lf 14832804045) (lf 14832804045)) (node (lf 139104664527069) (lf 1062926485121794060) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9002839851673342902292) (lf 9597689991)) (node (lf 15772016811) (lf 107215269249088) (lf 9076861061328427384936) (lf 15772016811)) (node (lf 14564253893) (lf 9298167914032467279916) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 1044926383417786406) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 3473751) (lf 891802890870751264) (lf 1204243)) (node (lf 11216124826914795126824) (lf 756691601501437980) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271053890756684) (lf 9298239976024551850036) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007367613317292) (lf 5534689829625983565832) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330573028832359645192) (lf 112155286855708) (lf 6789149506826970382372) (lf 10330573028832359645192)) (node (lf 9076653868811560468630) (lf 1080981565829988380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 8855446078252865290324) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 9002839845076273135624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526040113556504708) (lf 864785697394393132) (lf 1044926379995037734) (lf 8412526040113556504708)) (node (lf 8389107741) (lf 783718699374067752) (lf 8389107741) (lf 8389107741)) (node (lf 1826975) (lf 738671711003901972) (lf 1826975) (lf 1826975)) (node (lf 1024065) (lf 6789140487533087719438) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 6789077440436839301140) (lf 1597573)) (node (lf 8486322021408760414342) (lf 878307492130979886) (lf 129749620490288) (lf 8486322021408760414342)) (node (lf 1564855) (lf 9298023796645367906344) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 882790749182656534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80396297311661228071944203) (lf 3506487) (lf 1044917583901622294) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 963882483530252364) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 7822338317239982850094) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388457) (lf 101165472284728) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 116560313360530) (lf 3211625) (lf 108856349163552) (lf 116560313360530)) (node (lf 93089501971846011145191444) (lf 1134999473395925020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 9298239977124063477814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 8707538817509052563464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86441664234464075638292494) (lf 878294296917508126) (lf 7305739405685070168100) (lf 86441664234464075638292494)) (node (lf 466985) (lf 7084333437505344225310) (lf 466985) (lf 466985)) (node (lf 680011) (lf 74775045472264) (lf 680011) (lf 680011)) (node (lf 16577650871) (lf 76969035431948) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1062930883167911956) (lf 1409392645)) (node (lf 31338833158153) (lf 918841538447507508) (lf 1044936275599687736) (lf 31338833158153)) (node (lf 12953551032) (lf 8264925065921484406828) (lf 12953551032) (lf 12953551032)) (node (lf 1876069) (lf 10402529312) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3342661) (lf 6789149499130388987926) (lf 11610988683)) (node (lf 34637770711055) (lf 131948912164931) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871693) (lf 9298239972726016966702) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 972886381565771846) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118208171532423) (lf 3424633) (lf 1107986671322202144) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 864790088797028380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 8265105220901695832128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7583965233) (lf 6125057697579801018376) (lf 7583965233) (lf 7583965233))) (node (node (lf 4362346525) (lf 1080971123556745246) (lf 972867685371740196) (lf 4362346525)) (node (lf 516147) (lf 864777995108745246) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 85221546655756) (lf 6510321741) (lf 6510321741)) (node (lf 7852466233) (lf 1062926485121531916) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 828743699055116308) (lf 7231862348606289805445)) (node (lf 128105521160329) (lf 107214598160438) (lf 9003074066341757288518) (lf 128105521160329)) (node (lf 13758931077) (lf 8265006130714777223212) (lf 13758931077) (lf 13758931077)) (node (lf 15906676933) (lf 90170356006948) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3211601) (lf 972859988790345750) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1135024764781297750) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 9298077846437966217268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1071975468972752984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2214764553) (lf 107213658325020) (lf 1062968266563715104) (lf 2214764553)) (node (lf 135802102669491) (lf 1135012667535654940) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 9298167931624653324364) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 954870334661230632) (lf 828753594659766310) (lf 95119098552453)) (node (lf 1400987) (lf 8855392005370522796062) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 747682759824424974) (lf 1826911) (lf 1826911)) (node (lf 139104597278908) (lf 9076861010750892507148) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 972858889278717972) (lf 10134610055)) (node (lf 24741897609229) (lf 963875879145463872) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253833) (lf 810743595673223214) (lf 14564253833) (lf 14564253833)) (node (lf 16577798375) (lf 1107976778201088038) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 3391835) (lf 1062939679260966944) (lf 14161191059)) (node (lf 3691421747) (lf 864777994168942620) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 7896071254737473241142) (lf 5839151123) (lf 5839151123)) (node (lf 61029808201775) (lf 6789068426640514777096) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 237595) (lf 13086867484) (lf 7969741127546529169444) (lf 237595)) (node (lf 3825655861) (lf 1135039055815114780) (lf 3825655861) (lf 3825655861)) (node (lf 729175) (lf 9298167937122211463254) (lf 729175) (lf 729175)) (node (lf 134705544077493) (lf 8707754990291166740488) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 56628540203047) (lf 918841537910636588) (lf 9003056034351061729318) (lf 56628540203047)) (node (lf 12685058221) (lf 7084360464600666636328) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 828743699054944276) (lf 53332287299617) (lf 53332287299617)) (node (lf 794689) (lf 7969732108252646506510) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1597575) (lf 3440907) (lf 8559964871516177481748) (lf 1597575)) (node (lf 31338833174565) (lf 107214061289518) (lf 1062977062656868400) (lf 31338833174565)) (node (lf 1581121) (lf 963862685006020648) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3440955) (lf 1107967979624333334) (lf 11476787339)) (node (lf 1062952877763674276) (lf 1080976068271767619) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 954858784151945262) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1071957876786708536) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3195245) (lf 129749620228128) (lf 1237015)) (node (lf 101716973740197) (lf 918828887084204060) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 8265060184905422045248) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211025) (lf 747672307484590088) (lf 7584211025) (lf 7584211025))) (node (node (lf 105014031999119) (lf 864780749256523806) (lf 8707691955289546227748) (lf 105014031999119)) (node (lf 106115288703145) (lf 7084360459103108497438) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 74772159619080) (lf 1810643) (lf 1810643)) (node (lf 7986913369) (lf 1107962482066194444) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 6125057704176870785044) (lf 4630683653)) (node (lf 57728186064937) (lf 954870335466537012) (lf 9003074058645175894072) (lf 57728186064937)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 127553751547936) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758734477) (lf 3293511) (lf 828744798566744086) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 963886874261880899) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 8855256909476329340980) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 1062958374113345606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851410) (lf 3375485) (lf 1071964470836232224) (lf 963870386419851410)) (node (lf 31339772698647) (lf 1080962874132037660) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9298167925027583557696) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990184) (lf 8707601867903835865096) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 303139) (lf 774711505823563816) (lf 1098968476817162276) (lf 303139)) (node (lf 1007667) (lf 8855301933377975222302) (lf 1007667) (lf 1007667)) (node (lf 8389369941) (lf 828747552983023628) (lf 8389369941) (lf 8389369941)) (node (lf 7047159865) (lf 8560117989505461846028) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1044916484390125588) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 1135007172595253302) (lf 1071984262045827152) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 1008900880974069804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3375445) (lf 1098960780235767830) (lf 783713206178758790)) (node (lf 35737416622121) (lf 1080987063388209219) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434573) (lf 8265096207105371308084) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 1108013062084804712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972860937) (lf 95668450738204) (lf 1062977062656868384) (lf 5972860937)) (node (lf 135802102669479) (lf 1135019264605519900) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1008923970718318670) (lf 135804116164759) (lf 135804116164759)) (node (lf 64329148440629) (lf 1071931485487235080) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 125905424130181) (lf 1008913530189774888) (lf 1044926379994775590) (lf 125905424130181)) (node (lf 4362575917) (lf 9298122870339612098590) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 85221681266702) (lf 6376054863) (lf 6376054863)) (node (lf 16577847487) (lf 738668406630514702) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 1098959680724140052) (lf 13355901063)) (node (lf 59926672416781) (lf 1008913531800387648) (lf 59926672416781) (lf 59926672416781)) (node (lf 15637979273) (lf 7084369475098456277038) (lf 15637979273) (lf 15637979273)) (node (lf 16040911047) (lf 108862053597232) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3539291) (lf 91262686642208) (lf 1220629)) (node (lf 16308936883) (lf 963857187447488540) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 8265060179407863906358) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143398363182) (lf 7969660047360073564168) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302683) (lf 117653516083228) (lf 9002758795676143108132) (lf 1302683)) (node (lf 4362543159) (lf 7527028273677414498334) (lf 4362543159) (lf 4362543159)) (node (lf 794713) (lf 10402881584) (lf 794713) (lf 794713)) (node (lf 1103514964915290292) (lf 1071931485487497224) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120682653817520134) (lf 963864884029186092) (lf 891813885987192880) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 891797948303196180) (lf 123709958095064) (lf 123709958095064)) (node (lf 3219847) (lf 9076536752677232869390) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8560117990604973473806) (lf 548869)) (node (lf 100616656707719) (lf 1080971124496269356) (lf 1098979471933243440) (lf 100616656707719)) (node (lf 4228243487) (lf 8264961092519480180776) (lf 4228243487) (lf 4228243487)) (node (lf 15101296856) (lf 1071941933398343700) (lf 15101296856) (lf 15101296856))) (node (node (lf 1122439) (lf 3473717) (lf 738672804677025814) (lf 1122439)) (node (lf 90673421184014633310388236) (lf 1135012667535679552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557845958792) (lf 7527136368864564609070) (lf 127557845958792) (lf 127557845958792)) (node (lf 1908841) (lf 129750627352624) (lf 1908841) (lf 1908841))) (node (node (lf 5704687637) (lf 3473761) (lf 972868784883023904) (lf 5704687637)) (node (lf 31339638579237) (lf 810740295393411100) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 1135007169977630774) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194287) (lf 675614713043927048) (lf 16175194287) (lf 16175194287))) (node (node (lf 85837127537679366701088780) (lf 131952334995484) (lf 972867685371478052) (lf 85837127537679366701088780)) (node (lf 4362543157) (lf 6641602572536254922782) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 698139315229851656) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986798679) (lf 9003074032256896827400) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3244303) (lf 81367081943060) (lf 1597587)) (node (lf 57727649128487) (lf 1135002771931029550) (lf 1108015258624950320) (lf 57727649128487)) (node (lf 4362477601) (lf 9298113868637915480104) (lf 4362477601) (lf 4362477601)) (node (lf 1892515) (lf 91269867290656) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 3408193) (lf 7305649325995941199894) (lf 42333143932939)) (node (lf 1433647) (lf 116553870327875) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 8855392014166615818286) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 972885282054144068) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838921751) (lf 3457393) (lf 891813885987192864) (lf 5838921751)) (node (lf 134702591025317) (lf 1080958476085461020) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 1008911876090347584) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 74772159660040) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140077751713934) (lf 86866653634590) (lf 882795692287361060) (lf 8191210140077751713934)) (node (lf 105565532897448) (lf 9297969747952281223198) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826971) (lf 1062934733338279944) (lf 1826971) (lf 1826971)) (node (lf 7986815033) (lf 9002749775282748817420) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 8560027921910960783380) (lf 13221568645)) (node (lf 128104447402149) (lf 1080962877555081268) (lf 972885277557784644) (lf 128104447402149)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 135248185573408) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 3539277) (lf 7231952421693516349462) (lf 43433863667727)) (node (lf 105015105872015) (lf 1080980471888609364) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097415308) (lf 7896071253637961613364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 127553751547984) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675913) (lf 3506557) (lf 1107994367903711264) (lf 1543675913)) (node (lf 65424633159703) (lf 1135007169977434140) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1135019264605536332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 7305658325498614562824) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 878300894658461736) (lf 9002983975657512042532) (lf 1466531)) (node (lf 1548459) (lf 8855355976573503766558) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 1044920335097200652) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 9002893890470824935436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 828743700665794580) (lf 2617434119)) (node (lf 11611234443) (lf 918841539252813888) (lf 9076861052532334362712) (lf 11611234443)) (node (lf 12027736546106338197510) (lf 8265105209906579554348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535))) (node (node (lf 1163404) (lf 3359063) (lf 90163174998048) (lf 1163404)) (node (lf 62126769446957) (lf 1135039058432458864) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884099148) (lf 9298122882434240004148) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8855504637150434525356) (lf 1099009161364930670) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5973155849) (lf 105564055535644) (lf 1108016358136594464) (lf 5973155849)) (node (lf 7010591510958326464662) (lf 1080980466318344220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1135039055815114830) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 8560117987306438590472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526040113757855906) (lf 810742501865848876) (lf 8707691956389057855526) (lf 8412526040113757855906)) (node (lf 8389107765) (lf 8264916056523206393896) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 85222083526676) (lf 15101321375) (lf 15101321375)) (node (lf 135255903944894) (lf 1107963581577822222) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 675621310113693716) (lf 1138821)) (node (lf 6715398561535624495238) (lf 878300895061114926) (lf 1044943972181000240) (lf 6715398561535624495238)) (node (lf 1581247) (lf 7896071247040891846696) (lf 1581247) (lf 1581247)) (node (lf 827427) (lf 738675561106538518) (lf 827427) (lf 827427))) (node (node (lf 1384585) (lf 3408183) (lf 891795194289324054) (lf 1384585)) (node (lf 130303739125925) (lf 954875276826345539) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 135250333057072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136283269) (lf 3309923) (lf 1107976775717404704) (lf 117110136283269)) (node (lf 31339638464533) (lf 954855485616750620) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 8855401025763917086774) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 6789077433839769534472) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 138546787147804) (lf 1098968476816900132) (lf 1302559)) (node (lf 466997) (lf 8264916051025648255006) (lf 466997) (lf 466997)) (node (lf 1007709) (lf 747682759421771784) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 81369229426708) (lf 1409359877)) (node (lf 31339370061861) (lf 878307492533633076) (lf 9076680890955053170744) (lf 31339370061861)) (node (lf 106115624304824) (lf 9298167911833444024360) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 107762541953056) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 8707601875600417259542) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 123156241842254) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 9298122879135705120814) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469458493610) (lf 1071964473856475204) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 3252619) (lf 1062950674377408544) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 1008901980485435420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 8265096213702441074752) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161873) (lf 1071931485487104008) (lf 7584161873) (lf 7584161873))) (node (node (lf 4362346527) (lf 1008895937332641822) (lf 7969885242734605287460) (lf 4362346527)) (node (lf 499755) (lf 8855256897381701435422) (lf 499755) (lf 499755)) (node (lf 999920077649821850) (lf 698136016963354636) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 958521) (lf 882782497342357516) (lf 958521) (lf 958521)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 7231871355800711905300) (lf 11074183301)) (node (lf 101716168319113) (lf 1135014320561684532) (lf 9003074065242245660740) (lf 101716168319113)) (node (lf 11953940565910645915652) (lf 7527136367765052981292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 882795697320525860) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593105864873598986) (lf 3457359) (lf 8781478923887937257494) (lf 9961593105864873598986)) (node (lf 1071961176664260774) (lf 1008923970718318659) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 7822338320538517733428) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 135250333057104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5972959255) (lf 86865915133980) (lf 130849266335776) (lf 5972959255)) (node (lf 93696104730989123407757334) (lf 963875879145439260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 8855401037858544992332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 9002758780282980319240) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 918841537642201128) (lf 9076843009546522525732) (lf 88255274378863047984037892)) (node (lf 1564827) (lf 1080950779504345118) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 698140415144149006) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 1098955282677628940) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 9002893894868871446548) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 954868685058244672) (lf 9076870070726705397868) (lf 8633859947400709554314)) (node (lf 15637995717) (lf 9298239971626505338924) (lf 15637995717) (lf 15637995717)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 90165322481696) (lf 82814444134824463330082835)) (node (lf 11216124835161333678120) (lf 774706000279355420) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1728595) (lf 7527136373262611120182) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 666607513789169672) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028833030750216) (lf 112163272884252) (lf 7231871364596804927524) (lf 10330573028833030750216)) (node (lf 1515577) (lf 1135024762163740700) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 9298167936022699835476) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461525) (lf 882780299124572168) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 864785690951942188) (lf 1062940778772955174) (lf 1368103)) (node (lf 12953559221) (lf 8264925063722461151272) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 747682760227078164) (lf 1843297) (lf 1843297)) (node (lf 8389533793) (lf 7231862345302922264590) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 7305586274501646270484) (lf 1138823)) (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 130849266335792) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 7822338313941447966760) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 891797948437413910) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3522871) (lf 1062931982679539734) (lf 9597722763)) (node (lf 130303739076749) (lf 1008918477656555596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 972878684984377400) (lf 15638241449) (lf 15638241449))) (node (node (lf 954862087049461892) (lf 3228009) (lf 5369102368) (lf 954862087049461892)) (node (lf 93091568025198314593337380) (lf 810742494416699420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 918839882334961728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 8781325793804024987656) (lf 7584211049) (lf 7584211049))) (node (node (lf 86441664369572614550798358) (lf 774708756708950046) (lf 828752496758816804) (lf 86441664369572614550798358)) (node (lf 106115288719541) (lf 8264925058224903012382) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007699) (lf 828747552714588168) (lf 1007699) (lf 1007699)) (node (lf 1112522164304265398) (lf 828739301008474124) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 1071938082556870676) (lf 2483134469)) (node (lf 57728185999397) (lf 98961281540148) (lf 1062950674377605176) (lf 57728185999397)) (node (lf 565315) (lf 8855220876281263800364) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 118753161642011) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758472331) (lf 3162439) (lf 7305658333195195957270) (lf 13758472331)) (node (lf 61026049777679) (lf 131954482479182) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 7084369478396991160372) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662957) (lf 972886379418288198) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782210711) (lf 3449251) (lf 891820483057057824) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 98961281417244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 8855401031261475225664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111225344864161882050265136) (lf 738665108900970504) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6509830173) (lf 1134996726899245086) (lf 1044925280483409956) (lf 6509830173)) (node (lf 516139) (lf 7822284265248361283614) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 738675560435449868) (lf 8389402717) (lf 8389402717)) (node (lf 860249) (lf 1098955282677366796) (lf 860249) (lf 860249)))) (node (node (node (lf 1105927) (lf 3326245) (lf 882786895388868628) (lf 1105927)) (node (lf 828755251310133384) (lf 1008906383028650038) (lf 9076861042636729712710) (lf 828755251310133384)) (node (lf 14295801989) (lf 8855301941074556616748) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 972867689868099620) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3244369) (lf 1044917583902015510) (lf 10671480967)) (node (lf 26941189365801) (lf 1135024762163740739) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 1008905279020580916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 1062977065811017832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3825475605) (lf 94568939094044) (lf 1071975465952673824) (lf 3825475605)) (node (lf 105015777091751) (lf 112155421147164) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 9298239989218691383372) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679253) (lf 74772159791112) (lf 7852679253) (lf 7852679253))) (node (node (lf 125905692598437) (lf 963862690173468712) (lf 882796790993518630) (lf 125905692598437)) (node (lf 855787295240175770) (lf 9298113863140357341214) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 85221681004558) (lf 6510338135) (lf 6510338135)) (node (lf 139104060407996) (lf 6051198666989325418510) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 1044916484390387732) (lf 11208351879)) (node (lf 59926403964941) (lf 963877535526600768) (lf 59926403964941) (lf 59926403964941)) (node (lf 15637995657) (lf 8264952088618760306734) (lf 15637995657) (lf 15637995657)) (node (lf 15638257863) (lf 101165472088112) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3440987) (lf 1071946878649925664) (lf 12013723795)) (node (lf 7717969971) (lf 918821190502694940) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 8265006136212335362102) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995278) (lf 7231790284410349322248) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 253979) (lf 116559171977244) (lf 8560036937906308562980) (lf 253979)) (node (lf 3825655861) (lf 6346436652957855711262) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 9298239994716249522262) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 972852292208951304) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88858040197222780681601030) (lf 94568939372588) (lf 9076843010646034153510) (lf 88858040197222780681601030)) (node (lf 16980091061) (lf 7527082322370501181480) (lf 16980091061) (lf 16980091061)) (node (lf 6510288929) (lf 828747553519894548) (lf 6510288929) (lf 6510288929)) (node (lf 3162371) (lf 8560027918612425900046) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3457291) (lf 8707538824106122330132) (lf 1204363)) (node (lf 22542605918217) (lf 1008901984982138926) (lf 1071984262045827120) (lf 22542605918217)) (node (lf 4362575921) (lf 1008898681950814248) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 1062934734277804054) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3473723) (lf 6125057705276382412822) (lf 13624270987)) (node (lf 1062944631225090188) (lf 1080976073842098252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132727140421) (lf 963865983540903982) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838659603) (lf 3309933) (lf 130849266073632) (lf 5838659603)) (node (lf 134702322573477) (lf 94563234840604) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 8855355995265201438784) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584210993) (lf 74770012176392) (lf 7584210993) (lf 7584210993))) (node (node (lf 855771350710796430) (lf 864777994370547742) (lf 8781478931584518651940) (lf 855771350710796430)) (node (lf 864792845495992488) (lf 810734799580200990) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 85221278613512) (lf 1810635) (lf 1810635)) (node (lf 974953) (lf 738667307924226060) (lf 974953) (lf 974953)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 738671705970737172) (lf 4630814725)) (node (lf 57727649128457) (lf 963869287243235380) (lf 9076861034940148318264) (lf 57727649128457)) (node (lf 1614019) (lf 7822230229749414133804) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 129752774836256) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 3342663) (lf 82468741185558) (lf 112711552835717)) (node (lf 91277957943849737030778894) (lf 1008922875703066708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 9297978767246163886132) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429613) (lf 1071965573368102982) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963870385950048390) (lf 3391869) (lf 1107993268392067104) (lf 963870385950048390)) (node (lf 65424767508519) (lf 1135006070465789980) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 9298239982621621616704) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 9002749773083725561864) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 319523) (lf 878296496611885096) (lf 1107975676206120996) (lf 319523)) (node (lf 1007659) (lf 9298023791147809767454) (lf 1007659) (lf 1007659)) (node (lf 6241820701) (lf 882790748511567884) (lf 6241820701) (lf 6241820701)) (node (lf 13872483031964266987576) (lf 8707691942095406694412) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 1062930883168043028) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1135007169977540662) (lf 1099005860212703312) (lf 1044936279962468488)) (node (lf 1630279) (lf 1135001672419491884) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1098968479434702884) (lf 1892455) (lf 1892455))) (node (node (lf 9597722761) (lf 3391829) (lf 9002983967960930648086) (lf 9597722761)) (node (lf 62125695688745) (lf 1080987068958376032) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 8855392017465150701620) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 1071986464089030764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5973155861) (lf 107214061027356) (lf 1108013059601661984) (lf 5973155861)) (node (lf 135802102669463) (lf 123151745400860) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1080981565829988430) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 1098953083654111240) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413499013) (lf 1134999476013858856) (lf 1098969576328527910) (lf 99517413499013)) (node (lf 4362575901) (lf 8855446048566051340318) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 1044920335231418382) (lf 6376054815) (lf 6376054815)) (node (lf 16510730462) (lf 78068547059726) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 9002983966861419020308) (lf 13356032135)) (node (lf 33538124849165) (lf 1080969474624847936) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143113) (lf 7527091332868290822190) (lf 15638143113) (lf 15638143113)) (node (lf 16040911015) (lf 10402529328) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 3318163) (lf 828753594659684384) (lf 46731190509587)) (node (lf 12282388627) (lf 1008893184392282140) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269907) (lf 117660831105052) (lf 828752495148138532) (lf 1269907)) (node (lf 3825655849) (lf 8264898036627138740254) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509781) (lf 129752774959212) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298262528114529304756) (lf 1098953083654373384) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811120685952352403462) (lf 1008900885470511148) (lf 101160438923312) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 8855247895680004816936) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 85222083919892) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 6789149494732342476814) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228c45f881112761fec48684391ca619d49fb855b22e61e5c09f81bf0ce24d843a380ed0c2a11a40fd918500161a7c35086a30bba0ab426b88cb01d62504051881b0129085e21c93ff237e19b49a09173230a4fe433c81c3230a085c15382ef05d61af49de844d234d4ffe33a855b0f2e4ff63a593fb8f5e46f29fcc42121dd4fd633c81c3042a085c12582a7230a4fd48cb53f78cf2070c9828365232e085c153918527eb1cac21182eea7e719c421c8817114622fc2348539027a4fc620d85ed0fc54fbe04293ed80664fae23c91a6a7d31eb48de53e7855a07ea9f2c439037e19c40fe8469067614e43cb53e3854e03729f0c8bd279e07ea9efc04926514f7621c866d0a7611a29edc41b27b317b40d153d7a57a22e29eac8a3117d4f4e3d591bca7a31e7c8df53cf91fe217a9e6c5a509794e9e99b8912800f01ec8b9807d235a19c403a8ff3000600040028007055a4e9c0fd818f10c2228c45f84690a7214ec09e93cb86be46fa9e4c033278f469c23c93c5a36a058c87753c3855e07ea9e0c6290eed4efe21b86450a0e113a9decf3b08f24eee0b391b4a77313dc2b253b78e96196431953b58a12113a9d9c14b21dd4ec61a38338a75f1ef43d89197065246f29d6c031005a3e8a9d5c66d0a8611a29d4c8ff10294cb60de932c867306fc19c53a7837e0ab40fd80c910ba209e4978826a74b00440068138a747003409d43398cce019c0fe433586720f1419a53a18b8e178c2ff52bb80fe4aea9cfc59b273b10543f1539b828240a40ae912a8283056c0b39030827b050400c813ca7333bbc79883131e354e5e0e0804b03c91e0607881108ef7171c2c285fe8ddb1e0430d877a8dd31bb430c86e8a72b172c3014945928a219e4948866a7271d843b28d3290d722ac435539184c60af29c7c65d03d94e361b2835f04b14e2e3a58778a7130d541eb53878826105c10b538588220d9a9c1c63100514e06078813aa6ff228c48d537d81e2045a9bdc6a50dd54de63a5877c8e23485490b871124254dde2068430926b0f0449a893ca52b05f494a85aea6eb070c9b9c683042d4dc620592d4a6df10fc2e385c908b9181e1e383cd08611816303859b0c09224649b889089f313e43a9536d838a099c014536b8f363b329a6c05f26994da693c8110867f0cfc0fe5367881610aa9b2c2a70e194d8e00d8632a6c319c4233c43908cd4d7e21c806b08d14d760e1867f0c654d6e485880ea6b3092433f807104254d5e042885390a64d5649d881090fb24bc43e53538d1607ec9a8c90b1225236647f88d890f324e443c5347a6824d1c042534fa66e234a9a6c43908ce4d2e0429349916e4d1e49c880ea68b14449a1c94311c324dc4705341887206fc42c88b703fa1e24234533f8ce61a6a99ec393070633e249ac94b113120164028934a67710dc22644638872118a99cc851266f24e445b5335a66a4cdc884821b21e54cde119822721c94cd6873911b044243f2999c5a10b5a12fa0e7c1bd039d4cc60aa814b02c24052997c4370c761132996c30f0c7a00ec0e8532b8ee61f52994c0f102254c9e20d81a2a64b17b420d87e4a647173422884bea64317a43ca87e2a63f1f841ae82d4a63b05dc2028121032d4c6e0bb8407018e066298cc76f0ed218ca0d1c17d03454c5e20785e50fc619ec1f985cb0fae1a9408d53158bca4c4e20787e4a6231524987d2b710914c362e887d682371f543eb874b0ca618ca08ac1150022046a21ac1c1008a196c193824f03d510ce21a83c308651ff600587fd0ff54c2e3558494a61301f49844831926e20c2984c4410abe1a04235530788321f9a982c1c306b6092c10a53038c7a073a980c4150fc14bfe34092fd8e960d7c3cb52fb86020f5a97cc5cd09854bde17c8368a5eb007c09d52f381e204fa978c43f0382014c01452ef8caa12dc22e492192722482976cde30b5d22ce47f88b2a5d724ec42952e98e961e5a973c3050745215e027832d022d200e40188568143060405052e58cfa1a1416752d78bb6178462e4845a5ae211226ac4d525c7201c42552e1842e19fc34187e6a5bf1a0c10a52dd8386085a96dc0f702714b6607881389193232496bc94b12014b5613282d2a5a7173429752d18d024b3e220846aa59b1104342846aa597070c3428216a59322c4411c92f10454b1e1f98430a58b218c961c94b11914b063a587769117172425f480b9016222a95fc5cb07ee1f5a95ec93b115d4aee3428214a5732404473c94b11cd233e41d8902900f201c467486592822192477c90911dd4ade40288eaa56b224449b88cca56722cc47f8854a563174426252af910a24dc41e52ad915e24ec48a52ab8d12072c8c452a98d4a1b92953c885126e250a952c265059d4a8e4048946924f201c49352a187e210aa94fc1c5038e0f5a94ec26505414a6e1e382cea533229c41dc94110754a5e0e983f505354a5607c81a2910725044415293888611142d7529185ea0c62947c56d09e21452946c4f10a914a2e17c928984ca0fd41eb528782ea17140c4480d901a239c2a45285857a0eec1a5490b9272216243bc80b10ed1fe63fc890b0c2921ce494887290db252c436528381e200a2940c17d034949fe27b8530927f250449f527d914a49ee4a58844909b24244265279873a49de1f7842aa4eb0fd414e480990122102939c48f0979) (ReplayFast.packedGroup 6 0x10e4235823f03864fcc8cb93d30a7211a445e88ff10fe4f3c854807b06b608541d3820f0cfe107415391bb0e360bba9f7c68327dd4f4e9f991971e764f3c9e990a8a7f31cc400353f38f72001a235c0070d0e096c9e790a900f64fcc22086850ab211aa9f9c0070d0e09849e790a904b63cec24293d30b025034821805126514f4e1ad807b27a54fb62288586a7a704fc078940ea79f4ecc79d53bd8f3e001a9bfc81726fe1a2a8dbd37f102d3fce97493d28a3f147c2d7491d92762472412c9391049248e49789228d8b09f432084a70d8921e643c82ec9263007c06e4899837e24c2337c5e50c05085e4a588990781001e8db8217000e01cc79d807d0cde42a2003c217236e001c03793cf21513e8e2078430921b11ec8d34007a36e085c4868f3b1f4645cc8d68671277a001c8c241a58ab604f42f681a490b30fd419b400780ea3fcc02b822527ce216449c880f010a4fb400391b4a7cf06fc11293e6a77b502479d490d921a4ef29f5c64b0d4a1ce437353c98cd2134423353bda77a01d407453c78c521c329ded0a91e7605448cb50ef867a1a827d1c07701d122be2079278842f085c79d91b708ee22ba29bc1c3257514ce299859d0a6d22be8d682171e7646dc4868255279e42a4351917308fe11f48da91a70ce201ac21c808b21de056482180f1279211a445c893b115e4ef47d18039277e46f41948780a77b01ac72a80df230a3fcc15693bd074e4f1c09c53d58bce180a9e7c47f236a053c87753cba086051487753c98a7214ec9e5813ea78f04fc2f5840d03494f1633a92e8a77b19c40df833b06be07fc8df886127aa4f729d6c467268f0334982c827117546e630c870c926307ec177887990f22162486d19708fe4ef240ac55b06be04f219fc1bf067d1b1634f86c48c27189431380288c1f10e41a393ab0d424f3c45e44b9897212cc2d7444d8ab604fa10bd1b7042e1134a08844d0cf24eb48cb93052152183c8d386412372184c8d6866f88e64fe2307c47927f1183602f93dc889b18342268473280246d2306c609121a1134307860d22e60174a03881511fe217c33781fa8c1b113433b81c3280a4fcc226c609235a017c49891ad089a4f1402f890d27da02143069173278e4612306d1bf00be18349f68085102e228c45f93ab21524c143d19196889b46b4486844d268e45cc02f9185278e4f2404253c78c1e182440a88ff10be07ec15382af23764eee39c9340a68f070c9dd9404889b017c306860927da021440b8815114623fc45f885f08d214e4226917327ca1d2c8de864527d511360e1940527f61d2c2268796926319e433a9173237e4f149f69346921b46e432093c68f1716943014217a36e502c10b46f99276243430a4613a82e46fc336805f0872192c10c869b0e1e1ce48dd9185047608948cb9173260a070c10a821321520cec15393ab0a8622f447f892512621be4309878aa82f086433a9185047608948cb917306ba50560e18214a8274ef48cb540ba75a465ca059411a2e608948c2540fa08650360aa90eea81719e49829409a76642a29fcc15323694fd600f80c0a75b08ec8c24217a36e085c23991b527ea5002337d3ad054e19dc8c282af268246ea19fc66f067d4fd623991b5281245cc02e9407102224ec45787bb232e4fd49fc54098cee070c9f99405a32e092c9f7c35d04294fa621b8033089d4eb639c940923754d06352870c8e8f1ce4339870c842f46dc3a382169ca709c437347fb814603aa3a3d1ad0c961fec8cb8e5322e61d1c0158033005e4eb49f691a7208646d421f84bb08ba14ac9f447478ce206fc02f93ef03f60a9c21c8085269a204440b880f1276228c49c890d117e4d048df867527ca18a43a386150de646ec9fec7390e194fbe02f843910c221644518939117e203c23480850aea4fb48da4e5380be10e40e18679260a092c854821506ba46fc9d587a1116e46d449c880f27dd1fee02f87bb236a4fb40428817102a203c45188ff127222fc42f87fb22e619c49a091bf0cea4ff49f247fb8f7646d472987faa8074f043714e53889a05440ad90a92086156c979444d86ca394a10bd1b72372085c23991b5280645cc02e93f3232e501c408893b115e501423791a7086e00cc227844d277e14249fa8503094e46f482191bf1f460ca41a3804926fa42a2a04c2af23094fd621b93f4a80f021401993f8a80b01740df8811102a24ec47f88af10be07f4308866f237e11bc8d393f58066113c9df850927ea46f41949042a80711cc8da867703864fcc8cb824b042a0d74a00c7a1237d4ffe41d8846a7f311bc8d35355a6aa22ba9fbc033277d4fd6019844f277e140c8de864d26f14fce23993bd8f7646d240dc1bf0cde0d1c0fe4217a37246dc8d6843900be4f149f68085102e205445188ff117e217c10b833b0d4245cc40d919706ba0d6c8df93ab2151206e8db881b1ca70544854481b80be4fb4042881511fe217c10b833b0d4245cc43f93f70ff71e8c8df47db8e1e1a6a350c1bf0ce207f210bc05f27da021440a88ff10fe217c40b88a3117e204449d87fb0872020c10b90a9275646fc9fa9173037e19c40fe846903f6461409582a7055a0abc0058ff3237602443ee87db0346037210bc81511fe21fc408893b115e203c49c8217232e1a849f991730d4719e498246a1902a23fc43f885f102e)) (q (ReplayFast.packedGroup 6 0x4b82a16c33b25e550ae2e484bca8531a9447e51cb899e4b3c33e91caa84f4d843de8fef08f63fd2a12d34f09cd508e08680faa60700e498154218c8a113a46dc2ad03f513a639684e89053199c33891b089d30344274882911b5507e0cf8413082e083aa0ec40d033d506e855853b216524e649c919b22da089c8bf54178c124ceaa09c0390cca4c0c9ebd3d708d1503e2d484bea81b235c4585401909e16629f9c7bd23294b8697091a30f4a466a9f3ce510b5d4f96856819121e5427e84f819121c94f46851819121d14f2e3ff885ea793128c99d53bda676182423353b7a36245c41139182a55b4ab49b053b5a6a24d829c3c70f270d4ece9b0863b007a245495e844ea7574c7c96f53a18cca119a9c7c063055a199c0fd538791ae13aa46cc8d912314d8631d868aa6b319943998467263f4d3c27553178e661c848e5530389464cba195c32b0a5924ee49d92dea5c31ea43de91cea1df4d4c33882ad12753cee0789381027e104c4a5c5e72501250626684cb1ff524ee45f93f903f524e649c9189044645da49cc22b047a45aa49bc67f042524be8c18733236124b619d813c925701ac9f24929882a4c7a48dc6671235244633493bc921f070c970490980b23cea362c7150d8923fe02e93e691fb10fc9db460f80d6183a47dc439275523e603590ee91c706f4981414182c20502455d317262906260ba8188832705dc0c9419982ee06623e5c7c10f9507360de81cc83a306f40e8418b82ea062a0c6c175031906160ba8184830f05d40c34449886e1122225c4370895066e0bb819a832f05dc0cb419582ee06520ffc1bf03fd07de0df81f688d310e423441fb837e07ea0fcc1bf03f1119621c8464912f22ac44b484f9156213a421c8ab108520de4558836913b242444e48c59212238a451c909118920d648488349003228c4004829914620a240bc8a3102d1ffe47f87fe917b23fc45e47f792521fda461c929118523de49b88f681df24dc0774885926e221244dc941113520764a0881c913f252c44f481992962062446c94b1119235e49788d6904324ec410400b9272002a3a4c92d0e9123de49587488c2b244430a48f5921e18522ccc8fd0b3123ce47b8598914323e42cc489f91e6166244ec8fb0b31226e47a8598878322841e0482b913a0f0240fc89f0781207644d83c081df20ac0774095903a025240cc81901291fde40f809480171fdc00547ff8ffe002a400c80100154d4e338806b099a119a996c06527914c862bf93a08d4301ac350531b83864e1a985c1c1271d4bbe0e19358a5bf01ac9b052cb88864c2a945c5e1263546fe11b932ca37b10fc97740fb82fe03ea137c1c504dd084e0e182128423070c1084495888612520f6c1c103d907ae0e081ea83cf07040f341e9838207a2107c1c3041d117621f845c8607071c1814501888a14020f2c1c103c906860be81a0834f05f40d3419f82fa067a8dac07b25bd1a8e03d86a2a35b1054990517380fe4b2a430c06500d63fa2003c007235a2184035928b22e5465e1d283ef074d46160148625042542a6100813c800f0694003847523693fce0698028854b09248214007854a001c3de87a50f62465c8df91bd0abe4bfa152c0071fe6465c0d290a9054a01a48d6847528190a967f99352853f0a7c1e382a49fe73fcc0d29185236a42a4034847523593fce0d291851fe646d28c2c1a5230a5044a005185a15245cc8c293b2a75f01cc96742c38b320f0416188faa30b019c8c25353a30a504a14cc29907ad469e01e93b4a30b06947f9c47510c1246e113935290c3001ca0b9185000e21849e8490d8d4a1b8a430c90d27e6465c4308007235a19940d294110ab60d7c8b9822726a63fca430d0a92796461485491ad000e4a2c8b982270c1e46fc43086350c7218ec48691bd234e46d4295874b275e1df2430d1ad000e089c33284391236228c43086a1024e503a945c1a5000e4fcc8cb941127a12106208928a859321041e082c39212228210ac24900e2070c9ac867f05860b2410a5419860a045aa0bc7b723695046038824923754fe64518860842b08541a8c35107ad24360d280070c76243248dc0070cca246c9fc5353837e0abc38d9352a81f11a445e88ff12321cc4345540d8f7a46d296fc1c306ca4b7aa05d3a70d154fe69fc868aa8130a9c09e818f01a1501e1ae83a6a7df070c1ae8683042146ee0e193ee9fe73fcc8dd48df9282237a9dac4370c764ed294cd29908514ece9d991b4a57710e495d54058d060d7497453fb80fa4b329f0c07f2599113e21b844ea79f1c5c34541fd837e07f29e1c3f707ad4ef60df93c9056e4f820d2c1a523093fce003867b1fe54dce03d81c306ca4dca0d2c1a527671edc00350438386410a95dc53d08d123ae0df93c2916f1664475893711ed06960d291b5116e001c2ab93d0a0870d6c95d48b7834a4ef445b4f3b8cce4f9a45bd1bf0d0203a443fc079259d11ae31d86610e361a2a0d2d1b51e7646b402f80070cca10e4235823f10fe45cc9f99197034a14e423488bd116e23fc49c885f101e1a8419d83a5276642a42ad91bf0f3646f419490431cab00bc04241a59e76503c9e790a927e6465c003846b0d0e395407884850a4e014408b8329237a06943cd91be834b0d7c40a83a7027e103403a81a4a7a70fbc218487fa35a3cec02f80070cca) (q (ReplayFast.packedGroup 6 0x439c9ac85ef0b0e140c294844f007a408a066c0cb09d25044124834700ca001c2668071019a11fc33c86a304260a9c7f486fd1176119c2328787283614f48e446fd80e2092433c8213054e1a8c41388d7213e03442fa90f709d5033600380cb09d25044124834700ca133403887a508f61bf433f92ef282a0a9c1ad8fe9019a119c23286650f0e473a066c065099a22e445d92bd104e018406690ad214a000c9ac863b28aa113a37ec00700ca133437e919123a64cb415888bb104e428c03090b28dfb0194266866d08ce22ec41390a3283e064485090b1056242b433684671176248c39986fca1470d6ca04820e8f4b001c274834700ca133406587a52382461c33284671176209c84f82a705624bbc8e2509f80c20344855818f06b604f23d2c007019613a4a08834700ca13342fa87a527e506460c88543179513a627490e9213e11fc3dd90f0a13f43a43dc90f289d3001c1a384cd019601c4047909f08fe19e423e8213282a0a9c20890af236a507c851945b09d246a48c390ab23860184250872d104a234c27344e980ca13342fa87bb22fe464c8ce93d1094213a2851c2a7000e133416983c70856428c8cc9187215610840c88bb4a14713342fa90a72146192c45d93870d3542be1a3808f213e11fc23e800700ca1334857945b21da46a48e49187238619b4250872d284a119a876d45b0bea1eec8d1917f232646749ee84a10e5a50fc45d50af81960d1c047909f08fe01c433c8213054e001c03284cd215e47148c386690e424cb445d89230df942be2fa8165234645fc8cf93dd0e424c7a853c4cd0bea428c45d882711ae018427590b10e2642ba851c065265a119429e90b0a13f023c065909f23361e8c8e791b528b9427e0658071068e023c00390a7213e428a853c4cd00ca199423388bb104e1a0c8da8213054e018484f90a0a14745fc3d39190a13f019426685f926b11e969ac87a49fd301948c890a100c24c1447d48618a561172414c6210dc50d1e0658347105221847f494110f3e46ca7fcc24900e20d6c107813f027a0e9c205801f00224a049b885e701ce161c0608503092e513c2274fe98f72465260ec09904dd218606584750f724664a08879f23910d1e0658347056e46c4a1b90ed0d463072030c06128b120a641491b108fe46ba414c47508ee47020ffc1ff21e51e963de87a522fe50448c843478d0e15a415b944709010ade0658071259907fea2487a5282243ea0fcc22311f1032e0658fe9000e023c0fc8ff110c207fc7fa81f91fe23fac23f8ff70e6611ec7f78671044e4d84489890b03fa0cec3dc8fed074e465c7d141ff800e023c0658fe91fd607e47f881ff0ce221847ee85f5275625043db8ff708fa3fbca2d8ff90942190427688d511a64af499b84490ada11a20ffc7330e5a1c847fb8ff928b63fea0fccfeb08ea11dc03984711fea3fdc7f78667044e1ccc9b0891512264af448591a71fae4b3c340867d1ffa3fec9d882af1fb650b40fc40cb9052019400384cd011e07fc8b590e5019645dc23f847d22ea45bc2fa82b709d6235446992bd266e119c99684650c1245ec2b6945b089212848bc42b7800e1cb4390917928b645ea065d0e500ca1334332873308ce22e445d92bd104e235c27585ef0bea45d423d916f0c76161c281844f000600f4065903d031e50f484f41ff800e20a403284cd011e19c49a988bb117e209c9fc90a708fe11f415b82ad01a2428c8b881ff21e2064485541ff80ca4d4c45f93f90ce20ab40ff833b099a22ec41390a301a2033400188d711724af49df90f709d617d41a39086a1ef1cb439090f7234a516c0c890f4868f0d1c9e251a5a8b642ba87bd0f7032242c28b8d0eb0322429215bd353117e4fe445d88d7104e13348739187230217d4a2184eb09421c3c8c582b7029e428215bc67100ca428c15382b7231a19cc9a050a79052001c9a988bf27f222ec413867100ca133485382ad21de0344851822727c9429e414800721ce46249a988bb11ae13343979450a1474b840685041a81a4c0a497c641012600e413e80af25924cea414c82922e2513423b944a905320a423f847721da46bc4978c1d829e429a497c82908fe11dc49791af21da01bc0ac9457208124bea1b91ae9053001c60e91a5088e428c8d893b7230624bc414936126a24e3a851c475230e47041139432983b30743db9438983b428ca22806f000e023c23891cb183a4cd42fa92ff28be04f41d3840d2502179c2ba8d5ca8bf0d7c9f9c7a1239d4bfe11387a50f62464497f918e983b15a4003943318394b860c7892d03fd30768798c1d02b2411a851d44927e64b84a2f814f2145517e3de945d829a42b2a2dc6730c961ce434d5459832203429e2d0fb278a43e2a2bd38125e60d64a1754558a0617bc2c351cb80e6472a9f9d3f32361514e250932ea8a317e4275544fa81a139aa26d17108ea45d28d2d44d08ea4692a26d1af08e246a28e5c4cf23964b3c3d286810cfa474aa25c7b722ed512687987bd21d1511e23894458f6e46c2a21d2df269e1392a20c41507ad50fe46b84eca87b01bc9c0435386a604faa1dc3290a5950e6856814f21e53cee33e92ce983b3cec60f8573183950de3dd9194a86b1eec8bf50ef80c643ba8d2c47b234950ce33387b7230e46a49dad38f0e664ed2a18c41b285f17b494052e1a612) (ReplayFast.packedGroup 6 0x438a8d9d1b3009e01448e8930524a146ce771846f24a24c148e890ab848e42aa858c11d24de053c91388eb23f2070c03080790cee110404b804921624b74109802905fe092c1b5931b01b923ae33588eaa1630124913926f00c24994390814f054e0bb4138809724ca030424b84ed22ca17d48d94061a44e49bc0678f89201a0ac4858923f277a242c41293b523f21a8c87193ab00c14ef6858923f277a033c7c48059029e4f164078084a77b033c7c4802b006200bc8e89085276f094432893b1864a07aa858c0cf1f124ec4019925108f242c29d8c0cf1f1249bc02c814f270e203c99b932d2762495a9dac66b11fd4d461889350a763053c0678f8900b2489c9c3926f2762204c46b847324ca499c39085f309d54ec693793ab899e49929c3c0cf010a3e229b8c49726b3192499d53518c8e0742982c64927914bfe33486fd805a1bf2977c48f0d5d4b8645a881701094b2693392ad82c645928e9c0cf1f12473e0b09164a397172c3eb51c9810a47169ad81fa9fef19a437ec4cb2699053e37e8ff724da033c7c49227044a08ec11891f9247e4744351804f029e438a8e1c15522c946d60678f8902ba46ce2399266a333033c7c486a308e648fc858c16724cd3fde0678ff71f113fee34282129fef08fc91346fd819e3e2437e91d10462489a37ec0cf1f123fdc91f86fd23f208949134ff7819e3e2411d92268dfb489c10c80cf1f1208fc93686510d4607ac8718325029f051c84240cf9dc6489c0a78ffb247e1bf40208ff7043211fc9368233044e47448fc8827042a033a413c3212161033e0a7847524ae1bf4913847f24da037c80680650cca499426684671176209c152916524de0ac40d880ce9fef053c8cc814f1fee19948d94ff7829e3fdc8d9c47f24d93fde0a7847b24ca3fdc92846fd811e49947ea814f244e1bf423a847b08fe495c928926d0e6646be332851e8dfb053c23d8fd5235e438c92880390946053c913847508fe495c93680690e66089c37e91f909961334038926f0a4640328d7cfd51ff648fc0a7922700de11ec928847508fe495c932926d0cca128c98187331162147c46b822709ce47e426584cd06b649bc3d4900ca34b1ccc3454ffb829e11fc7fd516fa816119a7fbd2270e66147c7ea936112264cdc8b7846700ca3fda8ccc47524ad01860309164a2e300dc13c81cea2df13347fbc0df20193fc647088f29fdf196c0f54fdd807e3fdc48a414f9dc6499c0a791d1008a45bc0398fef234a49b47ee91f90a6e3fc43428213108246627f8d1a524da3fbc0a791d1008a499c8b881ea9fbb45bc23891a524da3fc47ee51a987ea4a728d2c47722dd468e05e84c09fdf053c8e8825324da499c1278feea33f094c02280712155466e32881e89fb73f6c933519983d245c632d8fdaa2df45c4047814f23a2011493384810ca207ac8b7923f02ca45928b7c14f23a2499c192916ea2e311f4936814f23a2499c3d892710f7a10d491f414fa44e053c8b880df24ca3f5401b827908e2495c23e926d046618f439988e30cca465697589150d1545c6932900d029e499c8b891938bea45928b8d17100ca11c492b5171a44e11c423e925724da0a962669358829f0a948719267029e4592859c5a30bfd0a969289267244e42cc8b88fd501be40348b282a502ca48fa8bdc03f0c9243dc1879177916a200c0e842a5a4a249948bb91f9054a1a8c2405177a44e3fa4877926d08ee495a8b8d227216600fc3248279039e2154459933b094649928b7d08502b2459287bc509089d43b6187923ea16708cc10d822f24da47e4351923e80c7018c1568667113142c614981e49fe3489c238847724a249b493282271fe142be32481cf2566113a856c73324c942ae33c8651214f505410981eb108207a2852c65d03d5428e1f8842b079a0a8284fc65d03d13ff602281e49ff71ee49364ff98f5649c27fbd2eb03a13fd63dc923e9fe71ef49334ff18cce037c7ea851f0e66489a7eed26524a2499c7ee900d1fd2489a7f7c7bd247d3fb601f844f03a2140ca0c4fe98cce4ed27eec2210456474491f84351fb71ec49384fd788da4944932871926c12506333822d03f5131e447834a898313042cf84c6926f19c403582af099624ea3d4c2cb0cfe4b72354c0f11fe64e02291c2cb126d147e9569302856f148c28f40cd80d24aea065c0cd056e3f6c0658ff5029e3f72065c0cb019a11fc7fb86a91fda50443cf8ffc8d53033423f87b91fed0ade06682b71fe2032c03880070d5246d47fe87a91fea11fc7fb89410cfe50541ad87a71fd92506066800701960adc7f886a90f523fd423f8ff708f63fbc31d91b51ffa01c47fd89410e321e9c7f6835b25e63f5c01e8ff88f5346d47fe8fdd1fd23fdc35187a91fd93fa68da8ffd0a7617d433680711fd219fca0a835b02ca3fb27f4cffb12821c6498f84628d5303347ee82b71fe2032c0038219049a09247fb8fed1fd619943998421284e245c43e82ef054e4dcc3d38ffc85230a443548c1c8f4b00e425186fc8f0f219c40f46fd89ce235446992bd266e4ef2274c065265a0ac49a343478e661c648c6430185f20cba0ffc30109f103461368632819f034400480ce819b032c003834709d2504406690fb03fe11fc3d090f083ff1334032941121f619b423388b9257a43cc0ff879b21e243e423d90eb0c76)))) (q (q (ReplayFast.packedGroup 6 0x513c8e8885700ae016c02e805f21c647e492b93ab0cfe3fcc91f48579fb6495c42b908500c219f4a0f8079019e3e2496791d310ae42140678f8902ba499a42bd26d1fea513c8e8804f24da127c0a780cf1f12090c19291f9244e199c42b8913122e2464485887d275207f419d83a3083a1cc49c3803322dd215e936849f289e474412191f90cce489c7ed9257215a49b4a2791d1029e033c7c493610d16494431c846d24e2499c295885701e2054c871516fa4a24c2c13882f09fb7033c7c4945d005600cc017802d24a242147ea944f23a249b48b78fdb28c30c9408a4fdb8a4e3f6a8b7d44f23a21974936923f0f6645bc938545da4da19949c3880f12164cdca2e8468a8bf49bc1eb47a980ee1ea2294c52910ad24c603a89310285517629c944f23a2127c0678f8928ba517c871946104863fe2a30c14f23f21a8419d92f32385517e24f814f019e3e240a88127247e1a8412191f8a8bb053ca0f807700ea47e487181270d41516631e80311022203c975890b11c607444a083e304c64ab2a2bc03126ae4f3aa27c0cf1f12513c92b805f24da053c91390ad2769513e0e4849f283e0184067867d00f24b3ca278fd5012e098412d87a9059651441ab80dd28ab17ac0d154518f520b2c09b80dca89f49b4030941f00f2033c7c480310392127c0a79227279e098412d88550f524ea41ad808500b6438aa26d41f00f2018433e92cf019e3e240b3815124ce156487152ad8cce01744a092ad03f9127e24f9226a55b0bd4450c403103f0af4439881e893f033c7c48061283e148c8fc805d029e22848e88031010a4ea448c849f24ca511c93684732559511e333863d2349127ea269257288e0184a0f852323f219c40678f8911424744018805d029e030c3778ee11dca4d340428811101e4af4975890b266e073c0e886a103f611a41f182f50806098c2ee83c1103a21bc15e82db276a49b423c926524a2132499d844f093e13c444e544da4ae511c030941f0a4647e433880cf1f1222848e8803100ba053c7708ee524ce0214408880f25d6242c99b81cf03a21a840fd80cd07c60bd42018263289720ac448944986ee0d2aa23c8a123a218f4936864924a2511623c92ada4ce033c9568f88a84317943f151d38ab2474a450c8a123854ede02580eaa3a7051c87151cf8a1e5082450c8a124da013c9db91d3247d3fe68e7923e9143470ca048ff890c7135c40388a08a4701dc29142b58c7a00c433380591022203c975890b11c60744484894103fa0bd41f182b3056a085c4318288a8870c1408a53c78c464f1aa1fc02f21ed50e6a16938ea86f17cc276542da85a217aa19c04f276d50b69d480849fdb19247f654278bd64a02a12c24703d5507e06780e8a837012408c54198cba014c853540b80f60d6ca0a5409809e196c19681eaa7e723a42a253e5810a4ea448c93d18e624d829e7c63d22e14f2632e805308b93fce96785591fe54ef643e82eca76b199401892c98c7a1552937c6ad04dd1bf631486190ef9018637e900d1faa49bc030926d0cc2053c0678f892592033c7c4814f201a3f5448c93a926fd1bf6937814f00c249b437e91d10c7a19849e7537f805a02128c9c02d1faf016404246fda326499c9bf93a9123240347ea926f00c249b4330814f019e3e2493286fd1fae495a8c9d37f101e242c937814f019e3e248c991f900ba23ac9135193a3264dfc9d4891924de01849368661029e4d8434592510c6a18e43de805324e248fc193824303d54eae1219042a6ff40347ea926f00c249b4330814f019e3e249bf92c980be495c93287190a3e494423692c8a6ff033c7c4900d1faa00b40a78084a3270184936926f0e36489a8b2c02d0cc21c642aad37f010915462aa85510b5d42c624b933aa01b0184936900d23a218f49378661029e42c48c993a912324f3a858d0b124ae033c7c4805b00ba438c8fc916502c6499c2ac93faa327464c9c3c14f270d403680691c3a10a033c8e18f88a01b012c0e091932162495c220926f00c249b4330814f019e3e249d5900d012e01e401480f121c6016c04293a91232499438c93610d16494431c91b524e14eae0259193244e033c7c4805924de01849368661029e1c6c158808510264ea443e891905da4d84345827124a218e4985832d24e1464e93790b124ae033c7c4803324a200c48e89265005e42148c984cf201a025c03c916525e2052c9d5519380c249b401580cf1f1200c48e8803324a200bc84291b524e218e4858925724de19840a787190d16245c46b84eb08da464c93351b58cba45be295832d08ba02f40f650b1a4de01849368661029e033c7c4845f00be46d4233934d117600ac0188033005e235c8e89251210a197493287191dc6139c31c8497090e49c4294845c9fb714ac7ed4ee38cc21c64265916e80c349bc8589257244e053c03091f9126e4992030d3bd24a249bc85892570cd2033c7c48061029e3b8c03b93c923a200c49da53c980a642aa9ded26f2162495c33480cf1f12053c01993b5a69a46d62659264a367113c99d85bb09e212b446188a0a163033c7c490b100b60174871919923f142c685891b5210942c60678f89216200cc2379250a163489c937806124ca01e4220814f019e3e240428811101e204c95e890b10fa235c47591f9038646cc7ea8097009242c401493ab81e2) (q (ReplayFast.packedGroup 6 0x16b42d094d5098627caa6ac62d0c4e18c40bf8181011e533450284dd1d914f96238846f04b52796047825a84a70f241ea82a11b0639bc6e486ef030205f421f84411d5a3af401c867100d6094c72d82790c92086c0e793e510a1094e73784411d7a01ac338843f1d5a00e430e818102fa07a410c89e51dae094c6d38085101e4f9648588db03f64f8c6f049e5843239bc2208ebd00d619c421f8ead007235fc1ea8173079e18ec9f288b3117a113c99d930308ce11a42dd849d09e2177444d88cb09ae030c15682cd12be02b44f253e58ce224648d28ec89b0716b40bf85a10302070c014843f088218742628d831b923ab475e803929aa396c0f48219048a091c6d38ed700be19949f254d5887e3ab413c89f509463b22a68c05f0109360e2d085ad087e13146c185a10b5a10fc262827b13ea53446df84a11b85534621f94d0a9a7017c40c4d838c3a110421f8d8304fa27d4a68c4a7094a3a8a6c1c17f1b7e37046db864103d208641218245048e36f46c18dc700661c9c332868b122a4af4227850302b6044c6d8419582460652995c5cf07ee4caaa0cc68500fe50620f3c32703cd533e056818aa99b1a6412d81c10052077431954cb8d921b4c31954b989b616d4056818b1e2252e2a64c6550ca614b2a63c8911151531635585aea98707140e182cca98316e48b854bf826204d401454a7865a529aa5ec26b05a552ee21f8443097952e62da84aca96f1b443638632a96b1dac3b88632a967104c2f58137034552c631186170ef952be24484830cee4b3a1d7c80711d90a2e2098133033d0a1e14583af050d52b630b86210dd61cfa9a1c5bd0ece1f2c9a1928e85130f7416c828884070f1c1e18202a95717e400354a980f2159aa53c65b03d912662ca84990a250b562f487e285a30b541e682d08513098c14454a58dae12f2a51c4f1113d5286383949ca93f1e0c3f1549d88321f92a4dc5cb0cdd08463418210a9330fcc3eb549780ee083aa4ac2db04c61af40568288885f103c21754938bd24c4aa48c3e303960e3418d548f818e21de15e887709ad4aae17292aaa5b30d6c03d92d8a91b0fbc7fc548b818e513a43ac8750579522632b81e6a90f2074447834890eb213443a548583e20ae2a41d47b25460632a40c5c90cdd51fe10082cea8fb098c16d8288a8f71b042e087ca895b122c256547989e215b42a448f58bc6180a3ffc7ff11e951de3c7879328eb1b543658632a8e7103ca38c3f1086151be1cd842aa3f30fe48fc546d8b9217faa34c0b928d151ae0e9832ea8d302d401454678b4a130aa32c4990a21518e18c945d90162392103c20706cd514605e80eaa89f10142ef812d0f12066c1a5944d91222122953c67f0421080e10192a6a88b1c1c20c82cf283f01dc16953c3843e47729c3c20b254f0364166528391ca202c18d46018bca180293bc84311c949c62f080c7033549b632b81eaa4cf074c198526587e23fe292bc4f70ac54946150829d0fa602e47f7523f8916135a913c07700513b8630d8ee0a3f3172c8e9c6d90fad474636d80bd0541470e19486eca3330fcc7fc4fd5882e3f528b8c101031145be9ff8188a1db4a9c18c50e3866e42de1e8829ca15b1b045ba508591c214427fcc40b08613fd628e85ae9fe7049c1a54fdb821606327eac0db12953e262e386009e8f12b4788818c91a319e4108487790ee2342788c8c3107d3c2e32d81e69dcb20ec4174ee18c521b8a47bc40910af0e5c93b475d809e079234ec2010599150632881e6893f079c0f28617001a084a246c0c717e10d161a2848d00d601a4785448d868a3d1c0338f10868b016c02e805f216d0d063249170858701140f4414f845e45c2076c0752505018642b944500c1033e33881fa812b1df43bb82f92785018691380cf1f124944019843710ae127c34c8fdb00c219cc0a7941f01863b847728ff324ae03b403b807523f2438c0df86711ff2204440792bd25d6242c99b81f90d4207ec96f8469247e04ac1a082a70552150412887fd0e1a4744246869d24ca192437c9305089e07443ae88f7012903b69288ff324ae033c7c480331fb6053ca0f80611dc23b947fa91d10c9220647ea809701da438c7fc8811101e4af4975890b266e4cec22781cf03a216ec1f1827324ca126484291f90ce21a8496f8469068a0bd42ee84f10585421616587a901ba10549ec4ff99fb64e1a076d41f019e3e240a78fdb24a200cc7fa91d10c9220647ea80971fe6495c03080ed28a214e48fc867112674d2c2344819a6ae45c2076cff523a249447f980cf0906028c3248ff324ae033c7c480331fb6215c24f814f010a204440792eb1216073c0e8827301da04fc19d88190d4201248fc9085049643b240cc0cf1f1200cc0a78fdb010a204497592bd1fda470a076c85724ca033c7c480330c924af499d8499029e4bac0e88569037a10dc7ed8687283e030c77080ed01e21ff48428819061e473c49987be9feb033c7c48857093e09447fc4ff3819e3e240198857093e3f6c0308673283e110403c8473270e4b3c9328811257a4bac7f991d104a2513491f4ff3819e3e240199267277e49c442b849f0d2e053ca0f8649260a074487b844f1faa0c148428503012e1df402486310e9a00a42f480f10ac93f6e42b80cf1f12016c02e805f21c647e48cc925690af01840678f8924da) (ReplayFast.packedGroup 6 0x24c274c4d109d14eb603293aca79f08cc9e754058aae50129f2c0510f014f769ee867f0cf639d29eecee90d0639c29bcc17f009e044a585c6a526b918d61108e4a84ff15a406681491be103360bf85a10b56044ca1d811080ab015406687b71d0501560668e831b7605f413f8055161639f433286351b26011c0228e791c9608dc1108e771cc239fca08930329d23a3c4568e13266e01a42a184688c6b08e4120822d1c9639dc730804f1be205f4a7486349617015413f80cd1d064de46c982391616392c0278df0a6f311d47404b0b847209041168e4b1cee39849d58635828e384a0a1c17f02fa156409d4055819a3a0c13f8bf7005636ec2d685a100aa011c02280431cf2392c6f88e7f097e4c0c25188b510060744080808d161501560668e8304fe2fdc31a802b1d02364c0a180850f72015473b4bf78c7618f473c80531c95015640892eb257a00ac3cf8e8f17ee4de473c8055009e37c48e78e8d0e960c9c3be40558056392ca218054a6f300ac02980511c9637c40e8830506264de47464bf7a5d64af40158503089e39e40298e4b29f607423d3c1df0535050e0bf817d00be017402d8e7d1cc2384c2ac814306ca0d6c74787a71ced18d613f802b019a3a0c6dd80ab02fa18d432a86570ca639e47258e8d27ca53cc6c9805527ba140c22788b5102e200c9a88e77010a017402d8bf6a7bb392c9ee88552887510c0e853dd91664f72a79ce8d1c9639e41e485a107a616ac0218df10a6a0cdc287831301122fe29f2ce4b1d1a08dc11c82211cee364c730941129ed09fe13f8e80a78b086412082391cee4ec4725538382fe0604317938284ff03347418d7d1b7602ac1ea817f02e60f240c08e7f278a00a40e081c30c3e18b414d8e4b1cc200dc31e866704424f94a79868b122a244c48c92eb12164ea40e781d104fe09d423d846d1b2639f497f9193255953ee29385251be20c4c74654f78f363a3aa79c0ab019a3a0c0c0817f278a00a430f862d07920f540e0829b038639843338e4b04424f9473f8e830e32070472581c31cc208846dd80371afa05cc23d8d9300ba021407280c328b14f9673f8dbb0b5a168473c84bf0a3e1c3c37353c59cfe03347418dbb0b5a16840be843f1cf212fc251896f13461cbc98188b111ae128c71481d5835a13b2066cdbb0b5a05fc2d0818103aa0334014843f1cf239fc25f84a3278a3a0423f80eaa78b15a473f85a70b4217f42f98a9a819b033474083c907aa070414d862d0156192c2d685a7079e168423c84bf0dce305e39c87e4819b36ec0e08e4b006e0f241ea829b0c5a070c055864b182e086434c86e726664f9423e8e7d1b26017c06693c4982f305c6c994f308ee39f2a79cc171b2636ec0e08e4b006e0334456847d1cf24f769828e7e819b070c730806b0ce20704725817f02fa242c99b80cd27ba11a47098e8f0a72050c1af833b1cee08743504c179b7607047258037038639841e483d50536020c10f805d137a254c05689cd01ca4ccc23794f31cf9184e0bf81810c2507560ea821901561f6ea2d94e08897192c225945b1d11112e26587db0f4907560ea8e8129ee39e46dd844b1b2639fc60b92d982ba37c260bc02b02fa013c7259305116a205c042816702a6017473b8bf79c264b64730444ba9ee39e40ea8e81008637c428485ab0b4214bc6dd8e7f2666128c0448c1683ab53dc0558dbb07aa0f240ea8043009e364c14d844b29fa3a22225c64b0b5a168439c86a5097e1b9a0ead4f71cf200ac055864b1b7637c4a7d87390d4a11cc23f8e7d1cfe4ccc6c9805500be128c373808503be07544088bf716164af4085844aa9f736ec74494fb008a364ca7ece7f25fe11cc73e54fba9ee11fc02a54f788f253daa7cc17f02fa04eaa7bc0511be2011c6c9815d1d01538ea718854815702aca7ac08b01d553ce33891c8a9e3017c3938637047e19942aa54ef810603aaa76d2e1267553ae0c0817d05960372497c4a7125d21ee975887aa9d30d6c9d254e782fe05f40ad81471c9a383c1ad8138a9cb46dc04252ed81ba4bb248fc67904251b16362891f29c722cc99d40ab815653862d383cf0fc9537ea6f82b1055a39c2a6fc5ad0b4e16842d58dd5055e4bb2a68c18102fa0372055c3c907aa0a842d685a101563a146dd94d10986392c14094cd094a39faa68cdbb1d0a0f241ea82a102fe06040e092f11b0600a473c82190882129c32080391cfa4cec04788b51b26205ca6854d39cca0ab46ec4d8382fe0604a694253843236e410d82271b6e466c6e340ab84a60f241ea82a10b5a05fc2d08181015609ec13e8db703824bc401484c5088218740f48d831b861cb454f94dd811e536e34c8484a39306040be80dd054e4722055c25307920f5415085ad0b4202ac2628d832999534e0f481c10c3a00a2a66c17f030227cc4fa80289b07360c25284a11b7d360e6e184a71d451ad60bf81810d6a00a404789be8d6b023c4de40ab84a60f241ea82a11b0616b40bf85a1030210fc978802913ee130c4f994d9137a4f9404789bd12ae18b4313863102fe0604a668a050d6a13746e18d9f000e3acc05594d2a9b3535423e94d7a9ae086c1188d8ea9af39241128d8ca9ab535411982271c91535672c821b1cd9094e1e483d50542360c0bf81811b9239bc12980290382396c13c821b137a27dc1e483d50542))) (q (ReplayFast.packedGroup 6 0x360c32b804503d6184c0149415088223dc0048e41094620846e58db49c8311040be8bed1c5e372e4ba8db9935206ac5364009888216b42d084bf02fa273c4b789a314ce06ac17480089b0703ac129895d0b5a16840e18c33097e02ac1ea83c90536022c50e4bed9d3e132c7574a1d82fe0604014861d0c561d0c373499984e2278c4cc8dae93c701146c14999838630cc5f6817f0b4e16ac0c0899913c6110434280290086287413c8e59262e3974330851f047a393482191bb259e11d42b24a1d9b6e371c6e58db104661ccc33093b30a1211d46e2499998662fb40bf818108be26646db8dc7104208cc4e98a1c933309e42518e591cba4104a83495d8b5a16840758253038630cc25f805501561ac4126950d133225726d7cdc304f2001a5f6d5291b7d26660bf85a70b4206040be808b08fe00a42ff899914360fa417189d3139e26544ee81ad2971257612980eb049a06040be85ad0b4e16840e18c33097e05fc5f6808b08fe00a42ff89d3139e25544ca895d13b92fb612980eb0b5a16840e18c33097e01540bf85a7030211dc045847f005217fca86899914360ba40da80099c6a36d47198e411c5e132c2518008943726640be8a67134229b453e895d835a25724ccc17d12de25444c2897512d606cc4aec4db1c691ad608393428a1738941178e2a84a71ad48d7825307920f54285829b01d601544cc84711c66278c4ae499980aa03ac4cc850b07920f5414d825327c653542d685a1097e3b3450d952b1b69286e0bf8181011600a40478a1782fa54424f1c5ad0b4e16842d58dc104f24f9a4aed52318651ad61e483d50a160a6c4cc80eb00aa02ac1e782cd14362574a6f874729aa278c13c8a17279e215445986b52606534a35ac0470d69285e6ef82ad1cd9278e72482ad1ba51d1e352874692bb015450d83cf07aa0b3412983c90a160a6c0758bed13c6257413c80ad1ca2285c238933297db03ac5f68c3382fe060421f804700512fb64cc825301d616b40bf85a1030212fc7668a1d811600a250dc3cf07aa0b34129850b01d601546e08db91b5e36dc10d82ad088205fc0c0808b0052023c4e042538a162664075805507aa05fc1e7818104a628741668c331b7236bc6db821b099a0ab45f68a1b299b02240144c33879e0f5450e82cd0b5a094c1e4850b05362664075805501561684a9684bf1866128c045817f030200a4a66952f151554b61e783d5059a05fc0c080470c2600a4316952d29be4ff4a6a808f137a2744a97c279099a374aa96c08f29b22702619ce4f1bb2399413c84cd055a30ca50ec25307920f54285829b133203ac02a80ab143a46bc9f1952b811653540bf8181005254ac13c86b4aa5753540be808f1c4a54464a981a913254f8e05583c907aa142c14d80eb27d611f499951af87aa0f3ca884a1d9b7236dc10d91af2666287423e8dc6943b086c338806b030205f450e9446a35f46bc6df847d08f6371c3db8dc4a35f19c4035818102fa24dc6e593eb1b8e1ccc9b08a1d9226242c9f181fa84a70f241ea850b0536266402a80ab0b5a169c1e785a1087e005430e862b097e1b9c3878a1d1b7e36e46db825300d619c401f89371b964fac6e39361122a244c95e92eb12164cdc99788e303f64b7c16c84db0862180c53e4a1d943a0f241ea850b053602ac2d685a1087e12fc00a899901d601541e794d1059e4faca6a86b5235e54a613c8e4ea35f128c04789ce943b18ac1e483d50a160a6c055861d0b5a168421f84bf0dce1c3c4cc8055079e0b34a948a1d29be4faca6a952b1cda46bc732552b8ce20ab46ec8ddf044e147a50eca19143a128c2668dd8aa5336e46d78b05899a0ab450e450b933206040bf92f10b5a168425f81c101d601140148055015605f42858db91b6a023ca94847f1b8e089c58255299b6a169c2d0817d1b8a17fc2fa8de7930a06a44d9450b830205fc0e0804500524bc432b8de71cca01142d085ab1c5e54a421a824f1d6207ac1928dfb0a6a060c4aa897b044e142c754847f1d4d54a671783c9079e05f42158e912a4f10844d09525835225aa6f3c5a10b5605f4251896f1346023c4e781a91c4e089c1118e3d1c5611fca19852f1c72379c2848a909d9b11040be8dc11d3e128c4b789a3035238ca4ccce691b8603ac02a817f0b4216ac0c08999044e086c1118ec7000e3a540e092f1008a50cc21a80291d4637fc76685350a1e25ec0c18e34933303ac0bf818102fa38d44cc81c1008a00a40478b0592aa06a44ca49999b8603ac02a83d502fe0f240c0817d0536001c13c8b052a4600a44cc81a912b5548e0be89970352255aa90c17f030226f44df8028960b010c0448dff03062c12410d5211b8102be1238522801300e427387a511aa002441080aeaa43132c6e552ed8b5a0f542d383cf0b4216ac0c0817d059e4bb2a8fc5a7079e305aa8ec6790d35541e39084cb09cd4ace9599506aa37092ca2d55199c02059c6fb551782ba11cc73552b3a5664c12a8ac22500ba50b4475551384763a62a88c2cf29a1543e01680331b7d542e33c950aaa1b0f241e78430aa17092c34d5509806200b46db550784620d02a82c90b11fe377aa81d4b50fa9183602f934b0c19540629287ab1b5553fe76a846b1d4d394e24b8e52a9f7050c70a54f786b60982a79ce9f276a393aa21c6290dd54ed602f93b4a877) (q (ReplayFast.packedGroup 6 0x20962a18c9e867b535419e463588fa536419ece830c6a39820fbc2190cae07dc0f442498cf61c320fbc2970253021c00440ab9cd605246f7408181023b22005c00b101d029e292877c810302ac6f082491d7a13340fb80a71b9204a4026843f0102396c0bf81811d0a021c23e808f00523b5c11989d0849304a423881f7815603a2095c17f0302070c03f8028825302042d085ad097a02ac0538dc901d20f541e4818100820a7406040c98c9200fc057d357039d02ae7428081014e37242d683d502fe0f242d08181053a02ac06f8da7015e01e406480c1005212f40e18e6f00ba020472d82310062021423793a91dae2464a2340c9814e372406f8da71c7e01240aa8e04815f020472d80a71b920f541e4829d01be369c1188031015605fc0c08ebd015e017c0428e6f101e070c03b93370052013402484851c0a056c74d86a30496387c29191bb11f64032057c0a71b920f5404083c9053a037c6d38e5b006216b42d08181043601ac33891c9010a003440793a90182242c99b8919097a24c4a238ed6815716840c0801529760302040c0a71b9205fc0c081c1009602ac737808125e200a475684411d7a01ac3388e85015e037c6d38033044a4722057c0a71b920604025817f01023a140e0802908823af40558e6f07aa0f3c6f082cd160902060408e1f01923a12040c0af0156047409480811bc104a60368da7029638fa064c0af1d7a02ac737807500de37846d3822521dd02060618087010102be02b80ab1cde029c6e4804b0b5a16840c0807300f201f46d38de11c3e02bc75684bd006603041388e85055a08947f480851dae203c40986510cee242c43e81f705da0cf43878e9b04a21a6a057c07d1c3e01cc6d3846d02a63b4a055c0ab00ee01c407440ab814e372402581c102fe06049788029088202ac0578245048e1212057c18102fe07040538dc9009600a4220817d1d7a378426689a912ea187430981eb282a38fc0d588f714d902ae0538dc90302012c0bf92f1038200a42208ebd0c3a184c0be80df1c7e12140579425048e3b7ca0a84cb12ea23dc6dc40a7814603246f089710252369c05382251d09029e41281291b4e03246f080a315163b5c055802d00ba02144079337121620440df85ad0b42028c261817d00f201d475e8e1f049210e433886a108d20944096812b16fa2bb405387fc951704a46d3802d00ba021440793371216204495e8825019237840bf81810cce4c0c0fe8ead25e201e403a8ebd1c3e27de0938468904b04a46d3802d019235fc0b98e5b104a3b5c11c863d13ee39bc02e9165010a515ca2c49f7819237840518077015520960648de1014620944b8ce6f00ee0022412ce5b104a3ab40948da7043e04a46d3805d005a03246f08085101e242c99b893182fa11bc23c8ebd1da619c435092bb08d207ec19d8e1f0a720a9c49848258252369c01692b31d09184610f8084825303246f080a31c9903260bf81810192369c3088e6f0252133475e844100e611dc76b808b0052070472d808f0442285c71f41298192369c04380c91b4e16b42d080a3098605fc0c088251d5a128c5458128904b028c1ea817f0792060461992f112e22a2c15180ad13ed18460648da7014601c40554129951a2d5c0148e3f0086060c70240c98106030c05180e2801706fc412890b03f607dc06486110252002a766c21f0cce4b2274ac1b503522ed2726c06d0155390603c94d09bff003406e4dcba81a4cea19cc22d0671371e03b80dc9b7f05f46088b1103562dfa557ce7f1d9623ac7344a699cfe132c73e49a5934a29a40d98aae9b6f05fc0c0808b005205f46d7cdaf12ce06ec4c04daf836a286e0d4899c92bb01fc7fd48799c5238f41138e26893b1274730823f1cd91276112822d1d05094e26d84d68493387c0a88e9a829f007400d86a5001a0f242d086e52a0607b2046c2af10f223aa02ac49d113d002607580ab04a6002404680551d8e0934a2d405581d6094c0e18c33011a01540bf81810d0e053c12480450052257411e8e95237610d49b58ece92bb11040bf817d12aa2654240895d13aa160409d89d9024638624aec50302064de46ff4249811a01540a780eb07aa0f2414d8daf000e08cc0459520829f03ac12981c318660234751863b1b8602ac00486a50b5a168425f805507aa05fc1e48181043209241228e950536001c0a792eb122a022401484410c3a3acc37386650e1e4d82046c0eb04a6070c619805502fe0604046895d043209341228a1b0882533250dca1b1d5239646c1c4a3007209e43248a1da9c6073a50dc5ad0b4e16842d5873314364c0c28f88b50cca200c9e793e694373a7c727866513334f3c31e919492bb094c4ae8008811b094c004808d12bb148c0734821883a0ea2046c0eb04a6070c6198dbf00aa08641268249048a371c6de8db7011a00fc31d817f030200a42208dc10cca469448a92bd25d6113c0e891bf0a060c1408c8db0801316b407582530b42070c61984bf12ba00241e483d5048a0a6c0558089143900264ae80091d8e03ac12981c31866370c02a89990b5a168425f83d502fe0f240c0817d1c6a022c3098029282a1874410895512b6254411e829b035e3a540f5839712d5208671a817f0b4e060c6ff811302221dec47b81b51435002602a80eb04a625744cc81c3186602ac0bf818102fa) (ReplayFast.packedGroup 6 0x264c399932f1162389c46b81d496af06f4220812b09d253bc041849d010205fc0c080c104e20a5c12d8b5711c621549d4808500ae01740148a171c4d2d5e040818101820a5c220812b093a392c724873300ba199c042880f2752242c48c890912824d845f644e9837a1104a778083010206040158033006200bc09584e90caa12ec22e80c108da0a5c72b8b571bd52fb66e982a71c8113a67278dfb0cae142c14b81ed064a097a0ded4ef0106020427486a517ee06f40158033006200bc5f6818101820a5c7278deb0caa11742938486834b38640608297034906f66fe8d7b0146127404081811d66017c0428811257a4bac70f80c104e20a5c47181bd1c35387e24b932f1c3137f66bd849d1bfa2044042805f00ba016402d8ddb1cce385c3d48e3306b638160b08e929bfb4bac6c08083093a02042d685a70b4216ac0c086550976117406084870a4a09c414b88e327ce397c02f86650c7202148db91a49b03020c2424d7b81021a9405c80bb0096012402680a3093a05f46bd8811010a017c02e805b1bfa399c70b815b29d23a4a6bdc49d01024bac6bd8dfb29e6393c387863d03a21b9c18986531d6135ee97592bd093a18ec22781bd1bfa39443fcc10703a106f631d8437093a05cc02f8665010a4d3440793a9266e24642348e210f861f146bd81bd0ff12fde24e8081030239f402f86651afe021440893a9257a4bac48c8d811bc203045fb868b0e1e09fa6f0c49709764cbc73c4d81893a0204138829711c6392a6bfc1811bc1246e471933908cd13a6a77849d02fe05f448d81c31afe13a46c08ebf0cc21c6c702846b0c76245448c92bd2752113c042850300ae016c70b813906b63a4c0ad93df1bf9381624e808102fe060474f843f009a00a46e7805725913606051849d010205cc0c0805f0cca4d340428811101e4ea495e92eb266e24642348e1f1b02388c7108eaf1c0a12ec4718e2b84e20302710c5dd0cca18ec8d28e212675388e6c085dd0cca028c24e8173009a012c7578e5d0c764d648d28e21891646ca70fc49d01021c6c265846b276a386c026804b29e5386e70c818101820a5c0034e1989763a8a274c1c3093a02040bf8181000200ac0018033006200bc702871b1b9e13a46e98077005210fca798dfb052e529c75886391dc63a8a6e7c5ad0b4e16842d5818127ce373c74f4e0583023abc6e78e5c9ba706046ec8dcf1ba535fe48d94ef093a02040c08e7d1d1219946e18d7f1bc300ac6f04dc39cfa070c03b8db902fe06040158033005210fc73c491ba9de127404081811b860174333891b1cfa3a244888dd71b9229a49a68de1806600c473c8e4b1b9f12ec14b80c09b930174006802b2391246e6e1805d29de028c24e8173123636046e4800d0056012c0428e5d056a4bb26e4c91b1d7e020c24e808103023b2c39993b51cba0a5c0608bed8976121248dc66700ba12740408181055e1c6c475891b011a217442f860b0c7609c449193a90df6021401580c109762fb47514dc3a9de020c24e80811cc2399c738805f0e364ed472486570a160a5c025825f03da0c9c7398e690c723b8a6dcca69269936de70988fb1d1d36d608d85a7079e1f8a6d9c11b0dc5369ea148eda9aff39f46eb8e831d12198464fc4d126992c167368e7108d63992049c07901c9002e6ee8e191b8639a4582802d01260ab40054b05a3262c1264ece69055a377224ec081043232746d9849d1b6a142c004807f104b086464e8db31b6a142c0048c9f093a01dc03d83d50b4e0f3c2d58d7f047e3ae470e8ddf1b6e369c61982d31db2159c76e82b1104936de75c84cd1d8d35fe64e8db3093a08646da850b001201ec6bf4db59b6a3a0c11c8e4a9b6b08fc1188e589b673274055821901d6364c6d2850b046636326d3cc9d0432127433f8c9f281635fc11f82311c3a396432b850b001200340f58325028e380a6bfcc9d0432384c74182391c96195c2858009001a4f140a38df0993f327c120823f1ced327ea898e828a17012c2854c9d84321f6a619c3d5079e4fbca0f91ba96fb535c7308e4b043e364a5abc52b0f62397a071c04901c52c166da814b1b652a2e036833c8157021c055450b8cae0a5c0f440ab8a160f3c05583c90856169c2d089e38c0636dc498c93112e306c40d78a7c926305f44d08951037226ca285c9311c4e01c405582191c5200244b8850a926302ac71582231c5106460c88e56867b037c00440ab84320f541e785a10b5602ac19e806d00e201cc03782cd1c22384c6e78e17044e086c1568e1d1c1e516ca1984351c4211f46f28e230a6a134470a850f19390cf6055821902fe05f400480410c2625c419e847d08fe03344f1813b02720d7c49849e39c16386c0ac8de4867b086419e940b1c1e384c1198e1c92e30a5c4f149318b4e16ac23b847f0ac102ae0558635801a0104004427f8792168437486e70ca61f520fbc17f030218ac316802883233b441108e6a8157021c31a81f7023a169c2d5800901be064419e847708fe158c06680ab0196086c13f8e808323184c08e821907aa05fc2d383cf0b5606040e191bb042600a416984410ace032c0c8823328b624c20c8c5a7023a16ac2b3817d1cfe375c73e8e8f032238a2498c5a7023a16ac2b3817d1d8e3ae46ef8e3d1dba064626681908c6b07dc4988c33038618d2498c0710c69))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c6eb48db9d1e19b40bf817d1cc2183c70994f90a7211a409c88bf06764fe435047db9d1e19b402f8085269a203c26693371bae01d46db444b828606f423c8e79006639fc04080cd1cfa017c325849d0b5a0f541e485a1001236ec25f801d00360214a7e84a31022203c74492bd12161a9433993eb267618cc225829b0c8a09441238e8d1cee39843a5833f1d1d06f673f8081019a39f40a18083093a3a0424181bd001236ec00d802d25fe18347448e8f0d4a19cc47e87ad1d1906f621f8081017e033473e805f0286192c041849d030235fc25d80c104e20a5c72580850c1a20444078e8f25d64cdc33a81cf0c12191c95d934d08d23a347098a690a721d2c74492fd2a3e1a6c352935d04ad03360a188db019a01f40de40cd888202fc0958143093a05fc0c0802908de11cc06641bd82a6384a0b9c4971c5503367408e7f0382020c1e485a7079e16840668257085638a42ff85f51b7d033674080cd25b102fe0068009009205cc6f8804b1c96013473c8143093a020405f8e7d0fb606f473b917b11b711cc74047db82e602fc73e800d0012013473c804b1c9619240248df10056050c24e8e6100ba021440892bd08e650fc74044e98cee00342748008817f0034004804902e637c404081430c96127402f815b1cee06f405f8e611d1246bc4888dd6837b092c3ed4173a9c2050c0b98679001a0024274808082e706f40b9800d001202040a1864b093a02fc0068e67005639c48d78669193e37520dec173001a002404081430c9612740de80bf8d4a1ce433988db017d23ee338893a91b71a9400980150cc70f242d08db4837b07bc015800d235e06f46ed8ddd126e378a0dec05d03de0214407890b266e23ac55793531d7d05ce0068009028606f4239805d0cee012c024804d00560034040849d02e6198c6f58085019220444078271257a242c9ac88eb092e4fac703466380ba012c015849d01020214408880f257a242c4758663287e4cec72b8ed5092e032413893ea8cc7012c04086491cba13a600980150c960f242d086a50e7236d405fc6e3017e1b920b9c1731bf506f60a181bd08e6198c274815d02b63a5a274c5ab001a02042d384e88cc7050c0068009037a020402484730b4e16ac70081671bee13a612586a32a3630cc2b292cc837b050c00680090092545c6f7417382ba3a9c0a394fa828753bc24e81431d0605cc754803309d239b43318eb9037a19c402e80851b92541440741bd828613a4736805d29de3a0c0b98ea90066020c24e8081037a021472c88110cae142c14b81ed257a097c19283271c06473c76d4663828613a4736805d29de3a0c0b98ea90066127404081810cc6003403c81bd1bbe021472c8811101e0a5c95e890b0182236c24b94168cc711040a194ef02fe06043318e590382012c0144663a9de13a40a18e6d1d06127402e81731d5200cc042881125d64af432481bd089e074402481071c0513a60a194ef1d0605f4274844102560124701815b0cc63a6402d94e91c39198e0a194ef1d0605cc75484e9088204ac0258e590c9201247018033093a020404280c9102209c495e92eb2676113c8e781d1092e140c76d83050ca61df431486e700fe020c15a874289d305cc6c041d5899a4d320dec1731d521924019849d03020214064881104e2069695e90b1018105ce24e808102fe060421f8655009a12ec22e80c104e20a5c72c803102e639b40e1812b00523ae402b807700f602146ef8e1d1022203c9759337039e4cb447d86471db23b749ee8da682e700c4041805d010a204440792eb1216073c304864711fe07ec76d8ddf054e14947208486828753bc0418081030205cc0a1802b006600c40d2414382e606f4a77814303aa13a4220812b009a3a8a0eac49d00ae01fc0ea414382e606f424e81430cc6015c0eac0791cfe07547344663828605cc274ce6900ba39fc24e866723920756a1c8ddc828712740de8441025653bc024804b0c76050c03f81730106075415ad4eb01d1075673f846b1d9505ce0de94ef093a13a40ea800d009a01240258173056a1ccc48494eb128218ec0a1846b26c23974703866302b63ba474e835d26ea0a9c58288b1116a21f440182ef03a210749734b0588d6473c8d38ee7280a53fa0a1c00d02fa245448c92bd25d64ea4227808500b62c146f294e902865462582c7f929cd25060be8e4f1bf618f475786610d16245497591bf028e3a44a748e149213020c07442b583aa53bc0248df102aa38a20b9d4ef03aa012400684e9037a12740b9808500ba016c6f78e11028605747354173a9de07540258049009a004c27481bd014612749d4891912120ad402e8172856b4ea448c8811257a110424e80811cc239945828def0e661a9433e91cf26c239cc33186531cea1d2c31941738c7a127440892eb03a2238c1f193a91232203c4858173288e3b344a08d7d0e32098c15a92ac9213393c7258e490c761ccc333868a83ab13a40de844129de1274040817f030204ac5ab8497097607545f680851022203c95e890b1bc24cbc7278e650382242401480791ba52fb60bf818100ae017401481c11c910756a7784e916ae020425d8497037a11040958083093a072412d8bed03aa02125f6c0810976125c24e881127524af448c8de1265e511c73241d582fe06040be805700ba00a47308e6512a6) (ReplayFast.packedGroup 6 0x36642398da51b26367c3998d8f0cce3fa49b08d85122601e448581290cfa390496782a70ab207ec0338d88825301e48d740cd80d623ea049d1cf062645da046c00b012602346d280eb0102121432a804d0976540422e4093819a023424e847b0252024c75c8e7d1cce3a7c75980df1fd2376a049c49d07aa05fc1e781810082023c06f8087059a024c0b9814f13a2274c0144173993a39fa0a7c3c90b4e0f3c2d084cd1ba210c44f140cd893a05fc0c0817d038603340388009008200a4047833d12aa26544e981a9023338d471984cd1ba10336046800b01d636946cd866503861274040817f030212146cf843f0caa013425d802908ba030402b80770a4e09c414b8d851b0e3634266803b1235023604085a7079e305c005847f08f236646cd8d930102192c24e80cd1b1e0234352867302321a6c1288d8d007e050c42888ad017e394c9ac41438ce201ac485936503f5046633980810d4a002c23f84791b32367c6c980eb0c9612740bf83c9079e06040be8d97028604640e082970096053c0148d8b0856549a0a1c0eb0c961a6c12b81c1052e012c0f686e5028652d2066c00b08fe11e46cc8d9f01d60204325849d0cc6542c066811929c21d2c352935d0287365c6c983c9079e10b439a8423150504666cb8d8d007e19240bf83c907a60cc46d5935110aa22cc22791cf0a06506c6c340cd8102192ca85847f001636b43d18d96817f00fc32481ce812705fc0c089c1138600a2046cd9b1b3e36a449b8d8e8017046406680bf02861274040817f079206040be800b011a3acc04981c30cc6394401881bd1d7e1c840fb8e9f02e6015c02c805b0052376c70b80dd0d4638cc9b38e9308422a0c34c89ca83ef070c24e808102fe060421f84bb0052030402b807704e202146ed881305624ef20dec08d023202040a1800b0126198c7288679038602fc325849d0d4a1ce40de8e9f087e12ec319844b0dc506f60b9805b1c2e1a8c7028e328127033408c808d1d66002c05f80810286192c24e83c9079e0604733805d012607040e4850b052e373c12880c100663a4c24b80851022203c95e890b267623ac19f86451d7e3b1476086a50e7219cc3a58735084618cc2168a828127023408c8e6700ba002c05f849d1ca205cc0498e9e82e700c40428811257a0604064817326b1024e719814308f2058c75a408d8016033405f8143093a1104095846f037a02340fb80931c5e11cc0b18ea681271104095818102fe00a40e080930b4e16840be8033010a204440992bd10fa472472084730c120a9c2ff933b092e030413880c905d60bb40038e25083a13744d24093812639920fbc05d1c4e11cc0b18e6a811b110405f812b011a017402c8dd4811b0f3c22080bf02560f5416680cd030205fc0de8029038207dc0058143010211bc33b849d27fa0232049c1811c92024c0b980c8837b002c0a1808108de110405f812b019a12741ea83cf0302015c03e8079059a06f4a6f808d0a160a5c12880c1092e139c01980851022203c95e890b12424cec557860903f63754738860b0e6a133c37d44e79c2a054474841bd8cee4eea046c1bd011a3a8c5578033285906f60c08e5d1d5e00c4064808504e2204406092bd26e102360c08721011a09c40608497012623ac42e885f11ae4ea42738085099e00cc6ec40939c92399401892e126b102360468e4901923992005c0830012024c24e80bf019a0464004800b0c26015c00d801d0102050c32580831b8200b4042880f1216039403b8e6711d63afc35287390ce606f2005c057003a3acc095807d00f2002a309d333092e002402b8119019a050c24e846f08f2370475a802d010a204c46b8735286d046605f814302fe184c016802f0fb6543ca848db108f250cc6e28dbd11fe046419688da91ff050c3ed8613005a00bc6d8950f08f23714a8494331b7a14ac46dc7b51b991f6e0a18613006200cc3ed8e4f08f2236c72b41bd837a1b8a46dc1631c491f6e0408143017e184c01981810a160a5c12880c109763a440b08e2e8c27184ca704663848e142a309d4ef0102050c32586a50e72184c37180bd0dc9184e0a1867301021ce435294ef00be12740428811101e204c95e890b10fa1c3415380cf12120a9c04080bf019a050c24e82cb1c4e526c3098271084e0baa309ce270c961a94339844b0c2605fc1e781810182125c25d8e6526b23924a2d81c103da00a493c89308c2700749b1444b8ce61a9431786310cc506f63528662819b39fc05f80cd1cfa050c24e81bd08f239e4019844b0cea1f6c309444b8896050c0de84791cf200cc0668e7d093a236c488893b1bae01dc730867111fe006c00e80810c9612741e485a10d4a1ce4319811b0e961b8c3728e8d092e09c414b8645143a392a49dc01b003a00cc73f8081019a39f402f81430c9612741e485a1099a02149a688110c1219a495e933b1d12125c35287391b6524460a181bd11b611e473c80331cfe020405f80cd1cfa017c24e83d502fe0f3c0c0938303ee0214407890b266e24ac73081c3005224446eb932d099a3a244e984650e721c3429c869d0f2d244624e80cd1cfa53ac74486691b85236e0a181bd08f239e401980cd1cfa1274747866d11b623fe6dc8e8891b712740668e7d00be02040de8e7f028611e473c80330fb6236c747866d0d4a1ce49a684cd0e1a)) (q (ReplayFast.packedGroup 6 0x16fc75f4ec18942246a75fc1030af6146a75ec5cd09793ae62f58137034d3ad637888749d671e24278856d025a1522758ce01050508de11b91dc9cef210c73b473b8ca6193439d4e3f8dfe38fa757c5ed252539b63398e6c9d5b1e2427885f58bbe17d2753cee502e13a5e2df8ea69ceb39d48c493c31eb139d674b822d047245aa6f0cde11ce93aa62df83df1d4f040c0c44ea380da01c41664e9f87a20c7c14e4e9d851e0cc274dd3f1264a17b433d8e349d330e4c73ac39518210c761fa831d1ce93a5e79b82211e813a4e081928e9cb30fd40ef8e589d23005401381129d1f0fd43b886df0fa53a2611d823f044a4792742c2231e8939f673e88489d070fb49434e7f89e217d21b3c2f906cd39f6418816e9cf31c0c9924e7792921f2a73ac28f07ad39ce0d18075250139c615791669cdf01bc09c4e6d8cea1f9a735c1f107024752734c3d10535399e3bb83369cc3040c7304e658d364cfc33a87e09cc349dc9474e5d911a20e272dc06f027d3966020829a9caf237c4174e5380e25052103c133040d36fe20c8dbe9ca304dc1b54e4f82420d2a726c11d034506863f68cb2826b04d40d0490f8bda106c4874e239c46344a725c3d1066d39263ca87e69c83028c0c24e3f8d924bba6dfc70b0e1236fa71ec6db053d38ce3f68e329c6b4a4c08d4e338fe635e2715d1d511a2480a713c6d72619388e61781f1196538860e38dc09c3f099420c8707069e36b434192a49c3b129c9144e1ba54610aa70cc59b28cd385e13483d69c2b1e0c9f84e118836030ca174e0782fe0bec9444e05a35a34d2701d001292e4752144c2891c03219c41f4dfda40a1f249034dfb8ba616ba6f7c777066537963bb83349bc7178498e4de187220df46034ddf88a213026eec3ff08022e5a487c90f00ee50ba6edc8a524f64a2c6b14dd98c2e46e26ebc33306624de41eb4dd5824e05aa6e9c0a3085503461e883c707aa03426e8c3d1078e0cc26e7c1a3252a04fa6e6cd0d02462eb26e4c2fd0ea537161988333009e07a256dcadb15be18ca6e1c5c10b8a2d626e0c2fb005136fe1fa9289253e0bf43194875a516101c43a4bed8f262fb26decd85001a011c96784869b5b0b3c6d682d29b77123c248826e9b7312149f684869b6f10643c9878f01a136d6026848881a34a7c06883d69b6710041fe8bac9b63012c8cd4da387fe368a6d6c077282936ae38393249b531a643a24da7874e36960e9825a9b470ff46414d9b85fa0f5a6ccc61b0c2e1e5a6cbc3d7253e09a43194c9f87ea327a6c9c1e1053d363e93e84289b1b013422e4d8b803e04fa6c4c74f0c65361e3f48d3a906f20dc4784d8589124ebc2404d8180e2083a6bfc09d04dd35f69f88249264935ee0ef829e993f0a7464ec31d07ad30ce3778c178bda106c3f34bf78e1618ca5f6c78f0c652d5e0908192960b1c249774aaf88260f5a545c45124e529a609685df032d28760ed826091471bbc15d475b88a214ca37cc75b0df121a64518868942f072413049e383a609824e9c26505391c0638087050c65206611888188933163424c49d187d252e24e1c23328ad018e1138062938319948d244e98bae13a2049c64701251ad61f386b4935f06dca6041958bbe06524d2c3e522e126561fa9266928301248da493b84724ed23fbc03726090d4e01e90f682f303dc1a940ef82f203ba3a4c7c30e9105ee0bd87f692630fa433e442b87da10aa48dc03f26b1033e03580ce83cf196c0f3491187e610ba47fc03d239d23ee1f5947a8c03172c30048278096209a46dc227271d2186206894a8df7134438a866905621a7c37d433f8cae0cfa0b9c65902e504ae220812a90bb014c84f47db87e6472a34ec0532615081620c870b040a4a9233ec5c3299d198e2e19299299d18d62de810307da0622309c2012709183e2f2939c8c1710141c181210326212c424887311224a122fad311032d16ae1e683c3053914262ef8123032d13a62b5928c89cf104434e44b787a20f140e9829c89630b3c1698097244d112e1fa90b7066110ae2e2818a884301dc9ba43d38dc24c321a7c4190e0e1f821a6c41b033d0cfe025829703d90cf625884b70b5d0bb63298b0a85d70d3c1da834c856b4c6c0d1427f80924fd4a0d41f78cae0a540f441bda57a4bac7f6417380a221820a7c03f0c92113a08cc6532805024e18981d0811b01d406e400b812603a40058093023201e46cd808d1b4601d46c480771b1e19c42d385ab0ac6015c6c9849d1b3e24dc95d860f1b5222fc6d693f90cf61a8419d92e90f5a36aa08cc08d0016024c6d180eb0102169c2d08d9f1b1617fc2fa814f0906122408c80930016362c24e83c9079e10c46df4119888205f46d185f502fe060434c81191b32368c6c980eb0b4216ac02484e91b0e14bc6d485090e4235b20a7c17f030205f421f804d023300a44c081a9135d024e545808d093a169c2d080870bfe18d40bf818102fa023c0498029088225544ca89dd035a04644e94093879e070ca6189c1142e389c6e882ad1c5102360498475011904a60908e0a81270204005849d011a11b46cc84731b4a18ec2208129025600ac07580491b0e012c6c680931b56194c03f81c31b26367c399817f28d202ec0a78da90cc211ac9d989150a064bac0e883050efa18a43a1827e829f002c046849d025201fc15a412988da) (q (ReplayFast.packedGroup 6 0x1ac41e482a09fe700c400344b19fe612c2354c0750d51198e1f4866288af115c7fa8028a9c708cc10d91eca9bf06c40db8950a9af06c40db8aeca9ab030400f8112a9a70fa40c549718bde25c2a4bc3e9292d005e00b800d018146160e19184988f24c462354d19eae087c8ec497192e226840dc8950a3c325ec3af89909d0b3a148f082251ec13a1611d8e84a3af3d4c8eb822923f5533e32c845ca99b149419954c7880214226c6c4bb1b19530e1fb87d8a9830f2c1e18330a97303d408954a7843608c47a4546f838251baa4bc3ed18b1508e8b9825e9feb13eca114e899e3e446c11690fc955f0bf47fa466b82fa2aba115ce8904550abe157866aa8f70f7c0c5546f838a0a72a33c6b1001548269049214a8bf09ec13c8fcca783194c9e086ea8cd719ac44c54598b6e16cc69950e18f124382a2bc10302d53a7e1fa8e9e9ecf0fa417186629e970fdca5a87d89d133a247a58227047a3d0a7a5ce891e96088c7b354438c36510a15ac68326e60ad2a14c1c12851513605d8028a8470beca1154478c3e18b437542c38cae0b0aa20c775066150fe2db85b90b6a2d727fac76d09f114862908ff4a8730cd419983f503d13b2e3b68eca9b2f0fd46cb543793da0b5c5084e1d9c3a48daa17c08f01d150a60e18256a84b0304075541f880e321a871c3f521c5506e0d881bb036e2bd26c6c6551b192e1617d833696ef2ddc5c24c9d908a065a190c3211939505e17c9440a817366496054058cc21a2a8eec3d1078e0cda115c22b23aa47741208f40845750147ac822b1ea1501611682292405500e2b885771a5948267d884a724114ff62db85b51a414fd693d931c9b834a7c6e083d68c47188c30b8776970b2dec5ca82d717112dde5c28b7905b22dda5c2c2dd05c62e129f7c3330e9637be7698deea7db175c2a24d8b802e362a9f3c62f0c4a1e5a9f1d3ff14d10ace20381770565066e2ef812d03353b7620d8edc8cfb02b435e867ca7bf101c28453dd82fa0c0c0d353cb8ca61b9a9e2c1cb05ca40fa9e1c85d29124e5c26053bd83522e3a9dcc5cf26321f521d6c57b02d620b4417888d10760d2c1d68e96a6231d9498850418aea048c76c8508856749ec446821703260acc1a44dcda08237329a9c40526a54ed63869312a6d71fcc53e530ba6d64c2c675536b8ec24daa9d9c65703d90c0e18183d6a75f007c17f945e86e70dcc6038bfd06e230429cec35f07450c0e1b183029b134a4c6c485aea71f040c66e4edd82fa4a7c76e5385a30e1edc8c4430381ee0c0a9c1ccdd0ade338a181c751060546ce20291b29fb70f947ed5379839630427edc5bf1fb50c1e0ba817715fd0a0e0ba83070506063296dc07b25b54b2608092c8a6eb17ac9dc5371985a072c63550b78eba42da9b5c75f19b93c2e78594890fa505a60b48196a6cb072c873536385ea4c429b0c3db06314d6613a8314a1db43b49a142a985520d229abc107251d4d4e42488911c9d4d4613183e31039393e17a83751c9d4d0e1f387caa673220c18c430d90ca20741868284a6671fcc56d532f87f20f5a98dc1010222409a988c3e5257646fa74dc41b02fa4a7c3eb86cf1d354c2e3b28d6e9bab15d46ea5305a55e2692164c9a508060bd416451b987ca04048dc89a4a32b2d448ca810121164bc681493a50f014bb6100841125494b663b08e76a5a70dd418a43d387f20f4a966c6b10eaa1f2a964c10716c90aee1dd82f305754aee08591a6a56704540819028a55b1b5c3e8528d88724a3275cc12302d539263f98bde8ec710547244759881251ba30ac7590ec61852700c10b0f0f1d9418c430f89e2144a184c4131d710a0e18783090f0e0a0a183c3e3060d19f6a3e8e010cf94a8e442882a86170c2c141528d80d64f2c0674ed781860b3241aced710790b161eb809d858a02721b4c39b08650c1e41c883f042e219c18342bb86d207bc15d430787760c1c14143c1906a2222139c27307814a1e2f68e4ca44f195c913528585fe0f5a937c29d24cf012c914c65103d5489e02281eaa39f194414f51cb8146114435884c0862f220c18b51c9a98e10a28dfc3e50b7e042c0c44a69880a29a2852c053214946e641e8885062946d60938caaa36704b42ef834b289a065a8d7c01704dd0e16326877886e70dcc65d838519ed0dce1b983791991469e95783189cef17141f68e7708554696150829d1fdf012c7f7519ba7fe24c28cacbbb024233da8c9c3f71c4d2fde3848bf6a2ef00340895171a6523d128b2c333009e0cc287bc3f70ee6173c3ec50b78b9a13142d48534a1630e0c85848578822215a858c39319ed427e1fe8428a087249c4255041824e04845ec500d8c5218843cb500188a214d27fdc58109ee11449694ff3838a070c1674f45865e3b4c0f44ee989ee16042e684510a5904ce099812f00513b9e024804b0669361e7198d869dcb103c9e9409d813a49ba76fc57b1ad13b762e8930d0d9a3a6a76dc7891fe5375e17c84131bad228e0f788a29db3212476bc83102d53b5654b8a9b00513b4e197865b0665361e6c38d3c928b25143e542078826081a557c2f9155d3b461318eb49cff177c2b78e7e9d9f46b46b94169909220c40b447ff9b760f5a0fac69904bd07ce0fa81f30ffd3b3603a81389d9704341994ec984c60a0a763c4d70b2a1522762c7ed16e5394617c8e509d7f) (ReplayFast.packedGroup 6 0x2aa2501c5b90b6a25ba4c2d4dd0749025604a8a0314f9025604a81b5130927762df89b38eca4a3a109c3f90db21f4a04ac985012a29f46fb956107be00540138023003a084c52d8ae51daa170c0c4883b114e3bb421489b314460b74a6e89dc9ddb261404a839314f92b461fc91d29367261404a8a7d1bee55841ef8015004e008c00e821314b62b9476a85c3031220e493d94a11b5617a44d9850915a137de10983ff0802288c6d589b295cb1744a524adfa37e2b0e93b851495371d9c81c4a5b940655b2522c26310eb031c43a4a03812a2612109c213130912b626e84ac84272b7c9b580958c4a18ac109843306de2a6c5118095148a0f94ab08a0315862b941cd8a5b05ea100c18c8881111a3b6c56885e927692b96317861d0c4a18ac56d956113ba1a6c16f868920b9280e01380150221084e04a8027002a0444501843315360254522821314b60bd45724213948a5584312861d003a00541cd89dd03d6084c5618df320c6414c10d904a9be7187431787790efa37b62e786d929312b96219836f012a29141f2956115ca2b0c18c4ae5910a250c4448809140602545229561158637b4ab18e83134a2b942d894989bdb280c04a8a4507ca1ac436c8ae50b8a1f2a501c43306de2a6c5118095148a0f940ba95610c3a009c00a8a0303da098c6fb839b0222296c17a84031bda2b0c18c88811112085c404858f1be609e40c64ac3887e11143aa87610eca2b94ab98ac29bdb37b495183149bef187400a81ed1406288c5229561004e27740e582d7022240fa54dc40b012a187400a92650862280c0f683f315ca2a6c559c0db28612a6e04a8a452ac2009c00a8111147a408c813827904f64b62370c70705a5025604a88af13b902565598219004e00540898095072e296c3708a2303e2189400e94152ac24094abb8a3c8dc3009c00e840b0dc2036c0cf9427027d1b863128219003a505452d8ac30af6558401389b30272048480890132036089c112901d08fe3bb204ac39504320fbcab08625003a025452d9415209a07c49b38a22812b55846fb843f20ca0fbc30e80150c5e0be42049569012a37bc1978f45051a0a3c3708f8d20d6129c54d4ab395664cac5724ab3aac255d4741883924f60fbc9bb89b3085e2acc1cb85e1263a296aabac3ef26ee28f2ab0d561148a04044c25561aac22612ab5c5e90b0d5586ab08ee514f9558607e95612aea55aaab6d56d15c955de1d29549074d1136013801d06be1132abac43f088a1dccab9c5cf0a6955c617a83770f1246caab7d18f22fa089479f52b187e63e8a370c443087e1b8405e92b0aadb1fb453e556b8fda2b92ab4c2f9072e0ccaab3ca9b036e25baab2d525036a2682ab1ca3d036e06d4a758a7caac3040c561555f82062a424bfc97f02462542a83c1b70206541aaaec7f11505556e26d8a6caa8f25ac3028a7d0fd62a242e78a730aee29ccaa38e91252d551e30281b714f95296221843f294954960d79524953f2a7c312861d088210fcaa34de78b96110c2228de6aa8f551c2414de782fa379a54fc441087e1202503d55b153e1b04503555b8d721aec4fa5559931626463f48990a3e708cc10d91f2a84f1034a1355338c8654caaabc2791ced379e2f385ae947b537c6f3450f8a1e0c4c51e55558fd62642aa9c123201d55463af9162aa9f105c940497589ba25d2aa6c5c929754a5e08190309c970fd40e98e4b252d51ae17c83f528d55376220843f29b9552e41e88e10a25552620d93d2aa8f023c34d4ab7aa8e2a342708ab6aa8f136c26f8a9ea3af17949494e859d0a475a6dac0411b690d461ab8350961f041c0808b0e960f2fe40818b06815f017c01880ae8a7f18f4345453da12617cc848453b8a76423c29f91468a7714f429d909caa27190ca8955458c7a08cc4e055438b9654d2a89c27b045e073a095c053025650628dbc22d0cce1ccc8db51c5844a01748e29512aa83019426693a0a76313c47f8928ea5734ae42fd528d809e4ec248ec1bf25191be601994528d87247437c86c2a99b149ca665349a6921192a9fc32d067d54f619f80eaa36f1a2c8db9512aa77217c9d49512aa73506c31fc63f035e06a45a8463f977606d457f45078c7e141c2508448aa6f12843208dcb09d954d61f987d4aa6709ec0e755318f563f4a43dc23304f621ec05f552f839e21ee43d82f0aa5b19cc33f825aaa571284320846700024ceaa94c5cd281f503c29a40e38086038aa93c40107b60bd421482b31149548608188351d2d3b460638ed0aa3f179c20681a2aa37048498e83751db154660198641089d3fbe1938feeaa2f0fd49448e170e19544601695108c2300c4308551380ba54461128084aa1f22dc2a7550d8ce24d7a362c4a700721b129b8cfd50e19479e9b88ce8a33b467479e8f69043a3d328ced19d046a08a48bc519da33a087c8f3550980e2084a8bbc01922ed45be2e283ed22dd2fae35e8beaaa0f061ca82c8cf0bf549fe1f987d28aff171c2bf927eaa073a0c9ff8196aa0326949ff8508a9ff0fcc71354fd88321f82a7dc1cb000d4bbe36692eea9f31b743b787d89d6b031c75a54f380ee247a759c5df1d650a9603282a49fd3089c7f4549787be525aa63c1af298d066e202819a960b09b45824dc38b6e370a049c03b012553ae1f89376a9d31934a8549af87ca26baa73c3d50016)))) (q (q (ReplayFast.packedGroup 6 0xcd44c889d513c2276435a89c69323072499a8395084e262e8ea8221240518ae2218625012a1814315861d003a005401180c1001226fc07586eb08fe1d124bac4a31fa11096312809512ea262c212842723fd262e2f2860512a2106c9f8844d0345261606e80e892eb110c31280950e0e00540118975018247e488b87ed14520b74a6e89e092eb110c31280950e0e18142f2801d0046039c06e911708364fc421181a3089a44a224cc4f10206126444f49559b1e531a312c311088513162bc9506888b036caa74443898a02542228ab7098a025431586250c3a110c21f8955297612fc05e86e5139e256a4aac5d1130913162228955098a262c4ba896e92ab5534a4d8954898b27c42628445153e2644a4d89550e521cd488e4991936a009c00e85850b063a44563813b15a6040caa9497f82063e2a262c62b0c4a13149b8949b12fe2644a4d81a90fd226ea4bfc98b035226d24aac62b0c3a1ac437185c90dcf002c8eb44c592aa28f2222c44513d22544373897f002a110c21f8023135227d4262942b018127d62e589bf07921f5a4d4c445135127c6315862526e127a6222862b0c4a4dc44d449cb92d627c44988a668dcf25fc315861d0dca1114a4d89a8888b103c96389e9088a25fc315861d004e0054011811313ea1b944e585c901821b9c7e69079098a060caac49cb8c5617944e549f58c5618944e7d1990e191316315861d0dca179426285c90dce4532262c62b0c3a1b94221843f2526131404086e7940e2bac50586bd1549111637389cf153e11142e794672931273e4e785c713d3261404a49cf8dce18ac4e5c62525261c341e48ff88dcf179404a862b0c4a1c342cd897f0c3a1b9ca5d91990dc91b9e315861d0dce52644c2c7f10fd62baa4bfc985012a1fc44bf498592fe51cca4d898492a35494ab28950937f172c8eb49a992b602524c2c7e90fe62a224bfc97f012a18ac312870d0832258a4bfd49b15d651cc3f68a82888b110c21f8445056e1484ab9497187d209f40c5467d87d219f24aac62b0c4a25524b1c7f50fd62a0c9638aea92bf1fc404a495b8fea55724aacab30e19241e2dc850e919f3a5c0818ea68dc3106437043118fea0c42297c17d1d5d143e0db88ce8623241c2198907081e4b1c483852f081e17bc188858729ba46b48cb8430862314bc30e862f0eee241c74883110a1e2554aa489848a1f187400a843f11ee0e6c0f5857d000e491c83a850f24b12556a6f83110afa4522297c90712e2537c4bf83110c3a009c00a862f087e11144af89a9022214d42978df30ef215a40f694ff000e280c2fd8903107653744b1895b137e255449889ce92c728d44f4893112c5256e0e589af12b526a6772890692bf241c207897106221104013801d0b3616c42e794a10fc6257c47b813927ce160492b495fa9be25fc30e8027002a18bc21f81110ef214cc2b485fb1202240c93d883b1432257c98e84072516295428491ad1559257e4af89af141d25c6207862b0c3a0054011817d2a923abca758a8d08664b1c2e680c10dd603ac3a282550749241e4b889a112d60c4453689cb02fa3abcaa385690bb21fac5448ae5264a299c377848b2862030c26b8807120e06dc2fd497194b6272c4d483110bde4cac53989f50ad255ac4b849f58aee06c48a449cb8b6e16d45448ae514cd26a65178311135253744e583a9071a15f491949a98622296c517861d002a15a44b8859b29ba272c0f5800703962b444f84971831e29b42ec8311294228544b88845908a4a2a4d1c3c7085d25fe2ec85db1351233e2fd88cf135d211642285fa8623288c18289a30bde1874013801d002a18bc57289f514c246b40888a8d02761de42be8311152a25fc2c391e121bd0c461828027002a044457285ef0c3a18bc3bc8a950b0e15f4182861d0c5e1de401380150222007421f94dd03d606dc4d78101107a20c4a57907f208a020c1888170952b10fc22285cd0a692a3620a85ed03464fc41af843294c32a344d14a4f880e54024fac9a314462a345729555081e2b940db89af020220f441887eb14c20dd44fa857d02d64a1c4dd4a239346288c5728a4f0fd62982527c9a315ca296c47b8a4e9447288c4d18ae52aa9288e4d18a23151b2b9452dc7eb1511294e0939520944753fc5118a4f8fd6293a511d4ff2a9227d450cc7eb137527d60db85b90bde288a4d1c5ef0c3a005452d8a9529ba273c501956712de28644fa81e9151a294c55d8a352a92288c4d14abb86fe072c17a91b8951b25bc2f79567004e005447b8111146a04040e590229433103c546896f0bde559c2ec83f129d610b44d18abb146a26bc41c927b263a4a2c5298a19294209941a785a727112aeea7589a3081e0fc4216896f0bde559c50183971446294a54aca5b081e136c54a4a238afa288a554c10102d52a5696387eb1575296eaad8a66944702542ed812107064c74423884924f61fac3fa883b10622014480816f02d617ec07e810314b62b3453994ff1445296e221843f14b63af42e686d70db612fc5058a7d8146534a52dc083012a0cec220843f088a296c2cd85e90a6a1d5424286870f7e1e2454a84db1559296e0418441088610fc24184850b024f9c3f187df07860f3c20787390a421f4c54442538916031c1294a238bb604841c1931d109249ec418890102d617ec081955f09b6) (q (ReplayFast.packedGroup 6 0x12c27b2c1c103864cd487e821f1e3e1eb423f91189e9f07040e193350432189c30f81c50c621de434d8e1b0ec23b640e590f521ce1ce416b82cf1449386e0e181c1221a448410d90f884af0fbc30f86310382095c0478953138a277c4de87790ec24484aab90f884af0fbc1ec861f0386004c012863103823d3c12b825b07364da43bc8f650ff6386a7b2c961131a1d843f5916313025204a234e1b883a3d9470d8f8c9ecb3d945254f8d8b8a107431386310f963d943af87eb1472290429893210f2d3d96316861f038607049cc8101204e409481a805d0dca1ce438782af206d3d3e1f783d912a627144ef85c51e9e210c4a4876126853d3e4ef85c50ff6062a7a5c76113193bf6520876115c129ce2bc8a729deb08c410d8f4e82cb05940dd81b712cd05964c081b514f105060a0815902c6059477a414182823d940ab8efc828305040aa9068953705840a590ca8eff2a14515861f00260094318877f022e29bc0838a9a9e73263435d89569e1f469c7414a538ade294a566c5df02462b32523ca4b0d76291a776c7f315cd3b664f3876114113b564f3810112ad3af62f294a09d5f27143b089de9d5b277c3f689c89d231fd44ed4e898fd22822742c98d0fda259a73fca4b0eca2b2272dc75f1471388687490ff043644426fbc7f50fd62a12363c2f528911abe3638df70fca166c2d287d7078e1aba6fbc3c3079a1f5c2cf86ae9be7288c9804def8f222b4a6f3c37126c5375e26e923e9ba71c1c3f34dc18cee21fa6dfc20125ed36de1698a0f0599365e20692c69b1f15b47564c9d8f8216f444d4c3d8bce299a55bcab71071105e13692ee833f105c06d819e97ef1fd467c4bf58c9a4b025f6c40f07ad2c2e53b87e2802b034c00a4b078fd634522b2c4ff02621592575c7910f1a18ca572d51f1506218254ad28f152a14224b7c26525aa0b3494e896f05352b7e2bd83932a4114c62f2840f0fc514b629893e50a592b4e2f487de959b06bc2008ac79db2065a561cac303112aee1fb87d4956f49ec9454aad8bca172c3f18a770fc92a962df810b15bd2a7e0918e7e952b23844244a3f8d3a2174193825e926700c449949fb8cea1d4431949d793ae27ec0e58a3e952308944754a8980660174a764a83812e012400a4a778cf61f5c352811a85db0bb435287690dd529ce0db929694db13c42eb854694cf1724301492b8bb632742fd41438cf622b44859337028618a449540eda82e1e5a04dc6a70136125200ac01501d9115e00a845694c300546cb4a5b802a3d2a52ac0151c4128f600a8dc0946b00549dc4133802a04ca517c01517ed28a600a8dbe81a300540684a23802a2fb250cc01528ed285600a8db6896300542584a0f802a2c2a176c01505d9282e00a94748e0300543804a07802a52fa501c015296d27d600a94ca93e30054a5a49e9802a51a2354c0150d51278600a936c93b300549ae49d5802a4c62455c0151155046e00a811a8c6700543194029802a00a24e7c66700ba08d44e7838303f9273e31e82350062216c975838f03a1272e98f9540938f013c85541bd81e2010c0de49bf937e271c61e86b91885271e36086bb19a526fe66a8c450d7a33b23fbc7f726aa4dfa308c05d0c2125464a893bd164926ee9a888a6805b00b48e241878206061a4d4c3ed015a520a197c3d1078e0cba143c1cb050d268600a80b7289926464c8908b1e42051c8144991a6623bd40a28f0e81c7038c088498b871e0e4c5fa497b961e2c1a4b7c0150cae2c2a4b5d3ad00064d324b1c0112745257e744895b1e560894884495b847e089c78e4951836206dc57744418bd61112188c5e50fbd02569958586802b110400a80950622256a00ac0150c0a160c2f287e50fbe10549f34939882a1f9245bc0331fed1b9e2f693128d8b0e5c488462f81fa0622315c3e91d2d18960bc83d6846f24e411b822f0466086c8f242379316087411b4443881e1f82220c6250886110404a840f12c51896220895e8c3b06dc74b452f850209e490a444d8c821b12221c44106220252220c015262910fe20492c6884b02f425f42958dd61d02011c007294e534200ac625012a0054aa685c90d621b9a00ac01528e618aa00ec75f1fa5005631280950c0a005400e896f0b7e1614548401d802a189404a86050b8616ec2c2897a802b00544b58a670c4a0254221801d00461c1c50a8a6d052a10944d080dd2516211c41d89cb23f22a246e980e6884b17944b586050ad21874317852f0836379c2e381a315123a44539811d07da040ca9087770f5e40e214aca6d0916189404a85e512d605d4302949b0cde2a242e387c114e654944d0841b27e2068c3c1811d0ab629dc2ee84f1004f22dca3c40158c5610942218625012a47e4302858529ba26a4383801d004e005401191851d220a5421f895101ba03a423f8745052e4cd221fc4430e0e00740138015004653748c28625012a18142c1858523f21794387861d088218bc21f841b27e250c40d193e701be11341b184851d0a1ce44c881eb072a46744da803f2a6d26d68b6917f044a3ce24c8c3f51bdd0a562218625012a47e42f287070c0a1874013801d002a18bc01180e7001203748eb80eb08364fc42e381a3056a3a442ad844d1cb61ddca6e847f0e8a1ac44c889a912720a3c14a8dd703d526a63f689e09323187431787770392) (ReplayFast.packedGroup 6 0x15fa053c3f7014d272e3cf912c936f0f7c2e181888aff10642bf498d93b61ad24a9c61f0026009431881c10226379235ac7ed0d69216626689ca8eb7071c0e088588d6b26340da89b713e6187c318877915aa263400980250222254c35a85850eb51ad652586b5159227ae2788aa4936f27cc525898d1542170c4d2898d15aa27cc5258a05136e27ac1e183890bca20f44188953020239340b54a059542170c200950093d72a841c48879136e1004ab88a5d082a4a7c5028a0913d6198a502d46728dd27ce56a898d13e60fd443c89b72902281441c927b298d281655085c307be07140e0818b01460a6a4fcc3991b7d27ce50489eb15aa26341ef895707263af451283ff0852198c4528aa124f6531c61e89b693d70b9c16c8ae71d7a28924f3c5e528d9277e10d823323e926363f6898c93b7160c30249d78bb64c724e6c7f513fd271616c842890f305f443c49bd825a363a4cdc9ff05b2287a4cbc5d12559261e16c8662930b1ce412d4977824225824b2c575159925862bd952092af1fb477642558906095424049538aea2b5243cc41b253d1f263fa87ed15c1064621481398fea368a094c08f2851018e0d488ce803b4684903827b247900262078013038a006c0e38021003a0fcc1eb800b00121ac498680c0803b187c318801d12ee10cc094813907de1de44eb841d038206444c280df00c6095423f860512a6386c80d81c10396412c0ac91c680c71ac40e1874500c6291c0808f39130d018e03190628323275c35a87c90382292c4c6899b0202171c4b281a927aa26da09cc129086625dc00e86b10026071400d81c700420f5c2d085ad0012030425e89570382265c30f86310ef2275c35885ad003600242d080130042030425e817d004a25840c8813910f106464eb839b0321265e712827b1c5121e643c827b1bd6051470748799be2051470941918386070423e8eaf08f621e4a6c819102b237c24abc61f0026009431881c7038211440898e668253071400d8025038e255c47b83ef13d60f5c0be9523132e04e40944957886625dc00e8a090d62187c31889c50ef23b644eb8957137a09543a2495792ae004c0e080211c361fac4ff9481018227cc4ed89cd1f4e060c82549db9f6e060c83149d78026009408849cd8386086c7d584a523e127167448a0493370704525898d15c2264e08081b712c926164c2828104fa463a4c2cfa704f63eda4bbc01d086210cc1f78977130a264a4a9c025002604440e08953138a276c080916312c9264e30f81c30c6207043bc825713be26f436089cd0fd652048744985930a1f2452581011319261600980251db204440e181c10f92292c4ef81cb207e40f41128ef092ef187c00980250c6208641cd93690ef210740e08977130a3b544c9912104f643e24c9c1c11326055479f499384f605547af4985a096418c78286430e5609ec018952e92ef006c01281c11db21f24525898d0eca04045648965221206a457089b7264204fca8f4965a04e09ec8114961804a004c08881c11d1a382472f827b1da91ad673f87611cb50076005929f12ee00722bfc707059d095eab78ef523be087c7af401d84ae10cc1f7862d0c3e004c01286310222295c3bc801d12c2255c7a590ab12a60e6c2bf8c3d0dd6420c0aa8f868aff259400d8025027225340908f1902aa408200ec3ef14ae0094009811104ae10cc1b783d90386070435a825b0736264c00e8f930c5a187c0e181c5003600842bf86e5288e1ce42e482cf27aa26122bfc1010c3e18c43bc80130042420c82f8f8d04f23e3a00ec61f0c621de40128013022218b400d80211496279c0d4899b2a3e30f409f86eb018228c42bf80ad003a28e24c9c02500260444316861f038200840d489931336279c61e86eb018228c40568fa49327187c31887790382040482590491f1a511a35ac3ef0c3e18c43bc84330386004c0e08021132618142c2858320221ad4ab78f8d28491ad64eb81cb14121ad44fc4993938a277c4c989bc94af295c12b4efd81b60b3252bc43306de0fbc1ec90470736414c5208efd13022b8452b81010b8a0bd48765047886618c430f83ef0ef2411c1f790e922c6404488490aaa2c706dc4a950ab838607048555109836e3d2a874c1c30382290477e89db2157072cab7497780164a7c12b83ef0c3e004c0128631038210cc4bb82550ef211fc30281112022411c8298efd13b6260408081cb2095414e0db87eb1319406e80d8960a08f414c4ab497780164a7c1f782570866023c8088977208d414e0db89fea08f28244de861f0386004c01286310ef21d840888ed5208b414c8318227210140768ba8227238125de30f86310ef2004c0128111203a25dc4a989df13b6264e0d481010b8a1d844c989a9187a27324bbc1c103964114080810702b23d2c4c089770b0a471a822c1c3038240fc81e8227208d40760e081b712a6072ca55501b836e2902808c3ef12c2465c0d48a8d13353e4e4ab8a091daa27ac2e282f50ec243b27c7c0c11f1d3e360d481b71dfa30f43b089b680c742048298fd90e62018a506d1cd044e45f212bc3ef141a095a7b2c9b51e9f3d4410f91d4941b0864313861f0386071431881c1266a1de434d8f4f1c36279c7b290f521ce1ce416b82cf14193d964f381c103864cd400981c5004a3d9410d827905ae442c7c98a0d0e72))) (q (ReplayFast.packedGroup 6 0x44fc84e836b05fe00a4048847722a6451c03481731fce025c8918f9d045e360a0b9c4cd268e119201ac03522be05cc23e8f32806b083c8a39153006a43ec12188bd123255148914243806a43ec0b98f3322a6083c8a386652a823f9c06f91230dee3e7201ac035048645a4295832d0229090e0b98f3308f604aa107c17308e23cca0b9c03502e6457c23c915b041e43eca198242852f08ec891424382ce44d2107c05902e6457c23c915b02ce44d4351815321390756118912282e705cc887915303aa090c87d41d5852e451c8918733127505ce0b981d5010600d410790fb064a0d5ea28869c841f454c10793a9123208b4333872f0a7d05ce01a817322d21ec48ad852727920bb63d990fa841f083c120c61121f5083e0ea8035064a083c2288114841f00d40b993c9041e45a20ead123006a090414b81d484831a1c0419135221e097c4e790fb28121b0a0eac243228e44d417691670cca0904343808321f6098401885231fce07548a94243852e00d432e8243226a0d5c0a8909c86af00d4028835722b6149c994435781061a1c2b4848685db08fc17687bc8487090c94642ed80be00d429391531dc64bfc31b8f9d1b1a018214bc46d1c99083e293812b8f62456a02cc7b3221d00d601a912280a71edc8af4035806a11ec490915f006a456c02990fb025610d402c412b9c7a457a02cc7b122d100d67998035221e24848af903b005e014c87d9153236e18e431b916900c228fc14b80ea806b014c87d80351fce24848af805922ce148c12187b922690166490915f047e40ec017805321f639148a98ff71cbd014e01a8fe71242457c81d803b08de18f4119910f00a63ccc10780610caa016448a92eb279e238c0498f9d04e245a425d8d8d05da454c2aa916680b3457c02c846f221e457c11981c902561a1403b81c30a461ea4352826106ae2b6c967420f9e6611bc887915f046600ec0e487272a664bac48a853f028e198484e91670a4653dc3d44053a2be014c975891508e201668a3954522a5014e9e78998806b24848af803521f618f411980531e6611c48a391532a824e9c4e04053806a43ec237910f1242457c119903b007601647eb89c300a620449d48f9d00c24bac48c865509763634471809304e245a4176812ba2ce198438d853e80a724848af803521f608cc81d803b126e54ca01ac92122be40ec1078001006a00bc7ce8f3311b619740298e45048a01c4095850b214e451c030867f22ce134437d8925117a4e82107c65d00a624848af8e45041e3ccc4b5824500e204ac85391470cfe01948b384d1274250ec45d8f9d1246142c37d806092d7083c799892122be236e88788db10be22f42388e5b228d083e490915f207608fc0ad8147226a4274107910f2a76236a107c35b04864eac03d820f282a451c153865f0cfe25ac26891669cbf451ca0c846d048638f671e915a9cb755048a94e4f82ba40ea490d03b08f2456c23e815d1e651ece23791228d871ecc8b4446f88de3ccc49091470d8611c489f46c3a2a61b0c7f3846f1e66086c6c189988d8711bc7998921228e454c7f4847722bd11be727915f08de44fc324805d0436454c3618a890192459c24b84a104e24fac0304e4f88de44fc3248e5a88df00c4237915f0c7a393a237c92108de451a49bc85527523f5a490c93712423cca49bd1530062397c338806b043624dc8b386110ce6204440792eb121654cc0fd8061054e4eea72fd15f0c7a24847998e5b8062393e8db91529243454c338821b21de3f9c490915f0dee2662490c21b21de3f9c490899981be3e72490c21b1b0611f489f46f78e662662361c61126b62a422aac71b0cc2070c7fb8555228e016c84e8a83207605749fd855922b51a7e3d99134800b128434f87190cc218ec21b84cb0dee54aca29891b089222e4002803d21f61b0c81d940922d11bde265869f115a248437b47bd8f7a456a726c7b722b538f63de91348fef1fdc0ad8f9d150640ea714c47908fe44fc79984a10c8200cc02f94ec8b33170424585989c4b173c70dc64d0c961f42709c5e50ef5383e008800d027d266611989989c1305fc4f494e69be342942604a6d8fd2304a4b7c96f15da06d45bd496f835206bc584420b88220994166820b07f225bc4f4817f250925be1fc841104ca539c97d896e8a5f14bc7d8456b8ad629b24dec4051379061e2df81869353170c4d449dd821627726f5c2db1da1379602e95109523017454849fb838e27ea2b2c5eb0ac9374e20c8dd29bab06d475444b58ba253e2186c64d271503461e680d0813712d404d428387c60c320f9c3e9050506fe0df81f29b9f39cc6e742bb876a0aea6dfc17f275d363e1c18eda90330e0c6ea4037806e20625f6c2fd1d952c2e2028e4e95cf0fe474d4ae18bd24c1c20b8aea95b717a457587e295ab17a4564c3f3081e2a865859312802b4f6400a943094bb28144f9c3f913e5295e05e8e3c949729bc542861f038618c40e0847f0eee1d7c12b4a47838a071c5f64a3988320f5a4abca3912ae1fa45424a3992ae29fa518c6491511286e4b38a2b0026009498d494d943606d40d7894c9437286c4b34a2583860704504c9b5043608c47a14a05940a282453f840f140a28249638a7e94131fc4502949b256229e2502c62d0c4e187c31887f30fea526c56d49f38db251ba2bfc1c3038a) (q (ReplayFast.packedGroup 6 0x220eac1bd29363a420decead034b51cc0044173950a1b04531414f8c0a0162095c1af2639038e0718a7f0fe229e2071c7f50c5a189c30f8631266503264c089ff0cc62a5a048c0ad051224c203fc9ed12ce02b45314077882a4a7a038c7ed13390186313861f002617f49b78d8480b71ddc3ad40599bee1f2453c4053838607044da8a251e9d013e0eb89d2808321740278532806f4a9c10887de806b1d0c3528744804f077c52a4005a24601048878071000a3ccc01a913f006600dc48c93a91fae3f9c03b8027090a12243428058806f009c8af873100b6018401b915b0082443c038802722be00d489f846b22ce19fc31d868b0cca451c03f802722be00d489f9153000a3ccc038803300a6021440892bd26063e7472292cf013615443dc87ab226a45a40a787cd01c643ea02dc03722b601048878071004e457c01a913f08d6459c33f80051e6600cc31d87270d1619948a3807f22a61be445a881700b30214029c05b259e156484e4041800a3ccc02e8035227e00cc03894e5004e457c0388667006a4f4489f4005a2a6448c002910f004e457c3338071006a44fc399851f1fd20162002c02722be0014332914708ea456c01bc02700a50016891802722be1cc40388035227e009c8af863b0d16244c99b91530a3e3e740028475228e550401b4005806a44fc038802722be001431d868b22a6147c7ce8915257a245c43e92eb2246456c24087b106a645a481d817321f607440de830500823fb4079808f0a6e257420882a706d620841774005804e457c01a913f007200f401f8f9d207643ec12294090a1645a403080050d3d01c604880711e650246013915f047e448a038c02722be032409580610122443c03881a522ce0864013915f1c8a142c32b80450586448c7ce81eb214e07dc147823d0d0a44d48a3831d06a250ec6c082c71fcd0246013809122bd06968918219004e457c722823f044e08cc11e8f33221e43ec89a804503ee0852095c219004e457c01a913f224608fc1138233047a3ccc88790fb226a00147ce892f089a3f9c2919166800b10d48b4802722be3914413821522ce00148a38475025500168a9802722be00d4002913e829f0c9c19f40e3a57a4bac48d814f017e125c28182712781032687d823322450246113912280b33e7401bc0df1fcd009e01b910f05da009c79980c9004e3ccc23b9147006e443c01a913f00b250cc21a903b22d223fc45693370aea543202cc7bb2269009e0488027226a016487d94331c9d0246013913522b600dc8878473228e024402c90fb04a2448c1128a9122ce516c0308e2922a5024601b910f10be4ea4120885f2752216c95e8037221e009c89a8035227e50cc128903b11fe45a47f78f9d1bca448a013c037221e00d489f80331c86391c02c90fb0122216c42f92bd117a059c8ad815b02a240ec84e80f108e614a48a391692a1a4b7c32285dd26764fa424585bb0a0a009a048c037221e08a402e8035227e00cc970805921f600dc887822900ba00d489f803301c6451c239915b27ee454c8b481730c1219040fd809100c105ce01a913f26760d4c25084a320760184a9f8f9c81c700dc887822900ba00d489f8033269600dc8878229019e0a9c47c950d25be038c030874722ce2a4489140e38bba00d489f80331c86391c3209519267613c42dd848b11e64adc0b3854881230a9c01b910f0e8e39c4891405980b200de01a913f006e09347998033049644d4891824721f60864071881110264af4975887d1236544c05f849700c209c49f591670e3e108c01b9123048e43ec10c8035227e0d047ce809120760934799817305620bba071c091207600d489f8037049a3ccc019824b226a448c12390fb0432070c7eb81511fce427454191531b063e72048c037049a3ccc125815b226900de0488f33006e40ec0ad8147226a1a8c84e40918122427401b903b0292032623f915a812339148cf90fb006e40ec3519135006a44fc23f912322b608bc8bd40378cf2070c01a8e45006e14e40488f3308fe01c4729804308ee456c48f84110a7603c4a1e836100521aa4940826b0b46166c1eb80e306564ca2048c091213a032487d943302a244d2064c1d5006e454c048909d00b600d489f80330a7203247f3852322ce3fdc9f09146819300d489f8649006602140648811101e204c13892bd266e235c760933b00c2125c9f591670e3a133c99684eb228e17cc239915a82e700d489f80330c92073c138933b092e01247f380970181024601b85390cf201ec04892cf228d0246722807b138e43ec3519135052e00d489f91530386017c3fb81731fcd00de8a98035227e0244a1990fb0c9200fc351909d006e3ccc23f915b08ee451c03481a51fce133423288b9257a113c9df850322d20ca408a41a5806a44fc29180df2246459c7ce872109961e9201bc035227e0244a1990fb0c9200fc351909d00b605cc7f39123046200dc04280c91f3a20441388097009206920b9c0c31211024689a8091228e11cc3dd915a81230244799805f226a391414b817300ee148c4e3916721f619a44994173a26a024479982971fce3ccc02f8035227e00cc8a984cd26920212048c1c300e2010c48f82a7041e03c423b802901aa454c8a380911fce01940b9420f80e2247c15386791ca61044722919f21f6010c89a81c3006a) (ReplayFast.packedGroup 6 0x4b2a25ed571168912ee96188dc893b3fc428944718bbe0bbc98794c688df4c949f8867b26e21a9499286ab0c52106c9ed93f10bce05f42e58601298a1f4494a855b0a3a1402235c3df070e4a644d24199818e066222bc41903850c8e2f2877b29360c8c302856908ae1fb44c744578fda0d04565444d8eca2a921a0c437087a16fc081954b1ba90cae12688e90a8d0c8e1a0844d08d617143e0832b0bce0c8c3bd951f023a05d421e8439154e14c430289db0f0615a455e854b0bba115a1a0c3410ad218121a0c46b0ebe11342df832b064610dc21e851113b60d02235c32308d611321a0c8e112862374473951f023a179c21e843914ce53ac1a08e150a950d0654988fb13f90cae2268175065611bc4dc85e50ef618144ed89ab0ad226b41a085dd134d11be02c8322889b0c8c195844d08de01644dc446f9b2e263a226c323086e10f423785e714ce1814a75896d089a15a44ac85c10d821d7c1f593450f9511be195894e864725a4195899f0bce0c8c9ca8a8686470cac4cf85e70ef629c42df817514d618142b485830646177453a446b8a621e0c02c85e5065610dc21e84391372547c337877b0c0a04742d88acb0ad2160c56b854b020623a446f851288af0934474444d8bce1dec4bc442391ce23720ccc4390876178426a819886cf177ca63857510924adc177435382ee10f421d85df0aea226c47482ee86570cac30243418b7a0c8a195c5850b0615a421b843d0682237c19585df05de23c442794c706a60d9c02c89690b7e040c289436786a6160c2c2834111be0cac2b485df05de23c442794c700b229c21a9c5830b0a0d0446f832b0ad20d4c2d8866e86a7177c17788f1109e05dc12687c1077214240d4898e86572af41a9832a868316142c1856911d20d042c482ef157a0d4e2df897c868316142c183410bc2177c555434191d215a40bb82ef157a0c8c56b832b11ca210c02c8a751baa25f2195c569086e10f4289810312f90c8e21b843d08761f043af908511e50bbe21e84390246151a176c5170b16146a158d1f320390a5e14683208513269472e86c6849b10ec21e889a848f53041b34245a8be14ba114c40f07e61744114424388324a92120c0db05a108fe32986a70051082e11981d080130024105423d80123822114c0091541088e0048ac8842b002456a421180122b6a107c00915c10056004801483f7002454141eb801237ca0e3c00915d507160048a768387002455641c180122b920dec00913410696004845682e7002452d4165801236220a7c009146904ce004813282530024517411b8012288a08bc009143104460048e3481c7002450540c980121c02055c009140d029e0048a0280ef00244fa4071801227c2033c00913d1018e00486a880c3002447e405b8012275202cc0091155014e004811a805300243194025801200a2010c0671035004e1e287cf0ea500260048a050025002600989f30012016c029802500c200841ca8219038a29e42be92011d020162030c0530c09009600989f300a61814012405b80a6004c02d83f713e600240108219038607041c883a91c4227cc004860502c9016e3fa80530026016c1ff86010afe287a02dc0210fea0e440098e2700a627cc004860110f200946d780c880a7004c4f980090042014c23f82190386070411b83a7038a0ea41fb87450156505a029c01313e6070c0e0802116fa00240098219038a0e54029805987520e9c1fb9416804b0024010857f00b61fd4a1b40138042004c00483f128de1ac424e8a468037088c1178f348027004c00d8059004a2a140e18021038208dc70980a7149629bc1ca875f0af648ea012c0210386070421384231c41006e00980210432189c30f81c5003618c40e381c100b2255c2bf83a7075246b420a92cf131a284416b89ed24ea2094530401380b2004c030802104320ea419183a70bca01dc2d086028027018402c8e13002600944a9811680c3008410c862d0c3e070c31881c70382038c11b8e7506de020c02c89570bca04441d3877b0c1e1e543a2877700c21d6c19b85691d0a263437583d9150a29bc61e806300e1044601081c1038608dc10c83a881c7053c01080591c26160c35a8a4a814f187c31880591c261dda03fc69913c9016e4cd8a788043069409481bd00b601fc0f581bd0252016c071807f037a04a402d87c900b6004c0128a5d00424cac089857f014e040c81387f51335029e3fa8abe8043004c0128111004204043fa8a40804329740e09027204600847c58279139900860e09023204e2974009802101821b5c81a827b139901fe0de812900b6004c01281c10042259c53c80a714ba27b4502807f1436044451581730202408c81a82790dae03047c5407f94ba259c009802500420fdc9958e27022629bc060807f12fd05ce4b38013004a070408889931455029e54281bd0252016c3f58a7880b7029ca4d861f00260094318866f2902171c0b9877f0226016a053c0130042263452e81f7018228142e5861f0c624e5430286d71c4e16943e880a7097907de04780ea82e718b430f8013004227b4060807f0dd605cc7cd41eb8fea2602094c12914ba00240b281d5129904a609481a5129904a609494eb001104a60de801b004a016409493db27e204fc2ad860482534f6c9f8835f025107562f39394837b06f40ea89c914ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc21e81a902062ac44d885130a8a23721b3c323044615fa195c32304462b040888acf0ada0c8c1958a7b032e088c56085bf02222b3c21b843d0682290c081851311ba239c30488f714b10d060cb843d08990cae19182231582065c0888acf0ada0d02111c22306460cac57185cf0eaa54d453d8367136215540da81968d0b147494046098f1210f421c8575024e152a2aac41b0bda0c8c1958ae32a6a29ec0cb87f315ce1f443f28add14021ac436b870715320244510436786460444567832b15c6173c11187552a6a0d9c53d45198b9e1f543e883c50dba1b3408d81eb09f204a2111c32306562b8c2e78111159e065c21e84391562177428c8a7b044617b499589b1148606a4091857502020e3c2a3883702d5153e2a8854e8a330c8c1c98ab10a321554521455f869e1c1c3c9878f014e1d022aac19707be0c8c0888acf06562b8c0da83670aea04044d885ed0a8a20e444088a50fe626dc18c8add15320ed4a5083d30852288416c8a008a8b177421e843908764b0c4738547023a0d342a280c30f0630cc26c451986460cac9958ae289fb10543c787e6895713f46e443cf83564a2a088c1110bd20c8c1958ae3032e1f8c56993f10786103c20c89b114f628840d58519079e1a9437f930d15ba2ac42558a988a330c8c9f889b106562b8c3ea85d115321f4c0cb81ab06460cac57186b1012228041098add156212ae26e8198879f0c8c1e78ac1032e04442f487e3081e29ec9f889b1035646b452c8ad306562b8c3aa8de7148612ac03843cf864604442f487e3081e29ec1e783c315a60cac57184f70b9e53140a784ab8e061a12088c5e906460cac57187950f222964255855d0ab6155452185191582173c08881c50792531402d81c729921f42088c7e529c20f0c08885af0d4e1f5a2aac32306562b8c2aa932b15811556191832b15c60fdc255855f0ab61e4437c8609064617a41958ae30aaa2394191832b15c6065c21b86a50fa61d5475f46f986460cac57183f7095604743ca8a590f06225c37c87010fba071438486ad0b4228841eb840305e60e0c1a54701864617a41958ae30aab4c4c35785548df30c8c1958ae307ee12ac2af855b0f2218260e380710fa610dc21c86550c96491492087b1248512ae191879514b21e343c8832b15c6065c21b843b0df22b042df875b0956071c28c8a4307ee3a3c03881c514021f4c2e883e90d621b4454c8add015a12bc463884310d6062ca3e87010c1114660cb85bf07ca0bd43b283770216518c28c44ab832e0c8c56085bf14b20cac57186190d4a12ac521877d05ea0ddc93f93110e0229ea255c3230dfe1c245108ab115ba1ab435287dd06562b8c0cb843708760fdc0e287d3261a168454c83d709ba3a7c50083e9015a1af4255886928f91d6e19186f9158217a49898a7b0e020c8c2f4832b15c64c4c53d879514b21e343c881970fe61f9456e83c3014e1abc3e981c70eaa1dc46f38a428e03065c19181ab27b626c237cc78d0f220c8c1958ae30b9e1be405387d100b61bee37f86ae8df30c8c1958ae30bd211c42aac68514f50d4e3ca8dd286570c8c2aa81970b8a1f0419186f9159e0d4c4d88ab10bba15440cb85c50f8205d437d87a106551bee0cb85c50f8205d421e84390876543a28cc197086e10f408585188df31be42f4840f032e0fb43e08175064606a44d8844529664f6c5108a59023a100c3f194eb0f062804aa4826314860bd4a2546f9864617a437c87610e011be62f4819707da0c8c37c88850df646b45218a590ea704041c792908e03290c37dc323032e17143e08175087a10ec3f48add294255245588a2113624a2c2f094008df3065c2e287c102ea0c8c21e843b107a23cc4d28a43156255242f089b08aff15ec5604197832e15fa37bd2e309b1069e2f580ab034d1b0e0968a69261e153a0cbc57d032d1ad62b88ad6802b106c00a46a98aee29c234fc4db14d51a163f98adc8cf31c0c6f74667815618e62c093748c4f106c3ca8e5089a72ad421c843b0977176426941978646260c3138323130625cc2ec819712fa10dc21e8439087617a49898639081e1bbc3f187eb0fe21e443c6898f1312029c1f9822908e21f4c4b689790eaa136c28884bb09a518e619189830b6216dc111898e8c6750c428ec0d701a6009228bc43d0872145a282c437087a10ec282889f11ba1472318c7f50fe22a02316ce310bf23a9230fc437087a10ec2d9849c85df10e421d84d3119217ea145c0d70515065e0cb811d02464f6c4a741978afe0bbc0cb89790c3e189e3fa89688c3f253c2f684710fd6263a238c5cf0445065e21c843d0bae151c478884f02ee11c40d8819707720cac2da85b712d225b44c794ff0fe22622304ca7b233228822f1c27906290bbe177894f27b6047421c843d27e21e0c2a588ed100e4c943779431018610ec2bf85d709b225ca2bfc323130515563f68a7a8aa304749ed453f83e20baa176c10705d90bbe191843d087605dc2ef812305de23c495b884f0a7e065c1dc88f30b66260a29fc3230362260a29dc6ef0f0614ce21e84390876177426983af0a89141621e84390a0914be0d485088a57020c3fd45298bc64e5228ec7990a21066620381988a37123c014432b887a10e419542ed8eca0bb228bc12d14d24c3c2a34505849a4fca26ac1ab1379133e9ed8dcf1b16) (ReplayFast.packedGroup 6 0x25ce36d8da888ab1154242496d8b9e16ba4b5c5d9247d0a6e4f0829a92d31a540144221a9c608824b3c7eb1705257620782108c0f0fc43034221a3b2088490946078c0e0a6a4acc7eb0fe232d216ac24905a9255e1958cec92a71fc43f58b75196a34544a68cec929f1fc43f58c30929b100c14449378eca2f5a499c64b239d24be2cd93cc90374d0440d47638bd21d8a492c7a904bd206e40d870c8ac74dcc2b1492388e611d4a114921854223fc371491f84b654b496e42b18562461c8ed8221243520a693782a082bf4e6c7778f2102be3ca238dc61710511c46388891924b61c6c93049198e2a1c9c92e4909a0ea3ddc0a390d491ff0a8432b829a91fb1fac69048f98fd62efa479c7eb1a5523c63f58c9291cb1fac66648e3a97212e246dc7f50fe21fac69f48c98bd25282463c5e90d9e1b7c51481c7260d230610986fb0cf201c245ed3a5265122e61348e3e9157111c260489781564f6a43cc5eb08361f8c9928e8f0dfe071a435c5d102e521a6094820e86a717a41a9485f8b6e16e45aa48378b7216cc5a64827901620962ad93da90432d24660862d19dd206e13482a09027099451c480b87461fdc8954801945212c2355c6ab013e12523fbc39307061fda3fec2490fc91fee29187bc8fef0e3c65b47cfa72633343af8cc48f9b374414d46cb88361b2c36a82108f930e0c60147bd85f20db228ac75f0a291ee617f932e8f6f1fc458047b38fd61fc45f147b18fe22db23d2c78306551dfe3f88c688eef1fc45ed475b8afa3b7a3a7c0c90e811cee17f836c861721941ed83ff04c60c2c9a847018de24e4237cc74f01f21402102c2050def1b7c36780288d87373484546b58fe234da354c765020e4d8234fc6f11bad199e208947e8c5b0bd41bb93108c3f115426044d38bb6134a30ac11b27e104460888614837f04440df4609822220022f9c1110ff915fe646928b1a49153e08195028a8b1d54a48453b8b8a2692299c6db1bbd145e20186c681db366c07645058b722dba269c5d9179512ee2be8587223112a63f5843a887b1fac657443b8fe235da21cc121125510de3c18b0a8553211c424881d11220aa21dec5e106810d9e1fc81c286831bc4063928b25c6375a195d35326390bbe03d813e849b19ec124951705f24032111c68106cd06660e38666832f17a427b85cf0fa21f5c3b783c307920844a6287e482230cac958832b02221b0c126869f159615dc0cb86ff03324c4c22185f90bd240341a088f71499065e34f8111032e088c17781ad0879088e34f83bd0656103c1088ad7087604441268acb0aee1b0c354843708721bbc38187070052289c11189b927e20d9c3a58ea11d6e3b0c23c87ab1d75088e0888197035a088a21dc1110d3e093456585770d5217640cb85b902ea1412126c1110fd60cac361824d0dfe4c4c2f4859b0d52044435a819909b618243648a8a85df4c9434f89b8849b0cac20786a9077a04440cb8211049a06b42fb85f90d3e2b5c4dc93f10a764c92126c1110fd61b0c354811105de136c30483bd0656103c10885d9086e2b5c228843d0dde1c1c5138223137218b412642238222176421c843b044510f61de832b081e084456b811105de17cc35485d9264a07ac4dc851714bd0bbe1de832b081e084408886a90bb2065c2dc8175087a10ec25482ef0bf61bbc4808443113e1e0c3e0854515ad12a608883bd0656103c10887eb0d690ef6088857d0afe12a41de819982221aa42ec81970b7210f421c87eb097626e40d681990bf6289c480834f2942239c3c185e927da2b5a25dc1110bb2065c2dc93250dde06dc17743bd895215fc30c86170656065c08885b907e61b44299814f29321d54038864d0cb2166c1de8a3b154e176428743bd82220cac0cb85b9086e10f421c843b0a22237496183bd262628dc37784ba877b065c08885b9087a10dc28888e5101605d41f28341021617c430f83bd1d561ee418c44a98d860cac2bf8197022216e421b843b0fe2153c37b953524fe166c358931309521bbc46092c309a51bde30c86c30c2e0cac1f9814f02221fc4562819700e229240db83408d8704443f587f115d115fe361857f02221fc455a46c38afe0cac35486d10a661abe32687448d532ae434fc7eb022115fe08885f909be136c2a7857f0c1218c636986930e89182608887eb154515fe30c86170656065c21e83f329fe14cc0a7875500e22a3c5528a328a9f0cac0888a9d0fd62ba41f985d10dba1f5a299c6d124fd0cae08881970c62153c2bf87eb150e29ac2ec85330fca4c943f086af0bd2267c3c18a75035a15c42a2832b09b62944532811b0e76265a299c57f0a9e04443188a6b0fd62a1c0cb86ef0e061bfc30485cf029e016c2aa8ad1078a265c35886d1014e27bc532821109f2136c4e88a750f0617dc2994609822218c42bf86ef14d61fac5438a710d52182408885d9032e16e41a082ef145a136c1fb8e2714c9182608881b7032d15fe3fa81108aab173c02d87d08a9f04443fa83c3022218c43f58a87083610644cf8a130222389c532869f032e04440d6819914d515160cb81110b7210f421c92b927d909360cb8175022216e412688e927e21e0c21e84390a9d0d9e967930900f20d32195c1110bae10f421c86c2864716949914223a516031c37b411186ce0cac191819704462b042df8111159e)) (q (ReplayFast.packedGroup 6 0x52344ab487789c22f3a129c06711fd066643b819904a64ac40db8a24946306dc0d88af690ef066451894b313c24ac44ac819925620664518825329662784a1380c328e606dc3f58b75168e2d8c59484e10806176424586f110ed28c60cc92b104a628be0d881b708e31fac581443985b6098c203848b0de2523a129c19904a617a420791ad0fc61e4421c8c7f0fe21fac64c8c9b101611c46398c950c5a2cb2516c7f11661281e3f88b988873281c0cc825312b216d48d689e114561fac6428ca3080a136c21c4a2b8fd62e6a129c19913d2094a513c7eb179128963f58b5c94471fac6a34a218fe22d8250fc7f118c5286e3f88b9094331af48564a138fd62f42508c7eb16c5282e2be85fa84a7094c503d2b1033128163f88b5a8c17176c2f484710afa1fc4090860b1a95280e3f88cfe940304841c18ac693ff136c2708b6093df0404a8d497fa7fe4c72305c38302062b1a129c2530c16254e3f587f11aad182e12981990bd2103c98991ad0fc6278437787830fd615f45ae8d471a022f2494580c70806048430583830512212466a883111220fbc0b782eb085a08941ce8c1a84a7066412985e9081e46b43f1878313de1ecc4879327023a156c3f58953115e1fc42be8c3112fe34524fec7eb0fe231ba4f7c19904a617a420787e30f0646b42ed89570fd61fc468a931d02420e0c424889105d607c44578c3092af176c3f587f112ae3452129c19904a646b44f789e10fd615f45818bd1126217644fcc4db2a0927862f4931312ba103c48781a3284e10c42198131232e278428e49ef83323b944f749f58fd62e4a4f9c7eb176127bea3989f313de1fac2ec8c5e93e71fac59449ef8fd615f46228c5f13db136c4834253833227b48d689f307de176c2f4840f26261f8c21789ef0dde1e0c1b7839d108e212c424883b100e224449889f102420bac0f88253161927ce8d685db0bd2103c98987e30dde1e0c4f78847109620ec403893113e20cac1298b3693df176c4f749ed83323b944f649f18fd62d1a4f7d28b263a1fac68349eda35a176c2f4840f0fc651cc3c189ed06561fac62249ed8fd631321bfc37f0a7d27a62d88215287d137e5e384df1781278604481dd0d2a096a4eacb9f135e2be24e9c6d51b25273e35c86bd172527365a289311895078e03386f705420a7c13489e103c600a22b1c10f004915862b1856093931a343a1499f871e2aa24b5c901258638443a946cb8d96267a479c7f511e51aa61c986a888d706d423545998f82166248cc21f14611d4e26d896a82bf1cb448c41418282057a31ec3e50ea50bb62bd82ec841718f410549c791b6361a1b0c36125b5139e13284e6938710444fc49b786e2549a4dac1a9149d26b60d4950090f71c9c43d480b8df60fdc41080710b3a1f4c36880a7038e37220ccc7f50332202c47e899389b623ca410c3f700e21f52405c199101606dc5a484db1695202e0cc8821235a196c4c98bb319de26dc2be812107062124418816b135a202c68c49ad82062d224c9c65b235a136c5da857d19e24c740908383109220c40b589931a46202e99585811015264e0818b4a9043066420d89930df608448d686d1032e26ac4108d1909b6348a410c9ad09b620824d6cb4b135a33c24c9c1990a1f143c68f84db1a51143e26f84e11a2d06663fa850f0332264c6438b950b6a46b463e88c1880a10e2287c7f50a1d209e3f58cfa8a1f143c0cc88f911fa264c413450fa35a143c2038993118233bc2be8121136a24aa460c50f1326066441344398afa10e2413c57d0b6a46b420385db125617ec090890124f6209a287c1991766264c3f88bbd0afa16d457a865b0bf6143c4818b9d107623044988b889373099c1348494936f4c7467749b58b722d2244bcaf5134a2e72413cba9251633c232dc5d90bb62ed218fc931134a30ea16acc47168106663fa819885474fc43c68791264a106c0be83f90d96196c57386f70fa60b542e786ad0dfa385c18f82a28cb71b2c20d86fb133e084c32d82108333209c479882711fa209c4c981990afa17649fe85fb120620ec262c99b12621fac62c41998afa264c41393fd11b617642fd8903107606644cd93fd134a23920ccc6cb03321312365c0b9016a225a0ccc3f50d96267c15081df03c2099c1348198898b209c26289b18fd634ca262d3fd13360fd4365841b098a028c4cf82a103c221e61348210904f264c4138b491a2e26c42ec85b90afa17ec2878903198220ec43c8c4f265618ac68c49b1904e263a482c7f11921209e4c9841b120a1bec8d693f104221b442be89ab104d26b63168cc293570fdc3b887d2934f040c662490593264fc499287912682065c48287f11a5124162be93250dde46b42da85d90bf6240448292c3106225ac061834d023a1fc45a98cf91a620e0ca2b49a18156068a4c9c7f51325267e365829e932746b44c9899d836e266e3f58b54932706dc5a481b71326506a4ccc7f11779264e0be8b2b16962d0420d932527e250c49ed848b0bb2100c1c186ef0f06030c08e84d7119a2244363834b166a0bcc3f883f707ae2d4c43c809c90ef098c16d8876931f1fc468f498d826e1e5431c432f808a010c1978e58931317a48d68036863b0c7419387d2930708840034981808e11724bfc1f1220d0d46132835092bb1bfc4ae497d8dfe00a24bcc7eb1acd) (q (ReplayFast.packedGroup 6 0x24c49958a1e8be30664a3987f10bb616d45b68c690afa24c441d890314a217ea270c7770fe221dc58085730bae16d42fd89071202240c5d2883b11be4cac53744a989b6138441e88311182040466c444580aa12a422288da895306dc0d88a750fde2c02222d4730332111425444d38b6a17ec481883b120e24c4621444593fa1ecc26984448bb31fac5ba4445824615cc2eb85b50bf624ac4818405107624c44f888f70fe21112270c4e109b616d44ff89a519b113a698e8d0489a7136c2708978888b20ec3f58994863f26bc16ac101106901560cc805502fa17b499293f10dde1e0c222896b05aa06dc2f885f728624f6c5a78b4b01861aac08e8753119a4adc2748549169a13bc4b642d592d601544ce819900aa11142be896b27e21e0c99287030dfe36ac2da89a30f2e264c1fb85d90bae134c26d85fb1202240c446883b063e0b545278b3489a732245a58cc309a633c24d1c57d0b6a1e3c08d80a70aaa26ac2ec85d71346136c2fd89031076237c18f8b3514962d324d1cb4b1986348c278844c8bb334942ec89a2933b4c9438186ff27e21b641098a5d0aaa1d2c357877c92d70154222899d00aa111499286ef0b6a15f447985d909b625ac2fd49d58f2e264e99286ff1b564fc420d817d0e961d4410984c587ae09bc6bf8a6a888b0664a75954928624f6c546843301a6298a14ad093012a253202ac5ef03320a5402a8ee5027a506c22286e10ae6424c04a84c4888b2ee467a8121088a42424bfc7eb1909196e3f58bdc852b066402a813d0b6a0a54a0d865b0dc225363fb83a321151b8609381231751196e5dc8cf51476176c4bf4295a5620a52269c12712990a560cc84d3081e51c432d8707069e40346cc82948cb728bc2b985d70b6a275426d8a1114262a0408089b52a363202269c40f28e2134a02ac5b5033217bc37088f72836196c2be89930abe4cac2c38e3b1c6e27b402a85fb09b62d2c5da8c891a46101c0818799953e1e6454a4055920249ec02a848b113e13c45db928b1915015648188df107624045a580551a4527b632d85b51772349464684db1089264e47b8897098b15cc32d85b511f2264c09185fb1256240c203883b11e2296c26248978fd634e2370c5b50dc24ac4a0d865b0afa268c2af889693472d3c66389ed1a490c5e524831692530b5c76446e18dc224a244bc8970bf6136c5a58bb5198626d464448979202240c93d883b112e14242038b2b134a31c2494c65b11ca15f44c9890713351b8620a85b528e2134c51786e109b628445098a81134a040441e883114ed1b8651785730bae27542fd87071202240c93d883b14fe065406186e11252268a269c5b509be134c5428a391076240c2be8a32947316d43f58a38950b1fac6b04a839ff210cc1e3835d059d2a063f58cda93ab15cc2eb85fb1202240c93d883b13aa29fc94587eb1666241c63d4a7f8fd62e9c4d28b0293ab15cc2eb8a1113aa241c297840718e912664708175093129ee37782be862f17ec4958903076a0c5a53cc7991d2529de1c788c08ecf1d9c9ab4a75836e06c45814a7186f60baa120c5ed1ba61c1c06d824106ca0d32537cb0100aa2f52104c3f904110bbe20d817d04ca381c06d8841069a0bbc166420985f2385c1044a6b9b160d32532c4030695145e093851694c7383c06081f70749294626d8a50913b519444e4a5f8bae16d469884f1113e122c6944a59813a2962373c3ef027a258c17c83970eb245c2312c5ed083639cc9ed943102fa0fcc3738911013a189251cca3916dd04363fd810c94bb084c37d93f1264a19ec0384a5b8832381c13283f50dc2511406a823d00ce1e9c51e4a59a01a305a528c4e11abd293e0938789135e1b1c2018b2a949b0dbc488499599da26bc5ba420985f210541cc82088ff7074c3fd410d87ea19ac133841505f205f470b810d066e1db43ba8a6102361c0c60b410d821e0434099851d06991fee1fa866b04ce105417c817d1c2e07840ef811b0266305c3fd834c84132654038879304124bda02ac17509e23a5c0c3810300a9292e3b2935694931d54a9a4a3b969e26946634a058cf603b2289c3d1078e0cca02ac51307660152501c1270f121522460c57303623ae2143c2e5050d137e0db81b115f9111626d8d248333066422284df1181263e1c3898e93d32694660498f86f632e2460c5e92942182e3fa898e89bf137c2228199088228c226fc199088228ec22288c109be1fac50291ad0fe2355c50184050c15230651d844511821fc45e348c1888a27a451d91ad1182280a523c2e526c9290e3fa8b5294831fd469448c78fea315a3c3c38307c60bd40838786888b231c2f58445033128fe04780e493932e443608be28e0b1c144e4487789b621da4abc0d501b20092463c957033217bc51d89c7009e1fc44638a0b8fea2ef2463d41b235a231c2ed85b50fea506c2878a0a918f176c3f88a34809f10642f4949d0e1208443f1878d0e1609941fc88010dee013c928480187f210641328e071002168400594e70d6202e493a87d9096207843b581289003106413288c7235249d405c81e110011d3e3b5874e947723240cc4a39934a24c462249578332255c46491990f6528de12587429467136c2fd4957833223245198956946b2404481927b10764c744e64a33a33206624abc1b1081617a48d687e30f06) (ReplayFast.packedGroup 6 0xd3408e86c719d24cac4b08d6c89ab04ac8d687f318d62f7c6b983dd072615d45b885c3036a24c441d88a7077232c406d834d023a0b54a9089fc825713540d787f318d634446b185e10256211c41d893116e1135626a81af235a1fcc6358ce91ae60f741c9932b024615d46b6952116e1135620e830509aa0e8c1ed8387080206bc0bb87530b8604044d28e2d107249ec526827314263442527c1c50fc5293696b812b189129266868de31ab920d65978b431c5a23f226ac40109aa1d4e3f98b7089ab170c4d68378879f0b8416c8c6a86f31fcc76741d787f21b6437d8ad10426166c2e781d700e21c0c3a941d783560f7c65d8cd719ba0f3c26a884724f6338c41d88a5106a0de405181d717f928ee759930f0335075e14f82a103ae0f3410846af95a2084c36c939f0d5e046a51cc3cb14530f4417e8db6934736ac5d1489f8df60d3ca50859b00a5202e24589a28fbf072c603475393321f7a0ffcaff16862d944de8b6a814f1bec2aa805b0da207fc0534445888a4a2a33cc679101512c637d889f273e1e4c3a9429d9bd6350a139c5c3015a534c41e888510120dc417a831504e6198a0b9c3f904ca0a7494e84191c0e0784258870b0e1228a42d08172946b030c0639431177528ce3c485dd08061bc4a458bbb28624f6c061811d09ae4ad41a54a3187ca38023dcc3e51fb61d9495d44399fb649dc4ee4243965e2c9421c8b5e83c7106413283f90012036411e87b925f6078c106870b0485094e17f825287230b741c88428944f2e3c2568bcc93ab31746ae89d51a052896512867d095a3282512cc5d077a30d2511c1c70955287e1fc81970d9e053a50ac2e905c22fba509c2e70cc527fe4de957113fb35b49958ce893db113469749e9889a35b24ead3e31261274662a80ad16a107fe08d81fe889b13c42b6844c939b0e445fe48638bba218a1d7c5dd1bae0ebca3c49c5812e03724ddcfd5262a14c433d93c7151a1e5a28ac4f10a2920969f888250c09268e2ee94a2913b05dc2ef856d09e222722a9c7e50fc64f1c33d82490f2e154ca6241c387ee070a4d0c4090e0e2a0c1a749998cea1cf24cac5eb134110e626e85e1087124d649a88fa86f30ffc16e83789267179420a860f0fca045c3c787930dfe1d144998028909f1d7c3e54599909e16624c9c6ff02350de61bc842892f3046c307496d8ed6029a4b5c0ad1d6224c247ec3ff06e20bd44dd83b883e7170c05681f30cc5230655b8930895b170c35e80ad12623c44256424d88364c949f8817d1d1e28a4151824c861f15b418748a385f20cda41ac5c328f51ee613284110f711dde1ca898a8c4b47ec8ff84a31f591766376955086c70d8c50a453d827a2532267c5ed0836133a04ac055033202540db8a311182136c512409580aa16d430585b500aa02543fa8b48812b16d402a8199012a4c94381853d0bb218941fb89008c4b16e44a985730c4a049c48187f5198118963fa8cee8bb314f40cc809527e24c9437f87030b6a01542f787770f1e254c05385730aaa161c08a8625206114f62da88fc852b0dec16e91c906fd02562da8055033217bc04a813d11fa254c2b988a3052902562f785b50b7201540cc88fd0df6157c4a9896b024620d4423883b0bb20fdc9958095113e0be429e939f12c60d7c08d93291da517663fa85d892d71fd45d949538fea346a47ec0550fea23f2480c9d527e116d6958840f033216d40be85ed29d64c949f89281013a19ec48083ef01d9240648085b4920f0e2c16a4901881e17b494080d327b653ac0cc8a8d14c610ca2dac5b507de066402a89010ae6175ca1f895311ee10bc09e88a306de0e744838a230fd62f2460d840514d21e2449588491062224495b816f0a7e0bac2a68c9b044a132c38390c2920f1fac680490386ea0b522dac19900aa16d448042d585aa26922dac573287e289451381230fd633542da89a492031fac6a8480d8b162032466ca5904dd23060dd81b71691228e09381231755227e37d88210bf7185c2fd4877882a1f9c451836c906b531ca0f85088eef1bec99293f10e061d4e3c7811b014e26aa312c1010206333a2fdc70303d517de9ff862a8be310143c485f48bb327a45a445b582020e3c41a44e9870e0f6c21440558fea0152270c04929a912764369390888b49f41dcc3dd07fe2712177c387155101563f882ef077201542da819916a634dc62b81b70bae15cc22242ef8fe213841dc831700aa06645a98d37036e15cc69b8ae70b9e34c4278932527e2106c5a9817d089a332c177824c8937128c24d849c888b24c441d8903088913861dc805511b50ee61dc83170332136ea758624893320e424c883c877301541dc81b709a71fc42ec43b98fe201540cc84d309b6175c2b985b513fa1764498883b12060ee42fd44db9aee2db463486c113a2357a269d4eb062d111628785fa8773136c4bc431780aa111418b941b133201540cc87f116a634dc28781230ae6176c0bb85b50bf6241c495890119960ee49958a5e862f0c5c254c1b703621eda18bc19909c21fc4a3985f1062e136c2ed89ff09524cac36284e9108e20ec4e68931137a287a254ca4d09510c5e09185730bb605dc1f985b50bf624ac4808a3507560ee42698b271442122c44f84f10eb22d9c48888f71626173c1b78b3d03960c5a269c5b50bf6240c41d84d31d2e)))) (q (q (ReplayFast.packedGroup 6 0x1d5456142878a82446a121c765021646fc9579490841b480c2a0917e830b18ac4988d48829f161c9c19118824b0444092814f18aa2e3c2078b252656318408181851892101409089bd18ce17a43f1878307060eb20c2d32b171e0fdc1cb91ad0eb2161c63386e717ce15d409183952195053e0928185029e4cac1068aff17a618ac081883d106229742f48229050d0836092814f2656103c0c2820d0bd2524c11487e30dde1e341218129122226ac1b7839d0d620a741f48289095a340c4bb8d58853b2d645a18b5f162213742f082e50d121cdc821931c8487090c14e428999fa3524140c12107062582106c125030a053c99581ff233229642fb8a6282e315d43ad414f830a04940888bbb19ee10140908171191e053c68e85d1041e42c469a8575137a41042f88d2f01fa13bc3b99000829f04440a74171822205c45dd4185824a1b1409282f9082a0fdc0888bbb030a349c6f58c8f041e34d4091857516a20fa41408e992a4234bc3b984b521ee29fc36684f9025200a43f3820d0b4a1ef44b181e9066e03f40b5882f1076390499142818ba2270c1cc8a5f082e530a0c2c1111a3a053e69384ad16a104ae6df91af0275049608881250ba204ac62a8b8f188208a4a9a8b250baa31743aa814f18920d3498e414f964a04041f285d12a6a1d5410a8c6707e61d645f3838b029e30d408f844d18c1053e94582df1d6a211c1dd9338825704942e88111025606146648ba319760fcc10a953502421dc409e8ce314d61d544248805070615d44de878919ba1efc0a787310e2e430a0c2c5d105020854a9a8755030a2bfc5d681010c7a0f0452e41858ba254d43aa82290baa0854144837d030a0ce21beca491a1a0d3642388830c790ce668195711ab90a265a18b6b0f120caa140cbbb19ee0dd40908b5102020e8c13ad2f1129904ae09285d1022204ac6648ba316760fcc10a83e90eb21dc46718bfd023e048c66e9383072a5482095c1250ba204441f1812b04ea0fcca4c95350eb21ac43aa8f0b05022dfc08082e50716072c18d88871112219c40482850c56098c5e9811f172d0a062e895350eaa526435883f30eb208540808281023e04549e28c29030a307a140c10107c6273453782e50716072c18d8881110e49ec433852f076e0a1213acbbb1a4e38140c2c5e1071e04041f181230aea410416a816b076a162c416882f106649ec473883b1106249c0ca85490a8e061418a8319099a134413c82810f361cda0b8cdeb1a4d04ae09285d115fe04ac1f9821529321d6453a86cd0dba2c44785811f03d64cfc17281cb0b0e4e12095c11116a10496088812518aa316c5c78c41164a4b5c2e18911134a0dbc41c927b263a31248d68c67024615d416a41258222049413a81710256103c143828906720dd467e433982020fa41448d4319fa178420282f5263a211c41d888310d6178c0c242898b8612b44ea8d030bd21014090949f051105c60b88274850f289c5e2427599a212b466b4171882a044409591ad07e61d6478581711a9a306422692ab1a92389473241718d7a24c405684ad107e307c4338286825734742568d26824b044457f8b3b024a2d445ac8b43081e090c5af85e106561e0c22187e30e12166ca4c93cb2a69049659d811116a22d645af83f309ba1d6478594fb1621044608887f30256354c0928d1104ea05c2177c17507fa0f7417a810127e21e0c3638289111e22442c7883b110620ac9ac818485070ff41ee842910d6229a13acd630bc210640d789ff1ae617a410787e30f4a33a2092c7f3022204940b8cab317bd04963f9812b1aa604443a9837912ca040c6b6811f8ede146436686dd0ed204a40f541118fe604446888c6b19620f3c1ff83dd06fa2dc40da83b9114e20ec435862b13f904463f98a8717be32c41e78c6b0256354c4c78b71036a0e4c1dc88a7107618ac6b6898d1ae615d445488051062229443681750bda0cec13183ff07ba2b64674810105060bbc6b1827502e202a4052811d024a047c179834d10ee17cc30480c30f06216c9c882b906721bcc37a81110f7d2a1e3f98c6b196206bc1c98ddb077121ae0ba886a89d32d640ba84e8950717443b9810f08b6503a4c7c3f71db921ae08082f504e913a65ac8cd1131e33f408084e905ea21aa528c1cb16fd28c66d18307083a18fc5ac8c9719a2263c67e83b905ea0404435c275114d1dc65288ba2853b2f1414e8c96838b0fdc0e287d7141e4bda20bc3f708321dc420b486993ba5174518476f960a14642aa876f0e1607aa27eca5f27e1130e9e384fc86171304261845b09220092141c83b29a606142c7830a841f083c36686dd10d2071c3b584aa841f1744a618b0510d61dc4385820e84eb220c41d8189030a0c5418c858f050209d414144178ed629fc09492f7082e0834038414f8e121c2c0a74a818bbe17846ae4a7f8ba2071420b811a94eb2cbc6f58b5e94df2fbc6f58c1e94d732ec5348ce294b327345348a5894c732946f58d58939b32ac6f58d5c87130e244e64a5f8d9a1b7408d49658726259252ecbad10322f6252ccc831bd6340a528cc771bd6335a526c6dd10d509ce0da817507ba04041394a258ade5482509c441165d090e512824289ab1424524412b89aa1fcc68883fd18d60f740958bdf083a42c45b881b51262198c41c83cf111a32c49f880db0f06) (q (ReplayFast.packedGroup 6 0x349c24584dd14660a8c69a427399922d4408083e505ea100c1ba83f9031218b441c883d1a5e223444285cf1b1e18f469a875509ee1f6436786df038e09cc31c811d0a5a15a416a42739776048471682b283af03bc13982ef19a22cec63b80a7133a075c5d142ef98ee32ec6748b3b036a0dec17083a322210bb66888cfd077a340a139c38701de029c1d1827315a2173c08a92c920aa109c054427381de0e8c1c380a704e6392457385cf022a4b24151858702e241a2139c0ef07460e1c05383f9031e06bc08880a90b9e1f5c50f8def0f221d1c4e5800481df03bc053821315a2173c37e86af014d03be05380ef04e634ec6478cc91a3a349c5dd86f116a2170ca598a351a6a17746eb88cb11be292c69785cf15cd09ce07780a70fe60de46748bdf16e22b9c0da85cf13d103be0c780ef1a76323c68e8d270c7e0ef2077c4010fe60de46a98ce901de2dc20c2cd5d150232ac6b983411a9902a608a827320524e3c59d40a78152029c1fb8e27014e02a40c282ed2656365c6308b8f11ee31244a889bd0cf2319a176c18518aa029c05484b10cf207fc9958c4918ce2e3c63081af13790616958818483ff12c40ff4185814e061405482ed03ff0fdc99286790e0624020c2c18505da33dc5dd80a707ee02a433c932b1a6a34bc51d80c31a4e031c647834f0e0e227c34182d0830b029c05482ed216254e46d983dd2656061457f8bd30cf237344b041858cf207fc26a93ff03090bb605484b1014d09d636b86fb1c4e15541e1870313321f8210bc0d5297908462e886d71c4e0f0c10881f39c361d12030ce19098201843f140a7a562029c05481f3042e315459281b51892310413a83ad18ba319c141c127069909d61d18c41164a040462a81b5070e31245c7812104e9085e0f98c41164a31540da80a7189218b463041f3814e02a40f98cc9167632ec10b8cdd0506063c59d81b519760ff41ee89a3062a31dc35886d705b202442744283999232ec59d821719ba06d40888b3b036a0f74464819718ee1ac436b82d9012228c210bc1b506f60f744b0862b024220ec45389a3077231da0f9c0a703e602a41808217014e2d4467b82f506ea02a469787870f72222405189d1118a347417686d71155085e0f980a701520a0c17790b10746085c180c5cf264a0c541d686d7099d085e17a83fd07c604540da92c916ca37d46fc86a90af6220483482170b0e098c50942ef836a2d0a141c1f3014e02a41d18301072e36ac17a8387076e0a0c16c82ef075a46d21dbc3fd165e0ee4452888d1b1e2dac1d6c6fb27e2065c36881c6872f0e1c5a18dab1b46320c16c866319fa1b5c18a4301870e04549648df51bf20c0447e8dab165e18b46524301a5920f8c5a18d090eca15ec8df93110486233c41e83010106221434c8a1706350c5637d93f1264a19ec2aa41f3aa72029c85883a3232a029ca9c8111015223240f94273822a4b2481441f38152029ca9c830721620e8c7168db3022220d408081f320521b5c0cb811483e707cc13988fd192d07ce6418cfd04c60b640f941119b9a14f2053c43f014d03be2e189ac814f04441cb8c55199230441c581cb062a54e4a598d3516a231541f180a901de34bc37d85fb014d0e5e18a811101523a641d49539296606d459d8b6b0df615d42fd80a7022a4b242c3906886730b8c16c8bee862b04441d48e9901521bec8d685fb014e04542c3902922564b249c141118152157c088430b837a0c2a0a7c10102d60ce416a411181521bec8d685fb014e0444a9c8397029e2f4c5d18aff089a2f620a7c14f18ee0c546554397999234d44f68b50829f053c16c8c4118ce0c569648964829f04540a792c9204d0446a1893db27e2034c08d81330d2a07749c640a9815204449588d3a81c34e5c7fe80e086032ff417a8c06829b0c040b0814d1e2d0c067b5814b219d04965bf81a9162102a695880a882171d543df40ef82161d9494189dc815304940888c55156650c45a88c8f0186349c16d86f101520fdc0778cf708064e44437886504de3b7468e426f87d25252077c111024a02a4693943101862acc6478b5118aa09bca598d1d1a6a17741be40a99566323c69386f118aa098c16d8b5107d205d49ed811d2862030c6648101060233dc201837505ea4e4440f886f10e2163c2cb87c30f8a20ec441889101de063431e8315069202a40528647037d0c066648ab3191e349c3788c5505b650c406980c316a24f6ca5981331a6a0e3c2ee83011a5e0df468e80bb08b613f4260437d87d21af4056869f258a51f2180c9dd10d223741da849c824b18fc092811125623152092d2b102220c0409285ed08362d441f48ab328624f6c7398c8f01a60474131867d1a3a09bc858837d12c204c40558d2f037a2a0a1becc8f19ee100c8588b5102ea106c1fb817d1a6a349c2ba81270bba548469790f70d9a0ac417984c485631e2409385751b1e223c44a881d11de165c2a4426f8222174420d85ed07ee05f433582f91b764f6c26185af026e04bc2808d350ee643dc25a85750d9a297c014826f182e39b4007867f25ee0e6460881e9066e0adc15843018602365c0924301860204941d193db06be4fc2180c12515660c021a6c1010aea20643c485dd12060ce6406882c8603044464782db022233241c79110853b04bc0de42898b7e0be4180833101fa) (ReplayFast.packedGroup 6 0x17bc99585870afa04f427fc123212513f602a860a89f31fc450544f3817a14ca274c7eb16dd13563698744898b0b5c52243179dca0c5a1dec1b716010c5e3fa84c5077a043c18b44c5898a0ef44a944d1a2e61582262c199077b1fd426283bd0fd6464c69c44c5898a0ef4085919309a206b40d9899a89a313543fa919311e64a2c423883b09a113561fa91d1017a274c10444d1a326266c42f9497031203f47fd84291335133e4928742898f098c16b9484898b0ef408784b7a32612d63fa88f8895b06e457e449f8b6e16e4581445ba516211c41d8971148910be2db8504877b042c08787f114161fd42f789c7265634c42d9857716a606b41de85db1482143c42243bd8bde271c9958d3116a606b41e98a41118e17dc94542f78eae13cc3c282f70e91085609685f08217085408587eb0fe231ec63c82eba9fe025210ac10b0fea31c2085c10f08b60fbc10a88f7012a127ca7f8a2b085e0dbc1ce810b095508b62288ddf259a54a2085c5db0fd615f46428bf30242275c2028ac7109203f41de8831112220142e6816f08a23fec65787890be20bac277822d021614d2255c7eb166508564ac8a07265606c451680950b720f4c2e882152a6a1d543f88ca7186e32b4730862a893f06c40db8af088b7116c3fa890488b7116c8c9849d8fea23c222dc7f508b5123e147828d0981116e02a8c8688b30b6c38043c18bda106c73983b7837a03aa087c10f076e116422d8199091e136c1e0448f8fde0154669445b821e0edc22c85ed04520aaa22cc3b7021e2a344f08095151a17b49ed80ef27e24c4c38192e91b2e17bc20b8587049229cc3f58ce0882f17b420d85cd079e373a1dbc10f0fea0a743fa810f076e015466043b7821e1fd40f988e4849f0e5c52b824f28a10aae3f587f119d90a763f88cca84931fac59f417984463cec60b410f8fea05e408783f5049205e404a80bd0db6468c075847d0e89043e0cc810f055505e620d8459053a0fbc93c88f72862034c20d85ed1ce64f6c7078179002a29547a2429d88b202542f7845b082e025420d85ed1ce64f6c247829d076d123e04a85cd083617b49ed8e0f1b9e005424783cf0eea1db473c802888b702542f7841708b250c49ed81ff012a116c09793f10f261e3c03b81a688b717bc2c393db1c1e00544cd8a7313611166aa4845882d706dc2bc81030c5605ac1c18c4c88b3066422c85ef082d116620d85ed1ce64f6c09881bd2862034c4ca93f10f221e3403b861e887f0eb40de83b6885318744d84417931e271a1e7c5a9079d0f760ed9440879f17348004249883605f499293f1049219ec13480ec8783015466a41f3a7e217444cb82750dae1d2c0f9877c877b040c65443b784e64fc2155c0bd07ea4fc4992867b1035069e06b851d037a187a087c3f523a2099c36d810f234602f44e988b90bda106c0e381a7055614742368564875b04bc7fa430988360c243b186270f2a04dc3de83990a450aae0d380ab0ace13fc28e42a993f224c20c9c17702420aa40c982ad0556521a1cbc0bd0db637c452b417982fa05e446683d6870f06a429d42a388020a8a04ec17d08364c949f89431013a4f6a1bcc2f508064d4426343618b8a11aa139c7930f1e01dc139434d880e49c21a0c0d1059d0c763838742862b0f8c2e1896b077646e2181c70729fa10642198fa3078e51148dd82ce86030c349c586530e790836106917f0d0e3ff424f822a85df251414242eda682185c95442a3835e2552139c4c125f2116428d424d9ed244bc0aa906a813b02741814213a2aa3cb40ae9034840b01d497a808c830b01f409d40a7971e29445d1400f801e37fa027c08b010e0092004c0a707a6029c004899d009d043e05c8d7a8153043c00a404f809e029c1268009801251cc0534009809e02a4004818483af3a3c36c874f04250616a9c80a704ca0fe420c8801216204f46e681d71c160e9c64f8d9b040902a600480a91bc20e9ca9c81d7009e19e40c2911084130f3443c41d7827a1b0a0e2c3df119d02a6053804f038a1b640548e491775071674781d307f21f5c3e984b70b56166c2d0876b1c2e1f943f181118cf600a2054c0a7009e0024a9c932b1d1e1b6436781c501521dac03881111bde283c3a381d6822354e409e81111a5e1fcc6b641d7814e013c0e989e4838b029c02781d300120fe436786df0152071409e88bd0bd2071c25583370dee0f2c17d83611cda39bc12d41c5838a161c08890930aea35a20e2d09b014e1b7c367804f038e12ac00286f70f361a4484a41118b0e424c2b7875a8153029c36c800902420442004c04f014e002447b80a88013002442080d9047906160c28a1519620b746164185991e34ec16f8c108153013c17c80a707f2105425895391d1e4cac8d680a903ae385c0f5811b278e545c4ec939f041219cc0e2831d266a06145bf41d78b42169c52794e0830b3a640c2858702e2040c88c8d2f142a35b20c2c18512ca41042038c8e8223320c1768bac81df383c3c0404f814e51cc02740a996b22dc45978aff077a2d7a027c0a901de013c559863e809f02a420c80a704ca0fe402780db0bda4f749f8404f8152029c027811081df078c05340a981de075c1398cc919ee0dd41d180a7133a2b44a9c85cf015109ce07781d7191e34740538cf71a762d442e183a304e618fc66482f506ea))) (q (ReplayFast.packedGroup 6 0x22142a2428587e628b43db809509520f4c9868a5f1442110c37787f116261314593418982d6016c059806f09a6256415585b9136a2a343d9416b8166016c037816b021e06240db82ab012a0f4c11485a50fe216e45d28cbd188626f418b8cdf108e20ec53e932283131fc459e416b80b601bc29c827309b60a144d7810102d620f44188a7703110a1625487b70fe212f2139c26b09a605ae0db85b902d509260d6957080b71fc43fa805a82d715cc2fd405b849202cc0b5806f19962d4c6488573012a16e44da85fb177a33e40be85d100de2d4c2f693f1264a0a2c3c98a5f089a1f4428c805b061613eca62424980de07b63f881bb836e06ec5a9416b80de236a077c38f029d01be24e806f13423fe41e3843308160c741a787070cea0b3c1258dac80df1274a39849d01660254a7f806f08122a3451780ef0492042c30e85b9080e1424423883b0fd6311431594d319c2028c13940ef893a02cc04a94ff0ae601bc5468a2f02d6048c3f5838f01de0c7c59940ef871e1fac091849d012a53fc2b98539080e142482088490202041c4188b6902de15e40418a1108a207b41cd80ee83db2ca41318599162a173c16b861f000d05ae24e80b3012a53fc2b9806f151a28bc204849f08e227d41f289a5107e219c3f5838f089a2e6c16a8bd70c6204740b5839b0eb21a641e2803502360daa0b5c26312ce141416b892923960a12077c699090a4f8412f406f893a02cc04a94ff00de28bc077824902161874203852f10924adc4488831108e20ec2b981230bae1fac65f816b0f120e0c670837f0a9a05bc2288c0108be020ca6d40ef945e03bcab889f112fe16e44da40ef945e15cc24f84710bf627ca037c49d01660254a7f85730a7217bc087832308664fc499293db00de366433d92fd01de383c2c3915903da40c418990f08647043c2b985d70bf206dc4f88a1109564fc49929431024e100c3c186ef018617c4363427384e60c8c3f1461f818e21d47f584cb10fe460a30ec7eb174d17ce30d89a68373043c0dc449d8be612743fa818f283604ac2f785390ae2025413a8587022a40c430d8b3514e6331230dc101020e2d3224ec5f3031e506c095849d0c331fd4472449d812a17cc09185730b5216e40c7941b025626d416a849d0fee0d3c38385790c131e3c2fbc0770e8117ce3fa85f70c1206dc2f980948c1317dc2dc8571096a02540db8dab264a043c37f85fb104e18c430a45fb824e240a2fbcaf5012a07cc2d445f3a32607cc13a8b9d089a2eda2f8c893112a201c4778ec68447088c9f845e3822e1d022e7cb29167e072c58a45b780aa2f1a28cc7f11a6101be219806f27b62a3499293f10a321c0c97e424f817a1b6c12790a280df035ca0e806f01d116ce34c9266877b25cc1cb407187f21b6437d8ad10fa61d043a2859b0c9a1c0c34c8071005246943a583cd0fc505ce20c850f1c0e05cc4ab86b10dbe28e40059288836306c41de404183be01022d6c57514050c2e2e6830a824b535c09245158b7a14521c8c3ff072116a63fa899a898f100c26345a78b7e3a4a0f9d19303e5168630d8a228b330e5c9e145978b7a1d9a287c0b90a1d162e2ed8a808af318842fd43178362275a11fc10b18ed02ce182823e81630c1418b4055892e0152001c0b3000602c2122c245000d079e34e81e729124e5c85b457781d207ec075456b8ca61de22b3c5d70bb62ee22b0c23304623de2282cba703962e0a25dd25b2492129c7e5449185ea0ddca2741b983722e740d68b34836712440d681b3169d06e60d981b915e512b6340887e892312b45dc43f7892a37ea193c5ad0ffd01061938040816f106470383f5017a02dca738812816f0fd413280bd016e143c15088ff0ace0092095c0950afa04aa0f5d4ef02dd04ae3fa81eb0a0a0c1409583f70e0e23241a780b70e821b4c364811b027a3fd42b543f787ee07ac8c98505060a04ac2f784910a72048c2c384190e0e0d3c849813d12c60d7c1b2932905f24a6c9f7449183d60c1409584911192225a248c305291a04aa1fbc1eb23261414182812b291a12d20f5c0950a0a0c1409585ef0afa52344e384f907ee4cac98685d10ac21b34410820f0e16161c25d915703d61c7c09e909302460484687426b8fe22c1a05bc26b01aa124405b80a08ad7013c07480eb01b206f22b3c0d9145115960de84c08ac3185c30c8a4c8aab3ba41948ffa8a8f4b9443f453d84662fa2299cd5b02062d82296caaf0051146e34886970051146697984168a1f09941fa87a68a0b0c14559812a89ff01f40bc423f821e08fc09544c98b320d3225bc12d21c110a63af8d992582437a11fcee5283504ae772812a831701e424241898fe22eba095c12b062e042c08787f5012a12dc21484f3012a1fac203919310be14244258873108e20ec62c8b5507d206240c580fd0146101c8c988f3018e377c228932303ee1b24a948c150eda08fc26385fb104d10a625b84070a12211c41d8095232610a42b9812328b224ac2848849256e211c46f81770bae13c454f856b09fe2d542648c9c89ff516453c44299a662d341f68428899313245a544b7896e0252095c8db02560f4c27e412b91b6043c18b850f265617bc28280950ba215cc20a83f70a72161c27f8e39282e1f5c52f86cd02561f8227fc5390bde15f42c384fe8a1f043c27c45058a72) (q (ReplayFast.packedGroup 6 0x33a222bc01319d511560098c48887b004c636443b80262e3a217c01318a910960098c6a87f3004c61443f380262ff21ecc01317dd0f4e0098be6877b004c5bf43b38026301a1d7c01318210e360098c2e8713004c592437f80262d421b8c01316750dae0098c228647004c588431f8026138a18ec0131ac90c5e0098d62861f004c5af430b8026340a181c013165d0bfe0098caa85d7004c65842d38026323a155c0131aa50aa60098b70853b004c68842938026335a142c01317c109d61d4898b12f625bc81441f3811e07cc0754249890e0924242427396a606bc58042498b0a4f220f9c4e725da08040f983f10526037c12d8249138e06ec384878f0a3509ae3f687f316e909260f9829309ce080406f869904b5084606881af036a2c0a0f9c4e701b208f403382ff1025061e3ba82f90732076c1ee833507b218ba068c0131a7a276c0098d3d1a7207cc2c28d3301a22efc09182111a4209245aa917703524e047068187212109260098d3903e634f42c28d3301a22efc1088d2116aa06a4081902f1bd2061a108c013290234f2068c0131a7a179c0688602841f034c27f841b02fa130c09781330a02013c0d384550b5e192c736869b0d4e146a068c0131a7a34e40f985851a66034469f85c91a4250c49ed93f1264a030c08e8d2b0f061bbc1d74187820616fc2b784f10bbe05dc24c849b030d0346009820f0cde34f2064c0c901a20b4a107c0131a7a171c5aa8d3304222efc1248d391d7a324c08181a9080e083a124c0131a5608445df85e11a7a171c6998b55020606a475e91ad192633ec203857b140108460098d2b1a7a08444ed8d388423004c69e8b5502ea1724690848b0b8e34cc2d8859b09e21774a18841b27b61f949f8810301860474377878328f223a4476883b11be226c403830f0766135c251818c841f004c69e85c71a6616c43cc41878352061a0f9c0130c0a34f20f6c64b1219078e7ea8d7c83af0f7c94c8dd483771064a1041b9a3aa14dc8fe41b78026002476241b380f23cea0d8c5c90849014e00983f90012115c1fc85cb0fae1f5436794b100a64d0418841ad8026526c00441a183422e843af8ba683431d8449b4199802631549bc8cc8814f004c053419780260e24664838d182106560ca8c270ec22fe20cac75f0eca30020c4c013034104ae00987ed17c1047e00987ed1775042e08587ed14d9042e61887f3182902ce0098cf72ae22eea04ec013013902c62b68514813b1f7c62440958026349a037c3a50865016e0bb84c880ab0dc41ed909e8027004c02a80b100b601bc1558095045217a404e406f80aa4ac402a840f00b602cc09584d30bd209ac4d787e305ea0dd441c8783111a2c2c3d9844127b6256408e8a6480b701bc02a805b002602c408f82eb021505ae206945480df015402d840f023e4b1c037411fa92606644ae810f8d2a1352037c05b002613a4217806f036e26bc41c927b0fd615f41c782d5023a1a643a18707195e4a2c9ed8bdc813b1fc4672405b80aa103c96380550866015402d80130162027408540b1a91a02c2085c0130fd6339a02dc05b0866015202dc3050026016c1d2810b235a047a085c12b00aa004c8d684db09be042c2da89af02020f4c2e8883d0616043a095d1ad0165047e3f88c2a821f004c3bf410b80261ec2059c7eb002610ea02dc30500b602768d683a480c31aac2d7405b80aa0c0c02a830500260e9454684df012a53fc274805b00c201bc9458847107626ba037c01315090186009865a80b7004c21e40558fea17bc02a89c700261ad4030805b053a083c05840618026015435a91ad00c201bc27c85db0fe215f452189ef17ed01be2f78055138e016c2e8830500261ad48d685e902fa4fc420d83a30fee01bc0cb81150afa186c83485530ab6067a037c6dd0d9a071a030c05503d9016e27e80558fea004c037805b01661bec04e88c90cf2043c0858cc3173a4a2c423883b00aa09d4713899707a61b5c1e194b118762cd441b8a7d00c1027666380b11566075c8c9932b0ace314c68d94031a4a05ac5a7405b80de004c02d86fb013a084402a409d80aa09d40f98d2d17722d3c8df862d107233d493d855f0afd016e1828013112e46b4413805b0b5226bc41e88850c7a1d5477487ce80df004c04e80b300de232433c81b880df004c03780548167186444b88c90161027602d806f013a1bec108409d860a016c1de83fb0b5202740d684b480df004c44b81f30365016e00980558332015468d40138fe2004c02d806f01662acc0d8812b23320aaa059c01300de02cc0dd812a81671fd466540138fe2016c0098ab3083201bc059857d036246642dc805b00de09cc3d98123135e241c41c894f24f61d641008195078e3b5a059c05b002601bc8cc84d280271fc4037805b156613e42f789c70bae290452181ad01662fdc0f188c70026047c305857102d5004e52085ef138e10642eb857102d6182c2e8818913d61d543e887d50dba297c98087e30252168c00941898fea14620b5c5b9055102ce03782491485016e059805b00de14e40b5818907e6136c3ac8285062e06dc085809507a64c3452f84430dde1fc45d28c4319b213145ff43178fe201bc02d816b031214e426d83f30eb20a142dc81b10afa0c5c4da8123120e2fc218bc5b7170226bc08083d30ba220f450d830baa6a) (ReplayFast.packedGroup 6 0x19fe91c8fc1094648ba33ec1a9169119e62008b7882cf059c8494675875e06d4191465b8352153a300c1ab1ad516d63f480ee8b3f1fcc33c45978b6a0b4c20384d28b13167c3c54515894a12847e144938012271a050c267016a0284249892089af196c5a942ab871e4102140c1010352540a077c4d71a3e0aac02c85311aae1e0c077951f023a0a0402986050cde35142ad85c71a9e352c2ee85970847108ca3c428189ae3b9468f40ef8556135c68f8b5b0a621e0c02c8d57178e06a414080530a7620e44468b0b19fe46b46a785df024603ba140c2ab09ae347c5ad8bc7035201646ab83ed0cde23dc2e38cff0502352a26bc4d7055614542c28d4a8a2b140c28a84d70b060aaa26bc2ab0c02135a28ac1ab1a9d135e3f68d5686cf17941e6826504d21ff4a1041ab8b52196c2268401031e14e40d583df12ca040c2ba83930246531c15181010fda21240298d711062224440281c30b7a05bc20a84190eaa020c6858ca70f120a5416c8a710f7e30941b381ef0b1111362d4867517aa2c042ba84d7036a37540818451089a20f420a805311c2070c28a8be28ceb19f4a4d86748cfb196c2a884d68cf31fb45f146758fda35c2335c053020e2d9a2d4c0090b51196e32d80090fda15ca32dd49b04d517be00485728b131a1c6d2414f829e162416a40ef8aea03ba2dec5cb157516b606994308a93002454689c689bb12f40da856e87d34f4c037420f8e1e276c4dd40ad815a083c3879321137502b63f4820f1b2e3f546548b330b7e040c7ea820f1b2e2ccc6518c3d29d6326c61c84dd09160fa405686bd1e8d083e1078fd50fe6322c288c5e70ef514061ef81b52a41135e0da83df15bd083e3f9820f0b96130e3f480d0841f135c2f38413034604bca5985031faa1c3c2618501129605f42d7820f0d564c92107c4131296179c0d194b31faa083a26bd3db1faa1c3c9f88d7d0c0a156c80643b1801210f21c4c3890762526c59443b187621fb458d43b187622c9c1c480590fd22ca202ac121035e01544db88a50b264fd21d8c3b107124c8426b43b18712384c59183b11641135e1c48b210762276c59143b187120ec4a408b1c87632c7c2ee84f107120164594875f0b7a1f042988783262a1bbc387848b0762226c9d888e9020e16b458b88f716310ec624585dd09e21d7c2de857b07120ec40bb8aef2a3e218408e80c30a9223a447688df127e201c28a85110f96135c08285ee8c9f1fa4154463f801218e63f4857c8c272c7435d8b5c8b9f273c5c586bb179116de4e48bc689632c9c50c8b5a88a3048c0938bae87ab417c88e81551eb50d8e0a6913086a73df40a590da849b09341a98f2d02ae3c021a9c15b02c240d2149c2f502024b4a120c009018e0c0c2be94730866169406385e103520e1c0808839107a49ec442931d04820e6c1ec87612921096614984d5018e08fa120c4db018e15b2103c009138e173c2db8393071e1264258836f0f461eec8d6809509f2177410384d302460904169834d10924adca3c854d0a0a117c0478699006a278c50e8745090a11443754241840e46b420a82f90e0e096430942078482081a12cd47f12c60f1c1ea8352840f4fc499289930bda0be4103869503b60ad412c435385f21c1c100861313860d4c1b182d100c63b4a2b2c0770ac918be21e87ed085d187e32786550e890f5e1fa83d7147a009c05c861e80a3014422e462d871a18ae3f683ae8c4f0b4c0f8854482bf057c38887210e6649a230fc3c51cd118763f685708c334a2c18e4611888a0c72306c7ed0c170b4c9458094815f00c410f86110c8e18340578811101e4bac48581d1019e0de435045ff806617ba238c5e526de17fa1b3cb9118c626f4634405380a62e942848ced06ce365c665436788e2014c5d28367187a334a1b3c053174a11c47ea8c7907fe1424676839308360d9c59e8c43036a261a284cb3d08e2384c2388053174a1fb466585c507da142467287c719be1d7c2d388e112861f2ca398c3d137d1426238850908e2014c5d287ed1996547c59e81030a0604543e386ed0af61d7c83f855b0a61014e59e81a900a5153e2ef81230a9d14269908cde80a7182c6658401167a11c430c8c4300a6339428488471076375466f86050b0a11c2029c47126421fb40298cec8c3311c430c89db19c918663058ccb08022cf42388509108e20ec498948119a5182ea3985d988e2179402c866f14ce33b42e386e9137e176466f4013802637722fdc01325910ce600983388013004c00445f9802627422f8c01310b117be00995368bb7004c8f345d7802637321b9c01306e51746009930a860f004c18345cf802642c22dcc0131bc116de0098e988b6b004c6d945b18026388a2d4c0131c650a9600982a48b4b004c61a457f80262e5a2bec0131965139600984e48ae7004c6bc4571802635522b7c01316e513b600984ec89d7004c275456d8026320a2b3c0131685157e0098cba8aa7004c67e4545802633da29bc0131a2514660098bd28a0b004c69744ff802635ba27ec0131ab913ee0098bd889f3004c69a44e9802635ca273c0131ae9138e0098afe89bf004c5e244db80262eb226ac0131745134e0098bba8993004c5ef44bd802634f225ac0131a3912ae0098d3a8953004c620449f8026334224ec01319b9126e0098ce28933004c66444718026))))) (q (q (q (ReplayFast.packedGroup 6 0x4842028177031e15bc18e810107ca1784a8d8169263a0cac423884b10921e0c41d8883100e22441a78443134a18f4149834904821bbc2c6858f015e1362016c16b00aa002429b812101a206bc1bd83fd03220a9c52d94a111920d3c335843d0baa139c3c1831d05c64c742ba9041042a46cc42588490b2a13d41dd883111224adc0b78a710a9a00bc230891d005a03140bd41918012034431f800901a206bc29b837b0afa064c45283b902420ff40c883bb072218641c6862f109621240e9887311220a743c187890686139c18e8ad3018e29ea14eca7103de01fa0c9c1af001249ec30c4191801215f429b80d1053a04840d7837b07fa064c15988a503210a76004857d0a6e048406881af06f60ff40bb83bf0b264c74158884924f6139c4188891114a17a41a4834b077207bc2d887830f4218bc0e98ad30fc605bc2d580831309015600480d1035e14dc1bd83fd02d6115c17a83db074655c427388c90afa015471681928407184421e416b8bde080c14e816b099204842028355062e178414082a885d74d44423834c82d7124c0b594eb084905ae24982a902ea080c14e835506ea4fc43c185ef02d62acc3e0837905d50d560298ee5092505ae101829d023a048409384c902d613a21a0c41902520d0212bc38f00a5080e2a485a909561324004820303520aa2101c573040623dc28442038ae61d841c78305081210c421982a907e20e6c08085da837b4a2c080916e81c34174392905e81ab02249db4011881610c41e28fd500de095c1f4820306aa00442e48a6711ea16242d1813d097e03ec0de401186aa01bc20583e90432095c21883c727a610cc93292c71faa0a9c04789db0c0a03a4075813d0b0a03542a386ed01821214008802b0096092c34c86e90a820e2c07089bf00a6417c39a90788a831ba41a286a7137e4e641a88085101e242c067910d204a0c4c872438b828a05541c58f151e1a09ec784438b871204040d48b8686ab102c218806f07d2080c12b83c524ca3f5404789db01d203ac09e80d5009a009406080fb0b46299a1a8c3510296051c8164351a11e055480b42578c0a102c9e98256859b28dc16742578b0a0452070c1e7009e03820f3c1a103521d843b28b6881c340840a58f0480df102c0708431078e01bc219835d059a035416783c906aa0d7c1b4926503ce4b1c42b8ebd0bca299c35582b706a2179453386e90cde07942ce85c701f61bb4027802304ae0e2c394824287170f5439a824286a3179453386e90d0619bc2ce85c701f62c3c027901f206a0c560a58f00856f045415b8f8884a70d1c8c442438ec21d946b841e783ce038420592c710ae090c59f41e781c2102c9638fd510ae079c5d382438fd23af402941e783ce09c4037843306be0e6c070840b258e215c3ca8ebd0bca014c53386e9137e06a488e909705ca048c5fd41e788164b1c42b9265188a1fa44d0805281c310cc4d0926501c21764327419f871e0e541f940e1801203841b4838c81c3215c00484571ff20fc421e80e1033e291c4d08572833f00242b7806f04860d940cf81e684873fe41e380090ade102c77e81e783520a12070cff907e20864004856f10ae115c03785410eba3ff407080db050a079c0d4895e83cf0d941ae838b132101be29880090d6e15bc29880090d6e26842b9806f050a10cc1cd8857081606a40f3843d07e2099433b823d25f60d44952812904a6204a0f3c573071a115c1b7827105ca072c121831509fe15c40f38a468d734874389921e8b97172c00446b78d6e10cc1a792650bb30e6c1b788570d72176408087610bb517663f485d88bb70fb4741883d110a1fa428485db063513ee8d684fa8d7310440d48431078e1ae43f489a109911ae620880db283a0d6c77e46b78a621ada0f2c1e5272e011407546b7869e193a347c4d503520dc2341c6830d1e2fac60d468f8d761ae45f2468381de2fa43608c308cef10449c345639fea158a335c8c909ce0a8c31fc3df0add18e609982848c37128c981940d09d917ce33b94ac893b17cc30d8b3488b3014c080866a88431c4c88f43c184b609841ae842086fb1a3c4b442f3836a075a176c10309390b160f8823e84df0e64a35413380de002438789c680df002403782c5026609bc3f4843d011e5142099d43101a64f6c1768132858b0b14a1880c3001253ac17987e9063a10f42b8826f06fa52cc2ee84e685e71fa42b7406f80de00243f4838c85db004404583c080df0bb410c8a8d00dd0bb600488f704de53ac3f4843c858b2acc31f426f9566002431c82712862030c9ed811d156617b4206800902fa1fa418e853708061164438889104de0fbc93c838d0b620e0429f83490f060bcc16287e684df1fa4004856f063a50c4061853708061164437886504de15c40ba86f105b609c4559890f27b617b40be870f08ae0bd49a88e631d1607c42d882ed011e069c74380eb1b2a03e435b84b9151239ea33cc3ff0cf11236610848d170109ce34181b50d1209ca33ec67d15ee06d45d946c395f206bc5a546b58b3a42ca357c3930f911aa61fa88a284eb045413a46a7a12e1a9c79645258a4a533a353c14720690cde84c8147206d01469e483370caa0142341c6890d062d4a2a7cba9168231f467981a9080e153c67a469f84e61a0e0da81a917791a06916923709463efa33ec1af0cf9) (ReplayFast.packedGroup 6 0x15fc8c8855703660d1ca02918c850f050c8c1847501d1094e0a1918308ea152c8c482191cea03a40038523068e0f5a0a1c36b2302001c2a5845f090a0a1c065814304a60e3606f8f9e84a7152c8c4861b0a961a248c44143800e0dac8c0854b08be121414380cb011e462433283f9071a3e7c981851f115a1c3c129890b0a4645ac35081430f1246421c6c28706d6152c22f848501be032a143c36b0a96117c242808f06d6152c22f84852302001c8c4838d1fd60a1c2f8438d8a72152c8c4866501be3e7c9819413115a01ac99b916b08c6148c265918c86d711ec79b855d08f63cdc236918300be152c8c486650a4e14e42c08469117e4fe440b85730b1e0dac12d82cb0f520f041cc91910f36463c00486ec86d73cdc02f854b0a4645ac73a836b0d420cec1d28009071a1d7c8c783291caa40fa2c7c0071fd617c407287251b1a462a2b9c47b1e6e11b48c1805f0a964624332853908d222ec46b8007068e463426584ea8a4f11ec79b85870a4e15cc81f458d8296439a2bfc54b0f3e46222a5c54b08fe3cda2b9c15521cd15768bf816121cd13969a784e48a9b235c275454b81060d8e8738f3701d203ac0aa814b207e07ec850414d829a0d8c797815121310f8e203828383520a0a0b9c2f507c605ca2a4cf212256054c84545478bba4ec22a0c4a3094e3dea294c755032a0fbc47b813f25e62e1228cc10301610aee20482ba86672abc19994b91b9101662948bd500b21fcc5db40598a522f5428c80590fd22f5a05acd81016914a628c85e515f614a45c68541176e299c9ca840f17864f4c5eb8ba1034204044d445298a3251cc5db91f90a51150628c949b0a5114de004863900590fae1f683eb071114b608d852c82231d2c0884061a7b64c949f8943109920182294c7ed17ad145e50287e48a2716d4690450fa41e47ac10d91b08a13277c50644f587ea1f320ebc1b503ad094e98b825280b7178402d41f5811e07d2020c1d9008107b639c81ec89d318a42d044d9a72a0022264c55d0df1083e1078132897f16f400440ad815a04ca0e1c1c3001112ae2e594c2892716ec44e420d84320832177c3eb05dd0bfe2698499012a15141bf85e105fd07760ee823e86730ce42d282dd07a5118600783c50225110e8ff92050e4a480a220c075295110b6143816a884b173c2db424186fe12f425a809509f214143e08dc3048210aa1fec4bd09a610ac1f2d3ff0c150f3e6d383a282bf057c38883cf0d710f869b788f487af1d0c0b543cf8e221c643929222876307ec0a04337866e3cba14dc52900110576033829a829324241d8814902ba3c4a1e2c01f003203720eac1d500110efe3fb89908773181400443b1a0ea40640a98efa87570eac398872f23fd0eae91a873524050e465de81231a6d0de61ca83788717180469841ab985606ac609437b977a34dc1d5904086f30e4c60943758a2628f21aac4a51c390d2e88e914d06931ccc8ae433f9efa453c0aa907a86570f541958713222e3d5c0aa905a8657447c7ae815520c10c763928727222d0c5e39684a101dd0bb689691271fc244a4152911084eb08dc13a42878e1e00244e387e905da3b94004856f02660a140d48009071a1a2422b94730762291c172828685db04cc00487e9050a3b9418e85e10ade115c08081a905da0e6c18b42ed826600243f48285081e3b942b781a908ae040418e85e1085a0fc41d882ed00de0c5e29b832b0f42546a17fc40502420a02176c31d1bd615f20c8c1910af90b8e2ba899e85b71d843b2838d1bda0daa16ac101020630fa159d06d226605547b642b18dda25ec0ca906c833f0e9408a86ed0ba2067c10a906c855726940808ea685530e54357429d8d023ee42508fba852b15342c8854a852713c4431428382020aaa132c72b04871c8c88d41d78726075a120c80b107108f60918121180908562fd82ed06e107865dc81a9169d07760c887ed05a506460c8830503ba15b420787610606171402a81a907d2036c2bf41dd951a15fc8d6830305fe17140918575071e06a416a41c7a5160c2a05ac0eb01d202d46e3419387ca3c3a0c8c7e902d505ee36a81e10eea438a0b9c26305b6228205bc24300a5028628784191c0e255c1328173016e0fd452d80a102de3a8c074416f847a0f5a0b4c5f9096904d61f083eb085d02be057849907be0dc2057c3db07ca0dfa044c09d0abd00b600480af097a00b4142816b011213742b783df0a6e139c093817d07fa17b499293f11b56243c37f8703063a1e0c2be8295071a05a428b845702de04d421e416f87be14dc1fe84e7024e0dec51284ff05b20ee433188a90ae220c42e68d990f2e20640b2876d01fa0f3a0b4c3df07fa049c14a838d06f6224445483b9087a04d41418456826b074c03f40db811e07dc34c80e90e861d1406d80d7067e247a062c0d7286102260168285018a022409893da818b17ac06b8134811300b41428633005a0a1405784bd0ade0f7c26e816b088215f429b83fd264a4fc49ed86ff0f0604740e38295071a022434a81dd123d02be016816b00120a1429b94eb087a552422b83750ade0f9408081751b564c949f8943127b615f437787830186047420183790d8e163c44788931076220c439818d052609e49c84055a60a18f2016c16b005a002402a81a90add015600485371dca002422b837505ea)) (q (ReplayFast.packedGroup 6 0x4c2052c0a504fa1afc3598277037e0ae210ad4a10c1508260cf87ed0a09067e77280ab8f8e02ac2f4840f0fc64c4c4ae91ad033e1a64047861f090a155c244413184120a82055c7c7040e004c1d1821480c350c406993f127b6132406293250dfe1c0c00480610bda05f4387813102d2004c1fb81b5005a02ac114413182d201842828009097a50c406993f127b6132406293250dfe1c0c2f6817d0206004c1fb857b0ebe0954055c13101561e341db80470ac909569ed80091c1e161ca05801520fd08a61f682070fda14142a28a5309f1018620d93d327e217b420d817d151a08a49ed8061099212e40fb83e8845317b40308229151a11f40cf84330446161c12a40618bda05f400485d300c10dc66e584ec86cb0f6c1f384bc86ab3d840aa9064869f0d3c0b081571de50d3e7a8815520a90cfe1e483c70786096c190825e867349344ba925a864700c41188084863306a41c4431583f603a2187c14b222d0c2678f8f0d028a3bca183c33f0e2a0caa181c2671ae10c064978a6685d7116405b908284cf1fb469841e387ea539c17c84151c2e24cc0f183f529ce505c13380eb01ce01b405080dc85c740bc39a902685b32ee40908cf485ab1d0c166c1b3090907860f081af036a2bf215ec7ed16c62c0c2228b328547130c5de429d800e3fcc01f8f6e85171fb4632428987320cd2141c48b0f82170c0ba81030ebe26a42a38c528483362c70780c0842f1a041aa829c834f179c209894b034604bc0d3420389620e2435e861283e71a9c0f98155028a3c520f9c315203d07ae28b87e283cb2da408081dd99c2040c59f41d79ee2055489d41b785aa0e220cbc059035206bc5a6418d9d2a1b0a0c4c0df0761053e17c83dd0a5904ae19c82d3085e0b5c1d7410d83ba15f2059c5790c124c02057c6951439004e1038013156654e4559800902d210b42bc834f0e0e1e3c2fb80b302561004057862d0bc618747b387ed087902be333826d06fa1d0a009c20702d2043405780130012115c26e93db2966047427385751c2a053a009c0af0026002425e4013815e0434009800908ad004e0b480af0026002414291ad0506139a057c0af02d20434a9c87ed09a612641f28386815f05a42e2810d015e06240da93db296650c41698499023a04bc27c80c3020214740158197031a028ca1893db025e53d428e41978aea1d8441c883d108621b44738831110a20144a4816d06321f2c1dd83b5264a4fc43778783057a0a54a7887be831305a408687ed093214ec41e8831235a13e42a882e2821b10b40b4810d032e06243f681b50516002421e857d05b20ffc33182f30ae210fc27f4189832e00240869539031204ac3f68202832f00240b481972a72134c8d6860b07fa13e442480a3024615d441881ea832f04340b48009097a10bc1848197075a1054992822308ca17b430f8693090a013c0699280832f1414081875f13524c9425a863108c90436004816902ea065c25e87c10b8a06dc26983090ff6043427c8a570a0a12d428c88dd101602520dbc009032e12f416983f505f210540b4818f0352101c8d6857907fa13e4051865b29ce274c2828e170a59065e004818902d20f7c00487ed09ba06dc1428009235a139c151896505ba065a0dbc00907fe0f7c1fa83090ff6043427384ff02e2075c27882dd05120e6431641978c5a03f4137416982d206dc1bf4169832e05a408e93db097d05a67728371256215bc0f28303085a51cc1c48169061e065c2b382f50f82100c06d830705d6138a0f2c42d0816065c7d18707078e10cc16683e8832f01bc1819473071223dc1b4816986e209c419181e50395032616b81428167106438393251192085c00480d1096a0dfc2e180950916134c0bb84f92942166c2d1834f016610bc0b486c11262090473b8839107e1d5493d88c30e821d0c349870514d212bca218545088e03241a087610a6a03641b28563093102ce00480d1119213e41a78707264a106495280a101660d7424c830103e61d840cb9132838f071c2b644bf8ace048427142158dda085408a85d120d912063768215022a41fa23ec5ed262618c44ae4477840a03a20e5c2d70396050a232c6ff0c29118e24c876100a90fe639685fe87af19a42658721050d0f363148c1d1b350ac608a82b0871b30343af8c1486d708cc3414363a8e20fc41e68828868f25b425f423f92f21bfc49c40b3816612620c8c191047d050e1b1814308fa0daa0a1c143068e11dc9c24347a3060f5c1c68007068e463426584631176235c38e84eb000d0d1e0a19187068e0954a1a4347a306050c24083d723020e34003918728b6462c1a3918f0f6a1e74283917f232222b4a08933726be45aa1a3d181000e050c240945b23161284320918307ae0e348c3864d0c0a1eec3d0917f232250441a3916b0a0601ac9eb844887af050c8c3866d0ce246448b5941128690f0603284cd09ca11921c6c1430aea461a1b5c14327090d1e00492c0850f119c2a688ba82870d8c0a18583000e152c8c4847b08ea032c8c091830cca0a1c1a3851f07190d1e003854b0e5e4622143c54b2312050c2c180cb08f6460400380df1f3e094e344861a82870dac8c08143230611d479b80330a96462431d8253122a4af4227850308ea3cdc2c690a10ab2161a129c28704a6050c8c1854b23120dac8c0863b000e) (q (ReplayFast.packedGroup 6 0x101c18585e10abe1c3c016810f12ba175c14040b5816a1a6405a805500261c3c01680470192093ca178745002a004c02380890e0e1ea400793b300fd032600a82fe816b011c0448707002601549538397014f02cc004810d0742029c1d740b3881e0fa2023cee50166022437f87070dde1c3c009802d0f82015400a800909a615141698597012a10bc09a817704c6031c023834d108e212c424881d10e64adc26382bf075e07bc1a180b509f215d434c807f011e0a543a281db08be36e437540b581121c1c02a80130a8a00542698095040e002405a81692a72082429583fc816b005402a84d301121c1c1698095018e004c2cb80b3085e098c3778047069a212c43982bf03de151426383af108e24fc052870f005a1eb447d81f50aaa12d2059c0890e061bfc38380a500260154a398545016600a43b68aaf09d21e0c27c801509a60b4c04a80c7033621244488831025a05a400482072a7214fc40c83fd075e03f40518e4a816751cc0b480890e0e015400a800913a6028ca9c83fc81573cf41129178815354f412d40898e861a6404482070026015400a83af074e02a470f80b52a720bda054c08900260e9c02a8047040e0054054813d2a72422a054c055075e004c2a288c913120b4c053c12b1cd5022620793d30866004c3a186990749007600a81c709b5004e009810900aa0054004806f11ee46b40c88169015600744a881a90d1e10cc080839b042a166409280a70191007602a8015235a02ac0b485c507da002447b806f03220294084801d0b16101c030852f135a048c42384a92a0620ec49f80fd126210ac24f80a30459007602a8015235a02ac0b485c507da002447b806f0322042421d84fb09aa0e3c2ba853b0ec204041558839107a210c0c98215010621b444289490166524418d93430dde0ef40e4827b0d620e6c13082bb061a0072030c49b037a13f202ac41d0e1e1fb4009802c808f00540b88544808b1d144af82c32669009e6c087051ca50056a1880d30836047c559890f002a04cc0b58027132a035403f4027823e106c559890f026605ac00a817d27e24c94806867b1b3200a434c808f03ee036c6d2833f0799005616480270cea05a401381b5023e0e9c2dc8169004e2acc31380471566243ca18822b046e011406f80151f52060c8264047823e2acc31385b9074e04cc0b5868711a238ac09580610bda106c062943127b616b49f880550312011c07586cb008a265202acab3023e2344099816b02fa156c23f84f325e6383c50481392451011e08f854509f2049c55982d303e2009c8f1813102b2058c6c5904d1e8603c40274041808e09da013c11f026605ac2d6802708362acc487806100aa55240bc899501120e9c020807e8113106c08f813302d616b40bc899500c201540549549040e009c559814101124444197812a82f34f6c062813302d6018402a80a92a92081c013841b023e2acc487817d027e088c17d8179028243fc8889129224e01ac1eb808f226204ac38183f502f62fb45304179804e0154aa4811f074e023c08f813302d655241d393db1c1e088c0628061015216b420d85ed01d6121c73693f104a24ba48ee841702de0302013c5ad004d04e61fa816f06ea26e42904027823e0154099816b2a9217b420d8179074e16e409c8061156605f405480c5222204ac1fa816f03be009c1ba94cd04d2123c24a852082f304e402a813302d6106c08f81d303b216b406293db132a05e434c808f03ee36e41204139823e2acc487813302d601fc02a811f2a920e9c02a813302d6552408f85b900c2063c29b8ab3264a4fc437f813928b605d4225812b1bf905d63ba81108273047c559890f266a0154aa4811f031e18ac29b405580aa04cc0b5811f01b50226559890f03e9015608f818f0a6e2acc00481690b8a022402a8175021a18ac16e84630a89015602a808902ea047c1cf8373031e14dc0b485c515660024086890f23aa189c0f8813908d6157a0bac11f081a0e949504055826605ac044811f031e14dc0b485c515660fcc1d983d908060d8402a82db075d022655982c90256047c1b98133073e47fc0ba820d011206e471585f11c0505d60ba83f281132acc095811f031e14dc0b485c50332022409c846b058a0fca164c11f081a0fa20bac11f031e14dc0b485c507da05d43e08ab307a60ecc1ec826305910df693692290e890bde31390fe82cf059c0b18a9a82cf020c2a4815102cd027e04f809711150ae632a898085430e142b58744850b1c6433084ed11b21a2a13ec47f0c0909de02680ea84ab106c0e14229880a2d5a10ac4df08761d844d442098bc206a40908e7d263905c609084d2823f2a3400940ff88f21d12052c0a51dca03fa052c013014a01842c381710bae04f408f909281ff03fc3e380a50ba2161c0b88480837f06cc2f9887e823f03fc3e380a500c2175c09e858702e2047c0d785450a0a13e421484b6833f03a46c682d4826342f485a82dd0c4d0426a39801281ff1c3c0168061014a02ac20e80128157002427382850e1e00b425e88f700de115c0c883e302d1029638780a5235a00b2052c169014a067c0309538814b08240cf80ab00c2047c00985c507da17a43f68545012a10143af8215108e212c426883b127e21cc17b842b1d061f2c05180ff02121ac4a5082d3018e029421783f513a6) (ReplayFast.packedGroup 6 0x4c408a81ad00fe00f409886ed01561f3c1c984271e4102ae79882b302ae3c1203fcda9075100f609881150e1e000c01e8ef320b617fc82b846d08f2416482e893b028601ce1ab81b0807b1c3c001874508f200f403985ff02aa445a039c155222500f67ab8f530942190401e8370800704c4001807300fd00b6239802c80ff05ec07540738262045400180eb00e601fc001824d03e60e8c9ce835900a901fe03f8003025a04c405581f30113004423b407f800601fc0e08da90e8a03a423c8363012e072c060407f800604b4074824d03e60ea41d1835b0d3201fc39f81b3090a06c405e869c80e704c40d686ed000604b4026804b017202ec056807301d209340df94db075101ce09681311b521d043a280e903e606cc4b1808900e502b605c8003025a04c405680ab03ad02b609881ad0dda000c09681b7210602dc3e782e1015a075e4b181f282f73d6c88e814b07aa05ec86041b7893a116417381b6800706b4098847f08f6000c11a84750dda075c11f925b0e6a08ea11fc6ed03ae1cc411dc745016d08d623f8475243a485490890050e5e17c2001c6ed011e037c0018235032a483490e921504a63ed2001c6ed046a065411d915d24b6493419c8fd10072191499d88b11046235c27682e505be000c05681a9034108ee0ca82270e8a02dc0af87330a4647ba11ad263244a49ac9278fd3040b1ccc30d41d7a4c6489492a926b054a402a0bdc04926f902ae0ac86ed02f6083c175409d80be0f5a044c02d047603f404e8089049a11e47b88f7b1e7a3d6c39a81f10a823bac09681311ef63d6c39a80fd1e5a03a40f98427012e1a8c11a8f4d01563e14338806b0ce62264153808d024a067408f85cb00aa0d7c97e879704823e1c9e394eb1b520e3204ec02d0476042424b8f3d1eb63dec23c8f71123607c4456870f0e42242c7c2809d01d20a9c1658f4d0156033a016c23b040a03f40eb824d04a200b20ebc23f092e204495e8155011211e40eb891b21e908fe02f802f01fa02140aa823e840b08ec02f802f01fa05541028085047f0f540f9824d044a1a8c8854205811211e4096815501fa204440792eb121603ac07483d503ae07cc12686a32216089406786a1054e0cec102824104e253ac05f83a70746074c87a408981fa022211dcf7502aa451211acf4d015601ac157422d8fda32a20b5c6570ca605ac30386e8845708443af8196845344b42139202843f084c34f421d8b3e0a8a10dc1310211080e21281a9040508560ab8efa8427019c0dac1b509ad04be209812f0d09083611b82b0841302dc22c907c840f076c34b825c83ef3c8c880821f21d503160629113094244720f8c4ed281a246a055c0ab0462086c7a6409f8ca64b02004c09f001107be13e8008834f069c00441e3a57e00220efc1e30011076611f8008839750ac00441c9856e0022008c0110011071e1f080088383162400441bd86ce00220ddc6b5001106e6238800883630924004419b837600220ccc1b10011064e18880088323276c004418f9d7a00220c4c9e70011060e298800882f707040044179987a00220bbca67001105c6a8f800882d7550c004416990c200220b1c60f001105769ea800882b31f6c0044141a902002209cd36f001104de3bd8008826b4c54004413391160022098c585001104b62c180088257171c00441278bca0022092c5e70011047e3018008821f17f4004410d8b920022084c605001104060d6871a81e311d406dc1b301d10356121911c819321fc9f082d0818f246c9aa8322818b439c8898f1f123243f205ac3010011027600485c90ce61d1c939870c80cf00242f393db018a50c4053809d1a5204dc09780d31a7e14743bd804f01d634c405d806701de0a0c5a940a58082121204ec0a71a7e029404e40a788de002204ec09d16a502964128008813b33e469b8d290bba4f6c08e8789012a34c42118518812b14440044089842605640aa8f8280e7002420685e71ce6547c3ed904921063c04118852880c301cc79d403f807e42ba02ad4210011011e9f084848037006c0a180471ec9006e504823b0035011e10e82351e8100b607580bd1b610026004842c803b53cc0744015866a50f41234013846e489c1154009803a51cc04a80b501121c1c00480470e1e004c0168055002a134c24c84b506ca1d842e08da90d621f2c49e927b2a72183200ec0b501121c1c0048047021a1c3c009802d0f82015400a801d09a615142cb8499096a0d9431781770ec20bd41318934803b02d404487070012011c086870f002600b400a840f02d2370c04e8101042a06a44da838700c220e42f4927b111a1f8c21b801c813b05a400a849f0abe135412c84a90d1e466c114409581121c1c0048047021a004c02a8015013a025424c83f304b251cc1c081f1074a12a416b8e02812b0274044870700264a9c0238055014e1c3c009802d0ec201540448707002651cc1d78627012a0024023810d002a134c06383a1013a4a9c0528377092213e48f48fff0bd213dc150874b001e0f143f1837d078611040ae409d816a02243838009008e04343878013005a01542a2855f0aa61d84a3985c10766115404e82630d820b5c17740b581121c1c0048047021a004c02a80b50a8a157c1278455019216640e583b28193015400980b50a8a05a404487070012011c086801509b6)))) (q (q (ReplayFast.packedGroup 6 0x7ac74e8dc4825f011409381d9074e04240568137031e064c3f2874307960f0c346847f068e4b049f7833108c2142c0724107828206b4375409187260af202cc0590122041c5a640ff857246f46c680b3801e0392048c09105163142048c0911a32322c4608d2281230e4c1168091088a3502022c127026e02b40c192b1013e04d439c840f0e1e04240bb9473025a03c49e9937b022a187c6cc848506d201140ca897b01664204837907d01be186c7c8404583060424096813528e64ac4056812702ee4dec6cc8a8d06d210cc1af835d0cae04dc20793d3022a027c39c8045015614248228145218902ce0ca897b2102418c7ec907d054a41ca056c1270e8a1a4c34c81d9016602b2049c12f0cf2024a056c0ff015a1d12097c23d012601645bb82f315d903fe09387450d26076434c82a9074e04dc0c780ff27e211841e28ecd021211fc4c840ff8e821d1434680ff024e1a4c0ec818f0f1a1f740978e0f27b2003a097c7450d1a03fc3a087dd0d2618a44fd8111024e1a6409b818f0212000ca1c932927b21182090cdbd237a3612083c7ed16d103fe3a287410d2625f2058cd671ab614cc5b0863524ee02c202ec5611eae08e4909403f88a2343c0908bda807b00f4397872900b900f601e803e81c3104c09781a28187103409e40b783ba0c1408381e4816b459419940ad83de03a2055c1a103ce06a459c875f167d01be037805280e7055c0394093981e048c5bd407f846e25bc176403d8e4600f202ec735243900fe90a873124b500f63959212800704c40018031011e11fc01e803f02b20ea43bb84430e4e1cb491a403f8dda00fc02e87250e4e486202ed2210e5a497a01fc195072a00fc107870f028251cc1018264807f06541d487cf05d2110a01ec03108fe1d140988569025a00c4041808f0076056405b86ed08f6000c05a80ef022a116410484a120dd00ee1d48777071600f401d85bf09ad00f61c582132566135a01dc0530716041c01d8d37072205b472b89b28077014c083803b159a06bc9598b6c807711345ed40318262045401f803b01d6028c01e8003025a04c4018805308b201bc03f905b0bfe017203fc231035a1bb407080b7214a01fa037cb13184a10e4615405da0ae11b423c90a501fe417449d8142806300fc01d80e901d6000c096803102f60ea43bb872d069e4442018c03f01d603a404b8003025a083c018872d036e04f4037808c8063056401f803b01d203ac01e8003025a0c1c0d9852300ba12148528093000e008c3938030812741dc0aa914a80bb148c9338023028251cc341403f807600f40018131015a00fc07480eb0e523d5c1838efb03ae148c4bd9267004500fe22c8eef037e1bb405b8f04807702b4098812d000600f402e8093043203a406180ab02e63d5c6d08d9d000e0c1c77d807303ae1c54321803b04f606cc23c824b2a663dcc7b78f4910a22154338803f00d64cdc459850d08ce11a499d848b052505ce07480c3025a1cb438987251e3e050c77983091b2a36441958f59069e190c01d86a3036611e47a08f551ea6128448d88ad116a242c40186a1019e073c0b981d0815704c422c8ef31dde3bec778864304f602ec77b846d08f23be477f89c1122e21f4178841d0369024e10c80e9022a024c05581d708b23bec77f863703ee03bc14294511e061a7416641f7892e12849e48ef683af1c9c3968f7881573bcc7ab8f590e4a1162049c251035a1bb405580b700e61cb41a78f1e80e73d8c10a8f2680bb00f4001813100ba0454049807308f209440ab81ad0e5a0382039c13100ba045404980e9007a075c039848483af000c096813108da06cc0af81ad01c311643768209016e0fe4837409380ba00f40988093204e056c888825101aa1162049c05d000605541a7905b04a203842ff905708da01ca02ec219007a000c098809300ba050c056803108b2418c81386ed037f056410f40318c8600c4074812d065606cc07f805f010a204495e92eb039e1af499d81bf02aa035423c9112837f416c82b847901c106de0db901302aa42220dbc1470296409a02ec09304320174056c1310229017601e8003025a04c402e81bf035a04c4376820900fe17fc0b8906f00be11b4839405d88b20554074872d0e4e02b40039151060e452c0b894e90366017402f910281270864074803d000604b40988115012606dc0aa84590e5a001c18381710366017c8a041b7837e02dc0ac81b6837f03a43968007060e05c40d9805f20e106de02987650715024e01e80030262050c0498053016e0c4c0ac821f204d024e01880e9025a0cac0d980ff00be021440892bd25d6024c82d80e11d8211e482b40ffa22a055482c403d81fe00f20b8c0312a66214c191407fa096055487c403d81d203ac03f803d0e1e000c096813102e206dc2ff81bf08661ddc892814b06aa431c0248062837f03a407583a9074a056420487410e8a0704a3885230b66072c13f81bf02aa07dc4bd41bf8dda41bc8278225032906de07480eb02f6056437687410e8a070429183630b66072c011819512f609fc83e417b87521ddc0ab91290092018c0a590c882e304b434c873f01e212120abc0ad20ce058481740ad82aa056c894407f81d601fc00884331b521d140e083a508f20d8c0e58017015a0d7c0c140bb894207c2056c0eb01d2025c0b880dc80ff) (q (ReplayFast.packedGroup 6 0x114045808f01210196084804508fe022c047806522960204048c3a70156029a040c10900ca0114008800901be05a423f914b010250440c14081a42647b4156809080cb037c0848045025a11fc0478081002205a40598065099a00241438d5f179e197c338866d024654248fb8815217502ce06f808102d200440848475038211ec23f808f2486483c004848d0166142c0e5831724a502ce04791b10a1e07c405d9509092e04049294081821211d4022813108fe022c0478569002a020c1d380ab010213348a180a780121a7a040c0091ab62d840c681c51a510116084847508fe00541d58433246a48c402280df0452401c26680091a510116084847f002a11ec915923508663ef425181c1026606b40224071a4263ecc251920a80db27dc0fe406780da062a029c1ad03d900561b78015235a00242198393070633e43f4829b01a10056004801500ce4ac41ca8383071e014c3f48cbf115e302a029c053115e3022033c393002a1fdc033932b04aa1ebc3d1838319ea2ea467986e10bbe02cc5a0406780120e4c1c18cfb0fd233e200ac01500e206b405a401580ce0024038841503860874093893902c61eec3d787a306de0e541c9810b014e130c00a8415038634fc69b839116a61a7c64885c501020f2405b40158f1e1c24094820102ea076c00a8206816f04ac093840727be17d442384ef107653140c3811a810310540e18d3f0f262d4c2e28d370bbe1bbc0a787090d4a1ab46488d2901da101c040950308b603f41378c56814f087406887e904ce34dc1c885df01662d4a033c0710012029c12a83930986019a053c0710012029c05ac00907260e3c12b87e9199901c600492b1071e23dc02987e900e102ce21185a6815f0c7406a872d229502b61658dc681570494070409f8716135c280952102060dea02ec05d000d024e04882d706322e42048cb9903522cc203fd0a51c0e217203ec2a9074e04f403e807f0dc20b6203fd0cd21921ccc85e407d8d3e00fc845407b88da042203bc35901860e9a038c21b00a6045405b8b3f00ee1bb4038903880ef06a41078ba680e3045403880b705c501c610780aa80b307041ce81c901f6064409e40518012011408494731f461ba4026c3ef0005011600480ef0fe6144a021c0430e3a1cbc90f4043a4261c5c90b4035825a00dc23c8034806f04c46c64035806e013401a865908a60c5409e86a9002f030400b92f4806f01340be812501d2025c0fd851d01f212e4060852521c500d609e88f712c60474098801308ba02f42b4874503c600f426b838b0d3e0de4a4b9520803f086c0758963003e12140d88013017a07a200fc13d05f2258c03e81852702007c01a80c1035a074c146816f06b250e431192ce806b02f40f493e100530e6412f4013825a000c009804d08ba04e42598029027a0e6412f820108ed00a609281a701d206746e740138c2e076c50e825b073201ec09e8ab325b9003e0c88745033e03aa004c127026e002402280130d26076434c83a9022a003c084812d08fe04f41df4013824e04dc0048115001e0114056818f005204b401a8163027a0e8c3fb807f006e004c158807112f6024c80a40358e861c0c01a80ad0d62002c0938009008a063c3ee8043021a1b4c36d86d700ee05941fd8751064d010e014800f015a049c09b818f008611ec32a8d8d01661172021c029031e049c09b80ad008a002400787430e0604b40788485011e489ca8483a904e900a63a18703024e003c0048045015a04dc0c781890772043c0dd80ff024212248d684d1011e489c1d187f70419003e0048045015a049c09b818f264a4fc420d873903aa4f6473982b5273a07d43bb8013056100260568127026e04240968009264a4fc420d81ff04461ce404f800f03b2195432b848500520cd41af93d88053106c021932927b1003e00780ad00124fc499286ff021204b46cc8106801f049c09b80ad001207fc9f8809f264a1ce43818109025a088c20d817d008a063c36d83f501c6045c0f582fd05220a3c02884f5090a023c1d34009821201140568127026e063c0048699011e1d0c014807f001e0f3c8b987a900b1003e0848009011e1a640568127025a04dc093818f023e050407f800e80ff023c34c80ad024e04dc0c78923099e01662428d8d147d00a609381d9073202ba004c109025a0114056818f0012185c34986310ca6187c32b86d5001e54240438d99002a0dbc02280ad0012195c30b818f021204b409386930c62187c36a800f2a12020c3a186ef0da215a409b802900b201fca4b88ce80ff0e24048807e810f058c02a83a729810166358818f00b101fe5a58b0907122bd42628b2a8053049c0968045015a1ac409b867d031a065c0f0821112de16ec3e083eb13061fb442782830ebe250c4a38af511c2124a007c743090a039400b8f3a801302b40938109025a011409b818f03b20e9c09786ff0e061ce41a3802905fa044402a83c3016a1d3400480e90d62002c00782d5067a1172004c045074e0aa4093812d026e063c387847b010e11d403f80dd01be00240a1867d03c2084433f8625084e1e242a741439f2e44b4894861b224901fe093818f006e01141d382a9015a039c285807e822304bc37f870300520bf4056812703b201141d38109025a1ac400587dd0222050c1fa810681cb0b540724143824e) (ReplayFast.packedGroup 6 0x3cb42508f22803b1a7c99e803f013d004e0bc8109002610340ae85cb27a653ac0118002802705742e5802701d6004c05580b9003a008e00486e8803b042401380eb002602ac02580e927b607ec001801d1dce0a241af8086803b0424009815d012a172c01380e901560104096862310fe12145fa81628027042401380e901d64f6c0ce80d701a604b4559817d048204fc07b8013000605bc00481bc80270a4414c400f804e3c9a003c109008a007400380271e2600540078f63026204b479380eb028a3bec02480ab022a051477d839911ee0c940f085431f020d74011896e801f3d8c0988f131e4e051477d8031035a4f6c8e18f7f22ee06b409380eb009203a404b8025045603d4079840f00b20fa2003c007004e15dc0394007825a00740188045001e11fc351802b00ee001c0098022800f04b4015807708fe00c4003801381d602449334007825a00ac03b847f0d463d2423c8f6f000e0a7407580e903f63bec009885b0d420cec03e402b88fe03ac34c869104a2086423f86a31e9211fc23c829d000e01ac7b78f57025a03a40fd8efb0026216c35080cf11d60cec1538f7d027a1c340ce900d00a9004e32492bd25d61fe4227400f8262004c013801d005604c409684851e4e03ac052805d0086028c00f8035001e083c037402b826200ac009c08f090a03ac01b801280570074018803b025a01dc0154031830205fc0278d9e8057142c001804b052e0c8404c814101810076084806d00a2011402f8083025a01c423c804d02f203a4075801d0056086412880071fe6020404281fb1022022497580650676090413894eb25ce0732015c08301d603a402f8031033a07ec044807d067602ac015804b0046019203ec3e9074d0136038847900da0144022805f003a013404583a70676024c86890b900fa00cc0324093874e20540b1406580be0192048c2971b61022e23c8131025a017c10c8251000e3fcc042880f121602044b1813d06760e64350937d011341440aa91048103021440892eb217e434485c8171018e02fca8a90d9092e09c49f590da809b04c40968083011242440188155073a045480c403188f2020c85f90d1217201f484880332a2a02140aa835310224064a2d92eb009a00c200ec07100da020c125808100220072040c06d00e2092ca038163074d01f685f8225217101c60368051008a020c242807102620494559817901d203ac020845d01ae034c070861701824b74a7583ce80e304c404180eb1b1a007c85f90d921ae42443d594f102aa43747f989412031007e0988d8d006204b401a865d003d01b6028807102c201b4848407180a24324036c08301d203ac0fd815680a301440a5815122510146028830e80cb50b4350405180da04c40288231000e052c0a3806480db01441188007023a020c0384051823a020c0288ff3005e01b4038c48728660522036c13102960196a30902e80a3052c0a980512291016e99b890b0ce201b2028c14702960114817813100be021440892eb022a01361828329064a001c10581d10c92191c92f8479249501160138f7301d24504075814b02aa434c0fd907080870e9c055896e807b00dc243403b81d6009e084808f08fe04b40988045004e037c00481ad0086042c0088169007630c46158b81184a30845f8812309e2016c0a08050807700f4048803a808701143448009004e037c0848045026204b42b48015010650c402181351f460244026404384e6019201dc7310085009e01380810211009e0228109026204b40458569002a020c04987310076009c05580090d3e01961c584d70166027a013c03b011e04241d3804501261cc423d847f002a050c01380090425009e213808f02120e9c022812d08fe005409e807d12de078401382270dc242d201dcee5008a024c3988109026204b4047856901060194004803a80cb01940478497086600240384093801206b4084808f092e019400a847b014e1892038c3a9074a102421892c707e21ba2032c045021211d423d813108fe023c2b4803d0e8a000c0f18065241201c47d784a11f6901c630d84a52419019600a8217092e020c049806500e202d425287ab249610d414f836b000d02d605a84350f56493a05ad1ab053e08cc13c8be880e308142538071048a0a7c29e800680e310d43d5926280cb01940388fcd10f61eac00384351f9d01c618283171f9201c47d284352a6101c631d954504663f72032cfc50f563f1c21a829f06d63e82022c10908f611fc0328071008a13043a280ef0976145419c40b3838a0e42022c009021211ec03281c10266011404781ad014f1ba4a3983a903be0e9a049c41d084e107c13588cf060501c60328109026211fc047870f007a01c4909871f24ba024c24b914b084e06b407385230232243492f865702d6260c1c6409382120194040c47b010101c6084847f00ca11ec39a80710103070409981ad00a10196022810908ea11fc045808f01be0194387803d0102024c909920f2236010c2668091074e02ac0c64093821204b406f808f08fe019401e850b01961c3c022808b0e6a1c7c8a5925d01220e9c055896f044250440b140918d4a00440938dd902ee13643714081a0121cd4801406581be04240518131025a11fc047806520063f8c040801102d20024a398fa307de024c037408181be042423f80651fc6))) (q (ReplayFast.packedGroup 5 0x4c0758097000200dc03380dd025a121407892d129f9005e208873a802b020c0758001002a005c0968037008d005e0758487091236d49f08655038d005608480090002192c04180eb01d2025c00980ad001600dc239950b2a3a001c016814d043200cc7fb908f02a2449a005c08301d603a404b8013021204b409e800b015a0d6c9f0806d002a4444893809d2261002e00080830212000c08680eb013603a403a8013025a04ec07c86b10016049c2d7400381d6042401b812d01d2025c009808d000603c402984848007004c09e841112c64a9400b400182120004015802f003e000c78f911b08f611d488991150c3617c47ca80df1fbd000e015801f000200bc001813100620074795847b08ea44e48a180bb0942190487984ed11aa4af499d8449020a00e48198f99065a037c2558fe3099a0f0400480b0803f001c23a8f26803b00c431b8001005e00ac009802701d203ac011801d005211b400f87a91e4a3c1c1a28f1d12be270402d891280630004017802b229a3cb48ae847b08ea44ec8a2861b054a3e6c06f8fe4805f02bc1a5402b8002020c011846d000e00ac057834901a900ae041802308da03ac0008013003e03a404b801d015a0d144af8041026204b4014802b007e423c84b8e0b212a4224093817129e2421c01793c911c6403a015c0010e8900a600080e901d6025c009801d015a257c0018131025a1d14014401d81d600040098023003e11b402080e9012e000c098812d02be1cfc0158dc7058e0b044ab801d040201fc0a0927501810076098812d0ad2004c09a801c8057001c009895f068a00a401f908f21120f5c84c402991ee00a40d5402381d203ac04b8001025a004c242806701e24b44a7e80dc800311fc2398479000e00ac000802d004644748b0809d228900b600391372226027489e402387f210842ff4001800e3cb47928f231e3e008c797871307ae1904265831f0002372a015c47f01d203ac04b8473000e11e400980ad005600b47968f251e463c7478f86410e5a13b40f888d511a63c6c95e890b267611240828eef03f650cc78381f91e4100b623f80e901d6025c00980ad005611cc0038479025a00b401891372226440402f872d044a13b4469890b00b61a84496908c806303a40758097002602b41fc85ff0c82031487e870f1512194410c933e805b11fc07580e908f211cc016402b88e6001c23f80eb01d211e4001812d004600ac016d13b223a442c8a2802d006608940359035010a07ec407805b212d00ae00384a1226e444c880805f044a05c4875804b005644940a8815b211a018c815402b9c5e50cc1288091205601dc0a3908c8047) (q (ReplayFast.packedGroup 4 0xe03d819127c2002c16884ad000a032432f80110e66001c000802712b63c747978f230c761a2c1428913092e242c00180211e0d004600380271e3d002e013800a801b0024610400b800e000407480eb1e3e3c9c005807900ae3c941eb8f2f0e8e00f4033400b802603a44e280ea800f06440048001002e020c074801101b21d1c006801900163704003864b01d6026c00a8131006e00b4019801b035a007c310869b04323fdc08983508037005c04180e90002004406c8747002a04c4005801308c20cda00ac001002e020c0748011001a370432581b90905004600b80830002192c00a800b0022002400d94af008206e200dc0e9002603ac04b80dd0036007607580370c96026c35280228037104432582cf07a209b408d836c8023000404180e9002a005c00980eb012e03740088dc1000e002c0848037003a009434c87390a160aa4016814d003622dc89340258002005400b864b004a18a43108340804b005c04180010c9603ac04d8023835a007e37181990dc900760008017010603a400980eb012e0374008864b003a0e8c1d3900d0d3206b405086e4803b020c074801301d6025c0cd80dc802f0054005808301d603a404b80010026007424384891b6a01e46c68655038e009406e8011034a4b4400b816701520e7a00ec08301d2) (ReplayFast.packedGroup 3 0x90076000400980030d3e06b43f48210800700040098127035a04240c19473028204dc37480270866205410184e103e50006013800b000a000c0088191000e000407480eb1e4e3cbc795850b0e42370478d8f2509960f5c006806b00d208bc78e8f070d463c82005c0050006004400582a70322001c0098219011e03a47938f2f1e56370479284cb07ae03340348f1d21523c1a002c19100021a940028015011e003c34c801d0a3606240d68ee0802b000c003800128b6009c795400380021a1c0018027001f03ac01e84848007064400380050006003a002c06101b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38824 : (runProg 6 (evenMask 217) (s38824,get4 s38824 0) p38824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h78 h80 h88 h100 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z7107 u88 88),(R u1 Z3 1)⟩,⟨Z967,Z4351,(R Z7636 u88 88),Z967⟩,⟨(R u29 Z1556 29),Z5350,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6206,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z139,Z3563,Z7280,Z139⟩,⟨Z1114,Z4539,Z1114,Z1114⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5524 u103 103),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2615 113),(R Z6466 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3758,(R Z7413 u80 80),(R u12 Z471 12)⟩,⟨(R u93 Z1293 93),(R Z5069 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5678,Z2133,Z2133⟩,⟨Z2817,Z6759,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4170 u78 78),(R Z7502 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),Z5204,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u100 Z2270 100),Z5939,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z2998 u124 124),(R Z6861 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7185,(R u65 Z29 65)⟩,⟨Z993,Z4403,(R Z7675 u88 88),Z993⟩,⟨Z1623,(R Z5393 u103 103),Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6278,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3595,(R Z7308 u88 88),Z244⟩,⟨(R Z1145 u88 88),Z4614,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R Z5561 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2687 49),Z6535,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3818,(R (R Z7431 u80 80) u88 88),(R u12 Z518 12)⟩,⟨Z1344,(R Z5095 u78 78),Z1344,Z1344⟩,⟨Z2174,Z5723,Z2174,Z2174⟩,⟨Z2850,(R Z6782 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z772 u80 80),Z4212,Z7519,(R Z772 u80 80)⟩,⟨(R Z1461 u124 124),Z5240,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2317 109),(R Z5999 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6949,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7206,(R u65 Z62 65)⟩,⟨Z1009,Z4450,Z7734,Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6334 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3671,(R Z7338 u88 88),(R Z298 u78 78)⟩,⟨Z1186,Z4655,Z1186,Z1186⟩,⟨(R Z1973 u104 104),Z5599,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2754,Z6590,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),Z3875,(R (R Z7453 u80 80) u104 104),(R Z563 u76 76)⟩,⟨Z1374,(R Z5127 u78 78),Z1374,Z1374⟩,⟨Z2204,(R Z5789 u103 103),Z2204,Z2204⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6806 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4258,Z7546,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1483 29),(R Z5277 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6990,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,(R Z7234 u88 88),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),Z4508,(R Z7808 u104 104),(R Z1041 u88 88)⟩,⟨Z1782,Z5489,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z6402 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3710,Z7381,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1210,Z4702,Z1210,Z1210⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨Z2780,Z6681,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z582 12),(R Z4138 u78 78),(R Z7479 u80 80),(R u12 Z582 12)⟩,⟨Z1400,(R (R Z5168 u78 78) u103 103),Z1400,Z1400⟩,⟨Z2236,(R Z5826 u103 103),Z2236,Z2236⟩,⟨(R u60 Z2959 60),Z6829,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z927,Z4308,Z7578,Z927⟩,⟨(R u29 Z1504 29),Z5305,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),Z6150,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7071 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7146 u104 104),(R u1 Z8 1)⟩,⟨Z971,Z4362,(R (R Z7644 u88 88) u104 104),Z971⟩,⟨(R u93 Z1580 93),Z5359,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6222,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3569,(R (R Z7295 u80 80) u88 88),(R u72 Z179 72)⟩,⟨Z1119,Z4548,Z1119,Z1119⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5534 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u60 Z2646 60),(R Z6478 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z477,Z3763,(R Z7417 u80 80),Z477⟩,⟨Z1310,(R Z5077 u78 78),Z1310,Z1310⟩,⟨Z2151,Z5688,Z2151,Z2151⟩,⟨(R u127 Z2828 127),Z6765,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z694,(R Z4175 u78 78),(R Z7506 u88 88),Z694⟩,⟨(R u60 Z1426 60),Z5211,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),Z5966,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3009 60),Z6876,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R Z7191 u80 80),(R u65 Z34 65)⟩,⟨Z997,Z4416,(R Z7689 u104 104),Z997⟩,⟨Z1627,Z5403,Z1627,Z1627⟩,⟨(R u113 Z2515 113),(R (R Z6302 u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3616,(R Z7312 u104 104),Z264⟩,⟨Z1149,(R Z4624 u103 103),Z1149,Z1149⟩,⟨Z1945,Z5570,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z3830,(R (R Z7436 u80 80) u104 104),Z524⟩,⟨Z1349,(R Z5100 u78 78),Z1349,Z1349⟩,⟨Z2178,(R Z5728 u103 103),Z2178,Z2178⟩,⟨(R u64 Z2854 64),(R Z6786 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z778 12),(R Z4224 u103 103),Z7524,(R u12 Z778 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5247,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6014,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3062 60),Z6960,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,Z7210,(R u65 Z66 65)⟩,⟨Z1023,Z4455,(R Z7742 u104 104),Z1023⟩,⟨(R Z1733 u36 36),Z5449,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3680,(R Z7345 u104 104),(R Z321 u8 8)⟩,⟨Z1192,Z4666,Z1192,Z1192⟩,⟨Z1978,Z5603,Z1978,Z1978⟩,⟨Z2763,(R Z6610 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z569 12),Z3879,(R (R Z7461 u80 80) u104 104),(R u12 Z569 12)⟩,⟨Z1381,(R Z5139 u78 78),Z1381,Z1381⟩,⟨Z2212,Z5797,Z2212,Z2212⟩,⟨Z2916,(R Z6810 u104 104),Z2916,Z2916⟩⟩,⟨⟨Z883,Z4270,Z7550,Z883⟩,⟨(R u93 Z1487 93),Z5283,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6082,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3169 64),Z7004,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,Z7241,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z4522 u103 103),Z7833,(R u93 Z1077 93)⟩,⟨(R Z1789 u36 36),Z5495,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2587 49),(R Z6418 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3718,(R Z7400 u80 80),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1219,Z4715,Z1219,Z1219⟩,⟨(R Z2054 u8 8),Z5643,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2784,Z6694,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z586 12),(R Z4147 u78 78),(R Z7486 u80 80),(R u12 Z586 12)⟩,⟨Z1408,(R Z5176 u78 78),Z1408,Z1408⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨Z2978,Z6834,Z2978,Z2978⟩⟩,⟨⟨Z932,Z4320,Z7585,Z932⟩,⟨(R u29 Z1508 29),Z5323,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6175 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7082,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7175,(R u65 Z21 65)⟩,⟨Z984,Z4378,(R Z7655 u88 88),Z984⟩,⟨(R u93 Z1590 93),Z5368,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z6242,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z194,Z3575,(R (R Z7299 u80 80) u104 104),Z194⟩,⟨Z1131,Z4596,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5538,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u100 Z2664 100),Z6494,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3774,(R (R Z7423 u80 80) u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1322,(R Z5083 u78 78),Z1322,Z1322⟩,⟨Z2157,Z5698,Z2157,Z2157⟩,⟨Z2841,Z6770,Z2841,Z2841⟩⟩,⟨⟨Z729,(R Z4184 u78 78),(R Z7510 u88 88),Z729⟩,⟨(R u60 Z1431 60),Z5218,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2302 45),(R Z5981 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 Z3042 127),Z6914,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R Z7195 u80 80),(R u1 Z38 1)⟩,⟨Z1001,Z4434,Z7699,Z1001⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5413,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2519 113),(R Z6311 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3635,Z7316,(R Z271 u8 8)⟩,⟨Z1158,(R Z4631 u103 103),Z1158,Z1158⟩,⟨Z1956,Z5577,Z1956,Z1956⟩,⟨Z2734,Z6558,Z2734,Z2734⟩⟩,⟨⟨Z551,Z3856,(R Z7440 u80 80),Z551⟩,⟨Z1355,(R Z5111 u78 78),Z1355,Z1355⟩,⟨Z2185,Z5734,Z2185,Z2185⟩,⟨(R u64 Z2858 64),(R Z6790 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z784 12),Z4235,Z7533,(R u12 Z784 12)⟩,⟨(R u29 Z1471 29),Z5256,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩,⟨(R u60 Z3066 60),(R (R Z6974 u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7219 u104 104),(R u65 Z70 65)⟩,⟨Z1030,Z4471,Z7761,Z1030⟩,⟨(R u100 Z1749 100),Z5457,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3688,(R Z7354 u104 104),(R Z325 u8 8)⟩,⟨(R Z1197 u88 88),Z4676,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,Z5620,Z1996,Z1996⟩,⟨Z2771,Z6630,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z573 12),(R Z4124 u78 78),(R (R Z7465 u80 80) u104 104),(R u12 Z573 12)⟩,⟨Z1388,(R Z5143 u78 78),Z1388,Z1388⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨(R u113 Z2934 113),(R Z6818 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,(R Z4282 u103 103),Z7559,Z907⟩,⟨(R u93 Z1493 93),(R Z5290 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6110 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7022,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R Z7257 u104 104),(R u65 Z117 65)⟩,⟨Z1095,Z4527,Z7846,Z1095⟩,⟨(R u100 Z1848 100),Z5510,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R Z7404 u80 80),(R u65 Z434 65)⟩,⟨(R Z1227 u8 8),(R Z5059 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z2084 45),(R Z5655 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,Z6750,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z4158 u78 78) u103 103),Z7492,(R u12 Z591 12)⟩,⟨Z1414,(R Z5183 u78 78),Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z5848,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2990,Z6843,Z2990,Z2990⟩⟩,⟨⟨Z941,Z4328,(R Z7609 u104 104),Z941⟩,⟨(R u93 Z1528 93),Z5336,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 Z2445 64),(R Z6186 u88 88),(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7086,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3361,(R Z7180 u104 104),(R u65 Z25 65)⟩,⟨Z989,Z4388,(R (R Z7664 u88 88) u104 104),Z989⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5385,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),(R Z6262 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R Z7303 u80 80),(R u65 Z226 65)⟩,⟨Z1141,Z4603,Z1141,Z1141⟩,⟨Z1925,Z5555,Z1925,Z1925⟩,⟨(R u100 Z2673 100),Z6510,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R Z510 u78 78),Z3799,(R (R Z7427 u80 80) u88 88),(R Z510 u78 78)⟩,⟨Z1330,(R Z5090 u78 78),Z1330,Z1330⟩,⟨Z2161,Z5718,Z2161,Z2161⟩,⟨Z2846,Z6776,Z2846,Z2846⟩⟩,⟨⟨Z748,Z4196,Z7515,Z748⟩,⟨Z1441,Z5231,Z1441,Z1441⟩,⟨(R u45 Z2312 45),Z5990,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6940 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R Z7199 u80 80),(R u1 Z42 1)⟩,⟨Z1005,Z4442,(R Z7710 u104 104),Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6322 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3644,(R Z7324 u104 104),(R u72 Z285 72)⟩,⟨Z1169,(R Z4643 u103 103),Z1169,Z1169⟩,⟨Z1968,Z5589,Z1968,Z1968⟩,⟨Z2748,Z6578,Z2748,Z2748⟩⟩,⟨⟨(R Z559 u76 76),Z3866,(R Z7447 u80 80),(R Z559 u76 76)⟩,⟨Z1359,(R Z5120 u78 78),Z1359,Z1359⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z2867,Z6795,Z2867,Z2867⟩⟩,⟨⟨Z793,Z4247,(R Z7541 u104 104),Z793⟩,⟨(R u29 Z1476 29),Z5262,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6982,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7229 u88 88),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z4495,(R Z7800 u104 104),(R Z1037 u88 88)⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3694,(R Z7372 u104 104),(R u72 Z332 72)⟩,⟨Z1203,Z4693,Z1203,Z1203⟩,⟨Z2003,(R Z5628 u103 103),Z2003,Z2003⟩,⟨Z2775,Z6658,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z578 12),(R Z4131 u78 78),(R Z7471 u80 80),(R u12 Z578 12)⟩,⟨Z1392,(R Z5160 u78 78),Z1392,Z1392⟩,⟨Z2224,(R Z5818 u103 103),Z2224,Z2224⟩,⟨(R u60 Z2950 60),(R Z6823 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z923,Z4292,(R (R Z7570 u88 88) u104 104),Z923⟩,⟨Z1500,Z5298,Z1500,Z1500⟩,⟨(R u45 Z2384 45),Z6130,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3209 u125 125),Z7050,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R Z7267 u104 104),(R u65 Z127 65)⟩,⟨Z1107,Z4534,Z1107,Z1107⟩,⟨(R u100 Z1858 100),Z5517,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2605 113),(R Z6454 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3738,(R Z7408 u80 80),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),(R (R Z5065 u78 78) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5659,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2809 u63 63),Z6755,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4163 u78 78),Z7496,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1418,Z5194,Z1418,Z1418⟩,⟨(R u12 Z2255 12),Z5864,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2994 u124 124),(R Z6857 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z958,Z4342,Z7625,Z958⟩,⟨(R u93 Z1535 93),Z5345,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2455 64),Z6191,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3318,Z7090,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z7112 u88 88),(R u1 Z4 1)⟩,⟨Z968,Z4352,(R Z7637 u88 88),Z968⟩,⟨(R u29 Z1564 29),Z5352,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6210,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z141,Z3564,Z7284,Z141⟩,⟨Z1116,Z4540,Z1116,Z1116⟩,⟨(R (R u100 Z1866 100) u104 104),Z5527,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2616 113),(R Z6470 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3759,(R Z7414 u80 80),(R u12 Z472 12)⟩,⟨Z1304,(R Z5071 u78 78),Z1304,Z1304⟩,⟨Z2136,(R Z5682 u103 103),Z2136,Z2136⟩,⟨(R u127 Z2818 127),Z6760,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z682,(R Z4171 u78 78),(R Z7503 u88 88),Z682⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5206,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u100 Z2273 100),Z5954,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2999,Z6864,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7188 u80 80),(R u65 Z30 65)⟩,⟨Z994,Z4404,(R Z7678 u88 88),Z994⟩,⟨(R u64 Z1624 64),Z5398,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z6282,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3613,Z7309,Z247⟩,⟨Z1146,Z4615,Z1146,Z1146⟩,⟨Z1937,(R Z5564 u103 103),Z1937,Z1937⟩,⟨(R u49 Z2688 49),(R Z6538 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3821,(R (R Z7432 u80 80) u88 88),(R u12 Z519 12)⟩,⟨Z1345,(R Z5096 u78 78),Z1345,Z1345⟩,⟨Z2175,(R Z5725 u103 103),Z2175,Z2175⟩,⟨(R u64 Z2851 64),(R Z6783 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4220,Z7520,(R Z773 u80 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5242,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),Z6002,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6951 u104 104),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R Z7207 u104 104),(R u65 Z63 65)⟩,⟨Z1017,Z4451,Z7735,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5439,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6341 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3675,(R Z7339 u88 88),Z300⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨(R Z1974 u104 104),(R Z5600 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2755,Z6591,Z2755,Z2755⟩⟩,⟨⟨Z564,Z3876,(R Z7455 u80 80),Z564⟩,⟨Z1375,(R Z5133 u78 78),Z1375,Z1375⟩,⟨Z2209,(R Z5791 u103 103),Z2209,Z2209⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6807,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4260,Z7547,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1484 93),Z5278,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6070 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6995,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R Z7235 u88 88),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4518,(R Z7809 u104 104),(R u29 Z1044 29)⟩,⟨(R Z1786 u36 36),Z5490,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2577 49),(R Z6403 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3713,Z7390,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1212,Z4703,Z1212,Z1212⟩,⟨(R Z2051 u36 36),Z5638,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2781,Z6682,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z583 12),(R Z4140 u78 78),(R Z7480 u80 80),(R u12 Z583 12)⟩,⟨Z1402,(R (R Z5170 u78 78) u103 103),Z1402,Z1402⟩,⟨Z2237,(R Z5828 u103 103),Z2237,Z2237⟩,⟨(R u60 Z2961 60),(R Z6831 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z928,Z4314,Z7581,Z928⟩,⟨(R u29 Z1505 29),Z5308,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6154,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7076 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,Z7164,(R u1 Z18 1)⟩,⟨Z979,Z4364,(R Z7646 u88 88),Z979⟩,⟨(R u93 Z1581 93),Z5361,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),(R Z6234 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3570,(R Z7296 u80 80),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1121,(R Z4590 u103 103),Z1121,Z1121⟩,⟨(R u45 Z1873 45),Z5535,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2651 u36 36),(R Z6479 u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z478,Z3765,(R Z7418 u80 80),Z478⟩,⟨Z1315,(R Z5079 u78 78),Z1315,Z1315⟩,⟨Z2152,Z5689,Z2152,Z2152⟩,⟨(R u127 Z2831 127),Z6766,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z695,(R Z4176 u78 78),(R Z7507 u88 88),Z695⟩,⟨(R u12 Z1427 12),Z5213,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2298 45),(R Z5970 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3025 u63 63),(R Z6902 u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3405,(R Z7192 u80 80),Z35⟩,⟨Z998,Z4426,Z7691,Z998⟩,⟨(R (R Z1653 u80 80) u88 88),Z5404,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6306 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z265,Z3620,Z7313,Z265⟩,⟨Z1151,(R Z4627 u103 103),Z1151,Z1151⟩,⟨Z1946,Z5572,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6547,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z528,Z3837,(R Z7437 u80 80),Z528⟩,⟨Z1352,(R Z5104 u78 78),Z1352,Z1352⟩,⟨Z2182,(R Z5730 u103 103),Z2182,Z2182⟩,⟨(R u64 Z2855 64),(R Z6787 u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z780,Z4227,Z7526,Z780⟩,⟨(R u29 Z1468 29),Z5249,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6018,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6968,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,Z7212,(R u65 Z67 65)⟩,⟨Z1024,Z4462,(R Z7745 u104 104),Z1024⟩,⟨(R Z1734 u36 36),Z5450,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2549 113),(R Z6354 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3682,Z7346,(R Z322 u8 8)⟩,⟨Z1193,Z4667,Z1193,Z1193⟩,⟨Z1983,Z5604,Z1983,Z1983⟩,⟨Z2764,(R Z6614 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z570 12),Z3881,(R (R Z7462 u80 80) u104 104),(R u12 Z570 12)⟩,⟨Z1383,(R (R Z5140 u78 78) u103 103),Z1383,Z1383⟩,⟨Z2213,Z5798,Z2213,Z2213⟩,⟨(R u113 Z2921 113),Z6812,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z894,Z4272,Z7553,Z894⟩,⟨(R u93 Z1489 93),(R Z5286 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6086,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,(R Z7010 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3534,Z7243,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z4523 u103 103),Z7834,(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z5499,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6422,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3719,(R Z7401 u80 80),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1222 u8 8),Z4716,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5645,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2785,Z6726,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z588 12),(R Z4148 u78 78),(R Z7489 u88 88),(R u12 Z588 12)⟩,⟨Z1409,(R Z5178 u78 78),Z1409,Z1409⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨Z2979,Z6835,Z2979,Z2979⟩⟩,⟨⟨Z933,Z4322,Z7599,Z933⟩,⟨(R u29 Z1509 29),Z5325,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6178,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7083 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R Z7176 u88 88),(R u65 Z22 65)⟩,⟨Z985,Z4379,(R (R Z7661 u88 88) u104 104),Z985⟩,⟨(R u93 Z1591 93),Z5369,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),(R Z6246 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3577,(R Z7300 u80 80),(R u1 Z195 1)⟩,⟨Z1138,Z4599,Z1138,Z1138⟩,⟨(R u109 Z1917 109),Z5540,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u100 Z2666 100),Z6498,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3793,(R (R Z7424 u80 80) u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨Z1327,(R Z5084 u78 78),Z1327,Z1327⟩,⟨Z2158,Z5700,Z2158,Z2158⟩,⟨Z2843,(R Z6771 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z745,Z4190,Z7512,Z745⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5220,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2304 45),(R Z5982 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3043 127),(R Z6933 u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,(R Z7196 u80 80),(R u1 Z39 1)⟩,⟨Z1002,Z4435,(R Z7705 u104 104),Z1002⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5423 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6314 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3639,Z7318,(R Z273 u8 8)⟩,⟨Z1160,(R Z4632 u103 103),Z1160,Z1160⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨Z2743,(R Z6570 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z555,Z3858,(R Z7441 u80 80),Z555⟩,⟨Z1356,(R Z5113 u78 78),Z1356,Z1356⟩,⟨Z2186,Z5736,Z2186,Z2186⟩,⟨Z2859,(R Z6791 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z787,Z4236,Z7537,Z787⟩,⟨(R u29 Z1472 29),Z5259,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z6038,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3067 60),(R Z6976 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7224,(R u65 Z71 65)⟩,⟨Z1031,Z4480,Z7782,Z1031⟩,⟨(R u100 Z1750 100),Z5458,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2553 113),(R Z6369 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3689,(R Z7362 u104 104),(R u72 Z328 72)⟩,⟨(R Z1198 u88 88),Z4680,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1998,Z5621,Z1998,Z1998⟩,⟨Z2772,Z6634,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z574 12),(R Z4126 u78 78),(R (R Z7466 u80 80) u104 104),(R u12 Z574 12)⟩,⟨Z1389,(R Z5144 u78 78),Z1389,Z1389⟩,⟨Z2218,Z5807,Z2218,Z2218⟩,⟨(R Z2942 u125 125),(R Z6819 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z920,(R Z4284 u103 103),Z7562,Z920⟩,⟨(R u93 Z1494 93),Z5293,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u78 78),Z6114,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7028,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7262,(R u65 Z118 65)⟩,⟨Z1096,Z4528,Z1096,Z1096⟩,⟨(R u100 Z1852 100),Z5512,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R Z7405 u80 80),(R u65 Z440 65)⟩,⟨Z1254,(R Z5060 u78 78),Z1254,Z1254⟩,⟨(R u45 Z2089 45),Z5656,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2803,(R Z6752 u88 88),Z2803,Z2803⟩⟩,⟨⟨Z618,(R (R Z4159 u78 78) u103 103),(R Z7493 u104 104),Z618⟩,⟨Z1415,(R Z5185 u78 78),Z1415,Z1415⟩,⟨(R u12 Z2249 12),Z5853,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2991,(R Z6848 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z953,Z4334,Z7612,Z953⟩,⟨(R u93 Z1530 93),Z5338,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2452 64),(R Z6187 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7087 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3363,Z7181,(R u65 Z26 65)⟩,⟨Z990,(R Z4390 u103 103),(R Z7667 u88 88),Z990⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5388,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),Z6266,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R Z7304 u80 80),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z4604,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1928,Z5557,Z1928,Z1928⟩,⟨(R Z2676 u124 124),Z6514,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3800,(R (R Z7428 u80 80) u88 88),(R (R Z511 u76 76) u78 78)⟩,⟨Z1333,(R Z5091 u78 78),Z1333,Z1333⟩,⟨Z2162,Z5719,Z2162,Z2162⟩,⟨Z2847,(R Z6779 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z750,Z4202,Z7516,Z750⟩,⟨Z1444,Z5233,Z1444,Z1444⟩,⟨(R u109 Z2313 109),Z5994,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3054 60),(R Z6941 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R Z7200 u80 80),(R u1 Z43 1)⟩,⟨Z1006,Z4443,Z7715,Z1006⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6323 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3645,Z7326,(R u72 Z286 72)⟩,⟨Z1170,(R Z4644 u103 103),Z1170,Z1170⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨Z2749,Z6579,Z2749,Z2749⟩⟩,⟨⟨(R Z560 u76 76),Z3868,(R Z7448 u80 80),(R Z560 u76 76)⟩,⟨Z1360,(R Z5122 u78 78),Z1360,Z1360⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6798 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z796 12),Z4248,(R Z7542 u104 104),(R u12 Z796 12)⟩,⟨(R u29 Z1477 29),Z5263,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z6054 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6984 u104 104),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R (R Z7230 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),Z4496,(R Z7803 u104 104),(R Z1038 u88 88)⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3696,(R Z7373 u104 104),(R u72 Z334 72)⟩,⟨Z1205,Z4694,Z1205,Z1205⟩,⟨Z2032,(R Z5630 u103 103),Z2032,Z2032⟩,⟨Z2776,Z6662,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z579 12),(R Z4132 u78 78),(R Z7472 u80 80),(R u12 Z579 12)⟩,⟨Z1394,(R Z5161 u78 78),Z1394,Z1394⟩,⟨Z2225,(R Z5819 u103 103),Z2225,Z2225⟩,⟨Z2952,(R Z6824 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z924,Z4294,(R Z7571 u88 88),Z924⟩,⟨(R u29 Z1501 29),Z5299,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6134,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u127 Z3254 127),Z7054,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R Z7268 u104 104),(R u65 Z128 65)⟩,⟨Z1108,Z4535,Z1108,Z1108⟩,⟨(R u100 Z1859 100),Z5519,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2612 113),(R Z6455 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3739,(R Z7409 u80 80),Z455⟩,⟨(R u93 Z1286 93),(R Z5066 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5661,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,(R Z6756 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4164 u78 78),Z7497,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1419 12),Z5197,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5899,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2995 u124 124),(R Z6858 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z959,Z4346,(R Z7633 u88 88),Z959⟩,⟨(R Z1552 u78 78),Z5346,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2457,Z6194,Z2457,Z2457⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,(R Z7113 u88 88),(R u1 Z6 1)⟩,⟨Z969,Z4354,(R Z7638 u88 88),Z969⟩,⟨(R u29 Z1565 29),Z5357,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6214,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3566,Z7285,(R (R Z164 u8 8) u36 36)⟩,⟨Z1117,Z4546,Z1117,Z1117⟩,⟨(R (R u100 Z1867 100) u104 104),Z5530,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2617 113),(R Z6474 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3760,(R (R Z7415 u80 80) u104 104),(R u12 Z474 12)⟩,⟨Z1307,(R Z5073 u78 78),Z1307,Z1307⟩,⟨Z2144,(R Z5683 u103 103),Z2144,Z2144⟩,⟨Z2820,Z6761,Z2820,Z2820⟩⟩,⟨⟨Z692,(R Z4172 u78 78),(R (R Z7504 u88 88) u104 104),Z692⟩,⟨Z1424,Z5208,Z1424,Z1424⟩,⟨(R u100 Z2279 100),Z5958,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3003 60),Z6874,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7189 u80 80),(R u65 Z31 65)⟩,⟨Z995,Z4414,(R Z7679 u88 88),Z995⟩,⟨(R u64 Z1625 64),Z5399,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2513 113),(R Z6294 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z255,Z3614,Z7310,Z255⟩,⟨(R Z1147 u88 88),Z4616,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z5567,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z6539 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z521 12),Z3824,(R Z7434 u80 80),(R u12 Z521 12)⟩,⟨Z1347,(R Z5097 u78 78),Z1347,Z1347⟩,⟨Z2176,(R Z5726 u103 103),Z2176,Z2176⟩,⟨Z2852,(R Z6784 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z774 u80 80),(R Z4222 u103 103),Z7522,(R Z774 u80 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5243,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3060 60),Z6954,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7208,(R u65 Z64 65)⟩,⟨Z1018,Z4452,Z7738,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6342 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,Z3677,(R Z7340 u88 88),Z315⟩,⟨Z1190,Z4659,Z1190,Z1190⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨Z2757,Z6594,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z566 12),Z3877,(R Z7456 u80 80),(R u12 Z566 12)⟩,⟨Z1377,(R Z5134 u78 78),Z1377,Z1377⟩,⟨Z2210,(R Z5792 u103 103),Z2210,Z2210⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6808,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4262,Z7548,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1485 93),Z5280,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6074,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6996,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,Z7238,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z4519,(R Z7810 u104 104),(R u93 Z1070 93)⟩,⟨(R Z1787 u36 36),Z5492,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3715,(R Z7398 u80 80),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1214,Z4704,Z1214,Z1214⟩,⟨(R (R Z2052 u8 8) u36 36),Z5639,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2782,Z6683,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z584 12),(R Z4142 u78 78),(R Z7481 u80 80),(R u12 Z584 12)⟩,⟨Z1406,(R Z5173 u78 78),Z1406,Z1406⟩,⟨Z2238,(R Z5830 u103 103),Z2238,Z2238⟩,⟨(R u60 Z2962 60),Z6832,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z930,Z4316,Z7582,Z930⟩,⟨(R u29 Z1506 29),Z5318,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6170,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7077 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z7165,(R u65 Z19 65)⟩,⟨Z980,Z4370,(R Z7647 u88 88),Z980⟩,⟨(R u93 Z1582 93),Z5366,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R Z6235 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3572,(R Z7297 u80 80),(R u100 Z183 100)⟩,⟨Z1127,(R Z4592 u103 103),Z1127,Z1127⟩,⟨(R u45 Z1886 45),Z5536,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u100 Z2660 100),(R Z6482 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z495,Z3767,(R Z7420 u80 80),Z495⟩,⟨Z1316,(R (R Z5080 u78 78) u103 103),Z1316,Z1316⟩,⟨Z2154,Z5693,Z2154,Z2154⟩,⟨(R Z2836 u103 103),(R Z6767 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z696,(R Z4182 u78 78),(R Z7508 u88 88),Z696⟩,⟨(R u60 Z1428 60),Z5215,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),Z5974,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 Z3037 127),Z6906,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R Z7193 u80 80),(R u1 Z36 1)⟩,⟨Z999,Z4427,Z7692,Z999⟩,⟨(R (R Z1654 u88 88) u128 128),Z5408,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6307 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3632,Z7314,Z267⟩,⟨Z1154,(R Z4628 u103 103),Z1154,Z1154⟩,⟨Z1948,Z5573,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6550,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z531,Z3840,(R Z7438 u80 80),Z531⟩,⟨Z1353,(R Z5106 u78 78),Z1353,Z1353⟩,⟨Z2183,Z5732,Z2183,Z2183⟩,⟨Z2856,(R Z6788 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z781,Z4231,(R Z7531 u104 104),Z781⟩,⟨(R u29 Z1469 29),Z5253,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6971 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z7216,(R u65 Z68 65)⟩,⟨Z1025,Z4463,Z7754,Z1025⟩,⟨(R Z1735 u36 36),Z5452,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3683,Z7347,(R Z323 u8 8)⟩,⟨(R Z1195 u88 88),Z4668,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1984,Z5606,Z1984,Z1984⟩,⟨Z2768,(R Z6618 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z571 12),(R Z4122 u78 78),(R (R Z7463 u80 80) u104 104),(R u12 Z571 12)⟩,⟨Z1384,(R Z5141 u78 78),Z1384,Z1384⟩,⟨Z2214,Z5802,Z2214,Z2214⟩,⟨(R u113 Z2927 113),Z6813,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z904,Z4278,Z7554,Z904⟩,⟨(R u93 Z1490 93),(R Z5287 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6090,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3201,(R Z7011 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7245,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4524 u103 103),Z7835,(R u93 Z1083 93)⟩,⟨(R u100 Z1846 100),Z5501,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),Z6426,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,Z3721,(R Z7402 u80 80),Z406⟩,⟨(R Z1224 u8 8),(R Z5057 u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2056 u8 8) u36 36),Z5648,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2786,Z6748,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z589 12),(R Z4155 u78 78),Z7490,(R u12 Z589 12)⟩,⟨Z1412,(R Z5179 u78 78),Z1412,Z1412⟩,⟨(R u60 Z2245 60),Z5843,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2982,Z6836,Z2982,Z2982⟩⟩,⟨⟨Z934,Z4326,(R Z7606 u104 104),Z934⟩,⟨(R u29 Z1510 29),(R Z5332 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6179,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7084,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z7177,(R u65 Z23 65)⟩,⟨Z986,Z4380,(R (R Z7662 u88 88) u104 104),Z986⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5371,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),Z6254,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z218,Z3578,(R Z7301 u80 80),Z218⟩,⟨Z1139,Z4600,Z1139,Z1139⟩,⟨(R Z1920 u103 103),Z5552,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2667,(R Z6502 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3794,(R (R Z7425 u80 80) u88 88),(R (R Z508 u76 76) u78 78)⟩,⟨Z1328,(R Z5086 u78 78),Z1328,Z1328⟩,⟨Z2159,Z5703,Z2159,Z2159⟩,⟨Z2844,Z6774,Z2844,Z2844⟩⟩,⟨⟨Z746,Z4192,Z7513,Z746⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5224,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2306 45),(R Z5983 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3044 127),(R (R Z6934 u80 80) u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7197 u80 80),(R u1 Z40 1)⟩,⟨Z1003,Z4436,(R Z7706 u104 104),Z1003⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5426,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2522,(R (R Z6318 u80 80) u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z276 72),Z3641,Z7321,(R u72 Z276 72)⟩,⟨Z1165,(R Z4635 u103 103),Z1165,Z1165⟩,⟨Z1960,Z5582,Z1960,Z1960⟩,⟨Z2746,Z6574,Z2746,Z2746⟩⟩,⟨⟨Z556,Z3860,(R Z7442 u80 80),Z556⟩,⟨Z1357,(R Z5116 u78 78),Z1357,Z1357⟩,⟨Z2187,Z5738,Z2187,Z2187⟩,⟨(R u64 Z2860 64),Z6793,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z789 12),Z4240,(R Z7539 u104 104),(R u12 Z789 12)⟩,⟨(R u29 Z1473 29),(R Z5260 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z6042 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3068 60),(R Z6977 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R Z7227 u88 88),Z87⟩,⟨Z1035,(R Z4484 u103 103),Z7788,Z1035⟩,⟨(R u100 Z1751 100),Z5459,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2554 113),(R Z6370 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3690,(R Z7370 u104 104),(R u72 Z329 72)⟩,⟨(R Z1199 u88 88),Z4686,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1999,Z5623,Z1999,Z1999⟩,⟨Z2773,Z6638,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z576 12),(R Z4128 u78 78),(R Z7469 u80 80),(R u12 Z576 12)⟩,⟨Z1390,(R Z5146 u78 78),Z1390,Z1390⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨Z2946,(R Z6820 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z921,Z4288,(R Z7567 u88 88),Z921⟩,⟨(R u93 Z1496 93),Z5294,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6118,Z2382,Z2382⟩,⟨(R (R Z3207 u125 125) u128 128),Z7029,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,(R Z7265 u104 104),(R u65 Z125 65)⟩,⟨Z1101,Z4531,Z1101,Z1101⟩,⟨(R u100 Z1853 100),(R Z5513 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3735,(R Z7406 u80 80),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R Z5062 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z5657,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2806,Z6753,Z2806,Z2806⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4160 u78 78) u103 103),Z7494,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1416 12),(R Z5188 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5855,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2992,Z6851,Z2992,Z2992⟩⟩,⟨⟨Z954,Z4336,Z7620,Z954⟩,⟨(R u93 Z1531 93),Z5341,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2453,Z6189,Z2453,Z2453⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7088,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3365,Z7182,(R u65 Z27 65)⟩,⟨Z991,(R Z4392 u103 103),(R Z7673 u88 88),Z991⟩,⟨Z1606,(R Z5391 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R Z7305 u80 80),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),Z4607,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,(R Z5559 u103 103),Z1931,Z1931⟩,⟨Z2681,Z6518,Z2681,Z2681⟩⟩,⟨⟨Z512,Z3811,(R (R Z7429 u80 80) u88 88),Z512⟩,⟨Z1335,(R Z5093 u78 78),Z1335,Z1335⟩,⟨Z2165,Z5720,Z2165,Z2165⟩,⟨(R u64 Z2848 64),(R Z6780 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z767,Z4210,Z7517,Z767⟩,⟨Z1450,Z5236,Z1450,Z1450⟩,⟨(R u109 Z2314 109),(R Z5997 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3055 60),(R Z6944 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,Z7202,(R u1 Z44 1)⟩,⟨Z1007,Z4444,Z7724,Z1007⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6326 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3649,(R Z7332 u88 88),(R u72 Z289 72)⟩,⟨Z1172,Z4651,Z1172,Z1172⟩,⟨(R Z1971 u104 104),Z5594,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,Z6582,Z2750,Z2750⟩⟩,⟨⟨(R Z561 u76 76),Z3873,(R Z7449 u80 80),(R Z561 u76 76)⟩,⟨Z1368,(R Z5123 u78 78),Z1368,Z1368⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R (R Z2888 u88 88) u128 128),Z6801,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4254,(R Z7543 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1479 29),Z5264,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2335 45),Z6058,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3072 60),Z6986,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7232 u88 88),(R u1 Z91 1)⟩,⟨Z1039,Z4506,(R Z7804 u104 104),Z1039⟩,⟨Z1763,(R Z5483 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3707,(R Z7374 u104 104),(R Z352 u103 103)⟩,⟨Z1206,Z4695,Z1206,Z1206⟩,⟨Z2033,Z5633,Z2033,Z2033⟩,⟨Z2777,Z6666,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z580 12),(R Z4134 u78 78),(R Z7474 u80 80),(R u12 Z580 12)⟩,⟨Z1395,(R Z5163 u78 78),Z1395,Z1395⟩,⟨Z2231,(R Z5823 u103 103),Z2231,Z2231⟩,⟨Z2956,(R Z6825 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z925,Z4296,(R Z7572 u88 88),Z925⟩,⟨(R u29 Z1502 29),Z5301,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),(R Z6138 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u127 Z3255 127),(R Z7068 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R Z7269 u104 104),(R u65 Z129 65)⟩,⟨Z1111,Z4536,Z1111,Z1111⟩,⟨(R u100 Z1860 100),Z5521,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2613 113),(R Z6458 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3741,(R (R Z7411 u80 80) u88 88),Z459⟩,⟨(R u93 Z1287 93),(R Z5067 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2812 u63 63),Z6757,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4167 u78 78),Z7498,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),Z5199,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5907 u88 88),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2996 u124 124),(R Z6859 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z960,Z4347,(R Z7634 u88 88),Z960⟩,⟨(R u29 Z1554 29),Z5347,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6198,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3320,Z7093,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,Z7122,(R u1 Z7 1)⟩,⟨Z970,Z4356,(R Z7640 u88 88),Z970⟩,⟨(R u29 Z1567 29),Z5358,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6218,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3568,(R Z7293 u80 80),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1118,Z4547,Z1118,Z1118⟩,⟨(R (R u100 Z1869 100) u104 104),Z5533,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2628,(R Z6475 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z475 12),Z3761,(R Z7416 u80 80),(R u12 Z475 12)⟩,⟨Z1309,(R Z5075 u78 78),Z1309,Z1309⟩,⟨Z2150,(R Z5685 u103 103),Z2150,Z2150⟩,⟨(R u127 Z2822 127),(R Z6764 u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z693,(R Z4174 u78 78),(R Z7505 u88 88),Z693⟩,⟨(R u12 Z1425 12),Z5209,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5962,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3007 60),Z6875,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R (R Z7190 u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z996,Z4415,(R Z7680 u88 88),Z996⟩,⟨(R u64 Z1626 64),Z5401,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2514 113),(R Z6298 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,Z3615,Z7311,Z256⟩,⟨Z1148,(R Z4623 u103 103),Z1148,Z1148⟩,⟨Z1943,Z5568,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6542,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3829,(R Z7435 u80 80),(R u12 Z522 12)⟩,⟨Z1348,(R Z5098 u78 78),Z1348,Z1348⟩,⟨Z2177,(R Z5727 u103 103),Z2177,Z2177⟩,⟨Z2853,(R (R Z6785 u80 80) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z776,(R Z4223 u103 103),(R Z7523 u104 104),Z776⟩,⟨(R (R Z1464 u76 76) u124 124),Z5245,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6010,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3061 60),Z6956,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,Z7209,(R u65 Z65 65)⟩,⟨Z1019,Z4454,(R Z7741 u104 104),Z1019⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z6343 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,Z3679,Z7343,Z320⟩,⟨Z1191,Z4660,Z1191,Z1191⟩,⟨(R Z1976 u104 104),Z5602,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2762,(R Z6606 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z567 12),Z3878,(R Z7459 u80 80),(R u12 Z567 12)⟩,⟨Z1380,(R Z5136 u78 78),Z1380,Z1380⟩,⟨Z2211,(R Z5794 u103 103),Z2211,Z2211⟩,⟨Z2893,Z6809,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4264,Z7549,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1486 93),Z5281,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6078,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6998,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R Z7240 u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4520,Z7825,(R u93 Z1076 93)⟩,⟨(R Z1788 u36 36),Z5494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3716,(R (R Z7399 u80 80) u88 88),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1216,Z4714,Z1216,Z1216⟩,⟨(R (R Z2053 u8 8) u36 36),Z5641,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2783,Z6690,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z585 12),(R Z4146 u78 78),(R Z7484 u80 80),(R u12 Z585 12)⟩,⟨Z1407,(R Z5174 u78 78),Z1407,Z1407⟩,⟨Z2241,(R Z5833 u103 103),Z2241,Z2241⟩,⟨Z2965,Z6833,Z2965,Z2965⟩⟩,⟨⟨Z931,Z4318,Z7583,Z931⟩,⟨(R u29 Z1507 29),Z5322,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R Z6174 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7080 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7173 u80 80),(R u65 Z20 65)⟩,⟨Z983,Z4372,(R Z7654 u88 88),Z983⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5367,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2494 49),Z6238,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3574,(R Z7298 u80 80),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1128,Z4595,Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2661,(R Z6486 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z505,Z3773,(R Z7421 u80 80),Z505⟩,⟨Z1321,(R Z5081 u78 78),Z1321,Z1321⟩,⟨Z2156,Z5694,Z2156,Z2156⟩,⟨Z2840,Z6768,Z2840,Z2840⟩⟩,⟨⟨Z724,(R Z4183 u78 78),(R Z7509 u88 88),Z724⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5217,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2300 45),Z5978,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3038 127),Z6912,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R (R Z7194 u80 80) u104 104),(R u1 Z37 1)⟩,⟨Z1000,Z4428,Z7695,Z1000⟩,⟨(R (R Z1655 u80 80) u128 128),Z5410,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),(R Z6310 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3633,Z7315,(R Z270 u8 8)⟩,⟨Z1155,(R Z4630 u103 103),Z1155,Z1155⟩,⟨Z1949,Z5575,Z1949,Z1949⟩,⟨(R Z2731 u125 125),Z6554,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z550,Z3854,(R Z7439 u80 80),Z550⟩,⟨Z1354,(R Z5110 u78 78),Z1354,Z1354⟩,⟨Z2184,Z5733,Z2184,Z2184⟩,⟨(R u64 Z2857 64),(R Z6789 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z783 12),Z4234,Z7532,(R u12 Z783 12)⟩,⟨(R u29 Z1470 29),Z5254,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6030,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6972 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,Z7217,(R u65 Z69 65)⟩,⟨Z1029,Z4464,Z7760,Z1029⟩,⟨(R Z1736 u36 36),Z5455,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2551 113),Z6362,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3684,Z7349,(R Z324 u8 8)⟩,⟨(R Z1196 u88 88),Z4675,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,Z5618,Z1987,Z1987⟩,⟨Z2769,(R Z6622 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z572 12),(R Z4123 u78 78),(R (R Z7464 u80 80) u104 104),(R u12 Z572 12)⟩,⟨Z1385,(R Z5142 u78 78),Z1385,Z1385⟩,⟨Z2215,Z5803,Z2215,Z2215⟩,⟨(R u113 Z2933 113),Z6815,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,Z4280,Z7555,Z906⟩,⟨(R u93 Z1491 93),(R Z5288 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6106,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,(R Z7013 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,Z7254,(R u65 Z116 65)⟩,⟨Z1091,Z4526,Z7844,Z1091⟩,⟨(R u100 Z1847 100),Z5504,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z429,Z3722,(R (R Z7403 u80 80) u104 104),Z429⟩,⟨(R Z1226 u8 8),(R Z5058 u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2083,Z5654,Z2083,Z2083⟩,⟨Z2787,(R Z6749 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z590 12),(R Z4156 u78 78),Z7491,(R u12 Z590 12)⟩,⟨Z1413,(R Z5181 u78 78),Z1413,Z1413⟩,⟨(R u12 Z2246 12),Z5845,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2989,(R Z6840 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z936,Z4327,(R Z7607 u104 104),Z936⟩,⟨(R u93 Z1527 93),Z5335,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩,⟨(R u64 Z3278 64),Z7085,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7179,(R u65 Z24 65)⟩,⟨Z988,Z4386,(R (R Z7663 u88 88) u104 104),Z988⟩,⟨(R u93 Z1593 93),Z5383,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6258,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R Z7302 u80 80),(R u65 Z221 65)⟩,⟨Z1140,Z4602,Z1140,Z1140⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨(R u100 Z2670 100),Z6506,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z509 u76 76),Z3795,(R (R (R Z7426 u80 80) u88 88) u104 104),(R Z509 u76 76)⟩,⟨Z1329,(R Z5089 u78 78),Z1329,Z1329⟩,⟨Z2160,(R Z5717 u103 103),Z2160,Z2160⟩,⟨(R u64 Z2845 64),Z6775,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z747,Z4194,(R Z7514 u104 104),Z747⟩,⟨Z1440,Z5230,Z1440,Z1440⟩,⟨(R u45 Z2307 45),Z5986,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3049 u124 124),(R Z6935 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,(R Z7198 u80 80),(R u1 Z41 1)⟩,⟨Z1004,(R Z4439 u103 103),(R Z7707 u104 104),Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5427,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6321 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3642,Z7323,(R u72 Z277 72)⟩,⟨Z1167,(R Z4636 u103 103),Z1167,Z1167⟩,⟨Z1967,Z5587,Z1967,Z1967⟩,⟨Z2747,Z6575,Z2747,Z2747⟩⟩,⟨⟨Z557,Z3861,(R Z7444 u80 80),Z557⟩,⟨Z1358,(R (R Z5119 u78 78) u103 103),Z1358,Z1358⟩,⟨Z2188,Z5739,Z2188,Z2188⟩,⟨Z2863,(R Z6794 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u12 Z790 12),Z4246,(R Z7540 u104 104),(R u12 Z790 12)⟩,⟨(R u29 Z1474 29),Z5261,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6046,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6979 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7228 u88 88),Z88⟩,⟨(R Z1036 u88 88),Z4494,Z7789,(R Z1036 u88 88)⟩,⟨(R u100 Z1753 100),Z5460,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2555 113),Z6374,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3691,(R Z7371 u104 104),(R u72 Z331 72)⟩,⟨Z1202,Z4687,Z1202,Z1202⟩,⟨Z2001,(R Z5627 u103 103),Z2001,Z2001⟩,⟨Z2774,Z6654,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z577 12),(R Z4130 u78 78),(R Z7470 u80 80),(R u12 Z577 12)⟩,⟨Z1391,(R (R Z5157 u78 78) u103 103),Z1391,Z1391⟩,⟨Z2223,Z5812,Z2223,Z2223⟩,⟨(R u60 Z2949 60),(R (R Z6821 u88 88) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z922,Z4290,(R Z7568 u88 88),Z922⟩,⟨(R (R u93 Z1499 93) u125 125),Z5296,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),(R Z6122 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7039,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R Z7266 u104 104),(R u65 Z126 65)⟩,⟨Z1105,Z4532,Z1105,Z1105⟩,⟨(R u100 Z1854 100),Z5516,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2604 113),(R Z6450 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3737,(R Z7407 u80 80),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),(R Z5064 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),Z5658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2808 u63 63),Z6754,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4162 u78 78),Z7495,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),Z5193,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2254 60),Z5858,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2993 u124 124),(R Z6856 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z957,(R Z4338 u103 103),Z7621,Z957⟩,⟨(R u93 Z1533 93),Z5343,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 Z2454 64),Z6190,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3317,Z7089,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3366,Z7183,(R u65 Z28 65)⟩,⟨Z992,Z4402,(R Z7674 u88 88),Z992⟩,⟨(R u64 Z1621 64),(R Z5392 u103 103),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2510 113),Z6274,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,Z7307,(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),Z4608,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1935,(R Z5560 u103 103),Z1935,Z1935⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3816,(R (R Z7430 u80 80) u88 88),(R u12 Z516 12)⟩,⟨Z1342,(R (R Z5094 u78 78) u103 103),Z1342,Z1342⟩,⟨Z2166,Z5721,Z2166,Z2166⟩,⟨(R u64 Z2849 64),(R (R Z6781 u80 80) u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4211,Z7518,(R Z771 u80 80)⟩,⟨(R Z1460 u76 76),(R Z5239 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2315 109),(R Z5998 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6947 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,(R Z7203 u88 88),(R u1 Z45 1)⟩,⟨Z1008,Z4446,Z7725,Z1008⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5436,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6330 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,Z3651,(R (R Z7335 u88 88) u104 104),Z292⟩,⟨Z1174,Z4654,Z1174,Z1174⟩,⟨(R Z1972 u104 104),Z5596,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2752,Z6586,Z2752,Z2752⟩⟩,⟨⟨(R Z562 u76 76),Z3874,(R Z7451 u80 80),(R Z562 u76 76)⟩,⟨Z1369,(R Z5125 u78 78),Z1369,Z1369⟩,⟨Z2199,Z5748,Z2199,Z2199⟩,⟨(R (R Z2889 u88 88) u104 104),Z6803,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4256,(R Z7544 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1481 29),Z5266,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2336 45),Z6062,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u60 Z3076 60),Z6987,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7233 u88 88),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),Z4507,(R Z7805 u104 104),(R Z1040 u88 88)⟩,⟨Z1765,(R Z5486 u103 103),Z1765,Z1765⟩,⟨Z2575,Z6390,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z380 72),Z3708,Z7380,(R u72 Z380 72)⟩,⟨Z1208,Z4696,Z1208,Z1208⟩,⟨Z2038,Z5634,Z2038,Z2038⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z581 12),(R Z4136 u78 78),(R Z7477 u80 80),(R u12 Z581 12)⟩,⟨Z1396,(R (R Z5167 u78 78) u103 103),Z1396,Z1396⟩,⟨Z2235,(R Z5824 u103 103),Z2235,Z2235⟩,⟨(R u60 Z2958 60),(R Z6826 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z926,Z4306,(R Z7575 u88 88),Z926⟩,⟨(R u29 Z1503 29),Z5303,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6146,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7070 u80 80) u88 88),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,Z7275,(R u65 Z130 65)⟩,⟨Z1112,Z4538,Z1112,Z1112⟩,⟨(R u100 Z1864 100),Z5523,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2614 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,Z3756,(R Z7412 u80 80),Z466⟩,⟨(R u93 Z1292 93),(R Z5068 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2815 127),Z6758,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4168 u78 78),(R Z7501 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1421 12),Z5203,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2269,Z5935,Z2269,Z2269⟩,⟨Z2997,(R Z6860 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z962,Z4350,(R (R Z7635 u88 88) u104 104),Z962⟩,⟨(R u29 Z1555 29),Z5348,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6202 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3325,Z7096,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38824 ok38824)

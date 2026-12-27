import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32513 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1134993975838007326) (lf 155655) (lf 155655)) (node (lf 16577388711) (lf 6641611579735509680158) (lf 16577388711) (lf 16577388711)) (node (lf 1843423) (lf 9372063014101892137072) (lf 1843423) (lf 1843423)) (node (lf 9298276040562678857908) (lf 1044949469739221000) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 115460667555987) (lf 1116992774085738550) (lf 115460667555987) (lf 115460667555987)) (node (lf 1728707) (lf 7822230227550390878248) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 17181925398) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2056435) (lf 936845490522816548) (lf 2056435) (lf 2056435))) (node (node (lf 88859811084653856798556166) (lf 1117015860944044099) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480645) (lf 1117015864433901664) (lf 7315480645) (lf 7315480645)) (node (lf 9224444023324234301610) (lf 936856485035114564) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260687) (lf 1062958375522631750) (lf 3260687) (lf 3260687))) (node (node (lf 97318524477583) (lf 1135002773273673774) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154714497220) (lf 8265042165009354391606) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303419363505) (lf 1071986464089030764) (lf 141303419363505) (lf 141303419363505)) (node (lf 3342711) (lf 1153049061915164752) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1105927) (lf 1144006675268616232) (lf 1105927) (lf 1105927)) (node (lf 417835) (lf 9297969747952281223198) (lf 417835) (lf 417835)) (node (lf 17248821471) (lf 108862053597192) (lf 17248821471) (lf 17248821471)) (node (lf 140204444672243) (lf 882802293517877262) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302683) (lf 1117002669690388552) (lf 1302683) (lf 1302683)) (node (lf 12027736542807803314182) (lf 9298113868637915480104) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1130537657895387172) (lf 16577847527) (lf 16577847527)) (node (lf 2089087) (lf 9002947946860493013028) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 1135043456478969976) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040681615) (lf 9371756733043346669614) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167084) (lf 140754334285892) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211559) (lf 1062977067220303976) (lf 3211559) (lf 3211559))) (node (node (lf 97318524493969) (lf 1116992772810670134) (lf 97318524493969) (lf 97318524493969)) (node (lf 135254360342726) (lf 8265096218100487585864) (lf 135254360342726) (lf 135254360342726)) (node (lf 9445818464106941382832) (lf 140753998143606) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 109962102702152) (lf 9003074085033454960744) (lf 109962102702152) (lf 109962102702152)))) (node (node (node (lf 145140366778374) (lf 138550008840259) (lf 145140366778374) (lf 145140366778374)) (node (lf 2056363) (lf 8265096195010743402526) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 17181138952) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968232630) (lf 891803990382395414) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 352291) (lf 1080980466318344259) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 900818893063913524) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 1062940781927301158) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304359002337) (lf 936845490657034278) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7181033515) (lf 1008893187614048286) (lf 7181033515) (lf 7181033515)) (node (lf 15101206729) (lf 9150548926545760272430) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 114359611883600) (lf 140203907735787) (lf 140203907735787)) (node (lf 3211591) (lf 8707800059272789360708) (lf 3211591) (lf 3211591))) (node (node (lf 7717969971) (lf 1008923973939626070) (lf 7717969971) (lf 7717969971)) (node (lf 12691900407449987498056) (lf 9372026963314640552008) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727329415253) (lf 1098968476816801800) (lf 68727329415253) (lf 68727329415253)) (lf 131954482741360))) (node (node (node (lf 10671480971) (lf 963869282075697204) (lf 10671480971) (lf 10671480971)) (node (lf 8523341871) (lf 9372026940224896368670) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1130537656418992142) (lf 7852630117) (lf 7852630117)) (node (lf 16712130805) (lf 17180590102) (lf 16712130805) (lf 16712130805))) (node (node (lf 125905692565637) (lf 1080981571400237142) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 1080973873275338824) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 16845766744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195139) (lf 9076861025044543668262) (lf 3195139) (lf 3195139))) (node (node (lf 1062946280693907620) (lf 100067102031926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 9298059832039456702516) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 134150821412952) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211625) (lf 1153035867104346182) (lf 3211625) (lf 3211625))) (node (node (lf 12685058213) (lf 7379454321087469649950) (lf 12685058213) (lf 12685058213)) (node (lf 1728667) (lf 9372081013107238862932) (lf 1728667) (lf 1728667)) (node (lf 139104664576181) (lf 130853695766536) (lf 139104664576181) (lf 139104664576181)) (lf 900806791725080606)))) (node (node (node (node (lf 1138821) (lf 94569275613224) (lf 1138821) (lf 1138821)) (node (lf 1499317) (lf 7895990176750040891422) (lf 1499317) (lf 1499317)) (node (lf 14967038111) (lf 137998238859272) (lf 14967038111) (lf 14967038111)) (node (lf 69827109511255) (lf 129749620555784) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 151738242203666) (lf 1144014371850010678) (lf 151738242203666) (lf 151738242203666)) (node (lf 125908377215173) (lf 8264961092519480180776) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 138000521789476) (lf 7047274567) (lf 7047274567)) (node (lf 8389607532) (lf 1071953479344177188) (lf 8389607532) (lf 8389607532))) (node (node (lf 127005338443943) (lf 1135030264486920288) (lf 127005338443943) (lf 127005338443943)) (node (lf 893009) (lf 1135039059036438640) (lf 893009) (lf 893009)) (node (lf 8389501035) (lf 1044942876092203076) (lf 8389501035) (lf 8389501035)) (node (lf 3277077) (lf 140750777352262) (lf 3277077) (lf 3277077))) (node (node (lf 96218744414351) (lf 954862086713409588) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 7896161326730020814902) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057856689) (lf 1130538762238869612) (lf 132507057856689) (lf 132507057856689)) (node (lf 100066497421366) (lf 9076897076931306881104) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 4764803079) (lf 116559775957027) (lf 4764803079) (lf 4764803079)) (node (lf 1548467) (lf 7896026205547059920926) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 10402594824) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204444672183) (lf 1153035863346249742) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34086941016078) (lf 1135017070347386952) (lf 34086941016078) (lf 34086941016078)) (node (lf 15503794375) (lf 9150593959243499175976) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 140754334023716) (lf 16577781927) (lf 16577781927)) (node (lf 572024230268092478) (lf 1062939679261392932) (lf 572024230268092478) (lf 572024230268092478))) (node (node (lf 57177356402696) (lf 1144050653250650179) (lf 57177356402696) (lf 57177356402696)) (node (lf 1071978771065159878) (lf 8264961095818015064110) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1135039063399366828) (lf 138001997561926) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3326247) (lf 1071986465498316908) (lf 3326247) (lf 3326247))) (node (node (lf 132503030833297) (lf 963880281084444744) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603593) (lf 9371900862525073948744) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896947) (lf 90162369576968) (lf 7986896947) (lf 7986896947)) (node (lf 116557896908867) (lf 1153056760107286632) (lf 116557896908867) (lf 116557896908867)))) (node (node (node (lf 145140367032329) (lf 819750800632234030) (lf 145140367032329) (lf 145140367032329)) (node (lf 16980091061) (lf 9371900839435329765406) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130494775464869902) (lf 1892515) (lf 1892515)) (node (lf 2039929) (lf 140748628738070) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 1117009268907638868) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 1080962878159061044) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 1098969578946330662) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224751857) (lf 140749300875302) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15772000427) (lf 1144001176435408926) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 9150593962542034059310) (lf 15101206673) (lf 15101206673)) (node (lf 17114734831) (lf 1062963871671484496) (lf 17114734831) (lf 17114734831)) (node (lf 3244369) (lf 1071964470836396100) (lf 3244369) (lf 3244369))) (node (node (lf 16308936883) (lf 1144031962760986710) (lf 16308936883) (lf 16308936883)) (node (lf 67076518199370) (lf 8265105231896812109908) (lf 67076518199370) (lf 67076518199370)) (node (lf 68727597867061) (lf 891803990382395400) (lf 68727597867061) (lf 68727597867061)) (lf 138549405024380))) (node (node (node (lf 11745222791) (lf 1008905279020490804) (lf 11745222791) (lf 11745222791)) (node (lf 17114325175) (lf 783720904437121064) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 11812429846) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283625) (lf 140753326931990) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526037914533249156) (lf 1117010368419266646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747652) (lf 963886880033259604) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579048063144) (lf 138004548419692) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293443) (lf 891820490170613828) (lf 3293443) (lf 3293443))) (node (node (lf 1433647) (lf 123156846215264) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9150539922645040398388) (lf 1744981) (lf 1744981)) (node (lf 62129789829224) (lf 17181925464) (lf 62129789829224) (lf 62129789829224)) (node (lf 3162479) (lf 1153049061244076102) (lf 3162479) (lf 3162479))) (node (node (lf 1499191) (lf 9297915704756752678942) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 9371954913417183887446) (lf 15101305045) (lf 15101305045)) (node (lf 139104933028021) (lf 891820483057057800) (lf 139104933028021) (lf 139104933028021)) (lf 954870333990141982)))) (node (node (node (node (lf 1138823) (lf 900812289283219496) (lf 1138823) (lf 1138823)) (node (lf 1482921) (lf 9297942726354516951070) (lf 1482921) (lf 1482921)) (node (lf 1843297) (lf 137999715434504) (lf 1843297) (lf 1843297)) (node (lf 66528440148023) (lf 140753058463752) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650327047) (lf 954873085252239432) (lf 30238650327047) (lf 30238650327047)) (node (lf 1026937276696404162) (lf 8265042157312772997160) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 936838892849070116) (lf 7449927719) (lf 7449927719)) (node (lf 141304224653533) (lf 7674728330355460833316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486322024707362447522) (lf 1135039055815114787) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027415695) (lf 6715425586424339398702) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091627) (lf 1071964473856475204) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326231) (lf 1071971072335528016) (lf 3326231) (lf 3326231))) (node (node (lf 8781505959783715651750) (lf 1116991673299042356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 8265105215404137693238) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419314385) (lf 1099009161364930670) (lf 141303419314385) (lf 141303419314385)) (node (lf 89620802043934) (lf 1071986461069115480) (lf 89620802043934) (lf 89620802043934)))) (node (node (node (lf 2617434119) (lf 123156845821987) (lf 2617434119) (lf 2617434119)) (node (lf 1564851) (lf 7822320294045380313118) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 138004279394312) (lf 827427) (lf 827427)) (node (lf 140204310421687) (lf 9076861011850404134926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999903581552459918) (lf 963886879429279828) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 9298275998224501112872) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642343) (lf 1130511269750145062) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358887615) (lf 9003056033251550101540) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104984289447) (lf 756691608480841758) (lf 128104984289447) (lf 128104984289447)) (node (lf 1071978771065127054) (lf 7896161322331974303790) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856897071) (lf 1130533262130511942) (lf 62129856897071) (lf 62129856897071)) (node (lf 3277107) (lf 140753864360052) (lf 3277107) (lf 3277107))) (node (node (lf 8855234388183685070992) (lf 1135017066924834888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426882121) (lf 9298122893429356281928) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880275) (lf 129749620015112) (lf 16577880275) (lf 16577880275)) (node (lf 117657408553027) (lf 1153056760375722092) (lf 117657408553027) (lf 117657408553027)))) (node (node (node (lf 25840603750407) (lf 1080959575597105187) (lf 25840603750407) (lf 25840603750407)) (node (lf 516151) (lf 9298122870339612098590) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1130511268139532302) (lf 1990851) (lf 1990851)) (node (lf 66528306077785) (lf 127555160834070) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1315106069458231330) (lf 1144030864524427348) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57730333745221) (lf 963870387358842934) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 140754334040102) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482770506747171700960) (lf 8560226090190170095654) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8633859947400709554314) (lf 900812294115098664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178546321) (lf 9298239972726016966702) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485231) (lf 1130538760359821392) (lf 140203773485231) (lf 140203773485231)) (node (lf 3293529) (lf 9003074065242245660740) (lf 3293529) (lf 3293529))) (node (node (lf 8929043885775664726162) (lf 1144037460319125600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056413) (lf 8855446078252865290324) (lf 2056413) (lf 2056413)) (node (lf 68727329300533) (lf 1098969576328445960) (lf 68727329300533) (lf 68727329300533)) (lf 139648916652158))) (node (node (node (lf 14026940559) (lf 1135006073083625524) (lf 14026940559) (lf 14026940559)) (node (lf 1144019320927797406) (lf 963864889532268584) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638241477) (lf 10402594838) (lf 15638241477) (lf 15638241477)) (node (lf 1153058410315284712) (lf 747687704002871332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 25841275035655) (lf 1144031961552699459) (lf 25841275035655) (lf 25841275035655)) (node (lf 127557309112518) (lf 1135023665873649748) (lf 127557309112518) (lf 127557309112518)) (node (lf 9150666052578913616040) (lf 138005085290612) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178761) (lf 1062957276011003972) (lf 3178761) (lf 3178761))) (node (node (lf 61026049777679) (lf 139649520631934) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852466261) (lf 8855446060660679245876) (lf 7852466261) (lf 7852466261)) (node (lf 132507192107241) (lf 1130534363923857512) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309935) (lf 1153056757825585222) (lf 3309935) (lf 3309935))) (node (node (lf 531458844581576742) (lf 900814494077878302) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826911) (lf 9372062999808240975958) (lf 1826911) (lf 1826911)) (node (lf 139104664461493) (lf 1062957271447273480) (lf 139104664461493) (lf 139104664461493)) (lf 1008893184392323102)))) (node (node (node (node (lf 1335443) (lf 1008898681950724136) (lf 1335443) (lf 1335443)) (node (lf 136351657132200) (lf 7896017198347805163550) (lf 136351657132200) (lf 136351657132200)) (node (lf 6510329944) (lf 11812167688) (lf 6510329944) (lf 6510329944)) (node (lf 69826975031351) (lf 140753461166088) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777031044682629126) (lf 1008916280780783688) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026937276495052932) (lf 9371846801737359360040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463)) (node (lf 9445872513900345131196) (lf 936838888352776228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1384489) (lf 1144046255204073507) (lf 1384489) (lf 1384489)) (node (lf 14966988943) (lf 8264952088618760306734) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 1107993270875504708) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260709) (lf 127555160834136) (lf 3260709) (lf 3260709))) (node (node (lf 8781505959233624260750) (lf 954863186225037366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 9371954895824997842998) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107210014928) (lf 140754334629998) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 95668451541038) (lf 140753461166168) (lf 95668451541038) (lf 95668451541038)))) (node (node (node (lf 13355835527) (lf 131952939393136) (lf 13355835527) (lf 13355835527)) (node (lf 1466539) (lf 9150485867354883948574) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 138004682096648) (lf 1892581) (lf 1892581)) (node (lf 140204310192311) (lf 936838887815544854) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033680016) (lf 1008922875703066708) (lf 15033680016) (lf 15033680016)) (node (lf 48933166964805) (lf 963865989312331822) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 91269867700262) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099197104318) (lf 1153051257985663012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637749925) (lf 819742003264143390) (lf 15637749925) (lf 15637749925)) (node (lf 7583965257) (lf 9298113871936450363438) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573222) (lf 1130538759688732742) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3260741) (lf 8560181070686570725444) (lf 3260741) (lf 3260741))) (node (node (lf 1466419) (lf 1080980468466057300) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 9298167929425630068808) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 936838887815544840) (lf 2007157) (lf 2007157)) (lf 123158389719136))) (node (node (node (lf 9731956871) (lf 819754099167117364) (lf 9731956871) (lf 9731956871)) (node (lf 4228309039) (lf 9298167906335885885470) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 1062934733740933134) (lf 7315726437) (lf 7315726437)) (node (lf 66528373178456) (lf 114355115524118) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 95119098552453) (lf 1008923970718318659) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852041) (lf 1135007173199233078) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835899593) (lf 138001998282822) (lf 136904835899593) (lf 136904835899593)) (node (lf 1157564758855909600) (lf 140748629147686) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 130304007577765) (lf 1116985076229275688) (lf 130304007577765) (lf 130304007577765)) (node (lf 7718215763) (lf 7896107282434980642868) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 129752774836312) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 1153056757691367492) (lf 3195235) (lf 3195235))) (node (node (lf 7852171301) (lf 1135043455203901560) (lf 7852171301) (lf 7852171301)) (node (lf 2056415) (lf 9150666041026793046100) (lf 2056415) (lf 2056415)) (node (lf 139104933028083) (lf 114361021104136) (lf 139104933028083) (lf 139104933028083)) (lf 94568940027934))) (node (node (node (lf 1204243) (lf 1008906378532012067) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 1135001675372658728) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 138004547862550) (lf 15906676901) (lf 15906676901)) (node (lf 1007731) (lf 9076545771971115532324) (lf 1007731) (lf 1007731))) (node (node (lf 30239724199943) (lf 1080987063388209219) (lf 30239724199943) (lf 30239724199943)) (node (lf 1925323) (lf 1117010366875762774) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 17181311099) (lf 16040960235) (lf 16040960235)) (node (lf 3293449) (lf 140750643134532) (lf 3293449) (lf 3293449))) (node (node (lf 495430047025676302) (lf 963865987433283630) (lf 495430047025676302) (lf 495430047025676302)) (node (lf 134705007206597) (lf 9150666023434607001652) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 1130538761970434152) (lf 141303419363561) (lf 141303419363561)) (node (lf 3342709) (lf 1098992666073038928) (lf 3342709) (lf 3342709))) (node (node (lf 12282388647) (lf 1080958479173025822) (lf 12282388647) (lf 12282388647)) (node (lf 8523604055) (lf 9298276029010826690656) (lf 8523604055) (lf 8523604055)) (node (lf 9298276040563618513076) (lf 1044943972181000200) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1116982328389730334))))) (node (node (node (node (node (lf 548871) (lf 1135014319085289502) (lf 548871) (lf 548871)) (node (lf 135801968418983) (lf 6715398556030482104350) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114603743) (lf 9372081028500401651824) (lf 17114603743) (lf 17114603743)) (node (lf 2023543) (lf 1062963868517138440) (lf 2023543) (lf 2023543))) (node (node (lf 434195) (lf 1116992771199623222) (lf 434195) (lf 434195)) (node (lf 1613893) (lf 8264952085320225423400) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455)) (node (lf 2056427) (lf 96768029818916) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120682653817520134) (lf 1135030259721961507) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 893003) (lf 1135030262943416416) (lf 893003) (lf 893003)) (node (lf 1941613) (lf 1130517868833275972) (lf 1941613) (lf 1941613)) (node (lf 3293455) (lf 1071965574777389126) (lf 3293455) (lf 3293455))) (node (node (lf 131403519221927) (lf 1144009972528431150) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 8855337975369133785142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507191877809) (lf 1130534364192292972) (lf 132507191877809) (lf 132507191877809)) (node (lf 3187075) (lf 9076861048134287851600) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 95669055676462) (lf 1006706695) (lf 1006706695)) (node (lf 1007659) (lf 9371756724247253647390) (lf 1007659) (lf 1007659)) (node (lf 15101305041) (lf 138001997414408) (lf 15101305041) (lf 15101305041)) (node (lf 136905775538391) (lf 96766553423886) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 1117002666804314179) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 8265105207707556298792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1107975678689460260) (lf 16040911047) (lf 16040911047)) (node (lf 69826975227999) (lf 9076734923155465437220) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 22542538801160) (lf 1135043453861691459) (lf 22542538801160) (lf 22542538801160)) (node (lf 14966907023) (lf 7379517380278345973806) (lf 14966907023) (lf 14966907023)) (node (lf 1080994218402152620) (lf 936857584546742342) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3227943) (lf 1071984266475061352) (lf 3227943) (lf 3227943))) (node (node (lf 132503030849681) (lf 1135007171320184886) (lf 132503030849681) (lf 132503030849681)) (node (lf 135254830145734) (lf 8855392028460266979400) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445818463007429755056) (lf 140754334695542) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 109960827043907) (lf 9076861061328427384936) (lf 109960827043907) (lf 109960827043907)))) (node (node (node (lf 1188989886728839174) (lf 139649520787582) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 2056347) (lf 8855392005370522796062) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 17180876808) (lf 1925351) (lf 1925351)) (node (lf 9150697582724241866934) (lf 936839987327189014) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 1080980471888609364) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 954862088592457780) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1130533259983028262) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304358969585) (lf 96768164036646) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1342130966160039970) (lf 1080950781652107294) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 16174948553) (lf 9298122879135705120814) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 138002668650576) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 1153035866970128452) (lf 3260743) (lf 3260743))) (node (node (lf 92487031301390908245950482) (lf 1080981567977685078) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691900407449987481672) (lf 9298276015816687157320) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 68727329415221) (lf 1107975676205760520) (lf 68727329415221) (lf 68727329415221)) (lf 136350381768824))) (node (node (node (lf 11745222795) (lf 963877534721294388) (lf 11745222795) (lf 11745222795)) (node (lf 8523341855) (lf 9298275992726942973982) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130538755930636302) (lf 7315693637) (lf 7315693637)) (node (lf 141303956300009) (lf 1062977062656868374) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6641602578041397330052) (lf 1117010363385823267) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 1117002670294368328) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 127555161251944) (lf 132506789159081) (lf 132506789159081)) (node (lf 3219847) (lf 1153051258119880742) (lf 3219847) (lf 3219847))) (node (node (lf 1062952877965025450) (lf 109962706681928) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16309215443) (lf 9371846808334429126708) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 138005084799064) (lf 62129856946257) (lf 62129856946257)) (node (lf 3309929) (lf 1044943972181147718) (lf 3309929) (lf 3309929))) (node (node (lf 16443220149) (lf 7822176178857304195102) (lf 16443220149) (lf 16443220149)) (node (lf 2056395) (lf 8855446079352376918102) (lf 2056395) (lf 2056395)) (node (lf 134706483601589) (lf 134152230699016) (lf 134706483601589) (lf 134706483601589)) (lf 900827138461597726)))) (node (node (node (node (lf 1204357) (lf 783718705078321192) (lf 1204357) (lf 1204357)) (node (lf 16711606453) (lf 8264925058224903012382) (lf 16711606453) (lf 16711606453)) (node (lf 2089183) (lf 10402054152) (lf 2089183) (lf 2089183)) (node (lf 69827109511223) (lf 17180590088) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650327059) (lf 954873077803057187) (lf 30238650327059) (lf 30238650327059)) (node (lf 117111478853765) (lf 9150404808059149271080) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 882795697320525860) (lf 7047274535) (lf 7047274535)) (node (lf 141304224719085) (lf 1098975077108449316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100616656707719) (lf 1144037459110920259) (lf 100616656707719) (lf 100616656707719)) (node (lf 892997) (lf 1144046258291196016) (lf 892997) (lf 892997)) (node (lf 7584194661) (lf 1130531062973005892) (lf 7584194661) (lf 7584194661)) (node (lf 3162391) (lf 114361021169744) (lf 3162391) (lf 3162391))) (node (node (lf 131403384971407) (lf 963869285968166964) (lf 131403384971407) (lf 131403384971407)) (node (lf 65427317923927) (lf 8265096208204882935862) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303419347153) (lf 140753327317100) (lf 141303419347153) (lf 141303419347153)) (node (lf 116559171977283) (lf 1153055658985029712) (lf 116559171977283) (lf 116559171977283)))) (node (node (node (lf 1543626759) (lf 117659287601187) (lf 1543626759) (lf 1543626759)) (node (lf 1548459) (lf 8264961087021922041886) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 8255111176) (lf 843877) (lf 843877)) (node (lf 136905775440087) (lf 1062927584633487374) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 51681207509014) (lf 1144024264971190339) (lf 51681207509014) (lf 51681207509014)) (node (lf 13490512007) (lf 9298167911833444024360) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 96768164585510) (lf 15503777959) (lf 15503777959)) (node (lf 141304358953199) (lf 1107975676206186532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 97318121824421) (lf 1144052854756982908) (lf 97318121824421) (lf 97318121824421)) (node (lf 999913480043151502) (lf 9150404811357684154414) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999)) (node (lf 3244331) (lf 1108015262517346412) (lf 3244331) (lf 3244331))) (node (node (lf 132503030800529) (lf 1008916277358231624) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426882133) (lf 8265105225299742343240) (lf 66526426882133) (lf 66526426882133)) (node (lf 4501537042520552914994) (lf 91262015422472) (lf 4501537042520552914994) (lf 4501537042520552914994)) (node (lf 116561319952468) (lf 9076870070726705397868) (lf 116561319952468) (lf 116561319952468)))) (node (node (node (lf 11476787339) (lf 900815587817930787) (lf 11476787339) (lf 11476787339)) (node (lf 16980091053) (lf 8265105202209998159902) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 96767426281486) (lf 1990891) (lf 1990891)) (node (lf 66528440393833) (lf 107763951239190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1466531) (lf 1135023665269669972) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 1116991675178090548) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803303) (lf 1130537658029604902) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751841) (lf 882796792335859750) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745452171) (lf 94569275457576) (lf 11745452171) (lf 11745452171)) (node (lf 16174948497) (lf 9298167915131978907694) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 1130533262801600592) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178841) (lf 140750642413636) (lf 3178841) (lf 3178841))) (node (node (lf 12282388627) (lf 1080987065535823968) (lf 12282388627) (lf 12282388627)) (node (lf 1827037) (lf 8855401042256591503444) (lf 1827037) (lf 1827037)) (node (lf 66528306045013) (lf 936839987327189000) (lf 66528306045013) (lf 66528306045013)) (lf 138548129792067))) (node (node (node (lf 11745353871) (lf 1008913530995081268) (lf 11745353871) (lf 11745353871)) (node (lf 12819226783) (lf 819749701456150568) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 11812167702) (lf 6778560549) (lf 6778560549)) (node (lf 17249018101) (lf 140753461166102) (lf 17249018101) (lf 17249018101))) (node (node (lf 8412526040113556504708) (lf 1135024764781297750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792580) (lf 1008922876307046484) (lf 114362699792580) (lf 114362699792580)) (node (lf 8855486620552901755048) (lf 130853696135278) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3318163) (lf 936856486444400708) (lf 3318163) (lf 3318163))) (node (node (lf 25841409253391) (lf 131952939237488) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973385299) (lf 8265105214304626065460) (lf 5973385299) (lf 5973385299)) (node (lf 62129789829200) (lf 1062977065811017832) (lf 62129789829200) (lf 62129789829200)) (node (lf 3211631) (lf 9076861042636729712710) (lf 3211631) (lf 3211631))) (node (node (lf 65424633258007) (lf 783720903766032414) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980386013) (lf 9150666042126304673878) (lf 16980386013) (lf 16980386013)) (node (lf 136905641205973) (lf 936856480001851400) (lf 136905641205973) (lf 136905641205973)) (lf 963859941058854942)))) (node (node (node (node (lf 1335431) (lf 954855490918711336) (lf 1335431) (lf 1335431)) (node (lf 16711590057) (lf 9371729702649489375262) (lf 16711590057) (lf 16711590057)) (node (lf 53332690018385) (lf 91269867290632) (lf 53332690018385) (lf 53332690018385)) (node (lf 69826975260759) (lf 1099008059235991560) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47830836371463) (lf 963880282359513160) (lf 47830836371463) (lf 47830836371463)) (node (lf 954873085387358340) (lf 8855337967672552390696) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798663) (lf 1130517866685792292) (lf 7986798663) (lf 7986798663)) (node (lf 141304224653501) (lf 1153029267752779812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486285992611741450374) (lf 1135039058432458864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966988999) (lf 7379508373079091216430) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873069) (lf 1130534361507938372) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178789) (lf 1098992670099800144) (lf 3178789) (lf 3178789))) (node (node (lf 8781442908838841073806) (lf 1135006071808557108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 8855446061760190873654) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419314353) (lf 1130537662861443182) (lf 141303419314353) (lf 141303419314353)) (node (lf 86871082819614) (lf 1099008059235991640) (lf 86871082819614) (lf 86871082819614)))) (node (node (node (lf 4764917767) (lf 123156846370912) (lf 4764917767) (lf 4764917767)) (node (lf 1564843) (lf 7896107270340352737310) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 129752774836232) (lf 843843) (lf 843843)) (node (lf 135805995245751) (lf 1153051256509267982) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302673) (lf 963886874261880899) (lf 1302673) (lf 1302673)) (node (lf 8486466154191170060422) (lf 810743601981456430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 1130512369261789222) (lf 66528037642341) (lf 66528037642341)) (node (lf 9445881521099734106334) (lf 9076843009546522525732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15637749927) (lf 94568604368926) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770662473870) (lf 8265096203806836424750) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 1071965573368102982) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 140753998577782) (lf 3350935) (lf 3350935))) (node (node (lf 1080961229026328720) (lf 1144024266179592264) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332425) (lf 9371909869724328706120) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880243) (lf 17180049416) (lf 16577880243) (lf 16577880243)) (node (lf 117660831580246) (lf 1153056760912593012) (lf 117660831580246) (lf 117660831580246)))) (node (node (node (lf 1215997190170861574) (lf 1116988373152940067) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516143) (lf 9371909846634584522782) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 85221681332238) (lf 1990819) (lf 1990819)) (node (lf 545000433883349080) (lf 17181310998) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 10773348927599102173218) (lf 1144030862041055299) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 48933166948361) (lf 1008906383632629814) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803301) (lf 107763951951940) (lf 136905372803301) (lf 136905372803301)) (node (lf 1157564759124410608) (lf 1153035864956862502) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 97318390292645) (lf 954855489643642920) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898621072) (lf 9298276001523035996206) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16040943791) (lf 140754334384208) (lf 16040943791) (lf 16040943791)) (node (lf 3342681) (lf 9076861041537218084932) (lf 3342681) (lf 3342681))) (node (node (lf 1482805) (lf 1117024658647875696) (lf 1482805) (lf 1482805)) (node (lf 1810587) (lf 9150593983432754987092) (lf 1810587) (lf 1810587)) (node (lf 68727329169461) (lf 140748628738056) (lf 68727329169461) (lf 68727329169461)) (lf 139647641436227))) (node (node (node (lf 114910844559503) (lf 1144013272338382900) (lf 114910844559503) (lf 114910844559503)) (node (lf 565315) (lf 1008900885806055464) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 127553751547926) (lf 15638241445) (lf 15638241445)) (node (lf 2056315) (lf 8560036937906308562980) (lf 2056315) (lf 2056315))) (node (node (lf 56628003282983) (lf 1144031966183538774) (lf 56628003282983) (lf 56628003282983)) (node (lf 127557309112516) (lf 1144030865128407124) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 135251742646390) (lf 7449976939) (lf 7449976939)) (node (lf 3211529) (lf 1071964475265761348) (lf 3211529) (lf 3211529))) (node (node (lf 279249018239107086) (lf 810743600102408238) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 7852433477) (lf 9150593965840568942644) (lf 7852433477) (lf 7852433477)) (node (lf 141303419363565) (lf 1099005862830047336) (lf 141303419363565) (lf 141303419363565)) (node (lf 3342703) (lf 1044949469739286608) (lf 3342703) (lf 3342703))) (node (node (lf 531458844581576726) (lf 954857689606422558) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6510338135) (lf 9150666047623862812768) (lf 6510338135) (lf 6510338135)) (node (lf 139104664330421) (lf 140750642249736) (lf 139104664330421) (lf 139104664330421)) (lf 1008895937332641822)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080956280485314600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 6510329936) (lf 16845766664) (lf 6510329936) (lf 6510329936)) (node (lf 113039213253971786519593046) (lf 140753863868424) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10256777044239291965458) (lf 1080973869248479299) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1630279) (lf 8265096200508301541416) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375)) (node (lf 9445872513900345000124) (lf 8560226089090658467876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 22542605918217) (lf 1144046255204073539) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730767) (lf 8855247898978539700270) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 1130538759554515012) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309861) (lf 129754184122456) (lf 3309861) (lf 3309861))) (node (node (lf 97318524526761) (lf 963870385479794742) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 9150666024534118629430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464107210014896) (lf 1130538762775740532) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 98966986424372) (lf 140753863868504) (lf 98966986424372) (lf 98966986424372)))) (node (node (node (lf 13356032135) (lf 136350985904248) (lf 13356032135) (lf 13356032135)) (node (lf 1466523) (lf 9298059819944828796958) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 138005084798984) (lf 1925349) (lf 1925349)) (node (lf 135805189939383) (lf 1044925280483049494) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1335331) (lf 1008922871206674499) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1008901985586118702) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 137999850078246) (lf 62129453998121) (lf 62129453998121)) (node (lf 9408965512754617893054) (lf 1153056755543883812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637815465) (lf 900806796556959774) (lf 15637815465) (lf 15637815465)) (node (lf 7584096337) (lf 9371900848231422787630) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332567834670) (lf 140750777180230) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3293509) (lf 1153030369411907652) (lf 3293509) (lf 3293509))) (node (node (lf 3691421747) (lf 1117009265485086804) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438565960) (lf 9371954905720602493000) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727597867123) (lf 90165859352584) (lf 68727597867123) (lf 68727597867123)) (lf 131951059927075))) (node (node (node (lf 10671497359) (lf 900818886352863267) (lf 10671497359) (lf 10671497359)) (node (lf 4228309023) (lf 9371954882630858309662) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1071941932995690510) (lf 7852597349) (lf 7852597349)) (node (lf 66528238960728) (lf 1107999865461932054) (lf 66528238960728) (lf 66528238960728))) (node (node (lf 125905692598437) (lf 1008923977362178134) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 1144014372453990454) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 114361021718608) (lf 136904835899561) (lf 136904835899561)) (node (lf 1157563659344281824) (lf 8707908129171172032550) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 130304812884133) (lf 1134999474738790440) (lf 130304812884133) (lf 130304812884133)) (node (lf 7718232147) (lf 8265042163909842763828) (lf 7718232147) (lf 7718232147)) (node (lf 17114718383) (lf 138004547862616) (lf 17114718383) (lf 17114718383)) (node (lf 3309923) (lf 936857580050448454) (lf 3309923) (lf 3309923))) (node (node (lf 63775231590436) (lf 1144050654458658936) (lf 63775231590436) (lf 63775231590436)) (node (lf 1826971) (lf 9298239993616737894484) (lf 1826971) (lf 1826971)) (node (lf 136905641320661) (lf 11811880968) (lf 136905641320661) (lf 136905641320661)) (lf 810737553727979550))) (node (node (node (lf 188435) (lf 1008906383028650038) (lf 188435) (lf 188435)) (node (lf 1614019) (lf 1144008874627416104) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 134150821412886) (lf 16443547845) (lf 16443547845)) (node (lf 1007723) (lf 1153012775078117412) (lf 1007723) (lf 1007723))) (node (node (lf 56628540203047) (lf 1080987068958376032) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663115) (lf 1135024765385277526) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 17181925552) (lf 15906726091) (lf 15906726091)) (node (lf 3326217) (lf 936857585956028486) (lf 3326217) (lf 3326217))) (node (node (lf 495430047025643534) (lf 1008901983707070510) (lf 495430047025643534) (lf 495430047025643534)) (node (lf 1098999269653364932) (lf 9298239976024551850036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 140753058881640) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162487) (lf 1107999865461997648) (lf 3162487) (lf 3162487))) (node (node (lf 16577388723) (lf 1116987276192055326) (lf 16577388723) (lf 16577388723)) (node (lf 6376054815) (lf 9372063005305799114848) (lf 6376054815) (lf 6376054815)) (node (lf 9298276040563618382004) (lf 1062958370958917640) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1116979577060089886))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1144001175226966046) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 135802505322663) (lf 7379481342685233922078) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827031) (lf 9372081032898448162936) (lf 1827031) (lf 1827031)) (node (lf 66528440377431) (lf 140751447654408) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 696339) (lf 1135007172595253302) (lf 696339) (lf 696339)) (node (lf 5704851525) (lf 9150395800859894513704) (lf 5704851525) (lf 5704851525)) (node (lf 7449944167) (lf 1130494776941264932) (lf 7449944167) (lf 7449944167)) (node (lf 2072701) (lf 1044931881579905060) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 1135030262339436640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315529797) (lf 1144037462198173792) (lf 7315529797) (lf 7315529797)) (node (lf 68727060930667) (lf 107762542116932) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178773) (lf 1098987172541661254) (lf 3178773) (lf 3178773))) (node (node (lf 131404458762415) (lf 819754097892048948) (lf 131404458762415) (lf 131404458762415)) (node (lf 134155184283844) (lf 9150485880549023481910) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419347177) (lf 1130537662727225452) (lf 141303419347177) (lf 141303419347177)) (node (lf 3219847) (lf 1153051260938453072) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 98967590559796) (lf 1543577607) (lf 1543577607)) (node (lf 67074370453546) (lf 7379517371482252951582) (lf 67074370453546) (lf 67074370453546)) (node (lf 17248821469) (lf 114359611817992) (lf 17248821469) (lf 17248821469)) (node (lf 140204444672231) (lf 140749300678670) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1269899) (lf 1117002671837872200) (lf 1269899) (lf 1269899)) (node (lf 12027736550504384708614) (lf 9150548923247225389096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 572024230805094462) (lf 1153035864822644772) (lf 572024230805094462) (lf 572024230805094462))) (node (node (lf 57177356419108) (lf 1135043458626453624) (lf 57177356419108) (lf 57177356419108)) (node (lf 16040648847) (lf 7822239238048180518958) (lf 16040648847) (lf 16040648847)) (node (lf 1135039063399415980) (lf 1130517868967493702) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260711) (lf 1099005864239333480) (lf 3260711) (lf 3260711))) (node (node (lf 97318390276241) (lf 1144014370574942262) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568553951430) (lf 9150539933640156676168) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1990771) (lf 96766552817672) (lf 1990771) (lf 1990771)) (node (lf 109964250185800) (lf 1153052362060709992) (lf 109964250185800) (lf 109964250185800)))) (node (node (node (lf 1188989886728839174) (lf 139649520484419) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 9224227824150015983770) (lf 9150539910550412492830) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 17181925384) (lf 1990887) (lf 1990887)) (node (lf 9372063017957162926262) (lf 91265370996758) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351843) (lf 1117009266760155220) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 963869287847215156) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 1071947981182058534) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304358969569) (lf 1044931881714122790) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11745468587) (lf 1116979578671136798) (lf 11745468587) (lf 11745468587)) (node (lf 14027399313) (lf 9371909855430677545006) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735783) (lf 1044949473161969744) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293511) (lf 1044942872669519940) (lf 3293511) (lf 3293511))) (node (node (lf 12282405043) (lf 1117010364996714582) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 9372062992111659581512) (lf 778315) (lf 778315)) (node (lf 64329148440629) (lf 140748494503944) (lf 64329148440629) (lf 64329148440629)) (lf 136349106503747))) (node (node (node (lf 96217938911367) (lf 1008905279020367907) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819292335) (lf 9372062969021915398174) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 90170355646486) (lf 7315693605) (lf 7315693605)) (node (lf 17249018103) (lf 140753058463766) (lf 17249018103) (lf 17249018103))) (node (node (lf 8412526040113757855906) (lf 1117010366271782998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 1135017068803883080) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 138004279984232) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227907) (lf 1153055656166457382) (lf 3227907) (lf 3227907))) (node (node (lf 1062952877763674276) (lf 116559776448596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 7896161325630509187124) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 138005219033176) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342697) (lf 1062958370959065158) (lf 3342697) (lf 3342697))) (node (node (lf 16443154597) (lf 8264898036627138740254) (lf 16443154597) (lf 16443154597)) (node (lf 1663131) (lf 9150593984532266614870) (lf 1663131) (lf 1663131)) (node (lf 139104933028069) (lf 135251742343176) (lf 139104933028069) (lf 139104933028069)) (lf 954852741804097566)))) (node (node (node (node (lf 1335429) (lf 819747502097350696) (lf 1335429) (lf 1335429)) (node (lf 1499305) (lf 8855220868584682405918) (lf 1499305) (lf 1499305)) (node (lf 1826975) (lf 16844505096) (lf 1826975) (lf 1826975)) (node (lf 66528440279127) (lf 1062977062656868360) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 47830836371475) (lf 954873083104755784) (lf 47830836371475) (lf 47830836371475)) (node (lf 125907571875973) (lf 7822320299542938452008) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 891802896575283236) (lf 7986864231) (lf 7986864231)) (node (lf 141304224719069) (lf 1107982276363206692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 127005875364007) (lf 1117024659922944112) (lf 127005875364007) (lf 127005875364007)) (node (lf 59378997215300) (lf 1135043457082949752) (lf 59378997215300) (lf 59378997215300)) (node (lf 8389533805) (lf 1062957274601717828) (lf 8389533805) (lf 8389533805)) (node (lf 3211543) (lf 1044949474571255888) (lf 3211543) (lf 3211543))) (node (node (lf 131403384938639) (lf 1008905282241953844) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 9150539923744552026166) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347121) (lf 140753327054956) (lf 141303419347121) (lf 141303419347121)) (node (lf 117658683621443) (lf 1062977062656868440) (lf 117658683621443) (lf 117658683621443)))) (node (node (node (lf 2617368583) (lf 117659288232022) (lf 2617368583) (lf 2617368583)) (node (lf 1548443) (lf 9150404802561591132190) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 16845045768) (lf 942181) (lf 942181)) (node (lf 136905775308983) (lf 140747018534926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51681207509006) (lf 1144024269602144328) (lf 51681207509006) (lf 51681207509006)) (node (lf 127008023060679) (lf 9371954888128416448552) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 138000521805862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358953183) (lf 140748494929956) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11342766245) (lf 1144052852273938499) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074081079438) (lf 9150485876150976970798) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574827) (lf 1130531063107223622) (lf 69826572574827) (lf 69826572574827)) (node (lf 3309867) (lf 140753327489132) (lf 3309867) (lf 3309867))) (node (node (lf 797232803100295312) (lf 1080973871396290632) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348809) (lf 8855401035659521736776) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 11811340296) (lf 16577896691) (lf 16577896691)) (node (lf 117657408552995) (lf 1153052362329145452) (lf 117657408552995) (lf 117657408552995)))) (node (node (node (lf 909820593553129611) (lf 1008901980485435427) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 138551150149804) (lf 8855401012569777553438) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 138000521609230) (lf 1925315) (lf 1925315)) (node (lf 66528440393817) (lf 114361021104150) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1351717) (lf 1135023662652096579) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1135006073687605300) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1130538757541249062) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224686305) (lf 1153029267886997542) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15772016811) (lf 810740301567524904) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353737) (lf 9371954891426951331886) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194287) (lf 1130534362313244752) (lf 16175194287) (lf 16175194287)) (node (lf 3211609) (lf 8707908145663846449220) (lf 3211609) (lf 3211609))) (node (node (lf 16308953267) (lf 1117015862554853472) (lf 16308953267) (lf 16308953267)) (node (lf 1810643) (lf 9150548947436481200212) (lf 1810643) (lf 1810643)) (node (lf 66528306044981) (lf 91265370996744) (lf 66528306044981) (lf 66528306044981)) (lf 138551552508028))) (node (node (node (lf 6420178585566483398790) (lf 1080962877555081268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114325167) (lf 900814494748966952) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 107762541953046) (lf 15906709733) (lf 15906709733)) (node (lf 16712114409) (lf 792724804888477732) (lf 16712114409) (lf 16712114409))) (node (node (lf 1368103) (lf 1135024762163740739) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 1080980470345105492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 138004682637422) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326211) (lf 107763951403076) (lf 3326211) (lf 3326211))) (node (node (lf 61026049810471) (lf 136350985748600) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610181) (lf 8855401024664405458996) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129789796432) (lf 1130533264412213352) (lf 62129789796432) (lf 62129789796432)) (node (lf 3244399) (lf 1153051260267364422) (lf 3244399) (lf 3244399))) (node (node (lf 65424633159703) (lf 810742501530304542) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 9298239994716249522262) (lf 16980353237) (lf 16980353237)) (node (lf 136905641074869) (lf 107758045659144) (lf 136905641074869) (lf 136905641074869)) (lf 963857187447791646)))) (node (node (node (node (lf 1597575) (lf 963862690173468712) (lf 1597575) (lf 1597575)) (node (lf 2039989) (lf 7379508364282998194206) (lf 2039989) (lf 2039989)) (node (lf 53332622901328) (lf 137999849668616) (lf 53332622901328) (lf 53332622901328)) (node (lf 69826975260727) (lf 1108015258624950280) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47832447049751) (lf 963880284506996808) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026930679425286276) (lf 9150485872852442087464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 90170356072484) (lf 7986798631) (lf 7986798631)) (node (lf 139104664527069) (lf 7674737337554715590692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8486322021408760414342) (lf 1135039055815114819) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040730823) (lf 7822230230848925761582) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 1098986071620747332) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195173) (lf 1107999869354557520) (lf 3195173) (lf 3195173))) (node (node (lf 8781505959783715651726) (lf 1144013271063314484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426780905495) (lf 9150593966940080570422) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 1108016360619688046) (lf 132506789224625) (lf 132506789224625)) (node (lf 92369916657704) (lf 1108015258624950360) (lf 92369916657704) (lf 92369916657704)))) (node (node (node (lf 4765048839) (lf 123156845822019) (lf 4765048839) (lf 4765048839)) (node (lf 1564827) (lf 8265042151815214858270) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 138004547862536) (lf 942147) (lf 942147)) (node (lf 140204310323415) (lf 747687700647411734) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1843359) (lf 963886881576763476) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 900815594529030190) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 936839992360697894) (lf 57731139051561) (lf 57731139051561)) (node (lf 9445881521099734106302) (lf 1153049058962374692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11879653541) (lf 783713206245113886) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 8855392014166615818286) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 1130534361642156102) (lf 69826438324271) (lf 69826438324271)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821))) (node (node (lf 1080961229026295952) (lf 963886878154211412) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 8855446071655795523656) (lf 66526963769429) (lf 66526963769429)) (node (lf 16309182643) (lf 747687700647411720) (lf 16309182643) (lf 16309182643)) (lf 123156242235488))) (node (node (node (lf 148437156880390) (lf 1135002774548742190) (lf 148437156880390) (lf 148437156880390)) (node (lf 516127) (lf 8855446048566051340318) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 1044920335231418382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 66528373276776) (lf 140750642249750) (lf 66528373276776) (lf 66528373276776))) (node (node (lf 1315106070263537698) (lf 1008923970718318627) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57729259970569) (lf 1080963977670688822) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 138001864065092) (lf 132506789388489) (lf 132506789388489)) (node (lf 1157564759124410592) (lf 1044926379995103270) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 130303739125925) (lf 963862688898400296) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 9372062977818008420398) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 127553751547992) (lf 17114718439) (lf 17114718439)) (node (lf 3318163) (lf 1153051260133146692) (lf 3318163) (lf 3318163))) (node (node (lf 3557187621) (lf 1135039057157390448) (lf 3557187621) (lf 3557187621)) (node (lf 1827027) (lf 9298167936022699835476) (lf 1827027) (lf 1827027)) (node (lf 112434676557187077582389332) (lf 107763951239176) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 139651064135806))) (node (node (node (lf 14027202705) (lf 954863187500105782) (lf 14027202705) (lf 14027202705)) (node (lf 581699) (lf 1080958479844114472) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 138004279394326) (lf 16443613413) (lf 16443613413)) (node (lf 1024123) (lf 8707610890496253411364) (lf 1024123) (lf 1024123))) (node (node (lf 30239321546759) (lf 1080987063388209187) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 1008923975818674262) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 138005219508342) (lf 7315742763) (lf 7315742763)) (node (lf 3227913) (lf 1098986073030033476) (lf 3227913) (lf 3227913))) (node (node (lf 495430047025676326) (lf 819750799357165614) (lf 495430047025676326) (lf 495430047025676326)) (node (lf 522465940991524932) (lf 9298167918430513791028) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 132507192107217) (lf 1130537662458789992) (lf 132507192107217) (lf 132507192107217)) (node (lf 3277173) (lf 1062963868517204048) (lf 3277173) (lf 3277173))) (node (node (lf 531454995955236886) (lf 963864888861179934) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 8523620447) (lf 9298240000213807661152) (lf 8523620447) (lf 8523620447)) (node (lf 134705544077493) (lf 936857579513495560) (lf 134705544077493) (lf 134705544077493)) (lf 1008893184392585246)))) (node (node (node (node (lf 13221798021) (lf 1080956277062393896) (lf 13221798021) (lf 13221798021)) (node (lf 516139) (lf 8855247890182446678046) (lf 516139) (lf 516139)) (node (lf 6510280784) (lf 107762541953032) (lf 6510280784) (lf 6510280784)) (node (lf 113039213253971786519593014) (lf 140753998102536) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10256777044238822162438) (lf 1080973874818842696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736550504451858498) (lf 8855392010868080934952) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 1130533259848810532) (lf 15638257863) (lf 15638257863)) (node (lf 9445872513899808129212) (lf 8707800041680603316260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112241189) (lf 1144046259834699888) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040681671) (lf 9150395804158429397038) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590573) (lf 140750642962500) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326245) (lf 130853695766616) (lf 3326245) (lf 3326245))) (node (node (lf 97318524526737) (lf 1008906381753581622) (lf 97318524526737) (lf 97318524526737)) (node (lf 122060220809414) (lf 9298239977124063477814) (lf 122060220809414) (lf 122060220809414)) (node (lf 8892402629997261095088) (lf 140753863925876) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 98965710725172) (lf 140753998102616) (lf 98965710725172) (lf 98965710725172)))) (node (node (node (lf 40134925950983) (lf 138550008840227) (lf 40134925950983) (lf 40134925950983)) (node (lf 2056371) (lf 9371846796239801221150) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 135250333057032) (lf 1990885) (lf 1990885)) (node (lf 9372063017957968363734) (lf 140748494503958) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 1116988376643207214) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1044926383417786406) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304359002361) (lf 882802295128490022) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1044931881915957412) (lf 954849992085504030) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192777) (lf 8265105211006091182126) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 140750776918086) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342661) (lf 936856480538820676) (lf 3342661) (lf 3342661))) (node (node (lf 7717953587) (lf 1135023663994601556) (lf 7717953587) (lf 7717953587)) (node (lf 12691900407449987498068) (lf 9150666034429723279432) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306159701) (lf 1044925280483049480) (lf 66528306159701) (lf 66528306159701)) (lf 131952335257712))) (node (node (node (lf 11745239183) (lf 954862087988478004) (lf 11745239183) (lf 11745239183)) (node (lf 8523341879) (lf 9150666011339979096094) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1130534357884059662) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300021) (lf 140751447654422) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 99517413499013) (lf 1080981565829988387) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 954873083708735560) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 138002669371472) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162371) (lf 9003056034351061729318) (lf 3162371) (lf 3162371))) (node (node (lf 846773498580123812) (lf 1144006673993547816) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430150867) (lf 8855337974269622157364) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 130852286480472) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342691) (lf 8560226107782356140102) (lf 3342691) (lf 3342691))) (node (node (lf 12148170917) (lf 1144052853481914492) (lf 12148170917) (lf 12148170917)) (node (lf 1728715) (lf 9372026969911710318676) (lf 1728715) (lf 1728715)) (node (lf 136905641320629) (lf 127555160834056) (lf 136905641320629) (lf 136905641320629)) (lf 810734798842003486))) (node (node (node (lf 3422740499) (lf 1008906378532118582) (lf 3422740499) (lf 3422740499)) (node (lf 1630403) (lf 7379481348182792060968) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 135250333057046) (lf 16443547813) (lf 16443547813)) (node (lf 2072827) (lf 882802294994272292) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 1117015860944044067) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772246155) (lf 1144031964640034902) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 891820488761327684) (lf 16040943819) (lf 16040943819)) (node (lf 3162383) (lf 108863463030854) (lf 3162383) (lf 3162383))) (node (node (lf 97318524510375) (lf 1080959577745129518) (lf 97318524510375) (lf 97318524510375)) (node (lf 120960574963908) (lf 9372026952319524274228) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507192074417) (lf 140753058619496) (lf 132507192074417) (lf 132507192074417)) (node (lf 3252619) (lf 140751447720016) (lf 3252619) (lf 3252619))) (node (node (lf 12819292327) (lf 1135001674701570078) (lf 12819292327) (lf 12819292327)) (node (lf 8523603999) (lf 9372081019704308629600) (lf 8523603999) (lf 8523603999)) (node (lf 9150688575524852891828) (lf 140750776483848) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1116999920575774750))))) (node (node (node (node (node (lf 1106053) (lf 1144021518340046878) (lf 1106053) (lf 1106053)) (node (lf 1107989974220161190) (lf 7822203200455068467230) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 85221680726024) (lf 17114587351) (lf 17114587351)) (node (lf 66528440377399) (lf 127550328864776) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 696373) (lf 1135007169977540662) (lf 696373) (lf 696373)) (node (lf 11953940565910847266882) (lf 9297969753449839362088) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986815079) (lf 96768030367780) (lf 7986815079) (lf 7986815079)) (node (lf 8389607540) (lf 1062946280089419812) (lf 8389607540) (lf 8389607540))) (node (node (lf 100617059377319) (lf 1135030259721961539) (lf 100617059377319) (lf 100617059377319)) (node (lf 663621) (lf 1117024660526923888) (lf 663621) (lf 663621)) (node (lf 7584194667) (lf 138001863344196) (lf 7584194667) (lf 7584194667)) (node (lf 3195157) (lf 1107994371796418630) (lf 3195157) (lf 3195157))) (node (node (lf 131403519221903) (lf 900818891184865332) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 9298059833138968330294) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1108015261108060268) (lf 132507057856721) (lf 132507057856721)) (node (lf 92369916026920) (lf 1153052360450097232) (lf 92369916026920) (lf 92369916026920)))) (node (node (node (lf 2617319431) (lf 109962706092067) (lf 2617319431) (lf 2617319431)) (node (lf 1564861) (lf 7822239229252087496734) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 138002668584968) (lf 17248821457) (lf 17248821457)) (node (lf 140204444672215) (lf 882783598196326414) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 1135017065582231619) (lf 1302559) (lf 1302559)) (node (lf 14430052551) (lf 8855446054063609479208) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 140748495478820) (lf 16577781959) (lf 16577781959)) (node (lf 572024230804963390) (lf 1044925280483475492) (lf 572024230804963390) (lf 572024230804963390))) (node (node (lf 57177356419080) (lf 1144050655733727352) (lf 57177356419080) (lf 57177356419080)) (node (lf 16040845455) (lf 7896026214343152943150) (lf 16040845455) (lf 16040845455)) (node (lf 1135037413930598572) (lf 108862053744710) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309863) (lf 140753059053672) (lf 3309863) (lf 3309863))) (node (node (lf 132503030833321) (lf 954873081829687368) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 9298113886230101524552) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 140747017928712) (lf 7986913395) (lf 7986913395)) (node (lf 116559172468820) (lf 1153055660595642472) (lf 116559172468820) (lf 116559172468820)))) (node (node (node (lf 1188989886728839174) (lf 810743593928343587) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12685058221) (lf 9298113863140357341214) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 738675560569667598) (lf 1892547) (lf 1892547)) (node (lf 9372058511608756486326) (lf 1044926379994693654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 1117009263874179139) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 1008905284121002036) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487591464) (lf 1130534359494672422) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304358904033) (lf 1098975077242667046) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11611234443) (lf 1134993977180651550) (lf 11611234443) (lf 11611234443)) (node (lf 16175079633) (lf 8855446057362144362542) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 1130531063778312272) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 1062957271447437380) (lf 3342663) (lf 3342663))) (node (node (lf 12148170899) (lf 1135024763506229334) (lf 12148170899) (lf 12148170899)) (node (lf 1007711) (lf 9372081006510169096264) (lf 1007711) (lf 1007711)) (node (lf 68727597867093) (lf 96768163627016) (lf 68727597867093) (lf 68727597867093)) (lf 138548129792035))) (node (node (node (lf 10671480967) (lf 1008905283517022260) (lf 10671480967) (lf 10671480967)) (node (lf 12819292319) (lf 9372080983420424912926) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 91269867290646) (lf 7852564549) (lf 7852564549)) (node (lf 16712130793) (lf 1108015258624950294) (lf 16712130793) (lf 16712130793))) (node (node (lf 8412490009117514285188) (lf 1117010363385823299) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 1144024268058640456) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 129754184507500) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260675) (lf 1153056755678101542) (lf 3260675) (lf 3260675))) (node (node (lf 1062952877965025444) (lf 117659288076374) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8929188018558074372242) (lf 8265096207105371308084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 17181139032) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244397) (lf 140750776631366) (lf 3244397) (lf 3244397))) (node (node (lf 1098981675319574692) (lf 9150341752166807830558) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956932425629850) (lf 9298167937122211463254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028053) (lf 17181310984) (lf 139104933028053) (lf 139104933028053)) (lf 954849988058832926)))) (node (node (node (node (lf 1597573) (lf 900812295390167080) (lf 1597573) (lf 1597573)) (node (lf 2039991) (lf 9150368773764572102686) (lf 2039991) (lf 2039991)) (node (lf 17114587295) (lf 90170355646472) (lf 17114587295) (lf 17114587295)) (node (lf 66528440279095) (lf 1099005860212703240) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 47832446984211) (lf 954873077803057219) (lf 47832446984211) (lf 47832446984211)) (node (lf 125908377182341) (lf 7896107275837910876200) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751)) (node (lf 141304224719037) (lf 140749300858916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6715398561535624495238) (lf 1117024657037197379) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415751) (lf 1144050656337707128) (lf 14027415751) (lf 14027415751)) (node (lf 13429788193594314408036) (lf 1130533261996294212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277079) (lf 1062963873080770640) (lf 3277079) (lf 3277079))) (node (node (lf 7010555477762724118670) (lf 1080962876280012852) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 9298113876334496874550) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 140754334613612) (lf 132507057660081) (lf 132507057660081)) (node (lf 136350381572163) (lf 140753058463832) (lf 136350381572163) (lf 136350381572163)))) (node (node (node (lf 4764852231) (lf 117659287601219) (lf 4764852231) (lf 4764852231)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 127553751547912) (lf 827459) (lf 827459)) (node (lf 140204310421719) (lf 8707908115977032499214) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 963886874261880867) (lf 12819095695) (lf 12819095695)) (node (lf 15503909063) (lf 9298239969427482083368) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 882796796832153638) (lf 1908841) (lf 1908841)) (node (lf 141304358953151) (lf 8707908128071660404772) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879653543) (lf 1144052856904466556) (lf 11879653543) (lf 11879653543)) (node (lf 1071978771065159822) (lf 9298059828740921819182) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856929839) (lf 1062958374113345606) (lf 62129856929839) (lf 62129856929839)) (node (lf 3326251) (lf 140753461706862) (lf 3326251) (lf 3326251))) (node (node (lf 1080961229026328744) (lf 1117002668415320136) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526963769431) (lf 9150548940839411433544) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662547) (lf 108856348950536) (lf 16443662547) (lf 16443662547)) (node (lf 117658684096598) (lf 9076897092324469669996) (lf 117658684096598) (lf 117658684096598)))) (node (node (node (lf 1171471) (lf 1008901980485607470) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 9150548917749667250206) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 882790748645785614) (lf 1925283) (lf 1925283)) (node (lf 66528440295513) (lf 11811880982) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 55528894308389) (lf 1135023667417153620) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 954863188104085558) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 140748629696550) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250849) (lf 936839987864404006) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15771984011) (lf 819747500822282280) (lf 15771984011) (lf 15771984011)) (node (lf 123709085524113) (lf 9150666020136072118318) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 1130537660848177232) (lf 17114718443) (lf 17114718443)) (node (lf 3277145) (lf 1153049061109858372) (lf 3277145) (lf 3277145))) (node (node (lf 16308920467) (lf 1135030261064368224) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 9371909876321398472788) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 1062940778772611080) (lf 66528305913909) (lf 66528305913909)) (lf 139647641436195))) (node (node (node (lf 11879456911) (lf 1116991674574110772) (lf 11879456911) (lf 11879456911)) (node (lf 17114325151) (lf 954857690277511208) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 138001863180310) (lf 16443580645) (lf 16443580645)) (node (lf 17249018089) (lf 7674593222366639472676) (lf 17249018089) (lf 17249018089))) (node (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556839325892) (lf 1117009267364134996) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150666052579047833768) (lf 134152231018612) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 1044942877501489220) (lf 3350935) (lf 3350935))) (node (node (lf 61026049810447) (lf 138550009004156) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973385285) (lf 9298122882434240004148) (lf 5973385285) (lf 5973385285)) (node (lf 62129655578704) (lf 1071984265065775208) (lf 62129655578704) (lf 62129655578704)) (node (lf 3285391) (lf 1153055658313941062) (lf 3285391) (lf 3285391))) (node (node (lf 279253416822489110) (lf 819749700785061918) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 138553499295956) (lf 9298276023513268551766) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104664461525) (lf 1044942872669356040) (lf 139104664461525) (lf 139104664461525)) (lf 963877533244899358)))) (node (node (node (node (lf 1335435) (lf 1008898686447255592) (lf 1335435) (lf 1335435)) (node (lf 2039977) (lf 7822230222052832739358) (lf 2039977) (lf 2039977)) (node (lf 53332622901328) (lf 11812429832) (lf 53332622901328) (lf 53332622901328)) (node (lf 69826975162455) (lf 140753326931976) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832446984199) (lf 1008916274136809539) (lf 47832446984199) (lf 47832446984199)) (node (lf 8412670170696942895236) (lf 9298059825442386935848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663)) (node (lf 9445872513900345131228) (lf 1153030367264423972) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707295297670) (lf 1135039060579942512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382927) (lf 7896017207143898185774) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091621) (lf 1130537660042870852) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227941) (lf 140751448440912) (lf 3227941) (lf 3227941))) (node (node (lf 8781505959783715618958) (lf 900819990696493110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116164807) (lf 9298167919530025418806) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419117745) (lf 1130538762373087342) (lf 141303419117745) (lf 141303419117745)) (node (lf 11544060048) (lf 140753326932056) (lf 11544060048) (lf 11544060048)))) (node (node (node (lf 11208351879) (lf 123158389948512) (lf 11208351879) (lf 11208351879)) (node (lf 2056383) (lf 8855337962174994251806) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 130852286480392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323383) (lf 96768029392918) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1843345) (lf 1008922871206674467) (lf 1843345) (lf 1843345)) (node (lf 44535120453701) (lf 954858790057574446) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1130517866820010022) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881521099733975230) (lf 9076861023945032040484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104984289445) (lf 810734804009386014) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223433) (lf 9150539919346505515054) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 1130537660177088582) (lf 69826438291503) (lf 69826438291503)) (node (lf 3195205) (lf 891820484265033796) (lf 3195205) (lf 3195205))) (node (node (lf 1080961228892078224) (lf 1008922874427998292) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426865737) (lf 9150593976835685220424) (lf 66526426865737) (lf 66526426865737)) (node (lf 9224480056519836713138) (lf 96768029392904) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123154966773827))) (node (node (node (lf 9731956875) (lf 1144009973803499566) (lf 9731956875) (lf 9731956875)) (node (lf 1040447) (lf 9150593953745941037086) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 1130531059349127182) (lf 1876069) (lf 1876069)) (node (lf 66528373276760) (lf 140750776483862) (lf 66528373276760) (lf 66528373276760))) (node (node (lf 99517413531813) (lf 1008923975214694486) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333810761) (lf 1116992774689718326) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388457) (lf 108863463579718) (lf 132506789388457) (lf 132506789388457)) (node (lf 1157564759124345056) (lf 1062940778773020710) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 103915728511141) (lf 1008898685172187176) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 138004279394392) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162467) (lf 1153055658179723332) (lf 3162467) (lf 3162467))) (node (node (lf 7852171315) (lf 1144046256412147824) (lf 7852171315) (lf 7852171315)) (node (lf 1827019) (lf 9371954912317672259668) (lf 1827019) (lf 1827019)) (node (lf 112434528969722038816768052) (lf 108863462883336) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 756694358199435294))) (node (node (node (lf 114361021636750) (lf 963870381587324982) (lf 114361021636750) (lf 114361021636750)) (node (lf 614467) (lf 1116987276863143976) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 129752774836246) (lf 15906676933) (lf 15906676933)) (node (lf 1040507) (lf 9002758795676143108132) (lf 1040507) (lf 1040507))) (node (node (lf 56627600613383) (lf 1080987066810892384) (lf 56627600613383) (lf 56627600613383)) (node (lf 876619) (lf 1080981569856733270) (lf 876619) (lf 876619)) (node (lf 4501501009324950503466) (lf 17181311131) (lf 4501501009324950503466) (lf 4501501009324950503466)) (node (lf 3260681) (lf 1107993272284790852) (lf 3260681) (lf 3260681))) (node (node (lf 495421800352890894) (lf 900815592649981998) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 134704470319301) (lf 9371954894725486215220) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107185) (lf 1108013062084804712) (lf 132507192107185) (lf 132507192107185)) (node (lf 3309941) (lf 1071971067906162768) (lf 3309941) (lf 3309941))) (node (node (lf 531458844581478422) (lf 1008900885134966814) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 6510338079) (lf 9372026976508780085344) (lf 6510338079) (lf 6510338079)) (node (lf 9298276040563618513108) (lf 108857557303304) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1080950779504255006)))) (node (node (node (node (lf 13154680965) (lf 1116985074618228776) (lf 13154680965) (lf 13154680965)) (node (lf 1007679) (lf 9150395795362336374814) (lf 1007679) (lf 1007679)) (node (lf 15101321425) (lf 138001863180296) (lf 15101321425) (lf 15101321425)) (node (lf 113038991888536552793096246) (lf 7674584203072756809742) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777044239291965446) (lf 1117002666804314147) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12027664485213765386246) (lf 9150539916047970631720) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 1071946881670430756) (lf 15638257831) (lf 15638257831)) (node (lf 9335178535360133824700) (lf 8781587017975575740452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241161) (lf 1135043453861691427) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624729743) (lf 9297969756748374245422) (lf 13624729743) (lf 13624729743)) (node (lf 1135039063399416036) (lf 140750642700356) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162407) (lf 17181311064) (lf 3162407) (lf 3162407))) (node (node (lf 132503030849709) (lf 1080963975791640630) (lf 132503030849709) (lf 132503030849709)) (node (lf 135254830145746) (lf 7896161336625625464904) (lf 135254830145746) (lf 135254830145746)) (node (lf 9445818464107209818288) (lf 140754334679156) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 100066498052150) (lf 8781713156148537688168) (lf 100066498052150) (lf 100066498052150)))) (node (node (node (lf 145138219294726) (lf 138550009159804) (lf 145138219294726) (lf 145138219294726)) (node (lf 1400987) (lf 7896161313535881281566) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 138005219033096) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363702) (lf 96768163627030) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 319523) (lf 1080980466318344227) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 1144009974407479342) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820872) (lf 1130531060959739942) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304359002353) (lf 891809494383247398) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1400875) (lf 963857191340261406) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756680) (lf 8855401021365870575662) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503584176538450182190) (lf 140754334302278) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3162439) (lf 8560226106682844512324) (lf 3162439) (lf 3162439))) (node (node (lf 3691405331) (lf 1144030863249358932) (lf 3691405331) (lf 3691405331)) (node (lf 12691900403601495457864) (lf 9298239987019668127816) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528306159669) (lf 1062939679260966920) (lf 66528306159669) (lf 66528306159669)) (lf 131951059927107))) (node (node (node (lf 96217938911371) (lf 963869287243235380) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228243487) (lf 9298239963929923944478) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 1098963530759962638) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554793) (lf 135247849783318) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 1080981565829988419) (lf 125906229502117) (lf 125906229502117)) (node (lf 3837319128084159954952) (lf 1008916279237279816) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 136905372803273) (lf 11812429912) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075))) (node (node (lf 8707709976289488486564) (lf 98967590404148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309199059) (lf 9150485879449511854132) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 138004682096728) (lf 1974385) (lf 1974385)) (node (lf 3178857) (lf 8707800060372300988486) (lf 3178857) (lf 3178857))) (node (node (lf 16443154611) (lf 6641584558137745408030) (lf 16443154611) (lf 16443154611)) (node (lf 2056403) (lf 9372062998708729348180) (lf 2056403) (lf 2056403)) (node (lf 139104664576213) (lf 129754184122376) (lf 139104664576213) (lf 139104664576213)) (lf 819744752982736926))) (node (node (node (lf 14161436819) (lf 1080963977066709046) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 8855220874082240544808) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 17181138966) (lf 15369543845) (lf 15369543845)) (node (lf 2089211) (lf 891809494249029668) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952419553314) (lf 1117015863829921888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 663627) (lf 1080987067414872160) (lf 663627) (lf 663627)) (node (lf 16040943787) (lf 1130512371275055172) (lf 16040943787) (lf 16040943787)) (node (lf 3244303) (lf 1044943977013116998) (lf 3244303) (lf 3244303))) (node (node (lf 105015240155303) (lf 1116988374764159022) (lf 105015240155303) (lf 105015240155303)) (node (lf 134155184283858) (lf 7896107283534492270646) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363537) (lf 140754334580840) (lf 141303419363537) (lf 141303419363537)) (node (lf 3277175) (lf 8707908152260916215888) (lf 3277175) (lf 3277175))) (node (node (lf 16577454263) (lf 1144008873956327454) (lf 16577454263) (lf 16577454263)) (node (lf 15101321431) (lf 9298276037806919712880) (lf 15101321431) (lf 15101321431)) (node (lf 9298262528114529304756) (lf 114355115524104) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1134996726899245086))))))
set_option maxRecDepth 524288 in
private def p32513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a8c0138457086210ac87484991d3e3a6424987450eaa1c9c87690e7220143b675181ed1c714366102811908ae10ac24d90d909da3a742318e9105c63a648768e94a197432c102d0cf040943963108454853f00a42494205a20e0a7c87242038406081412250f18df243c429c51079d3a118c74890e521ae43f2872ce9500523a64024842f08561bec399874705460e3c71c40479d364394023510585c613aa87cc02521f1440e3998780a20304140b481711c3e43fe03781b48eb31e143ac8436a1b311b408c849b21b143ee0638114a1cb433c87250f386da42bc2ea86eb8dd61cea3bdc7830ef54396872849d02323a6487e8e91219639bc01390f309d211bc87d50cba1ca3a6424e90caa1fb1274171847109d9432e063811902263a040c08e1f0046432c238846f1d2243ee75090f9a15e43de8298040a197432c75250f589de43ce8738e80a1e31d543b850e59d2a3a6408c90e51cde125c876d0ed1c7143be39f8492a1db00a4875c275071e1cfc15150e989d2439e2c98ea4a18b10f42d284e9086e15f486250e5805209d4063849f022a38e41008ea3213a1cfe39f878321b71bc4020429f853e127423690daa1c713e429150e185c6139a86fc201022943761398286a1b7435c27450d9853e13a2858d0b10a3d434e2d6868b0bed0a7e2c28ea4808f3a6c14f8e9921a639bc0138047219e436437987850e6e436c86b8a94a1b31bcc3c2873721b2436e17190d51d21436624e864921aa3a4423884ed21af04ec74050d584e6428a869ce99093a031c0998e39022a00940f48201008e3a8c37883910f061c2c868c07b0139433e3378ea4a0a7414c39b50cd817e12540f68102a197127c098859309d1432605f84970205431e13a80bf092e040c15181e9070e190a862c4f31d3d430e1078aa4853f3a540148e99008e1bec3998747053e38e2249c27509260e34151429f84ea0e3c14f50c18306405a85fc2dd1d3142f67f58740a1771d5439350b989421aac83390b78896157285ac4c5216741043af50b1889617da857c27308ce0db414350ad8df61ccc3a382a0a15709d414f50a984ea1d0c14f43a383a617f21d0c3a107aa0e8a853c35d073d42962d6847b08a9428e1b78286a1430094022509f83da425284ec493072a0a8a83dd07b0052426e3b1804521331d5437c509788de19b42765095817e423a849c7230dff1df437f5091a0b20112847c48b0062040a846c5ad0cc2190a845c72521131dbc3875087880a0a9c1cd4fe980763fa2842c409073d420e20585490d653fe61368ff8a1030b9c23884e6a0ff0f441e582690d6d41f6314901e8c03121c22d85a7097e1d7c3c1877b0c3917ee1fb84188a53180421e85fa8a4b14a421d8524a0f7122426240eb88fe03aa83cc5ad0bf141de2d6847b0bf107fe0ff81fb0489045e133826b022d41d621c843b0ab941ce3998764a0e316b4833506f8cfe19f436a46458b5a17f2320c641088a1912836cf0f1e221584786506b818e12a408b50699e263c343288f0aa0cf1284355863ea0cb0e7431e506386be16da823d0471e19418606481470035417e014904e8d63125c150c275054106160c286b10ab9417613a803505451dd638c876f0ee9416e06384a508a941663ab86f0a0af415c4c985c71311415e2e485cf1379415602187158e2a414e3c286f2a0a31d5c3af504f84ea0a84826c04320971cfc3c186f0a0930b6c1608c22a08f3c4c3258f14a08b115434085b107cd410e24c84e8a0831e0c39f40d1817a03422d7c6810b5e0f9a81fc45d05a2131281ec145009601b281dc5f30d3540e620480b0a06f103c13786b8a06b19fc20386390d6d40ce2f785df08a940c61f9841aa05f19f41f685e70d3d40b61b88418a0570be4341840b0a9e1ae411985008d3b19f434d869d0b5a11d422a50298de61b8e00286e30dc1409e33f86210d6e0f542db502584da1aea811c74f0ded408622f80d0a03f09a435a501d8b2e06d280dc37706f20f9a80cc4110171405e063849f0262044a216c61f085a131280ac1cd0489404e13e82e5093a0aca35dc67f0d750a6613d8298a02309ec062801d0035403e2238439053140362c88f08a01711c41484c5d88ee0a423bbc7850e0d1da63c187688dd71bac3bb4c5b98ba316c1f3500988fe007414a5007884e02e2802c74d0e3b1e1438a46ef8dde1c720bfc01b009b0294026417d82fe05f4122474f8ede1d3a800c3172001400e2958194a0030c540ca4fff8cfe045c25284a90d753ff606381169ff701ac0ca4ff98cfe102c2ad86b89fef031c25581169feb1ce4384c76f0e111d9e3be87669fe716b42fb4ff18b1616342c28f0c9fdf0fac1248fed8cfa1a727f5c7850e6d3fa625581149fcf13941794fe5877e3f8e39b87850e991ad633f86b49fc31cdc3c287609fbf05140c84fdd8936139a7edc46f0bf2111427344f1887218fa277c4ef087213c27ecc4a10c7d3f5e06480cb04893f560a281628e3f1c7c3c187349fa708ac0cc4fd1897215b2343c6750d0d3f3e33a85c90d0d3f161288fc49f9b035c123815c9f9709fc14083e69f9316e41bf4fc7838a051412382449647094c1288b229f8b06ec0f94fc38e261d5e3c1871e8dbf1b7c3ab84369f830d741bf4fbf84aa02b27dec24702bd3eee1fb8fb984aa02aa7dbc501047e0f9a7dac2f90651) (ReplayFast.packedGroup 6 0x431a7dbc4a920c9045609781148f070b4c879477f859241ea300c64b0c011df60638ffe8edf1a0c7db475d84f642923adc275213906162c081848eab02f481047518cfa40ea399c0752039035605e80d481a702f40694105817e041207ec0bf01f90a8e13a82a2820302fc08040ff817e03fa352c6770d491a9e33b86a6854b09d415246898cea1a22354c6770d511b9e39986e68ddb1ccc37646fb8e661bea374c7550dd11d263aa87508e8b1d543a247038eaa1c0a0e1c76f03851cc63b7877e8e571df4395472f8efa1d2236ec7830db910de3ae84368e5b1d6c21b41c38e62070a0a1c72d02851cae39581428dcf1cbc0a140058dce0012372c6e500091b7636e80048dd31ba400246ed8dda0012218c02f086140e601a90c8853f0b1c14f4117818e045a075c0c501d540de3409062a06b1194068500b8cfe420a358c0350d614026050903898bb09ec62e4ff784f6402a040c0a3010116de34085b682a303240a846b38cfe1aca35bc67f0d6d1ae633f86b88227031c0894111818e0442074c0c501d1039606280e481cf0314073410f818e043a149c27b0525140634185008d3719f434d46998cfa1a6234bc67d0d2d0ace13e82b283a3032c0e8436785020d9a071c0c501c502c605080b08d3f19f434f429584f60a52148c27b05213fa620590529f8f00dc8804ea584d240d2751c67f206d3a8601d8ff69d3f09ec8044e99929e25743058958853b122413a90b505391c461ae839a82cf0b44388416182c208ac0b34e95879e0cba748c561097d3a0601880bf21a2422c8474e6f85a2428a71cc4870e1e427a6dcc4f90a3d324e1328fc68e531ccc3944c9183f209123c2c4a122591d9627c8fb48e2340fc7f090a28e1f4144262442da166130a0bec6e30e81011e6dc90e9085a04646dc8047023e39bc0be803b0dc23a8c74c864f1c720e4416e8e81018e12ac2438fe903d23244649811521a2445c3888e910e661d4c3c09121077e187c75083690b4a11ec0f185ff0d1e3a92383c16900a91be60638201095204420bec6f91c7104560638115022607e40be46f9808e36e474a842d023e39bc06381191d021be401b87071d460804254913302211c1e0238db905920e5488d46f99b7201ec0238e95059209d4216811f1cde031c08c8e810dc23a8c84e83950e861dbc387809d03d244c408a46e1818e437a216cdb9008e42fc6dc842d1cde009c71c8db91d321be42168e6f0e0e011c24580450df61ccc3b284c5017e10bc37987850dc201ec0024e9d80721cde037806c8e0f0e1c02386490c9e19447518ea11d4a1c1c71c442da2761be41c38e991d0236e4097842c8e0f16b40238045223e01ec37986fb03d21e1439990670e6e1c1c3b28e9f090a428c74890d31d3a11642b084c2a1a711ec869868b06d241dc0e98088a14709cc22e90a2a2771be41c38db9008e3a5413a84890052413415150c3814e02e237cce39218639bc89e8db91d320094022804709161bec37c87330eaa1d9439384c5213e116c751913b1d41430e74c8e81008e12bc09790c31d2a0bc41c78a8ea27b3a646dc8e39008e193c75186511d4244e47378027008a44ee02391391cde122c37d86f90e661d543a38727212a07a484684a71d2a43e613a90f8a27312a4100908ca26f02fc0b88100a26b0dcc86e4103817e040a899c183065944c608784a503020cb2897c489215944b6355863ca2571224150442d808e0b740638fe9085a38e439986fb214110b63c08765008e07a41008ea3090e193c216511f804a011429d90d0a187011c0638fe904023a8c3278391218543e61c782a2a1eb031c1008fe8a1d3009471c50df8952437a873c4fb07cd433e345851ea0e71bec83984c2a0a7156c8124e9ba0a60112023ce9b219e011a1ccc39921cd435e39484370e661d72023c0471d36435c15a90f4a1af435c74d4e1f86460f9a198c3f508350cb619683d706611db623383730bad1dae02a86fd8f061bf239dc77d0ed914ee387876f0ded011e74d80470042447c01d8e6f1c7236e429d86490cce19b474c8ea31d4207b424a83910b4e187c3bf876f0dee010229dc0391c3e36e471c803b1cde12740108e991d0204ec87e8e910a763a8c0f6839121d209cc22b82868a7709cc09d90f90b123a7423190d50e761cdc3c287550e421dac3ad853aa1f304ec87c84e8a1c31274870512980f60dbc044511fa23e011a893c24703cd44962008428a24716b431e511f8042447a890c371077d447e74a8e391b723a641c7911ba236010288ec4f90ae2148a88dc6fb0e661d1c85550f988e211bc74890f91d41011e0238db8a207031c7f443858c3e440c394438187020f341c251198dd6175a88bc07b06de02741df87110e661d4a88ac62d07410a5e13d8296a227126c274511187ba0f5c1cd428786de01ec143809d0e6a1c2e3c1870aa21f0f741cd453d82d214f2862c73706de1e143a683c28a7702fc2af857d1d3e12440b884f3218a041429d81e9221b1a8431f510b8b6618fa884c47109d1441e1b083e6a203060480b50ed888e112400d50bba1761d12870c47121c1439e1cb83e6a1b310141f350a98e1e1dbc85450cba09a1ac2218c48f054108163c28737215d011e74d8047219e081408c84571d0210c424e90fd09d23a442c484631d3910c686c8205219639bc74081191d2a)) (q (ReplayFast.packedGroup 6 0x46240d74e67807a060c25281190226001c0888e151b12361c7338fa302423adc0fe81f92315399e08c803d0e0f3ec48214131807a129471887071f464304098857d00763dac7339135230a1bc48208f6b1c2a38c40119173215544d670a82b5057a44d42754707807a38c470a8707230a0b6c1648f83062a3daa8c2c1571c291c1e70a8e3100461c1a7d5c44b087617f2383ce150de2410401e8183094a04bc089803b1ed60b24895403d807a399a0abc023008500f68c28e15007a009402291991d6e055c7d187071f060c1c7a9801d1c2a3eac01e9185004a466c22d8faf08ae079407481351e55467e09a81e501d11c1e3838f2aa31b007414b47078de21bf4820875723323adc70a8025230a00f47d5919f1c6210c40bf8f6b1dc24634255812b0e0e044a8cfc6f1208246147d581571f46121418b82a11ed5466e242856520e741cc021519982ae3e8c70a8025230a00f48cbc043232b1bcc8c9c71d0ea9461670a8157230a3e8a8c6c1571f463eac70a803b00723b8470f8e30a30b0b747ca47198e32034a70fc17122d510b6242842c82af055c795472f88e24652380c31f1c3d1bd639786f4836311bc33484e682ff12443804157827638540ab8f8302fe3e5416c81b108e23eac8c38f6b093a461427541b183623e0a0abc1571f29413e15e82a082af38548c68e15232600f40ab8f5308e24664241849d209e3daa0abc1571d6e11ac8c9803d232e1bcc38e80d082ff466c0bf8f82a3370ad470a803d1f560c1c8cf8f5282ff0ad4172919b1ed5055e01e817f02ae120c24e8f6b2326413c70a415788e6055c7c1859509d6055c7c1817f1c2a464c01e8fab05ca3dac247904ea3373eac2478e15007a417a0abc15703630c1c7a9415782fe055c239803d1f5638540d8919b233f0b8c7b5919d891e417a8cdc4eb035225428ccc59505ce13aa0d8c17f007a3854241849d20be3daa0bfc47302fd055e23980e7000e06c4770817f02ad06c623980e7003a3eac2488f53232600f48cb86f10eae04040b481711c621dac2ca80730361465e01f8e14a327385401380231dc23f1c71851919c2a46360bf82d322691c6638c8088a2ef12741719096a26b11c47a950178922009c380c1710086045682c8100807b3eac01e81151f461c047959135202e3d4a89ac11908e205fa80bce1505a63e52380cf2b022a3e8c0038e1502ae3b8408d8eb7003a3d4c0ab8ee10e023dac2488e15004e1cfa380ce15004e010437886fd0e0238c418b876b860e3e0a380ce15004e05c402a41579c2a3f1c80b8e3102d2008c020876b0de104560038e1502423adc00e8f5305aa04548c68f6a822b117470a82d502423adc795811f1dc204646c48d87232212ac71881150046055c0f0804101ca1bcc23e8feb226a3eba01ec1191f5638546c48d87232600f475b87011f46047c1648ee11e5646647b54701807a3adc23981191e5605fe7ca82b51c2a0b1c16c8f6b1f0612748bb403d9c2a00f415a81191b12361c090811b1f463b8479580c7093e3f1c7188e67232e3dac13e803b22060454089903b03d208ac0b48387080a01543809089013a0e7c03c83dd02fd465e70a82c71f29464e70a81191b12361c8c68f6b232638c401180410de21bf48cb8fa3023e04847708f2b1d6e466601d84ab022a038e0ab81e101c5465e70a8023232e3adc08d8ee11e5600ec3839016a32f127408c8473232a3d4c1838f8305ca13ac2ca8f2aa32b0b8c14a51939c2a04648c88fa31e563f1c770811b004e3adc02084730de603a47f581e51f5e464c7d8c66f1f61464e87e8f53215e3e528c8c0390232385408f8ee11e5606048c7c4ab022546368c38e14a31703a407381e12313054c1225187891e00a439fc73f0541460e0119182a30b164c7d851838e7e10c28c0c3cb073d45fe1238fd4a2fb11cc07350d986ba4362863c499218d45ee23f80e8a2f308cc0b151778b2a13aa8bac47f01cd45ce1c78f9482fb01ec13a817d21f145c6139807b20c644a28b7c405073545b638e80d28e331c2438c516b8916047c0805169804e047c0225167938a27341d389baa2cb06342528ffca0cb063483250f9806643e28b1c5a7215e187c3988738a2c31594744515f8952044a0e6c1cd206d45760a68454a2b70f541ee832e822f045c8a951598722187a8abc3db07ca0caa8aac4430a3d454e20680b0a2a33f8425f514f893211b42b884e8a29b11b4274514b86de0efa8a4c57d2085451e237849b0cbe13a28a2c581036944fe249838d227d450e3938104a28311642b384bea27f1d0c3a783c0a22f07b41c89116a18b4314737513d87d20df289dd1311d1144ce04686e2885b0a842b2842ca26316b432e8784a25b1d7c88fd0410d61440623390dca1e73a0c1c88e8ca1d3103413380b0a1bf089c10344c7898e0152869c49b0cce13b2864c1c70101431e2bc84e68dff126c32f91228993072c04044c78dfe1b92215c4c90856131a5d7cbaf012a2e1285fc471052942ee20780b0991f323464783e6a16b422400250a5a14a11743b08feb21b9429622e84c2a147128c159509da17640e2841d0830d61424e23b8294a11f0f541ee832aa11701548498100a1071d1c3948100a0f7060c832c4a5022540861e59020a0c71c24002505389560aca81dc49d056540861e7832aa03b19748694fff806a) (ReplayFast.packedGroup 6 0x447466989530232305c66f82d3243a48cc24f849d093632ac66b8cf3004e43ba919cc1719a6337c169858708da13ac27482e519ae00a4020923185a61bcc3788feb208242bc14f8cef0cbe33ca90ed11d24391e0e2338782a45f110c293495392a6305a916c15d0a45254e4a984990e3611b4006800f09f2115466f911d19a60b4c90e831519ae0124915c02905a61bcc3788feb208242bc2498cef0b5a33ca90ed18319a5254e88e8cd312a6460e1838cda92a744746698cdf182e0b4c67583d307c2007c1be836f02722a34172895319ae01c48c18c4aa23b1c6c11f822d003a05746438c17243a305c66f911d2456127c24e849b1956335c679838d1e55447660b846d056a0b8c66b9187223a33aa915c46d19ee161433784e6a44f161467b521d87b60f8408c811b19561b8424f90fb19e631a40f4802519be0e7c1c890d121121d0c14f8cd705c640ea38dc23f045a058c90e8ce72456334c60b801d190e08fc11a8cdf244e0b1c16c82dd19ae336c6718317093a400462580230e36046408d81131955489e60b8cdf003a321c1ed83e1244e0464090811b245a338c65586e1093e33cc1cf8c6921f60e44574808704122b12913d227206948b660b801d190e0f4c1f0828b06fe29b4090811b19c632ac24f9096a4570c2c6735229804a00fa6c4c2b500911c6e81a8d890e35489e38d9099009148969128d2305b2349a912c2c3058e350260ecc1d003a303a3b8c7450ee1488e1fb80aca4430094868521f84fa0cca90ec22d047e058c673921d190e028c05283090616336c669827b0036031c2208cab052a0b9c60b813d0236202290ecce701460294808830b19a51d461f682490ea1486e0f280e4a4330ecc1da89aea42f0a0413e839ca42b11dc23a837aa4271024316839ea42309440f7520f8d0613f627e83e68bdb17b41c0520d87ea19dc1e4520b86ba0df2904c5170a221152903c5e10be211527d1c25d1f4548161ee83d7073d480e1ae9201880a47fe153839ca3fb09bc36c50e38aea438a8fdc2cf059a38428fccf431be60b6c7a751f780b20ac419651f58872110c8f9c5270b3947c682c8102a3df12bc09e4e759b7e3abc08f8e74a3db10141588332832f189c20386b68327065c1198192a3d701742a681a3032947a636186272015479e01c82b2a3cb1b1c8efc54b23bd478e2948f30a3c309a432151df84da1ae28eec6032049476e2548110a3b30d9404051d7879a0e7a8eac037021d474e881832ca3a314cc8e7c26307fa1aa2026c2fb0099039e23c80e69ea73fb423a8f530a4542de22290b6a39b19fc86c5003809e400a8e5c47901c9472631486b6a38f14cc35251c58376076a7d1c3f51f45470e1a5854d00ba0cba8e0c6cb237f17a434d51bd88061aea8ddc2fb00ae01328dcc6e90e5946de3188637236b14642898454a3170fe48c551b384ae1a9a8d8c5d30d0d46be2818164a32b0fac12584030d8209a47f686b70d7214548ca518d849646328d6c145033a01742ad826d032946ae29986a8a3530ff47d751a784961b2c8d2c3eb0d3546361f5918ca34704447508555065946862528110a3331d643a0519589421a728c8c36101013b1608d8ec4a31b1b3489a518b8c121a9a8c4c4b90add46161ae839ca2e70abc22a516581de07c28a2c4b90ca944d628d8feca243098c353510583ce08e40af50cb86ba0dea860c5030619412e2e386869fcb18643534faf84ba3e8e30586a69f0711f40724f6b85060c327a8c4771c8305740a4851e9b9311d42fc844b0a3d36be23980e49b5739046d78035006636aa6d7ce411b9200c46d74e41804a009c0148e409e57009c1638497008a412c1514ee186de3f9486e4e1588e24412334c46f0cd11c1e23784711ea100f610b84e6802300f400883251ed6385418d8f8305863cac7d180111f8e3b847d78707007a385419290cb1ed542b61ab83c89f5f00f40088faf1c293e8e008803d1c2a3e8c7d7c0291f5d3e8e008803d1f5e38547d182c9091242b48605101806e4592860c707008a3852334c4990af219a4274506588061ada2bdc57b09d53ebe1928f6a9d373a6c8574eb78ca244821b9c37322011c1e008803d1c2a04647ca8ee102361c1c75b4f95806e4192383c119007a385408f8fa31e5611cc3834f53889617f2718c2d321a900467188fa31e5600447708f951c2a0b748b486f31fd639bc7a991351c623e8c79580111dc238547ca82dd22d21bcc7f58e6f1ea642643b1848b023e13143288faf08f646548608eb6a26b115c22f845b1d6e3ebc860c01d233d41ce23f918c9f6315ec8404e3180223b8470a90731d6e046c71880231f620114795813b21813ec67d8813b1e553ec67958fb1218346447ca4fb1807a15f437890410de63fac0088ee11f621ac47b54fb19f2a430422b84711f61430601e8499208613ac33682e31f5e42bc7a95073807a11cc09c8f2b0e0f15f43834fb1a1aa3d4a6c4d099007d00460088f2a8ed711fc0fcc01d053104c622f907281c705441224011807a129470a8d891b0e060c09881190226044400880070ed615f47d181211d6e07f40fc80e3048a054c733c4ff02a11dae01e8183094a04640888e670876157420582690d6e43047d184711ea63ec48a284ef068a1daa860c03d0306129408c8113000e044470a8d891b0e048475b81f901c6))) (q (q (ReplayFast.packedGroup 6 0x1db464b84311aaa00941ed83e10dc235dc1cf86fd0de2010415a82c720a634aa37ec0250232410437e829f1a56463c0b4818100aa311a218c121192a1db421882dd02320f941ed83e118ca001c370907b073e35bc8c38c8d231e414c0c082e1065d01ce0398c5898cb00940908c950eda10c413d82dd07ca0f6c1e983e10e36323c24490ea8863048464a876d19160b74090811907ca0f6c1e983e11cde0dbc39a873920821d3c6328ca30dc21be401d80370306323c62384311add319616e864f077e0e446324c9b998a046c64f4c83994e046c667476d9906326c61746eb8dd61db2623cc550242311a64bcc7302423192641cc83197a046c64b4c83823e04846414c9b982604746074c778b12127c9224c59814a02840c0806c9867199c88940e782b2039a3adc47d233d1c6623481d90e31014e67380531a9201d43ad413788e6165409b84ea8eb7401c6c540d19f86034239bc0290e6a4104827471b81460294063803b003504ae235905501a1014e19a805318b21cdc6ac875b198200dc38d812b1c291d6e619802701da1cdc0298c5919360464896847319ce32d401c8d2f18ee01048c386f11b02410424c857d0eb613a43338d86996b1cdc239805318b20cd41f283db014a0284037806d196a49540c3866f065212742744c9b8e6e30cc0298c590146029464d90112121326e01380430de241043ab86f3017e00e46978c7704ea125c81c82a3011e1b8a39bcc33193634346b582db02421cdc6608027232d1cde0298c59014a028401b871b03021cda70ac181006e41ec92c4d0d80a631646868cc11f8e00dc4a94d0d99360c1c6868d59047e08b40b28c33023638526accd5918653856619802708e2014c62c80430de2410470a829512c6001c037871a9c2b0b8c3588d2e8263046c021405380a630ca07ec4410529014e027833507ca0f6c02980fd12a600ec19540fd80a6013c19a83e507b60cbc097804f066a0f941ed8183231e0caa029c023198202fc63b8053225a046c6738c9b08e603f403d84c704e6460c68640539ab2055c82c80231982422c6c08c7702ae1bc484c904100a61d8c3588d2f19ce04c484a8e151ad504c60b481e901f607b40088e151ad60c1c6869183193604c422f855f098a362c32490b8a3070f4c1f0801d08fe1dac8cf837e9c2b128c2be813b1c2a42461838d0c9ab30b646ac508b82e212448454e9d856a010207ec11902e236042be90430cde362a029c0bf0dfa1d5c08080fd00a610cc04586dc8263046c16d848b026132d69268cb52306336a65ace9d02d2060492f8cb524aa164c6a28d41184a0b74013811f212245aa92fd25f0b26495292fce9d0302068c0cf925f249a0c24619525fa49a252c184912ca4af0ff4056512d9982047c6b54e9d9d3a0c947ca924d0abe495c6a48c251a4644b42be8cdaa25b32d424b8d45059244b492d52579d3a49348c1858124a9460e1848ce69d3b495c05280a11d3a460a92ec11f2129496e22c811f098549661f283db231e0ca2926c5750b1e1634926925587b60f4c050806f085202e22bad24d014215d403892548aeb49342ba925792a600e48c1525399c60b2466b524da49a02849299255868e02e2929c34b2499493e16a82dd1a09463e01d918ea3370b6c22f8121233535be64f81211add49362ba924ca44b028405c4575a44a15dc2b9857507b60f4c050842900ee02e2912c57712a615c42ba8039006e305c92882f1244a493c4a852519956047c671524f8aea492c4a9524d87ca0f6c197524b80b201da924c34b00ed491e61082c51851401e0509006a0c7418c0445235894a48d2922c46d09d5490e313839aa4830e3c795523f8882006a91ec27d065148ee2c284e8a47334441b9921b1b2148d60638133246948de1fe9120a46b11b411d83e109f2453c22a866d0cce16da919c00f08a94136014904d053d489e379803ea1c711dc871518387ca0f6c194514b80520a8a80ec4f920b538e613d827d05dd254e8a5895319c61c6c66f8e39246a31a405180a5203a006c13d827d19ae0bbc1c78894a03b338c11f822d2039452e4a98ce31c7208fc051822d07b6029490b801b203b0314063815d190e32ac08e813d101138e666f895319c61c6c1ed83e11c7232ac80e8cf318d20e7c8a582b5058a414c66b514b8722193c9138c172306028c0528121190e40446698e311fc6452a913d1832466487280ed1830952305c16e922719a640746344e399c7231a291ac2b505a248b68498cd29c7338e416e8c169c7348b42459183047e08b471c8cf32466130c262855f0c9219446778cf708ea16b434585f903ca057429252338ec642640248c169c73193c71c522d823e305a913c6e1023204b40248c870de63fac38e90af21ba034c677836903a611d43308644a03b009416e9183001a0f6c11a801d190e048403d80450de642643bb871d0ec6034c0ec8cef243a33cc33085ad040240743ae863f09f21ae290ec4870c9e13128c1c45d08be334c00e8c86a23b03740ae50ed804a31a24a9c0a3014a254c88e801b04f6334c8c180a50146254c88e801b089a43b438d846d047e08b42c3922d243a04e4274521d99be09f466b827b19a60f6c1e983e10cda199c677837b19e60e6c1b6838d1169447638d80c5045a08fc0ae844f08da489c29150ed8146029487649538e36) (ReplayFast.packedGroup 6 0x102c3594d0d81de3b22684c22102e93416025815099fb03740b04cf782be33ce0ee824499df103c13786ba99d7155c22a4ce78c621152671c6870b720e0266fc3fb0159336e2a5819f0b35335e1338244999f0254664c3fb0155307612380d7034e30740f34cc58a1a1a22660cc8b05e532f611c8164997305840b28145036932d62a1854708a932be1a185a0995710141974ca7854e0e82627c401189d07de15d81f68e1f0b74387442d858210b2039c58d00e5328e245925a993f0b448624c9b84c246aa382c4850e0915d622d8574886311a42184c978052413a64ac2dd22d1323e16191868cf7009c70f44f78cf613da2d5c6790b55070e06181c2828703040a146e781821b9a395c0c10e5504260cd810898db09746364c37849230da609c40b18251c1e2368706991b0b4c8574c67881a319a645c01d22e9320e01d905281d700740754c7d87fa448463dc603073d0426136855702123f7a63bc33b083531ce74f815c98e3109c1a94c6d87f23f92634c40304d21ada633c26b00d602c2632c4a7072e0aca62fc3f50831316e02d873e98b31b6c7fc4c5587e61062629c233044e06940af4c4f868e312e19783cf0851311e02780ac987b103c13786b6986f17a434c4c218a923a8a60ec2390452035c0af4c138aaa18943594c0f868e10a2605c6c70851301e01b906a90ef153c22a482b84da152c35a477f8c4a439239fc26f2175086e23a901c83ef117424480450efe1bcc3788feb208243741d5914a83eb07dc10d81f48e37009c8b5470f88ba42bc32891508e0b116474846fd88d64372375c475216115d6243864b098910c60ec80d2885b00d4216417f88221b5a0abc70f0201042e2f3869a80d304ec6194015802a305a024c0491a4e348c1658cfc8093012468282bf1a01012615c82b71a81008601a8430802b042c02985750092335c0bf8021002a337c4a9919d209a33ac679849919ee0f941ed815700d20caa085c0530aea012466b817f004211b400a85870dd6334c66f8cd700520f6c1f08953008641343789231245633cc3ab904109363ffc2748cab02160e7432146eb85ce424a0bfc2b5057a48b2024c57500a6012466f82d905a6336c11d8cd28093254c01c8c4b04fa15d438d8c691956009c05f8015014201240bf86f319d60c5403b82b1055626a449d87a3226515d600389528863125c84140218042335c00a8ce30592122482f415789f21aac2b9855c8043055c4a9803b0072001c00a8053062a08ec0108caa84770b84849402199d6254c010823b0e4e42640218ce305aa334a11dc491020205c46254157846a254c01c823f0076063c009801500a632ac6258ce318d2336c24582db202e055c67586f1213213e425187570ec60c1c84f8cd319e61d74677845b0986157c2ae86ab19ed005602980150476305c92889530076305c11d925319ae338c87684890e7d08ee11d811908da15d4619423b847608d41ed84990d761bac218811908da254c00380e903ca0f8424e83d306fe33dc2c284ef0db21dac21382ea8dd719bc67b4431886203920bec46d02f910c624f823b88da046467b817d8cde48ea072ccab190e046c60b401580a600540be40738d161b4a00ac23b002a0394641870507b61bac24e80730a560f9419485890cde08d41ed870500e614ac35d84308dd708ec00a80e50b1211b408c84e90cde320a072c58908da046411683d302b2039437584e90cde1a6c29246eb8b1211b40734431884e1b62072c46d02b2162407280e78886148a072c46d02b203942c484e90bd21492039c58908da046411683d300e613e48a7866d0cde1a6c28f4073802a08ec2368119193635746ca815901ce0394688921b03a60b4c6c892390b4e1934375401582320f941ed807318ee005438286fd08611c1608c846d0b1230ca218c431023200546998c771aba0f9403983d307b60f8462d82b50e0a08ea00ad07b002a48d2382c02321de3652218c3db0a56046463b807307ca10c437ec2e5065d10c608c807307ca0f6c29583328477162423681190476127c21884e8847716242368c0b00f630a46098031017e04641ed823504760f84619839f040e30f40f68391013a21dc85a44318cde3102073c01d01cd05f6029811902fa033423c80e702b2486c00e80e503a610c437e8c1d185e30a422e82d121aa1ce4384912918151bf638286fd18e6047c63347059aaa047c65c46fd8dfa35cc684846710551bf608f924f19921c14657443180a605f423c811902b203940e9921b01ce00741c08007019a0f6c1f080730dc20e7c2188c070dfa31546298c5f189e493c382c705215d301e6398c6d18e231f463d864f08ba38c41b785a722311bf601186fd1aaa34146b0924f21ee0dca37ec6fd072235dc68c845d105738c4382cff522511bf6415802322e2342468a924f1d6e408c020443187b60f841cf8c1d1852302c6038c3d04e644a41b7807b00560e4438288af0db905f608c83e507b61db42188c0f185e02f4039817d0dfa41ec03a832e8dfb1db42188c2f181e02f40be811900e600ec03a915682fb04646058073180e00ac614817d023230a460583db07c21b8483d8c3d073e30dc1c88c410b1a401c4e18565184901ce70a803700e505f601d8c21248e12240be44318eda325c2188d550dfa00ec695838f058e009488d46fd8232)) (q (ReplayFast.packedGroup 6 0x4ac22acc3ed20661a6a086c10d0ab2064a968d2d10d1102a611280a902d607ba083c10700ba063a981c47d0bf14bd614a8380a5a74bd49698b74a5eb172497a523386363c5a3adc75b08fa48ca2f2c51d0bca1a62980c2270d354bfe2d981d084b706ec0f9c25b03e534260778d0922c94bf61f6837aa5f7047c76452f9855e0e8297bc11d1c014bd62e38b66a5cb05c476451efa5ca47ba86bc40518f903fe05f90d701fd05b633b816ca5e70d8c1f352f18c460d8c1cd52ef9bb637741628dd6a5db188c31591b4a5d70d94040823d07cd41162539044a5d316bc2ff52e79606143457f52e581da4b8e0dd825103e14b8612585d90d354b7e125824481b7036c0b052dd88f617f28f7d1c523de195296dc4790a3d35660668d58896314c4258856ca5b318441d58656a5af145428e8ce6a4ef09bc33f80a11fae49dc7f652d58c4e429a93bc51524ed4b4e2e78bd4a5a3140c0b052cf827e0572966c40b08aa339c2aa86baa59718e48534e9587963a5295ec2570d5148460dd9210813f180c954409b83764af2000c09f0002026a964c2a705e14b1e33e83ed06ba1c041ce4e319c621a1a962c08717a14b0e2e18758a5830c6c8a9410b87da042a95fc48b02054af633b860b02d94aee92b91cf009e14ac0cc52b98b5a18fa95bc5e50d2d45d61349174a56b16fc2e68436a567127422a417b8b7205ea958c5e70d2d4abe35f8c209c6316e47e0418b84d238c2025c18b00954ab604186ec843b11cc074417b819a076a0bbc17b043a05da955c62d214d4aa620290a6a54f11c41c052a5881a429a951c4f50dc94a860ec868698f710241ae8c7aa007098c801529f84b6333a92fc4390bf145ee00e917a83e702540f945eb8bd61152675cceb24be2e62675cceb17f618445f44ceb8c1618645f245518aa233aa94ec3fd04c602aa94dc2490be60fb434f525784c6495a94cc343099a0aa41765297855a0bc294ac2a7235710148d552938a56013c0c951d3a3a6064a948c44b0886190a0a5c14b0099399e17c90d88a43101c35d425d88f214820f5c25d07fa48dc0f580aa9a5f1a04697404b8096399a8f7c0cd23dd4a3e2a4832e995f138c65751c986ca0f9a8b9c32f065a0be48b94cd784d247220e2c1c519ad03e607d80f9237105b612c816d04494a3625b856ea517129c31f5289895218fa814d02900894a1e6828244a50b0d0c8a5528388ea11bc2cc528187960df293fc3df07a20df2939c40f1f95494e24c9252a4db153c9364ec5a4e63a147628ddca4e749cc08f81211cd949f6266859ca4f719541b88658a4f310347e552778cfa30f4751840f094243ba67bc67d048e33dc0af83d303ca1a7a8a8c25922a149d66f38ec902363a3a92cc24703ba4962939cdb7023a371a938c76b02b91296252855ca4df102c35c86b70a9e339a936c555240d49ae12385f10a3a1a62934c49f09d1499e3049236a4cb0aa419645dd86c6188c2ee8e148e5746d46ca84548dcb1cac37252638ab60662930cea319de199436d525f972a18245c8525b864a0e8292cc15504891ab632186ad230949561f18332a4a7126c35d5251854e493e2028328a49b08e40ae519da33a374a923c4051b0d4916236846f0ecd48f62548037022548ee24d863ea4730d9c1f3523586e2418a43bc40b182621dc35c426184c2462a918ce91038e0912916c1491b2902c62068e91016148ae1fc8c9a9ff7067c0a2826b1ff5487e20282690c7245c290dc2692189467e8d0919ea38f0c2434451aba11e0e728d1d1db1d420e828cfcea123aa0cb28cecdc5023a38428cbc26f0d8643120b9c173044207ba3bac7750bad42ee85d8b96a30f3ffc8c1c23903cd45d631c86baa2e3152435d516b81da064a7fdc54d1ff545a63019236a2bb146c3648c36a2a3182c8e3416d82da1a928a7c0d7034e05828a5c4df05e1155e2ab9024a2670aa417547738dde1dca0a6c14d1b2944b61ee839c9ac30bcc6b082f09b0f361c1ce5121896e196a88dc2f90a9e140288cc2a705d5444e1fd8fbea1ef1a347e59206a1df3f2c34e50ed8d3e43ae2dc8654a1cb08cc0b250c58a92414a85dcaab01de2d2a858c52b0c0633ba848c1e721173a7c1c05083809e41f6153832ca0d7440c1d0505f838e46420c8c19f028a09b42a5882b032212a47ef5003a39e400c92b50598d12140c8bf50558d0605241224e318c5238c2829c40b0d71413e361907c9d23019c748502381de408a0b6c22102da07c2032c32506360ba202fc06500bd41368ea91a2a047459411081729fcb46d47f284549fff05942c6815c9feb319c05c4fe589aa16727e3cc8b07013ade129825514153a46030801a8efb1df401b873e9c63102c35b4d73847208ac11f8d7280bf017c00d4e1f84fe487a70ac1c90b6d20de419883708a923ee47b88fb08a9365617c85009b23071c00d4ce78c6e339a6c5c5b10c85361e1ee83289ad701ac05c4191832235ac0ca4d81842206b26bbc4a70c8535ce7eb915d048935be12a8251145534ce1298d329ad700dc87d4d6185521d726aec549081609a48db86ba9ab304fc0b24d4989be1b0c2d04d3384a22ca2697c1c9048934ae13d827d05d1120614485f50901349e21e84390c8532f60e481e68ecf32f40f347178ece1c5a691c2451fae052422a4d1984fe48f267bc24719ed345606f81609a23) (q (ReplayFast.packedGroup 6 0xed444648a191420ecc462510f9b7617ec88789e3209627a26e6c67f03c21abc1cf8dcd263a3eec5c683b9075e0ed45cf5313835601da91fc7710a920d2c2d8832d0d7e1b0c87881a9054e08240598dcd26523eec5c683af22fb0ed45744b8d95f202541d38b8c9b9b17ec6e6510f8bf6279a882d23f053143c63b8834b00ee16c610885b0a09b3d6c7b982c91bfd393e205904d22be09a435d45b18ee201bc2d84d778cfe49646bb4d8b848e44126c3d10f065135de38084a7268a362a2d8c771069615246bb859d0b623174281801500ae016402e805b0816346435f86c31b0e0ca47da83dd22fa149c1238e4f209a43c28bec44108f245f2878c5490ee20d2c20586c30d7e016c02c80571aee16c46c3832907ba3ed42ce8503002a346433f8527048e43c42228449095a17dc3578d91230605726c8c24702aa03746c850f1848e140c00a86bf0d8643c411986af02ba03148da81e51c2943c6123867f0d763f5c7f991b5039234bc0aa81e69c9f19fc1348fd71ab9361e20885490b3a31742818015009e0fbc2058d190cfe1df43808d870d76089c119824f21e20acc1b29313088211e47275313a6260314227815d0a4d43c61579323262a43c2991cf0b060e3bb2989c2b306c646d499193111e323b0c6ed932713c3047c4f045b18ee235dc208834b0d7e0fbc17885490b3a140c00a86bf081619fc18f82a70e0216c435d822704660bcc23b829924e2002c76ac52708960d9a6bbc7710a920d2c35f86c30b0a35dc76a52318462089c0f350f1815a4ca276acff700ae016402d804f08220fbc2058d190cfe254c76a832907ba43c4220847322fb007c864801aa1e313b492982270466093c0b1839d2626323a76ac49d20761c042768365088211cc727c01f003535de2c287710d7e15241a586c3099a13546bb805b009e393c0b0840b06520f747da8d1905d60a64006845521e23b5464750f18c5e421a76ad31304aa4ca2727c76b05d535de15386c3063e1dc402e8059099a044c26a82b50b0a016c02784110d7e0fbc20585490696346433f86a10abe254c3808ed502c216c435d824f2626393a2d8c6c30a92102c2d88d769dab10441f780c521e21a8476a8e4ea1e3091c0b182330292411435d4ed5a2fa002c1b385b10d76093c9894e4f9e3a3c6c7618ddb09e6124401390f100811dc63b892308efb3b5488147718efa0c4418b86bf0b22162c2cb86c30a92157c8038411017219fc1f7840b07ce3f2c13786a11c9e091c0b08fd70ed60374748836522ce1dc2727c6a103a6393c99887739e3a3c6c7418f19090a13cc23285390ee60352727c76b26621dc678e8eed1c9e3c6c78c8efd090a13cc01982bb05421dc429c5321812a3a9a3bec77d2463104439f80b89dab487c6414ea787ee02aa3bec4110efa02e2679c3ad154907860f08cf29b9b3154990477d8efa164c2c686bf0d864d0410893470a92102c035826f1a3219fc0d681531b9a0a4423d93429b9b19fc205854904de346403581ad02a602841238fd706520f7400f90c91d2136ee7538dbb023a04846e64dbb9b76047c7384ea79d4e381c08d8ed482a702841238fd702a60374918534780d608442a48cef035a0ba49a385ad08f617da9a3c76b2687091c3b353418a9233bc35f86c3081619fc253831f00ce028420883ef0e024d142d882b31aef08246bb52598a92102c90f8269056618dc35d4fe5848e3f923bec77d2031361e01c84a712a64d14159477d88221afc1f7840b0a92346433f80a104de33bc6c382471fae1df431a862f268a46d47da859d08aa3f96239846f22091df6137867f0142361c1238fd71fca102c104806b0a9233bc20886bf07de346436192911a4e4d0c137867f01421df467786c31a4e0844869859d24b2459c9928ec512a1361e7f2840b0412152467780a108221afc1f786c30cfe4d046c39345872e1c029a0c26f19de4a4469385270b3a494c10884ec9fcb1524677826f014208242058d190cfe10449a082471fae4d1415386350c5e3ed47f2534584de19fc05082471fae152467786bf07de102c68c86c32522349c9a182470d861524677826f08164d143219253263d4d160e485ad05d61dac0f35343863e41129a0c54908164d04153912d24a14d06104854919de028420886bf07de1b0c33f92911a4e149c2ce84cd0c8616c438086c322ce323a99fce4d1d82376477d804702364902647cefd1e3a3c2c6478ddaa67b11cc869533b8d0e1ffa99cc35d21b20c3c1ce53379d3e07941c049559d8a255299acfd71b2336441225333a2ce0a9c90cd21913760ee44d351678822459c1d783b513694cc64b683b512c94cbe0b88f1ca65b0f3c194532b94c60ed45235329a6420ebc1d38a44a64f3c2c6ed82cf1dd94c4e9119312a64b3c646ed82c91df94c8e988931ca64328fc527904b14a14c7e6bb831f05e14c764f889f3076e27ea6bbc34324a235dc1944c19983208928b2c25922c94c6e90c8964a63329b453783b714ed4c5e53183b914754c561fb83f3146628fc1db8a4e92ab25541d78958a62727d41d789faa6230fdc7df530f87ba0cca986d05f1d214c2e1d783b9151d4c2622884470c85400e0a2819d04ca400a2f5c3cd0b6d02a612f80a88bb7176c2f5528d86724a32983c25723154c161f6840b20561a5c7f69033044e155435c52b187da) (ReplayFast.packedGroup 6 0x18620880610171143e0e48d76838b0b5479e415381420712030c15301fa10442878061042a1b5438bc51b2535143e2c581dda536085436a406180ce0184035840d0142054c07e8411042a084410486d5035a4754963929b0be616141c08c8b12aa077218cc3370f49054e10a815283bf36ec5f78f0a838f0a042288447200d054e20880b90822077c07e86d50a363b5420680af0b2e34648378153033e069c2c98685038e157c10491d50a1e0c648b393332259143e6dd8951066e3dcc0238f771eea11643aa84f30e2e143a76ac4111daa02e2803c63f07493b5676a841120de077c12380a1015e3f5c20680fd0daa146c20e841b07ea2054647921719fa3a426b5cd6b1e8a0af47b14ed58822077c07e86d50a36071c19a859d1fca0cd4123821109da1274357869f03ca0582727c0c902bd37366b58ded1b2b0aec6fb4d6b85920b5479b4bcf979e26ba0efc21503bd33ce19b89b2998312343874c8f86ca432262dc53b0131077e10881de86470cdc4d84319a666493c8b341df86460c5c2c58319066a03f42088c5b0cfa092480380b900d602bc20e820908360fd440a839d07420f341b1863f0d3e110c0ef928698b7104436a432388220c8c5f882490cfa071c2088c5b0b3a140c2888c5d002a02e4206806b00c2019c0578d191a0a078400f933498b74c6c7fb932297e3104407e86d497df0cdc4a84bdf98ba16725e7c9971f4626ca5d8c337135d2ebe2388296901b317c20c83f315f9071e10881c7250a2032535c01d268527864f083af076a28fa4f0ca45074e293a406c343038e0bc44068343038e135414c82ea916327841d783b51161278646283a711c9205640a83af076a2f3a40acbf1074e2f7a406c1c706860bc420880fd038e0d0c3578585099a20540a6880c902b1abc0f1840d1f6a203636a800d001e1df612492070d3d1abe1e5932c838f08540e3448194d629ec6368a70864735ac0d641c7838e1634154827d01fa104405c86d520de0284057806b035a054c1248fd704924d0c0b28149240d071e191831f068610440e384df05e6167423b8503002a120414c45b19d063b0c08d8dda838f0a9c191831f068603f420886d5049216c42ce85030a361a443458015038e33040f345b1868616149998f0b06f30c2478d41c7838e0de2240c2a70686002c26f86c905e611dc1f78481045e091c76a83e68903002c36483ef06f2007433581e68827145c14c4379847a072491c424f852a003422a40fd842216c435f86c301fa0de4357858d0b2615241a5840b034606a42098c5b065e0f3c1ee832d05f23464104837d06fe16e42fa85e3052a00348b98455094e1aec1278dcd0efa0fdc05584810d0e2ec41dc8bee89030eb41d78bae8827102c19783cf07ba0be4196918f24ca0a9c05989e10902102c68c837f0bc611542dc8209211a1aec12784130d0e23ac1d789208d5f03f41bc9248882736ec3eb8815264220321bcc0fd00de03f41a585490d861afc1bc84130b3a0174679805b009e140c3b8868926224c5a356c439245d104e1bc854901fa0d2c02e8cf300b6102c2d886bf0d86164c357832907ba0f3c35684ed24a6093c727804f191e0dfc2dc933f082602b43bec687262d1abe24e90fd09da17d41c0437981fa0d2c1bc82f1099a16c42a480fd0696102c1bc83290d5a1afc1e783dd1f6a016c0278d190d860dfc2dc85e308aa0e7420582090c861aec127910e86f30aa407e805700b2102c2a4834b1a3216c433f877d05e60a241458d950a06163400a83790d7e1abc293844f1b23417c00d46af848e461c2c68503002a19fc0628d91236a08c4357903683bb43c480881dd232136562a4834b00de16721bcc37906ee1c023bec5b101fa161436186bf09aa15241a5805b009e102c68c90fd0702178c2dc82a9081608243be86bb0466093c6ca8455221f488c99d40fd882203f405c4e4f9d3e0df26bbc5e3206d348e118903699e700dc72749e199160df23b9d2150a4d1ab61e783dd0bea11c41bd41e38012001c03640fd8e7e03f42cb85910b1616c4361854919de319c033915f062e0d0c20586a10abe078c74f81d3230a25543b941e38a9233bc633826f081619fc050838104124cdc0ef81e3048a461494881611a0903f639f854908161b0c35f85b10d5a03f419483dd1f6a2784033806b1c9e35dc74f8d23048e3ffc11c81e70b720e74887919b066e41349858cf2a3371a1c54b510f9b76443c1d683b91389443e34389b09a4706b469184770b3935de19483cf07ba0df2691c1ad23e503f62a489e100ce01ac727840b1a3233bc13780a10cfe129c6bb82b30c5e4cdc6918379221e03f4986510f801a0a3c22a910f0a264d0a887c1ad0b3a3b14281868912b543c678c8ddb1d063b0c7858f1d004e466a691d05f01420e040f18fd7003e02c24f0c40b04de494c27685f5254d1ab635685b09143091c69146ad8816152468c8cef0d86082435682f3263e0a2c229930c8d5b1b0c2a4840b099a1df419486ad07ba0f3c2f1837e8efb0a9c87e908d07011dc69888f191d863c2c6ed82db13c116c6108854908161dc41a585b1065e0be417d90f1034606a40a88593247e0cb43be83e507ba1afc361820918b6102c4504dcd8d0e17ec4fe48a19b9a443c98e83f70836228456ec3b9076a2b72450c337238e2f0a446c8a10772))))) (q (q (q (ReplayFast.packedGroup 6 0x325622e86810cfa079423e85ff26060da432490dd1fc2454a121d2b3026a046434183e30d02090c1ec83d10cfa031413d847f261632548228cf50aea33c40f293030cd633ea64ac02719b244bc64a8ce0a23f447c66c530b8ec642640138044a5e7079498152b3827204d4672415982b2149a927c6091b4548fe2138d42a13b427482e46638cc6311291ec5911889488e341868104fa4aca12ec58f04b9466e3b1909924450976341867d04b9459e2519167233548e6341867d0abe158461a825d82b20972917c3151871488e16a8044a3ef0b4c6ab51f3a3e630b469482bd1a0d47ce8f98c1f058e33fa8f9c2b905a6308a8eaccdd23830b5c670519b862a340a8c3cced0aca33728b3c6830d02031413d847f08a91b4621386d0a2c712242458cb2a2bf117422d8d168baf021c4d3446786da119c2eb515389161312896c65f20f102a60dd80a8a21f199c277510584920fac8e0502da05a1a1a87bc46321b9432623480d4a16742cc8648dfca1e33e6c70d82c71edd439e87390f11ece0b0c7be50f1858e0b647b050e79c16381415f8dfca0e341c47b08f3b05963d9a864cf3b05a63d9a859d0b31c160af47a550b385720b1c6f95071a0e23d2c15b8f7ca0e30a6c15f9070877f0e3c1df505d892e4172838cf4305723d8282fc48f0dbd0a9682082a4a0233fe40da500787663df27ffc3a718a93fc612b83f90d4d3dde1fb841a9e3b0f741e7837a9dab0ffc8c24e4f87aa10a271cc3371359388e641862d2205387e14283b31e9536561f48fc09b23485428f868321cd362e13686b4899f133c2ce4d878d924ac26c0c55508160ca26bbc3f3179f0ebc20c4153a47a054a2f2cbcf05aa0b2477441f7805207da039c66b00e5154e12585e482971974838406380c6052a0a6c553029908fe11f80150a0608b40b14d2f8c9a458a143c273050d34661458d908ee30cdc20e4543880a361a193cd6b209a07866f682cd1c0d071e711932f1d85012e0f085730822085407e86d50a9a084410491a10b02150c2a3857900960d2c68c804f00b60c94193929b05e2082410a82110ee235dc44681c70efa0f345f84d1983c216046974b8d9c72441417941e1842a0782448c691112a0e9c4484b8981ba007a348c3ad076622d2240c10d06510786025834b01fa07842c681a30352082420886d520de4a6c124806f01660cb474a827104fa0d9c2f885e109021014655917307ca3f5a240ccc1090220544f08fbb23660e445c683b51f462e22240ccc108310786104804b016603f420886d5090209c4124906f069608440f0840523ee323c9238d19055e0a9c03b8057063e254c7eb801b0d22167487e84ed08e6007a348c69125e648220f0c04b016603f40f08d2f009e35de6608419102a495c4f04d2fa492012a240c34b00ba08448e941e18096104407e86d504920d2c94d85f30e2e0fb41c085030b0a14441bf810d002a0f541ae836122b6470c02c80571a0a40440f38211041208c48ea81e1090133de6ec811b1d8133061fa83f707e6294a65ecc830659325e1ec83e3065d2fc6202839c97df0f54987441389561152109ca51074e291a0a7c12102363b42025c04b203101860a785008097084c2c08061048e15cc0258412979f3bbc15e8efe92ab1c148598c968427085410948b194d60a4a395c45502921caa406cd6b0aff37b46ca8e068427018420880fd0daa146c02582130b2e091c209d17922a5084e030840d082203f436a804b065e146c1e7836703ca091c8a982331ffd077e6ee8dd50576375a030c21500c1054621c82b280c3012c206806117e24a6c2f9858b0ae60cbc086c3dd079e0dfa030c04b081a01842b9841318ba162c19782f9065a16342c2855f021a1b24335821304161994293910308f2077c7628bef1e223c547f88dd91e263304775410d809601842b984130b160cb42c6858518ce04341088150882715cc206858b065e0be470f858524ca0bcc23b85270d160924209876b001a32f4904436784921a7a0eec3f52365054e87491da821b43a4750406198ce360410a82110822012c07e86d500c2150c2a3857f0af2319c0868151041246820a8d31b02a10436208906f04921034050915305e20bcc118831d054e322c0f3868d0bc243dc1f3801906cd018610a821118ce012c07e8153066a0d0c2c884110daa0924837840d0142043406386f9231e0ccc1ee83cf05f20bec1cd869f21ee01840ee8331102907769928bce821b07742f881e505223b1498c810c83bb0924206869f079e0ccc8a9823103ce322c999810c82a7104407e86d5049241bc025840d01420cbc196859d079e0be424e869f21ee079484b80c7054e22c42d8880882a33c2c6ed8f191d86047c5f7410d83263c746ed8eed1e32388c76182d502e2047c53e4061821a05440a9404b882203f4030857303ba012a057c0c51c9d012e20880b9042a02bc050804b048e018419385810a86151c192857f0af215cc07e84110daa41bc67b8fd705e243dc6c5876b0472104436a8247064e0c9434f8d8b079a0374040839d1d22459c99387a4809701842b980fd0822077420880b9042a012a0f0cec503c2339460d811f1959012e05780a100c2012c2c08547064a15fc2bc80fd08221b54837824902a6078469791010c7e04f41d082f1101a3b1440a8bef06611d561ec83e30651) (ReplayFast.packedGroup 6 0x207c40e85970ce115ee18b8c62877f3fac0b3845923e619241df92b32516346c6cd827321ee16f43ac4301a3e6306c1808cad023e3252282c16708b247cc25f86492566059c8f983bf0a0a19446b284a91976328c61645059876366c65184a919950efe32786d084bb059c007830b19fd087618b8c4882cf003c0b38d3104ba33620b3d3030af60c5410e825d1a1e360c24283bf1a1e47cc6ad845d1b0a198c324816688bb42bc7f0903e877f097409a8c3523e61a0c34080c5023e330c25591030eb607a41008c791b0a00446ad83911a5d0876674821d0b1633ea180c135048208dc800918e805f00bc2ff8d4a805f003c69293031a8e05fc6a7802f1a0647cc09a8673077e32dc881803b03d208046a883011a9a41ec66e4301890e169c22e85610e0a18043b0875f0d463fac3bd861f060242b486e43bf801e34940bf8d4f1a064c0c6a3802f08ba47cc1b98feb0ec214148a9402f8ca2350a007c00f005e0efc2ff830b1a9517fe0ac8cdc8a0b047c61343bf860e00ba10ec6830cfa4b6a017c00f05361a0c33e802f1a1611cc10e83bf1a1d087600785fe805f003c681821d23e612242828c51005e1d143b18cd502b2343c8a08649261e346c2548c1f023e32c20acc6830cfa11e40ac4505843a003c14d8135183e047c6588f950ea900be017912a843b003c28286830cfa1ac468784790a3e08742b98d208d63003c28285ff8612340a282c30b001e47cc341867d060e352c23c851f0abe14146a38489214a0dbc6a145058b0a354a1dfc51f0ae21d5210ec29b0ea907de26f8d2a801f003c0bfc47d0d0219f410e400f8a0a12240bf8bcd23e6457c007912f0bfe1312007cbcd07be0f441bd850502fe003c14d91f3026a07dc1df836d187514160078d0b02fe2f3414d91f3026a49fc1b783bf85de2a320bfc6810cfa1414358800f02fe342c6188bcd23e635d41b68c8d0e721d3c1df8c748d63003c0bf8bcd23e619243318d750c9a1ac46bc417f979a0a6c34083d90cfe0f7c0bf86490ca2193c3318c3b1b36047c7db8cca8cc711f4770417f89122f348f9817f183e047c6588cd50b0609746898d0f0e0a17fe3af904121f231ba0bfc6810cfa05fc282c47d043b079493f85fe82ff2f34244821d0a060974331867d0cfe33c4387855f193e05fc67d421d979a0f7c1e8837b001e0a6c177848904ea47cc10e8cf119d219f41b68ba511162e9c60d845d0e1e323467d85050e6a199436f85a719e908765e68489043a361439b8c34843b2f341ef83d106f6003c14d82ef09121d044aa821d187525568f9867d06da2e9c286836d0e1e25523a0cbcd07be0f441bd800f05360bbc8f985830e8230e461d923906da25569858ba28e830f7c1e8837b091247cc3a089551b251d0624491f30e1e0db42af8561174a060c6cc86650e81160e2c1818289531a0433f84a9040218fa358cd0b06e61cd48208d0709521ac465f4d078d0219fc31e863f070e080482e8cbe979b2f3467085971ad12f366b48b9f8cfa19fc21386d68da319243258d6283071a0c33f81830949198e5e68c348af735b412e8ce4843b047c665400f8af611cc33186d1001e3b841ef83d106f60f6414d8603073633546708b9f19e1003e1ec829b07be180c1cd8473026a1a0c34080c509a21154007821d0bda3354670838d06de22d2368c6630da2199c67a46d188e6198c341868107b219fc0628cf5093618f490b84548cc711cc09a825d0b2a363c274849b1dc2198c1ef83d106f60f6414d839b1b0a343c6ad8b9f0021198e2398ee10cc6097409a8595208613a424d8741090649a413a84f30da2345c6838cb11a36118405f829f0b4e4662368c5950cfa19fc36886d31ad11b462398595026a13a424186d10e6f1cdc64646d18cfa19fc3688d9e9dc31a0433e927f0bed1d068f98d131abe360c6cb8463053e1d047f590d49b1f15ec23981350d061a0406284d108aa003c10a821c952734846b490af1b3d15ee8f9857b152609742ca867d136226b42868c711b1d2a4e09a8ee109de19bc67d4a7d95322a4c2998a7c9dc3164467d457b80e215ea331c663179b097460d46638cc630d22bdc3d9053604d4239857b24a9198e239829b026a0f641e883df183e118c91e8ee11876198c274849b06f630b41cd8c3f173f0db4326838d1799198e5cf8663187d2e7e61d8c1f08e60a6c8f986830d020f641e883df018a180c1bd8c2d07360db41c68b9f116a134422a4ee1983e11cc8f986810cfa49fc61685f70c92197c61f838d1dc147ce15a91f71d3e47ca2bdc4990af541268248c2705923492986c58709d54bce979930d1a520adc6a1530d85960ae469252f399fe340c15f8d06a3ef4bcc8fb9303056a4c3474f8d0aa61b47dc15a82dd2619358e9598d62a61f192432592b31a2d4c3674f8d06a5e747dc15a8e9f183d47de97991f6a617165c6224105817e169c0f684370e520412956d2ad086d47de8fb9303818a11cc91151f7a3ee30c2979c2d505a230b2630c31718c1104e341868104fa104a09ac12d0269090e340867f095218f209ac135195a090c09a8c1aa5171a0433f928aa5671a0433e92f2a337309c16b8c2ca07f194481f512f9a2e1944683504588ba0b5486e4243a56604d412182dd19c1090e08c81352566090c64ac48b004e335422e8c9519e2466c262865119c1)) (q (ReplayFast.packedGroup 6 0x1b4427288e1083e245c2c588c3074e0fcc024889d04fa09ec448841689cb32442c586d109ca218c45a44e59922162c02486d109ca1eaa431c3f3117913966488c950da22a34272827b010e218c1b8836f0bd23d5a300c60108392a361d384e5992a13942c18f1f202209f413d8a8c9923107c3688c90992b107c36886bd192323bc63cc3f318ed31d635e818a98df22743f18c6386763dda630c33b1c7130ee07e90c48b07107c61d85828f9b1afc90d45838b061f32628c24b1fd930ee35f84111842160c05c4c1f8142307a492c41f124930b613781968b070d2c13e827f0816160a60fc67f24e52f3613e828112112e9e125851b0d312a4e1259134951b01d41754955837618440f9490988120e7244cc38111f617e2351c0490d46226247dc27b0502236e1f6837c919f0c2c7a148c989be168a45ec0490f5609f413d841b11230cd417546b187e20fd41fb83f30d611eae44a889118a90efe1df88cf076a24941d388ef0da224bc2f6c3f52366180c3d543bf84f60efc2f68924877f09f413d83af077e23ba445c27d04f60d44175457b8af60d04331486b87d6100c36084288af701242bd481d80ea254a3e0c3ff07391d1633784ec8e6f0fac282c3ff08510126282827b04fa01242bf8737087e09ec13e80490afe111c15a84e70cde42ca39bc591216515fe6b582c705ba0b4c79c40498a0a01243a285910e6e15fa3a2c27b04fa42ca3a0c40707cd1cde13e827b0e6e1a4615c82c51bdd162e2f3886a8a0b14142c5457f84fa09ec2bf4049856a111c13e827b009220746e687c11c0d01263a08049089a111c21f827d08a21d141c3888b05720eb434888fb10d6147c484850d1bf5222e15a858b00920d4c03a8dda90d709ec14092fc8e8b1d043a2886b050a22d2435c81d04f609f46e68e07087e111c15a84e704fa0a04202886a8e8b10fc22382b5103a09ec13e8dcd1c0e139c226828106f60f2c1f6851f1c121d14435c6670735207621f8447056a09f43a082b905a237e4273821709d51a4634888db075222f23e0c1b121651eae13e828122dd1d16470850d11dd1d0613d8dd5056a10fc223827b1bda09f46f482c51bde04ec27546d188161b4239bcde90c3f0b446fc458b84fa09ec2c58ded1bee0adc6ff458b84fa09ec3d5827d04f63cf415e8f5a8a7b09f413d8736883f162c0ef80498a7a09f413d861f083e012419a84270e8a0ae469d461f8a7a09f413d92f3066a109c3a082b91a7d107e13e827f04f60a0430f90710846107c1f3453d84fa09fc13d82810a7a0cd4838842508424bcc02483e683bf077c3e0858b0a0b141413e827b1039207e0f4863e8f831f042c5881f056e0b3c13e8df6903f1f040ef858b04fa3d6c15e8dfe8f8309ec0ef8f3d04fa09ec79b858b05861f0240ec7fd1bd20afc6f547fd85960ae46fa47c184f637b23d5c2cf05863cda282c2d30a09077e13d81df0f56338c45e47b9848e035c8c18fcc8f6708442fc47ab8f66077c3d5827b19c51ece19a858b083a106c1dc83ad07e20fdc1fa80b30d621ff23d2c0c1018608920efc3350b16077c3adc3b30839077e043858b089a111c21f84510f7221ac03a81df069623ea0efc685089a111c21f84510abe147c0ef8705106d077e21f8447056a09f413d84eb03bd1d166a084271acd1d0691f8d688e6f137c1774705834a035c0b046d184fa0a0492146b184fa0a0435844e584fa09ec27282ee8d631fbc92188068b1709ec358858b04fa0baa358c58b068a162c66283430f8114f63588427084614f2358c27b1e86340c680861e8d4709f413d87b9068a0baa339c27d04fe103402d832a8c03180420c466384fa09ec175461f884210947e5460187e60fdc1f8833504fa09fc3f7832b00b61eca2ffcfff076a23a22f2c8b5075e23222c5c7a50af622648e3841b07ee02cc3f145838a920ca22bdc0b70f4914f613d8d1d1a42107c7e5450584fa09ec16c82c71e69120e33685f883fb07f464840e78872039a021c02305b6010a23fc12f0dc1118e22f84c2877f0d74940918483bf17940ef43738cba11d4345907884bb09745548bf309762eda12ec25d154e12dc548425d897212f45da421d894e1d720fcc62b073504d61c78c80801f04d40fc800f03ca45ea0fcc00f08fe0f441ef837f03f1060666c8cf5071a33820bfc39d0c81059e26682a905e105661828cd4801f0564184800e82b3003c0ac83071a1d0566007830702b23352017c181192d003e10e802f02ce003c8f9813504ba33fc696827308c611cc0bf8d3706e61cd41df8d3f0b22117633784e8877f120c24c849b093e34d469c8cb309e6169c05f86de84bb09740179303043a35fc180c597173d09769818ce5043b003c10e825d19fe459c689425d843a00bc12e922f001e308a12ec21d005e003c12e8d35001e33642c18cb322c6047c00791f302fe34dc22e8d2884bb0874017813502fe0c546c9825d0abe2e7c6cc425d8602331c245825c8603440c1008d97090e09763878d5e843b00bc12e848502ce158427991f30a0a1d843af8feb0eae1da4180817f077e087460f837318750efe09a853d231d08760bf8feb23e6087433d8cb106e6332a10ec16702fe121427991f3026a318410e80bf023e009c08181e9077e3fac242856109e616e42bd928b0cca2a4a2bdc5b908b212bc2bd85a70eb2) (q (ReplayFast.packedGroup 6 0x8be1828ce908ea33c43878ce0825f00ec64183d907be1b841cf402f825e00ba0acc159025e00bc8248d4718620b0c696402f805e463a0acd1d519c904d602480210d061a043378135018e127c099845509de05f4238859102b104d6010866f0cfa19fc117829d026a127433782ed21fa13bc0be81598b2633740ac8ce885db19bc1764115822a04c2176c13b023233846568cdd19da306c24882d9202e313401c903b004e0f641ef839f05da07a48f88044854b003c6568c890236306a117c0210cde19f433f822f053b15e4369422f80420f641f18329026b16445cf4021845e34fc09a8d7f004235a40078ca9053a348423582b921aa1cd48208c45001e32a408d829f19a2368c33384a8853b01241178d3f026a35fc010811908e2434c6d1800f19521a0c34083d907be35a41cd838d053a224c22a849f082e3342010c021053b08bc69f8d69058e3112121c3b117d108f61528712804304d46bf822f1a7e19fc14e838707260084668813304862a649278a94804304d46bf823d00410e4e3338da3071a35a2010c049026a35fc0108d9909320a741c3822f1a7e003c65486830d0219f433f880f152e2a6484b84551b3e115c2388d2107261c8481c81e90c32191c6d14021826a35fc1178d3f0a560efc67d83d100410efe09a823d1afd0a7611783bf05390f460b483e307b219fc53e859506510e4e7f5871d21ba174c069429d826a35fc547823d827633ea09ac22f1a7e003c654845f1ad20b1409a8da3071a193c14e800f047a32a209ac00f195208f41178d3f1ad20b1433f8393095233441e8864103d204d484e43d1845e0efe1ec83df07390e4e1628489001e32a422f86490cc213146cf824f8ec21c74218422f801e32a4127822f1afe08f60908c44845f093c08c83931b46003c654849d212e367c0ec822f1a4235a42d384690c9a119c3bc86ef01a908be024800f1952367c0ec823d045e079c341868107a20f7c23884551ad20dfc1b8885c849f35a41c98da307b208dc11e83df049e3484640839f0722320c668820703da2dfc1698c44849f0e4c12784ab093a368c6bf8cd119020e440f68e80849f0e4c6d1800f19520f641ef824f1afe117c1df921d0ebe1d5c640839f213e320c66843bf849e35fc16e8c44849f01243418681049d0e4e340867f094e32041c98d7f0cce12a4176863d19a20e1c01883bf083e083487e441f83d235a40078ca91a4211ac1434417823631121dfc049072635fc6b484a70d061a0462282d31a42093e238824e872731146408d69001e32a4090802505ba0114378875707261924254928b19a207a495f43939ad232040078ca905ba0484012804521321d8c22f915319a200ec23f8cfa85db1a0433f923a850310e431e427f809211e480e427d93be021c4f141f783ee0c241858f3c83ef3dd41838f4683bf0d14179404983ee077c02487ef04fa15ec62a86a2809315ec3519311009e09fc024427d8af61a8c024841703ee179420f857b0d46012420b843f11f60efa0fbc04904fa0a04203839c80930e4c29e81df03ee01243f141f783ee48dc29e8583112a15ec35182ed11d20ee40ef84e50831160e0fb86090a7a0bb402488a48a7b077c2bd8663068a02e2176c04903ee15ec35181df09ca09f40ee860305da3eec1d0853d112a0e4420c453d8af61a8c20f827d03ee077430182ed1f760e840ef84e50a7a160c2c588bc8b0715ec13e86d711de0e441ca8f6685db0bb41c9c57b0d4617b40fb42ed8af61a8c0ef841f1006162c3f481f70fde0e9c62f427b87260f220fbc6b103be201c2bd86a304fa09ec17583351eed077e176841f03ee160c20881df0c02317c49741f783ee107c3008bcd11dd07de024841f075e0fcc3008925115231dc48b81f7066a106a300c583014219f41f692788b0702d43518583179a1eac45e458384fa0a04207839d016a1a8c20b85e50c0106560a2819d0329077e35181df0b063a8c60f841711170fb436d433388061aca13fc1df04fa09fc205833290c70fd464d47d59c4a4b94797467386a219ca228d19d0236048476f443f887e114413d88988f570fd41f988f28da301740c9467389be16820fece0502363b4a0c4c18903f90c6667b804683bf077c176c57b0d45077e17683310da20c6433981df05da14ac19b91cf0fc5077e18c888b03bd0c6618c86d10cc50bb60ef86d105da15e42c0858304fa09ec3d582e911591eae13e827b066e3c3477582bb1df50bb60ef858304f61eac19b87d5115a0bb42b8857d1e5a0c1477c47ab8836077c2c1827d05020fc41f9839d11e51b460ef85830bfe0d0c358c049115917fe19a8330889b37cc6fe82bb1c21111e8fd91f8881b09248df41df889a111c024857b0d46103419a81df0aba17fc1a28331115917fe2bd8ff483bf15ec35184170bfe1b6c206804903be0c6c1a286b083bf077c45446b18d46105c05c826f21d230f480493088bff15ec3518417081a0cd418d86b10172307c13783ed201210742f2c5ff0bc91ac6206857b0d4601241a280b318dd13961fa83f7100d10362bd86a3009209f4140840d17e2198c4528d77112910362bd86a3009214ac226844704fa09ec20b855d081a139448e88ad05d212bc19d856c89cb473c2bd86a30d62105c95e8806881b09f413f840d00d60caa176c27d04f60d1417644178b06) (ReplayFast.packedGroup 6 0x230c1d0485990b22386059879690b3085c106821111d221643e187f9016e23ec47f485991c223bc47480b9122e1f6c433885907ee02ac04a88f3123a217248bc8e9122e21ec0438d7711e621d248bc9170fe6021c3f283ed06fe0d746bb87ea922f255448b491d876a106248bc08711e622e447dc3f7015a106c027833500ed23ce1f6837f06ba20b2477c0b70f361e7c3c88955010e1ebc6ca87a691d3095412887de91c320947e7883e91a319fc1378fd6912718fc449886a9187101c31f48bd8a561f5245ac8730b9e2342454c8a9124221c42e788ca915322a442e85c710dd22b67458ec70236378a454c5c90ba62312452c86d121a172448948a18f861f242e4879a913302dc3cd8899041e1e7c04387a7253e1ebc44ec3ff113921de2008876913b0fa41ae8fc10cc20e7a44cc0b50f2122562a48c4e9127110400682e1052922462008c0e90ef1b3c607481f862a0e82408c3e90851201e227844102164ac412585229007031c0628ec48ffb179c7e047ef880e4b523f4c6250c42086c6c347e38a221f8c35c83cb07ae3fb411585008fc7089c1198fed079e14023d5c2cd203d1dfe31a86808efb152c35d47618be63f023aac9cd13a2182c4ce473592d614344b74327852a15fc19387fd0e571a446f4471b8cea0f22387c34522311bbe2378ff28d630d941cf46a38c6a18bc0bf469d88020e841cf8315079a10a213fc6270bb216cc340418f828a06540ce818f1faa09fc0ae4681880e1aca331c3eb0cbb0d0489246478bce3652314cfc90d0d18061a0886a8bdb1b042f2c2490d35176e20183eb0d6e156435c45b38aaa153c0bf40d18236009c06881028b17126c2d9817e87a71a6c1e583d30d6e3f5c11b4583a11e421a2bdcc330cce349a2bac24b25c2154c7f6851502fd15662508fed09f206022a8c62918d114f627c84a302fd00fe011803e89cb042c6c38229044e409c35a8545043513161ff8710895716b432e86428953102c17c854f065d1296236930c88ff19bc2c884ee88cf11ec34f404980923462231c0491141117e024872a88ab01243be443f80921562216c0492609107e02485da882f012496b441380924b321f1c04925d90f7e024855087b3012493643d1809245ca1dfc04919690e4e024887681630124058432b809249ba180c0491d21017e024805e85db01246b942cd8092339a14ec049236d093e0248d5c846f01243bf422f809246d210dc049241108160249206831b01248ca4187809241820c1c04920650606024869c82ff012422a401b8092006a0acc27520bd055e09c933c826b009403d8c5b214104c620386270d6504be0d18192822b0f6433f83df251605fa021c65d0a5241dc1be402f942a021c5184021808604d4010802f06023392076c029058e44fa039c0270261010e0178135004204540768cad183604bc0398043024233d41ec83df19c20b7490e875f20820a7c66c839f190504be33284a881db01cc05e8043001e19fc076848b023a306c09e81570c9219ac3328cf119ea33842d382dd10222a6426287610ebe1d643ab812f0e3614d46764157884e41ba097c315223d04560108301005d01ce00783011911010e007867f008500be010800f0cfe055c017804388be116408a8c8900e63272017c159004200bc09a8043025e055c0c18187004e426c245867d0cfe130c0c09152830f060c0078c85196e331c2b2848508c6464c3b04183801e047c0908c848303157c32486d282b3055c0978021026a00bc021800f184e305461c8c110aca117c08e842d184605640188c0c82b3003c608811d0916118c3af8757020607a40ac8c3f213e30320acc6652515055e09a8c31026a3394010802f008635c40078c99197e046c097901718ae01bc33e867f02ae1b4c10b895082af04d46728d47004216341848d6c825f04d409740438086339466e91c1008633940078c89195a0474340815702b2060c66c8187213a0e1c3c28180830f010c672815702b21a0433f81e91fb233d43278ce08307003c6448cad023a122c34182410d0208dc33f83250946063c626855d005a157c2318ce10ebe193c3ab8cf5103e040a0acc15719ca003c6448cad023a04f454a415799ca003c644845f195a047424586490cd613141278cf0808719f433f85810da6192433586650086061c10b90fe822b003c22f845b1941010e1f183d90656003c341867f094615740b4812f022a010c61f8c1118123054243845f005a04740ab404382b2117c09081830ebe010c3ab871b196d060e8a984c5090e3332021c75f0ec61d5c84c871b008631220acc00f190a3284652811f0e3641442ba4115801e326465f8d7918ae12540168c3102360452097c12f1a8e355c16c8c30825f466c16d82dd1a8500be09a8021005e04bc2c08182825f339402481590d021a0c82d8457025e3e541069100825f337467083e307b231340c6812f0655063616b81191836010c84c87630856487432484a919e905660248cdd0d021a0c82d83e307b219fc2af8567094a33a40c6821b08ee0cac6268cf119aa0b340978c1b0232010c67082050de500be09a8159005e461c6724159826a0564017c02f0ea905663aa800f191202f46768ce5090a117c66e8159018e19f4209812f0232118c60d87610e3a08bc0698cd508f611dc6788ce90b3a13cc5df889b2585)))) (q (q (ReplayFast.packedGroup 6 0x6d2135c67f04d23f5a0ebc0c7018a46746e98da70afa05c470c40898f5e1e5c0d380f70c2602e43f582470f921f6c30980b904de031c06286750f321e543da82530d0e1a24950826b03ae020c3618197044a39ec27a80888f5f1f4407b87c90c261ed43d0c3f50f3f471c20d479b87d20d34214479181ee184c05c45d184da1742135c7c911421a1a07bc26b0f361f0c07b826704de02d43cf87d11f461ed207bc0f70232219c3cd87910f862e7c135879b01721f0c1f582270d8221ac7f683350a06163c3de865d0ade12dc3d0479b842e03da135c0f7042e09ac06480cb0f3648947fa886d03651e6e3e180f7023219f4224844108a60fac4098fd701420f841ed8791041a084443388ef0f3625542fe87af06fa429c44991849027092c3cb426b81ee069c3cb40f781ee204c3e187950cfa112422080c7018a06dc0da84e904961db47eb826b04ca09b43c8879f173f46a43e840f78192032c40980f7036e06d491280b904d621b2409c8130f2d2a5e5cf81a3152d2e7e10b854d080a2e7c02e8a96973f064c5bfd2ab2206461254cc35d080a07e615781f8952f319c05c887787d221da547d1a123b61aca546c07b00561b72263c02b098d1bae34586ea94fb072c8ec471980f61c624a8c4991f6124be1f685e70d92361c28b85110d3619c411484cb206e05fa492c19f1fa92486237846d0d2d245e20183e909da13a41a68c0a91e70b4c74d48e984ae0fd4354418f849619f41328145047e40540c748e5880e4b2a470c62d25511fa635e87e909cb179c272425984b2408a3fcc3d70ff11a461638690890711bc241410784ca041a282c3e90a09235e1f4865c8fc71afc3f1458b8196162a3fec3ed0ff91ac620486b08efb09b43be48d187d2432a465c46f225923160ec90c8848308cc12045518d8a154245cc00f191103e605f80f8916319f487748a984b23422452c405258d0f4620283d091333174458445f877e117a440c46d1fc9041e0d08106882709a4209432b849649da176c2690655090612082ec90eb101c35186b690e31af408545db8d82176a057c24b015d21b633e92de90cf1e54106879e90bf49441ee908690bb12540f6846901a11176224844108b9215e301825a815f146c05748258a564772409c0c9018a092c28d81648ff30f7418e839a8f1b031c06292748f131afc862470986ba47fa2c1c2a70b051b9e1f588908c7b095c12988568ba3100c35c45bb896e196207bd105113103ce335869e8177089c06480c501760592078c81b0fae318c40b40bb816606740d280bb04d203c405b86d881e306940ce80b3041e02ee227844104e2147c34586bd0ff20862044c0bb0f12022437381430dd203dc078868501761a2434385b908c2174421b87db0b761fe441d40f18d0a02ec10a86870ba21f6a044c789017603c407980050dda1c2404445d18ba2170c21b45c18c7a081a044c0bb0d121a1c23084370b861704044478984f219d413b878d07e60f223c3c8e90cea1a1c34485d10b864a8404181d7044a13d410b87870f120d748c08e308f0f031c05d80c50cce19947568e3d1d6a39ec6e280310f0d1e2606380c5102619bc75d8e3d0f1239ea409c8e9018e03144098ea71c6a38ec6d4811f0fad204e06380bb018a204c7398e711cf236d42438391004a1e348dc48138176031401887891d563acc6e18787823e0b743c390288f1300c405d849503da1e248dc47db90e2031466288250f3621b40d492d081eb229443380f51102232a07ac0f510ba1b943ed868706e240b462f83f310e6217c3f2c26f0f4f189c804878ba4b633ba372c3f7205903d604380f50f161b9410788748dcb021c3f282550cea031c06281bb1d4e1a2404592a10dca39ea3c5c08701661e9a372c78b01761f9412a83f71d4e02b4112803102d64a8a07ac0870f1619d406380bb018a19bc10b820f102621d412881bb0d121a1c11284610b8613d4950808301ea4b8c90881231ce6009424391b881eb03bc07a86e490cf184c41fc867010e22e23f9c5b91b29185e8eb84288c27184c30b88a9107e36542dc86870fe520fe30b80b711a11fce41f82470fe522a622084530bf23654452c8a9114a1a1c46548a58d0e2206043887090df21bc04388c48f1f02dc3ca46138c2e1e3c30988810d8e1124229900b23c24312440ccc51072331434385b9114a1fe606580c5224d1fce2278441019203143e4816502ba06a428f478f816e1f22309c6130c2f085444c461391021fcc46b88e507f224843c78257017602d43fc80ab0d121a1c0498461041248dc8e7886f0c2e184c27992ac91af1fcc12b88d7231623aa46bc7f3260e1a1c2e4820910bd1fce49589270192031442186891f9e140c3f988729103032c06288811256249c34385b90b9221cc0f382471085220606580c504ae22048c588eb0d0e3f3c2dc885f03ce091c416488191ca31b444048d18f921f0c82587a690b3100c8f247f3848e05923efc3a708311ece3d9821710751ece42c844108a619243ef87b28fd7028446847df841a23cc470879710b21124846821111d2031c06280b7027a12bc46b87f30fbe1fac1d786110cb1235e47d88d710f6184404a89551cbe0ebc43348f38c9223cc42c48ffa4ae4a4c8e748f38882031c0068453018a083410885fd027a0fb41ae837d0e5e230e2248453230a) (ReplayFast.packedGroup 6 0x3fb434b8227049211ec322906489070fd41fb8a4888c715241a581a908bf146c2cf445d9db207b47304199828a066222ac73321fe0cb2229c6c5066511260ec8448889f169c326915888931dd4069444788ea13ec044400d801a24ba220c00d0fd110fe0068874885b00343d5441f801a139220bc00d0a79104e00685b287c7003435143df801a15621edc00d0ae909fe006827e87b300342ed421d801a08721e8c00d244501260068048877f003422f4393801a1152180c00d087d0bb6006842c859b003420f42a5801a105a14ec00d082509c600683e284d700341ef4261801a0f62127c00d07a108de00683be845f00341c940b1801a02c210dc00d05d90816006830080bf003402f41d7801a0b320c6c00d0539060e00688b083030034127417f801a358207bc00d046d03d6006822e81cb003410d40cb801a0812064c00d0319031e006875c818b00340c140af801a0602044c00d02fd006e006801a802f00c4866400d802e031400680c90892022408c80f5015e05f47de87970892005c0448119015e02dc062800d01ea03240be8fbd1066005c07a8089023202bc025845c815f02240068802802f03d40448119018a031c0068ec508ba005c07a844901120314063800d1d8a0464337821902fa039405786d504d6058412640af81ea03dc06280c7001a022408c8ec508ba19bc10c844902fa1afc05788ad019620fc0eb81dd0c9a21ba0ebc8b5124d032e22480c708a6032c1f6837f0d3e0d7411385c0815f03d40448119018a031c0068ec508ba1afc05784490cde08640be80e5054a1a3c3468fd704ca098207bc089001a031c06285b081eb0224006878c8113003422980c5011209c407b821101ea120c7988e8f1ca63c7c0c2c3710e3103d6044821701ee09c400687b30892110406380af09ce0ad47648e531e3e379c018924101ea438478440f7801a02243d980c5030a092c07b81d70db609c42c2816084e3022400680c7018a04f20ebc2170111061600680c5019202240ae87b282571c5421840f7801a031406480890f66184c125815c81eb00340628de71d1e04ac77c40bb81fa3082044c08901661e52044c7d70f1e205c3ca8255001a23ea039ce7500e63b6c08d8e0c80e7048408e8dce803309242fe4013846a0f6c35c400d8112113c2208013017601d400c81a5001a148c0398309060e3d52006c00d08820a5405d829911ae004c0448019034a0612039c8cf1f090066044807501760064009844908820034039829509d6203c078d1f9088e3e0416a8e0480e7006405d808900ea004c40d80f100de031c15a8271102e0cec7698e291c0a01cc80b86f30e3a40d42b540f188820034062804706720c1c19d880f1d26205c46b829881771ed405d80190026022407881a501e903c605d80f10c261f42078c01301ed02ee04480f10d82004c00c80bb030b1f4405980f790720cec7bb87d881e3004c00c80bb011203c40d0880881e3004c00c80bb04e21b6410b81ae817702ec06480c50496059205dc089089e110406480cb0a3e148c05d819d034a21b4405881b014203c43eb86c123a2208207ac61301e101a603d84c68033022403a808900de004c00c81190112113c224844100d206bc27a80f5044e061474a80b70dae1b6433585230d3d03d608c8013011201a40d784f5016603dc42140698032022400981d7089211040648453019602ec43682710dae1b6c33f840b0cca118c0598069214e03d2138c0b7011101a60eb80c9019621b403488f7198a24120ebc119018e031422e876c80d3113c22080c9018a1b6c28f8165048e1f6c07a820f0f0e1ffc475929f1109006600c8119002602242248441018e03141a284eb08a10066009844f0882006428f8685011204640098449088200340eb84e909d6201c14c806900de19b406380c5056a19243e1863d04e237147498ebb1c7a009c88b463d9ba63b347738ee50b4e1e0a138c11b1be6369c70e8db3005a445a0ebc0c7018a114200cc019018a1e4406381d680d3110406280c700d211420ebc30903f9006606380c51dc63ae408d8e168027004c3d7879901120d2c063800d018a18f4228857d065a1cbc0eb87c88027004c00bc6cd0c25004e044858d06961e642c08e950b2603143d780c70eda456c64b87b5035206ac0d1800d0026006400b8dbb0fa209c402586bf0d920864130868f06fe2e3444642618882032422981ff0d3e17f49548823108620b4130883a84e31f4413886d501fa093413582188fa3113c224844108a620da138c6c3041e1f44138824d1fad1f4622784490882114c02588368f9303143c841d78112031c31e81a9034607f43e481d710451f2608d8ee3060a3b323e1c0c7018a1ef676c8ead0236382a3dac0b301111ebe04481ab035220223ccc06f01111e4602383091d7118f606380c50b1a1624228c451233a39ec08f8eb489eb031c064826d24c502263c88c67011103de06380c925761f62044c79909ea022407b863d1112212443f861310c621ea31ec79901121ebc07b86d70f6a18f40da813b0f7a1a2434385b90f86085c10889271f9e21ca3e1c3f503ba3e8c19886a90c06158c338890c8f7b2154495886312251ebe07b86128f3303dc309879701721fac1238089036a13d407b844908a6085c93086db0e7e30f41928643118603d227ac089041a)) (q (ReplayFast.packedGroup 6 0x6a446f47f586ea1f461d785fa8f6f0dd413c827724191ece28d88448bd70fb4062869684ff09fc2f584128f1f08544304511801a145c28886238c56188c044471986ba435a1bac4f506ea242c38c83fd106d1c6627a83750f1e242a1bac4f50e3222ec1ba88d9107e1fd494f887d010e0824434471989ea1c6448387b3120220b443847b389ea20dc27a837511b209543d98ccf10f91ece13484f50e32241c1f687b30b72102c41a824b0d3e0a9428e86bb039a104a3d9c7b309ea095412988170fe91ece27a8719120e0fb43db87d111f21ecc434880f041221f2407c4f506ea236466788368fa31afc98090c48f6713d438c890708161edc1f6837511b219fc3e8880f10fa18444aa86570fea0ec4050873f0702225c14587b2901f13d42ad884f06ea236441b825309ea0fec05588190722203c32d481989ea20623e8c4f508161f4413486bb0c06206632a880f8972083440c480384d218c435d47d189ea0dd446c887d0c2206ec0f988368f6f13d438c89070bde17cc43485df08261f443db88f88fa3102c27a837511b21c6448386bf255e1acc10d87f50c06203a3dbc4f50e32241c20585f310d217bc2ef841306ea23643db86bb0c06195c32a83b1095e12e444b88190fa2083443e47d189ea1c6448385ef0bbe104c20585f310d21edc35d864906ea236433f81e912aa190c3fa84a701421cfc17882ef0622406a3dbc4f506ea236413782690fea255443e437589ea1c64483867f080e200c41986bd0d7e240447c87d1204a1aec8ba884f0462089c119823510fa0dd445d83ed21b220d408685b90d1617cc0b28869019a47121bac4f504e609e404388690f6e21541ba85b903ce084406688190972217e077812490ab13d41db889710870d1442f47d189ea1c6448387d110aa17bc2f8884290ab1f4420984f50e32241c2ef85e1108722ec0438868906f20fc3fa47d19086153c29584f510061f4445d808710d2212441a84f50e32241c2aa8837011121261b18e148fa313d438c890710661afc47c86bd1202200c1f6869f0a060d7427a87d10ad1210e27a8719105a241a41fc4f501661eda419c803080e1adc3408231044e20cc27a8719120e1a6c1e685b70d3213d438c8907106a20ee28e8412906713d441988bb10061a0438c8907010e0984434483389ea200c20386b7046a089c3408719120e19fc1ae83ed0d363fb41f385ef0bbe105c88841838cfe1ae4009822703060f9c27d8fec900713d431c86270c5e1c644838803117620cc833854f07c6021c434926b106920ce27a880311761c644838833079e20d404388691072052428a85009073092c31a83e3019620de28e876781be1d9a419c4f50e32241c3138901100622ec31a860310660f8c27a808710d20e4c28e8834906713d438c89070fc623e40438869049220cc2dc869f0a2a20d2419c4f50caa12e41088818904715043f1480389ea1c6448383ed1046200c416c24b1069208e27a8719120e101c1f6835d0c6a20d41258821018a0f8c28e869e90430be428a876e902f319c427471989ea1edc05984f50d0a1fd441089010e320fec46c86870d1216e42e4850310d21edc40b8309106a487c60e834b235a06a443e8819233e213c0778ec0904313d43fa86850e320fec46c91e9102d206e32686868f87102c3e1481789ea23e4662890690270fe495e480f84b621f23c5c78b0e7d202e19b841a90130f7c1d048078fce0ecc3f048038d560f7a3f4c7e90fcd1ffe00d87f385622fc23f5c8ed075e248a3f4c3b50ff51f6e47883a711a51f663ec88e7076a22ca3ecc3af074e231a3ebc7ed074e1f9a3e8c4b7210e225a3e4c5450efd1f0e35b86bb0a921b6a3dac26f20111ece19087afa20e08123d5c0ef03e91e663608ff88f271fcc343478d87fe429a3c3c391246d180601083e689eb13d43c687870d8e18048f4834710d6141405b87988c031e1c30087918d8e100c2a4900b068e312c21486af094e479a3c3c0b50f0e02dc3c887928f331f143d4904b0f9505461498291000e05423cac29118ba11ec34b468d921e2304825891489eb13d405a80b70f2513d666284f50d1a1e54139827710d61b0419a90c105d91e5e11a822d07b113d63cb868d07f60ff41f8878707d61804010827304ea21ac36084f51a3a3cec1a487b1061e0c541cc86b28f2f1e5c300827304f209dc34686c109ea347c1e447978e2a19dc3c34601816e1802347c2a70c790a36281859880cb0a9c5f8924723560d8c1b2857900ca08dc14682048c03180405a87928c031a3c30087958f221e1a0c7c19d031d1e461fe878f8cee1c523c6c0b70f7d1d7688892508d1f1a3c346875d0e311e1e05b87d28f07189c843475d8eba1e0c3bac3710d0d1d761fd83f1016e1c243d8468f8d1a1dd4347834104ea1d741538f670f0e329c92386ab0cca24a23c3c27904ee0ff438d4775a0961dd43c1c0b70f511dd634786870b7236543aec0b70f611c6633a871584f209dc1e446fd854e3d9a351c4030d8a10a2347c3fb04f209dc38d868d816e1f2a322c26907b118f620491848c27102c8b845db8bb63d3c15e8f688bb70b541648f3a8b832f5c0438b768b6708049024039807240ea2bac3eb0d3d15669698b7317a6174c5fc4493806a0ae424990bd0df914f62c38fdc89eb0fac62e84e5256e0a42272c3eb18ba) (q (ReplayFast.packedGroup 6 0x48d2002c00300091ba600186ec8dbb000c36e46e380061cb236fc0030eb110de00184368bab000c36f43f180061ba213cc0030dc509d613486c7218908be2138f4a843f1b0c13c41b9881608ba034c069127e02d4034893f0baa09bc10f83f1078a02844e08275255e270c4b38c6712f2094c19d841d0d1a27141da89b507da0cac37e898b0372140c345830d05060e020dcc3ed04961a7c2dc85ef0bbe076c0dc81bb20aa0a744cd41db878e08946ac81da8dfb0f142f9929b0702140c7b5468d8d7a154c1174275938e1a3413a422f8d6e1884117468d93821754034893f232e1bf22eac21f00d224fc4e483f5016a270210fc21f138201a405a893e843f1754346821f0d92271448e89b507da106c19a89670496146c19b89a90d3e177c2f78167077d1bf64e28069127e09bc61d8fcf13151a363cf89c6843f087c2eacc771385087e10f89c712ce2a4c1f689b508360cd419b89a909ea021c4c544f5974e146c93585e1046e0efc2668598843f1e844e48069127e331461089c280d3087c03484f50d821afc4e08c63138513d64b3821f049601a486183eb231a3fb44e1850306ea2714946865d13510dd660983da843f271c13a89c7043e0fdc4e0896700d21b1c8628549068e402c1348279138a349c34386892096172428189b5131616648a7849b122d09e680585490c42304c07a83bf09a6166210fc9c7043e270413a806910b225e412f86c7015a013c44a4275998a270a10fc411218501a6001806912f227241fe82630f5a4a7492b86a900f601440b7821f03d7098c33b81eb044909ce7c18fc680d3272400181690f5a4a740349256843f42d4868405b84a2016a0b9c6bf1525016e07781728007016c1ba821f075e175402d8375043e0ee40018273016618f415387a284e70dd402d821f076a000c05987a8843f09cc10f405b84e6016c10fc00301661f1202dc3750dfa0fcc2ea8375083a0dd413a800304de1c247e7821f18761cfc02d879c843f0dd419b8709198a13d413a827904e6000c13787c30c5e1b6c346889b043e3a8a384c3750dfa0fcc27a827504f209cc001826f0f86180c476862f0c6a1964257841d066a09d41ba833b122a1f2c420854901ea06a42ce46fd88320dd213cc27904ea000c95780b30f7d09e61ba82778676107213ac0030f6e09d2139c7b704e6000c13ac0b30fa509ce001837504f209d413b82730dfa1c2435e8ea30e2a0fcc1e48d3d064a1cfa38ac0030d7a30b445980870f1d1c26001826f06ea23347ff87a711d91bf6001826f06ea09e413b867507920fcc3d385d5800602cc3d8427380060dd413c82770fde20b4139867507920fcc8cb8cc511bd09ce00180b30f95000e00187b706ea09e413b880504e61bf43f687d707e60ebc1d687fb079219d42ea88008dfb000c1ba87b7100a101c13986fd0ff61fa41dc87090fc11bf6001837504e61edc40282750c4e47a43fb8cc5100220b435e88070fce1a0460982a7010e0dc42a787dd01963dba139c00306ea203c3f68273100210d68e3841c886709a431c87c284e70dd420e80030f6e201413986bf08661fda139c00306ea107413983370fc109ce13a86fc843f09cc13a82a708260a2479d400386ea17ec1ba83f704f209dc38d8435043e000c1ba88cd076a0e9c1d9892311da229c31384070f960a9c1a2911922220bc49788329097f11c42094435843e000c1ba87150cea10d4476835d080e12fc49183b923fe229a25fc00311da1fbc10f44358e2a19d40018375070e1fac94f820f110d087e001837507ee1edc13c82770e3624b2001c3750bf6087c001835d07da10d425f840709fa485430d869b0bbe1de4340877f03051de61ef84170735186e2038227045a1ae4907843e89fb101c1ae83ed0cfa1a5c7f685ef044e08b421f84fd0d7112fe001843507da0dd41fb87b7097e1de47f644bf8f6e0dd43d98c77123510d6001821f0f6e10d425f87fd125112fe21a821f00060dd43db83b9240622aa21ac37507ee106c19a821f080e095400180ad009e429c355862f06ba0fb41bf85ef049d10ce19d8374800709541ba83f7043e13d40538003102e10cc20d8335017223ec0379294886710cc3db83751156223c35e83b5114510ce3db837507660ee446986bd118d000e1ba85fb06ea0fdc13c827707920dd41fb8003083510be23d8290800709d469e821f06ea000c21788c707660a9c451442f84ea34f41ba83b9076a0a9c447400384ea34f43db8375085e19241c387b7086a000c21986271b42186c3c086fb18860b64020442f91a60ecc15388aa843f205c1ba821f0e2a1fd47bb83750fb21e2435e8c4300060b6402090990ec60cec13a8d3d04e6347c219842f097e35f41718ff68e2b0dd41fb87148f131edc3ed8374843f20643fa837511ce1edc49483f704f209dc1e48789043e09a466788828f131edc494837518ee1e24487481986ea0fdc13c827710320f22416c5e707da1af443892b1044e0e041bf847707aa1adc35c84f901ed206640b87f506ea20641d6837507ee1edc2ea882d0d92246c63b8374905b1edc0858779849621122eac5e706d21a1421a8003085e1af46ce85d50ef21bec0208c429033179c3db827311e21af443892b11a3e08a41138477204e08ba40bc5fb06e9203e62a83748feb0dd41fb87f504aa1ec44178c7711f6) (ReplayFast.packedGroup 6 0x1f9c90c841c87270a1c3f38411017200043e28393050e1f9c20880b9000248644038f7d176233cc7d18209066e265a3f2c4a709360bc2355c29108f622621c9c28700960002143c7e70822000435580b906a60a1c15392010db61b648fe83a1079a0d8c960863507251aae3f38411017200043f2828701721b643c586ab10091a3e123854901fa30ec3bf8681046218bc1df80df0bea079a0e4c20906ba091c34790850c7a129c31f92b90392424209ac6d90ea208241ae81352402318209ac4110db20d74842863d2402129c1a98817026a18fc1dc884513a5201e05d80008fef42c40bb41e583ca32e23f6c49d07411f9e10a80008f8b02ec347c343054e242492383a106c608247ec42878412201a0a9d07302c1045e12583cd06c61a6c3e28fec8003104405c81530d1e104405c87ed02a60084143811700021f9c0508405101d00060a980010fee146c1f6824b0d3e17bc2ef83bf046e0abc1968855814222923fbc1170fda0a1c3f34117814200840a984050fee045c407c3ed2671045e3fb87ed02a600047fd835d050e101420886d5210a461430182af05620c5c874811710aa069c40783b913623f3c4c3480f92fe22f443447f7814200840a9835d080a4614157880f080a054c1439185055e0d7484287ed0002104436a87f708220a1c3f686d502a60d748428603000221bc2818871077207744ed48718d1226c2437c405230a0d748428ffb0c0621540d3859f064a4024436c22722f121a647489da8fef43a43198325077e03d42cc9283254d1fb6000854919de18d431783bf0f6a054c90f87f7050e1fb418b863c8fdb08640d384d70b39054e20880b90fda000414392af02a60a9c4848065079a2a4a0a9d21918be054a433c08713751fb614387ec90c3146c6c34287850e000454b835d23d2406490990850c06085c42a428780022184143800090c30a9c942485583ba26544c189a512ba20fe07792e2850f47a40a982870bb70cdc198415382a626fa079c30307910006208800106ba03cc41f85db054e242405c484f85160bba2edc35d080a10440109225230a0abc2ed880f87da20dc1f345db8822101405c91851082203c1a98c61026a176c8708fdb0701211621e844b216e139c28f8f871f0215847c248419d460c943da483f88221b6436d906f103202e241bc3ed05f220d6062837e8fc3092c1f6835d080a18bc31a86ab0f1220843f0481984960fb41ae840501421ed41f382f9064233bc31786350f121f86062869e81e7000420880f30fc21a3c05c47e1882202e41ae8411185a31841a9880f210a1f8409acc6102691f8633385db9f020b7470240f38822000480c87ef0dae092c2ed4001882203cc3f287e10172000440347e1882203cc3f286d9054e1f8419a83a10d56491a3f0c0f308221f943f0841d0fc60fdc20d8c7710311f8636d824b0db20a9c05091fd12121e2c1e6836306ca18d431c92ff0f12415434f83e308de1f823f6c7ed106726f40438992905f415c416c9bb010e2642407c411101d1f96079921918c21072079c41101e602e20a9c087132903ce0a982a7222a03cc2088c670fc9054e20880b901e610446168c6106a604d48038152850f269c043898682a70cc44df4135866226ca019c0a32391000615383a10c76445475281e9056a0e1c0538c67105a491c1068153036a36ac09a908109d2115c01980011ca500ce7b38e57050e3cea000c001006642a2416c26720ea4b04178820d09d1201e9008363054e0e8415a80a7100e4a247ec863f093604d2403d20106c60f74751826f258212fa3f2c7db100e329c31382a70fc9201e0539201194e0a9c15a8bef180e199c09acdab070e201c3b58451105a04d48558743211201ec04c4135826a37f2416ce611cae39247958db28fcb15740a48217036a199c17882ef2582089c93840f3882202e420887e50dae199412583a10fea421415783630f1203ca415c2f105d611c414c47ed8fda415c34344bf854e494488c84bf05e120663db83b513710e4e3c4922d07251f5e3eb8788902f104436d880f86a631847be43a5a11e0e92403d24705de0d4a402c2a7248d20060d3854920161dfc31780f5077e135c2cd47fb940e28448258a0e8fef09bc289851907c610fc2b98cee8feb0f348c047ed932246c44dd47eb8a0202223f4c93d128a412c4a347e798be27744ed8fcf13291f8e49e83b512891f8606382ee8fbb05140cd815c89b32cd41da8b4e89a3134426c80888fb70abc31583a08fb30d8c1cf45dba54a1f64817444d8bb611323ecc51d0a2a188a3ebc3630b6d1f4e5f78bf08f970d8c84347c58a3a17f23dfc145033e05723dbc33b13a501961a180648f67075c41546e78d9a1b9a3d8c2a91b010c2e125810a85bf0c2c16f47a98496146c492462585f20312310c54b0fc6477c1e5882b0c4a18843d480e5256d1eb62a980f68f5303dc6c547a78bb208da1acc0850dd210dc2de83590c0e16aa3d1c09d0f3b4224002478f8d7a0dd23c4c51d0a2a0222259c4b30a1615ba3c0c52f0a0e15aa084c1090a9609b427086c319b61ad431080f48ef300e435747498e921b8a0f8c0f903e11d661f886e28e5b09b461d414387e2050a38dc25704aa294a001c0031519131e00184c68e2b000c83141058006041207fc00301fd1c2600192b481f3000c07c46ed8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c00180770de20cd41a29229054a2e0216fc0b303af27dc57a929f15a507360eb81cc837b1b640de8604854b12dc94683b105bd06f605981bd14aa2f8c5f991ad040e094c1068209054a0d6e9628b70837b02cc8d681bd040f21345058469167906f6134840b01660834104816b07da06f452b865713c906f61f68253049609a4205860d16e623f45f2808319be013c02882070dd22edc12e83390f0215bc2b685030a1614ac298869f0d7610dc2dc8603037a0d6c2d5460d84a60fb4134840b054a195c55142a587da092c134840b19be0fec02780ab040e097448a82a50b721aec0e6883b0d3d081e1a2820682d71e142e5816b1225172e5b985bd810e2f4a0b5c25307f602ac0468cdf00a224844328a8316ce000c37484b907561c4c48a86590b7a172c462860d024a10dc0b8816b05ee141c27b4921810e22dc54d800309721bc448a81d9123704a4092804102e20ce47e849158cb60e4432a49139482021c50d47859792021c5b5465789720a9435d852b120d0a961258603054a43b2302c0b30c0a05a44fb883115ea11a61fd8fb908d23efa302c6d90166244c027887d04122bfc58089f710622bd455d8ac707f601447dc808d0dd2081c19a834509661e042588adf086e1c241d886050cad081e25488f107da09a41bf838106be456c84784130f0a0a2423b8c830d3e08a4103491393ee444c57a487d95d6021c1048ac687b309241ec46b980720cba2a0c26523d506361348c690d72063431886370a8221f42d1490f8a061a22206c40d07960f3c8e1490d8696087a2cdc6bf0b35242e35f81908f474c1c94e9257246e01ec028860b0f4524264349250920f15a41848fd0920b0d8c4614901861e0e62312c67d0c4a406a47ccf3f1ee60b4c70048f79c960e4477b472b901a15fc395487ba53e01a211cc55d047221ea34ec07b0e29114e36286270d3a189c229489ba53a226c92b40d7848e035a234c08d098d1126234844891471afc41188a3085b10e421648f18bbe17bc14e48ef8c62075c07285f0885b151421647b390462a4c5d385530f5a0f2c477439b83520e6a0c8cea30a8a150461e81a90a362e9c47685eb0b5a06442fe459b9046152c8ef81a30f660f2c28b89210b3505ee83f819103ad057e0af817b0d3d23be2ec86b30a8a02220c8c47d02c10426361854b0212413c0c845e98cde36ea1e9c2470cfe1af42f48c370aa614541e948ed8d7e2e9c4118c3d1d46128406548eb8a3a1a2c28a82a5039a0a7206bc0d70fb9041e0a281068fcf463c3f348e98b42167428d86d49037317c40d81dc91cf0cf420e48df87da485427e48db86aa0f22166ca990599236604184c691a741ac47f487f8346017443f48cf8dba1bc2143c6bf050d1df620383e30ef9226653e801a90ff0d2c8e9480f88360cd43d3c05d0a9a474a097c05d0a9a0d2c3d3812f026616823d3c05d0a9a0d2c43f418f80ba063a2fac33b12f90e96153825f015a013c196880f07be0e9222fc34b046e167a1cdcba70aa61e9c22f437b880a0a9c1ae839b0c5e0d1444c880f08260a242fa837a919b013c464c3452529071e28c8d1480e301c40e340b194fa02c2463c5d90111038e17d80e291871e240b181610292061c070808891830cdc19d8bc0917b032c70a411786ba045a45dc0a325d513d61a184f4820b00c40824417a16e105a0fcc6bf03f11eb635e87ac8d1b102c34644638d7e118a29ec46d0a79107e35e841e8c431af431048b5800201a2377c65f0ddd2286202933887a71af41e94105892a0412315c24b0a361a7a2c1c5df0bde22822a1c5470c560abc2a144d1a0fa134425085829167094c12a8a0e9163094c12b8255142522b61298255141922ae35f88230492228c06583cd0d32145c07283e31c29229e84180ac874b10141d248a38492032c34d42e986ba1014153834309be421c97882e90512188c11b8fb4914308dc127445f8d92117a44dc07b098d22661a2907c82631af409845f1849217c434c45118a22361a44bc351119122561a2925085fb0a2c00f406185fa018220bd075082d20d61ae83ed1069224e7508bf0911f12741cd488d880e3a9454746f9a31e1be41d04889880a2dfa341c6831ccd13461539157054e101483e880f211e1342443c33b13ad22161b19200910704448d0849f0b3521fe2d0859f065a11b415382af09d9210642083a090fb135c044487b88ea079a43ac37502c2038404048738cfa0fb486c47418cfe1d02438c35d11b50ab6156849b0741020611c8081030d21be203917490d30bc4175847120852116153840505e24464929910889e310f4278484186c618fa40fc40522ea18e492d4819880a2fc41cf82af0c660efa40bc40522ea18e440f47cb880a45d431c87cb0825203e1539020900f010c1bf47e79d063b0c08e8f188d0310e48aa455d9c820582268d20f0ab911e626882f086eb058c23c815c83f3208c1f180890a8a1a020cbc2dd05a237aa098c197046204c431381f884ff15543bf41f98aa609fc1ba4135881a04d41e683cb03f11f162088ff48ec30fb43b0439386760cc2143c40723bd0726128825312e904d63c48c368003104405c8c67082202e41438001042a0e4c0e482870002104405c8215026a0e4e20880b9000202ec05c840906ba0e7410a867f1082206436d4287850e0e4c1a18393066a) (ReplayFast.packedGroup 6 0x14ac1298cc5120629645f38bf907f6337c0b580ab00a22aac04681a503be379a103d1ad01661b6c0a08a55115a081c5f18221844208545b84221810e1fbc5e84207841e333c5c9414182823314103821516e9081e04387ef17a90506059820f026b331452c8be702634a7c5cb40d5998a2d2a057d2e700af1a24581401380ae02bc00980d5173204c40a08b770ec249ac5eb82070bba04d2103cbf717f6084455684b924f6180c10384ef2086210a103cbf7155a12e4793807500de067437c845d09a20edc5dd41d7810e2f5a0a0c24b080a021c5eb83ed1fda145418082af230904c636c8131042a2dda098c0870ffa2f5a06ac40501aa09fc07c813117a2021c5b8926b04421acc31783e30f1240aa098d1ad026209fc07c814103ae086493582070443153c130841307c62122103c27f080a07d435941d7842209fc07c8131080a045c103839e828302cc0e981410b96021c21b8a41116e0bdc0f88a9b034a379c0438083148222dc27b8e528283021c5c540f9849613f428a830081ab04c48d680b31ade03e45f988f514aa2e4c5a380d517a2021c5b88211154e468c0a083df03ad05de1a28804828303bc29590b904c222a40ba81771092183c110814100a2104c22b835883af051c15240f9826246b407c81d723460f6c2aa83df8c6a0abc25684ef068a1d721edc131235a092c1ed852b21720f7c13088490f121d9c20943df96e605ac54143db828e04c410c82a583ea0a920a3c147237507d631788390f1248b20ebc21103ea03540d28131080a081c0eb86bb049610143fc83a10fea0e7c45d82b11209075e12582310466075c0b1420796ce04c45b981a50c0618bc93d8789096e05845ad876b0e1d03e61ed8131235a02cc6b78087010603545e98b33148222dc17b81f1153603e40fac63525f103e60d280d5026246b412584050cfa03e485c83a1240a081a0f8c4b901de14bc09240f98376092c08c81a503ea16fc2e681f101f2192c90884f708d10f6e09891ad049610145ca80d51716021c5ab82111512468c25c816b24f614ac30186bb046646ec15282af095a115427792710e1d0a9620286bb0466323c12583a1073e0ac41b1801b1186037415240d5880a0fb41ae87e110e20dfc388847b0d16177c157841307b60222009c057015e03545828ff915a60f7c0098aeb010e084456343df9576223453981af1a19004e20283ed06ba13f446f887106fe039c29186250a9e004a06acb0515fe02cc1ef86bd15a627dc5808ac70ec22bac108883114e612e493d86031fd22aec0d791a301de049c09280d51c7d0f7e202808715d60fb41ae887106fe11ec34585df08260f6c04483e3055e1c421edc2f90edd0a968d6824b00ea43fc254915b02ca22f43c442078fea0e7c1588033120907d68e280cd034a47bc30186bb0462314c0ebc6eb0fad06f69288fb507c64442057c1bd1d4a2c1405791150c5a0abc3fa83da815f06f47528b0505be092c752840503a6021c08b8bd725520fb431d83df104202ba0dec20f0db22394104835b10de14ac10488e50b9608340b58a83010e2a6a0b5c4b9120d03ee563805b810e2baa02bc05b02d602cc6b781d700ae01f452d8b99199e2fa203ec5530496304c346878f046201f481588c70d3101f61e685150f121a543d685b680af02cc0eb807d17222f945258be917c623542058ff9167a015c5b5821115462a3c07780978972049c09280d51c91015e0598be517223fe459e8d6f03a6015c10c407d816606f47fc807d14aa4a7c5c9407d816601f4594929f141501f60598d6f012e01f452b4097816635bc17b82a51456184404b8a1b0ea229041d58659097208444f240978c2202cc3f881bb1f8a4b8c0419165012e03ec4f286e90e1206948f741bd837a296a0b5c20f00b602cc0fa818f040e2cf45f4816b17c5081e0fa820704962fdc10d8439087649ac180835a840f063c059820717f62d240b5c16b0435081e0c78207169a092c7fc821b087210ec9358301086f2c640438b32840f02cc129816b0436296c1fd80ab040e0b7e1048b76840f092c043820d17ae2ab41f684b90d3616e448a416b849610e421d926b0a3a0c0434c816b08fa06940b041f5960a21f410d843b05da23c40f7c4770701016e059805b0d7a06fe52d8be9041e06f694f8b9880b706f416f86d9235a02cc6b7805b14ae2f9403ecccf1729016e05982071ade01f45c88a4b17c6235417b8507154603bc25c8127024a14bc06a805b03ea07bc02886070c1e06fc37484370a16394471f845724d1142e03a90ff233e390c7228e470c9a0c2418384ef0e0e452493284e881ab022c04882790dba1bcc389804101aa142c946452f8106484497180cf0122181c30787588a0f015c1088b6a80af069411f811911aa02cc525824b0cfa074c0dd80830f0a0fb402b846909ee31ac05444f78122077a234cddd183204e496741df919e48a202bc4af096e2eac1a2924b05e2077c03b87010516015c1b0801a80fb02cc6b782a50fe22954515861105ee11a44f280ef097245943d592e30caa196403e80970dd911a605987f1034a11a41088a1a88d318447e292e3010647bc04b80fb0dd21c2217bc2f70a5e141c0a084f6854b0fec94f8b9310f2337c055805100061bc438982a5151212e448a88c512350a9608c81a507f64a7c66f80ab10f2)) (q (ReplayFast.packedGroup 6 0x7848c78113006f00dc19641e1835206ac8e5858d0239068616b8dbc832f08a486f411d88a229ca08dc11b023a04846e8411b9dba046c70740f78d8612a407b900a832306440cb88f883230b2c16b82d91bdd038e0718012830f380482682c51be905ee0f08dfe81f738247c6811f1dad038e2a4806f00ea03ec13481a3035219fc02d824d0816184c254832f03f60f9407140fb81f606ac10c80750a921b0c2cc866d0cce132c26986b50d6608c411983d507ae16dc3f540fb82f6016c29285770b1e01bc07d915b09523a543b9417b8352004a061c67d033a08fc649405b80b6004c3d480c28293061c067c34b2495030e061814902f602cc51580cf00b6004c8ae8a570c16282c0d4851b0e0a279412c804f249105ee02d8013018645740bd41498026016c061915d03a606440d040c380b6004c0d4851b0292016c00987a9016605ec0618a1a8307146c1f682210c5617bc0c1422187da177c3154183877e08dc26740cf8166033c02d80130d9245743d487b30441033e02d8013019e296c3d4817a819f004c02d86bf15260f2c8ef817b00b61afc5d388230a36033c50d80cb0a8a060a110c0c316ed068606181a0825b1524096421b8346153436841cb83964642072c6bf104610b407241f581ce45320ebc3b10b75073634d8fed08ea086a0d0c0b30412286a0bdc01300b6030c0c8824b0a3606a41a5846302f6213444d8b4c82f709540bd81a10cee1e9400282110f462aa20d0cb99253e2fa4647816102c60374925818682f72dcc0bd8b768323118c0d081cd0322082458c419183221c5c5e988b70f4507365bb871717ad06861b481a1041210da0d0c46305be08240c8cb7302f721943d140c380b6004c28d81a9018605263648553174e176422f40c380b6004c061814902f6033c0e681f4819f2a4c1f68191019d05ee54983ed0a3606a41a584630b3e14ac8e781d68293030c02d8013035205240bd81c282830504112417b834205ea0e6c1c3034302cc515809b141505ee35f81f4828304fc0a041498d7e34cc125851b02c2058c066813f010e052433b81eb0f4a2ca43d18b9482932e645eb91c507da16e431540c38026016c0618a9307da02cc0678a9307960fb41e6814903ae16f463e81d3260e1e120a4ca9307da074c5d38fab0a3606a40bd40c38026016c35f80c303ea0524059808714820fb41ae818f8c5617bc40c41498166295c9838a4a819f021c52040c383d2092c28d81a904aa033c33b83fd041a3ee40418163027e495c112802b018609e4386809d260e2d240028aa8819f1afc125851b03522fec0b18149010e2f5c1a583ed0c5616e406285470b3a12bc24d84cd0cb64aa41218bba80b7004c0c780cf0d92016c2068ac680b707340c78013019e2b4c310805b1609033e0e68013031e2b4c58080cf034246a458241a1850e0682103cb81012a2eaa0e6c013031e073405981691062226c4fb41cd8b362c120c7cabb0026063c0e68b05158e085410341cd839a004c0c78b0515a6026c580805b98da2bd4288805a839b004c0c781cc840f2c0406788310f4507e60598a1a83eb02cc52d41cd960a033c41887a3041e2c020e1c0b314ad063e3e68ad3019e063c56380d503434a7c57a418f831e2bd402d812390461afc091418f84b6255404386031602107c57541838d7e1d445208249104617c47f686990796032c359849b094e16641a88a3505220a14395412d8d7e0d2c205900b22b63a5419684a70305048e02881f9087e0f8c2ef8d2281cb208c35f85eb018a145c0e680e481ab1afc3e488aa819f02cc4fb405990461afc451907f0c6e23ba020c0590035004e06780b3002629646628a548027004c0e1801307fa033c091821701aa23d402040d599360352091c10711ea081a083d1d10259033e0598013020e033c0c78a5515fe06748018b9318da048c5f1418f8166070c4fb824b033a063c02e8a2b18da292c7ea8503034202cc52b928d119228d20e1c169025b095c33b87a51135048e8b488d2819f02cc09688f514aa01065a38aa7000b0ff412b8677253a02b48e7923700f600ac00185370a6a05bc0b883f1000a1bc411281eb0b521b8c0e180cf024a048c25a8040825b02cc0968a0b13ca14cc64d83f9149605ac52b81a18ffa29040438215143504b61fe8c9b109a226a083c01303ea08841258217020e05140d08257016604b452b8a2b0c163f343528a1b0a564b8c02e916a825b068447f812d0fb9088610b80b313ee2c0410691a915a507d60098217016607d447a8a55040f2d1c3d18bf283eb02cc0fa8a0b14ae45441068a2a83eb0ff48e88b49041a3ebc594407d8d7a01f20f8c3ed0d3e23c40efc149223506f62ac91e282bf036417e41418496057a09ac345054e02bc434863503e902be1a282a722222422054c2a722320bc443484710379025e13c9226811b0bc4888847107c501461ae88de8027004c057805117fa33145fb40518166081c0288a5517ea02345c9929f17c6025c1108bf2812f3f3c82586890d0e2dc45e885030b72323c1ae8381028e29ac3ff408d97ea062c5f98fcf04122dc2028c20700a246b40a080d501663a9417b8cc5120629645cb8bf9011a2dd41088aab2176223404b408d9206020c0f88aab034a33e46f384f7015101461038051016604d2028d1ad0166062c134905301aa) (ReplayFast.packedGroup 6 0x10b221bc1a9086e10641a5842d07ea299221bc81b086e412c524443783520d2c216c0fd0a92402c13f859f0c5e03d2209c9fb209627ca0e3c18f14c6251c4fe81a9038e104c1dc92031475104e4fe868f0825071e99581c70827317c53341c7838e03f4805827f0c5e0efa0c7c0d50ec2104c647842d031e146c0d48cfd028e033c00d442d81aa1d842098249191e10b40a4c51b035233f40a48162885b035420c83f513fd104e4a483f50fc610621e9caf1076a2c321bdc9f3076627c20c7c18f13f502be10a80ae85bf1e0c1a283dd097d02be152811f05be0fdc12f80af06f62fac46e841307a62fb2209cbeb04be10442fd83b507722f2c5d683ed0ea217cc94d837f0db204341af88fb15ee06943c487330f610dee63182de815f047c16f83f7054a02bc63185fb06f6104c1dc841f8f3e2ffa209c3f724060f5e3cf8bbe86f7097c1fb837b17fe40b45ec437b87ee0ed41dc8ba3026b233405640af85be047c1528c630bf61d8409a8bd907662ef4153834505e20bac2388211015e1f9427441358ec20ed41dc88bf17462bb41088a9d026a00145ee42df80ca0b7c526837b198a29421bdc27713c20cec37e8c7685bf019408f82a505be0dec52e8a5f20961a24521835d07ae0ee49008a3687af0c2420e437b88221b6c13b886307ae0dec1dc8cc514c50dee6628a6714760cec1a2837b00de3c5a1ebccc526550b7e032811f054a1d8416f83d714ba290c1da841318be2982209ca5d0ec2290c1da8211083a0cdc09a8a3687af0b7c3b0827707ae0f941da886314c90f96524848319350f5e3b083e5148a0ecc1eb8a3887cb1d841da83b914620f5e108813485bf27e43b0825b93f609dc0c7c3b513e5047e0c7806504b6280416f929f023d0b7e12d82df163e0194500825507ee211c1eb42df831e096c1f288b5083e2c6c36488610a3606a42a98b15112e2c4c1488e1e831f096c58e806514020fdc12a818f163e206c8258b211f7602b416f8d77162d0b7e0158b15108e239416f8b10831f096c58e8d7704b60f9458e806514022c5c2068b1507da0d742098b2123522c4420f818f1635107e032825b18c62802209c25b00ca280458e840d162a2c5c1fb812318ee2c6a206c3f712390f96559825b842a096a1efc3a70bf50bf626f80e284c3095447d425b80ca096c13082fd07b70fdc3cf42fd941e206c50982fd07b60ebc504868f13d50f6e6bb841d1412480c19b8a0485fb1a143fd426184b6019413083f705fa214c12a83d79f7602b4816839a85fb019412d826107ee0bf4428825507a7412c7dd80ad073700ac34e42fd998a096a16fc08b0e2909866628a0c84b7019412d826105be0bf45a983af07720ed45a18b2f24062ce217ec2fd07362d041d38b3703fa08245aa8c6d16550e6e1d783b5166207f41048b4523522c9a17ec0d505fa0e6c1048b2a8737214c458835987ee3eec05683278116131a17ec0d50ec20ed459d83b50ec246a41048b2485bf283c50883af076a28243b08a0684c3019413085fb18aa2822130c25b00ca17ec5078a1101aa284c7d182091405096e032825b04c20b7c6318b4f075e2cfa16fc06504b617ec13042a580ca4062130ca0f1aee282212dc06504b60fdc1308c7716a109863b085fb18c6136212dca0f141a28443b08a07076a09da121c44524bd07462da81d0823b0ebc08e41fd8d7e1d420fdc611134907de3048619134101960598064823b0e9c5b441118d920e6a087c3b311cd02ee30481dc80cb043c03289911aee22d44af4065823a043c03281f700021c5c10488ed022201a2032c065017610641fa83f300d225c41378211083a0cd44228c60817725b41d783b500d21d844b24065817625b4032841907ea25c2032c065075e01a2032c2490ec248641a19201054e201403283cd101107de45a83f3179e22d41f981e18f6e106a093caef07662b8a08ec10f023a049c0d5c8b503430fcc3cf4127823a1a244b6881b12e202ec39a411d93b225bc08dcd771169043e08d811d024e25cc8ae810f130617d419841278236047409388b507e606844c78c9b00fa26520d0c11b023a049c45a83f310c21f7c4c44127a2ba082c08788b507e6049c20d8c9b110d049e45a899f18da275a08dc11b042a33144c9411f841e2c4208dc11d042a263c08d88b51fe218641078984823b08544af411ba32e2652088c3f308320e9c4df8c6d1331043e13783d281e30d4417940e386a20bc202bc11b1b823ac408f8e768027004c05981a3035606a402d80570b2a164c5638a7301c6083c5818fcf1601038e6d784af0432137c2658adf0222038c0fe8abb15a603bc09382d91db1038e0238dc505b23ab202bc1a3035606a4071805701e201d402d918f041e1b5417890e715bd03c60d581a300ae463c0d48111021e10e400380f106a2165c56f8295089903c6178832715bd015e0d480e300ae0474075834b041e016c36a80f105e62b7a0bdc19102f5047602b805b035206ac071811d041e1b5202bc1e10352015c1a580eb05e62b7c0c881f680af06a40d58a7301c604742cb821900b6047433585e900ae192402d8ac703f62b7c0d080bd08ca046c4fb8b0315a62c148e7923718da46c428485c3091a1d241de41a1808e0b640d041fb80b62c0c5698b05236231b457582e915e907860d181ab0352016c2bb858f0d5a))) (q (q (ReplayFast.packedGroup 6 0xed41a58ac1158a145456541cf8372073c631808715d9073e0258c631591047608e8b648393083c4f741b98016019c053c08713e502660438a4307ca281a03cc0871491019e02589ec801710dc0dc8549255e465c05983590096093439f806b00ca01e419a800b100a0c8c7e78bb08017465c1378613255e002c17682052322072c0e78d270c8641e4154810d1b01002e8cb826f0c2601ac03392af081e19fc050800b03960a3c102400b9a4e117c83c800b25e901e61ac80b3086e06e439f919700d6152405381ef206201a4472835d100a224c0e4820500f202644b683b912c5026672c8ecf006202fc3ce80988393012c1ac80b3086e06e439f919704de184c957824d00d615240f78065206201a440288e50cfe028400592ff048a04fc682843b20f2422c02381c908360f1c0ea822483df0d64059843703721cfc8cb83170c7a01a428581ee851f1524309867f0016117c92c86370c621abc1948fb501120f74147838308fa007a0f7c3f3082906e6059841118ce06cc0dc81ef0a4a1b6c18dc7351e5907be0f78359063602cc0dc87b718c20cd40258c6703660fb442a8069075e3c7c176820506c20dfc345837885db0a2c2a3801f02720bca0f7c73f086d06e6059835906363184208804b086e0cd4137873f037207bc1029191039e49842a7832508f107be1458fe70a8d06e635e85e705da07bc0dc431b816610440258359086e319c0d9831b0a6e144436d92331d451446207867f014210441f6885500d2144418887af06a60c5c145884f003e04e42a34537816610dc3da903100d10c6e1ac80b3086e319c0d987ef00d20c6c78b8f0b1c9a0e443328f14863702cc2088359086e319c0d985370e7e0c6c930454785160e047c1801e8a6f1af47518c3d05da3c5c33390e306a60c54177437d87da0a2c1c0837d018a0aa45f745119e16142e1d7896c88bf4a4497f9286886f0d6421b80b300d21024853860303ba117a284c35d106e21ca22fc0b312e110de0598971016610dc636820f12c110de983896c881b31b44d143d5875e0eb44d7435986b202cc4b2435998ce021c032426b8676297a0fec3e506b1012e10a81d303fa012c07e838700ca0dea0fec1d3009603f413583af03fa0fcc21b41fd83a6012c07e826b075e0f541048ad718da2c3c0fe8c63160d0f560e9804b01fa0e1c206826b83a6012c62a80fc80970854025826b18ce27f44fd881b08bd012e633826b00961d841bd43d39f4628a21bdc9fb1aee27d2135c21504d50c9e12d8fb884d7082413587c507ee08440d1880e84d70824135428795f635dc586426b83a6012c135836902d20a1c7dd825507ee096a135c327009610441f685f30ea24a6c36c826d07020dfc23b83d506be09ac35d92910a450c9e0e9804b02d21d841048fbb050e0fdc12a836904b50a1e1fb8255015a3eec56c883d064d096e33a80ad0f4a0e6a025cc6700960a1c4ff826d1876012c63389f9042a096a143c21518ce012c4fd8fa3041227ba025c2150bf60fdc025840d06f60a1c1e983b518ee2bb21bdc5fb06f614d4998440d8a1645f4288437b841217ec1fb850906f646a41e9cc77160d0dee579840d161d0d6652183a71499030612a8359018207aa025cc6707a627f44f989330a6e1cb44ff881b13f6317c1d3804b06f514de63389f90a6333144fe43d387a617ec2988535834609821e9c3d30dca33145764531842a4cc21e9c96f15e214c458485fb07a60e9c1d98afb01c62b92298c96f07ee017420d8fff021e0cd457d929515c914be40d8a488a3b21ec4d14517842a274a025c1a301c63304529871b0d5214ac02586728a2b0a9c8a540e389be0a9c071445f88be27fa288caf90a170e9c1d78aee8a132b3c1da8ad68a0f440c87d849f05e1117e396845e8097104402586d689ef394c78f83911e6513d62a6887e89b30c540c944cf8e3e4112266c80d0e5615fc348861e897f0b0c7b144b59bce4bec79344ad90820e72234c19d028a091c88e445f8822316222ac54509d911361a2924a887f1f6c275443988722f641dc8ba288730ed41d98bbc885b0e6c05541358a92168207ec215024e01a4057811f00ca03f409a84138352063e12988fa826b0fdc09a879f15f504d609a82110e2e118c2fd8815031e238c0028aa4831f0ed445787a2826b2be409a8afd235208245684135825a013c98840fd949e01a409a8a511036294c4fa81a9069603f42a48149921e167a09ac9f50e2e278420c84631981049e10a818f023e0fdc05780650292049c45a81a9069610b409a879f180a247c0028211156104d60d4834b085a17ec1da83b904120fdc3cf813524062f1c8d48b86826b2e3c8d48be0824f406420985fb026a049c38c8b0e824f097c1fb80ad009e23240934135877204d49018ae710362b9209ac25f07ee04d456e441387ee104c21bc79f1619104e2a485fb06960fdc1dc841324061e7c572441384be0fdc4538adc8293323c1248413029222d2209c761082617ec21c8127069609241fb843688731d842fd834b04920fdc56e843780960e92209c761266217ea0e3c04b09e9063e03280af038e063c209843724061a3c51c85db14c910de40d843507721a3c9018a3c882727ec3448309083a0ee490189f0831f071c0c787e9082610dc21c8775148910e60d4881b076a0ee45248a3106a2) (ReplayFast.packedGroup 6 0x45ec94c88c280e3281c9018a0880b3002c06091ad00e2016406180f918c62ef207cc0c300b201c407c81270bf60ebc0e88b5d198a2d82093c3f71f9e31dc5df40f98186016403880f90fa207446318b5c81f3016403880f900b2097c06183f700e203046bb8419015a013c20d8335024e12a48d582af106a31dc21c412798ee2eb207cc3f7109609547dc88d90159030e02c80c300e2002c060846307b62f0a061c05907ee01c40618287023e097c07c8387024e2d84147cfb92096096a143c07100b2030c1768413001503e62fd83af03a22d62061c0c301810166038828700b201c407c80b3142a02be6bb80ae81f301c407c8059010e01c4060800b051e002c1258087164635dc0598a371462289451983ed06ba06ec438837f050616e419d8c77078a43040ed428f81660734518405980e20164143c0b314710166038805901662854091cd7703a1016602c807101f302cc7e78a3a80b301c4060800b121605cc50283ed1462021c1da8059142901c6060800b235a01c2065d0a70c6a1f8407c407186f2032c03881d3015e02cc1438c5480e3032c14780c1001602cc52e8a1f11660cf420d83c5078e0fcc0438a4f0246291451681bb198a0894531813f049621c41418e9f235e0c3202cc05900e1032e1bc80c1051e030c06543298166287a065c00b0352032c1d980b314c629140d1c68725a216e484541238166293c4728a44819702cc21a8a6280e306a428d88230d7e2e9c10880cb0346220c2a280708187118c00540c18016048c059819d06b203041308a3c818303041ac83f5018631dc5de40c381820d640918393001602cc51b8fa31036095c5c18bbf01860ca2091c3590182048c0598a3d11823dda091c35901820fd40918b2d19362ef2091c35904ae030409180bb03a20e4c194c32916b9048e060835906f602cc091437b816628da1acc0c10bb623041ac8f77016629921acc0c10bb623041dc841c85bf297464d8a0e84cf19dc3d280830519030616f800b04ce06a41ac80c1178e2f147e7905916c50306059816906f628e41c180c117090e0e00580b3200628e21bdc00b028a1504059837b2352206c5c3435980161ea4133c2df06b202cc1c18a3d178e2f147e785fb04ce2d8a1c1c2df01660d641fa83830f3e2f0a1c1c257017607441bd832910362d821bdc81b14750d6616f800b01660d6451e8bc511620fdc1a5837b16c62f3c0e8437b87ee021c6bb8ba9015a2ecc1f6804f0b0618aa1acc2df0166002c0d4834b06b228e4596889f000a2a54108818316be021c5d243598016146c12580bb03a20d641bd811f10b61e8a1bdc00b0496146c1ac825706510d6605d81d1001628545198fa3010e2894518835d0fe621d440c4329a35202ec1fa86771f7202b4041802b21a21e943ce432380ba01da16fc0b3051e176c1bc8a648553095400581a911f50a3e1dc8770851b1e8c2634287875a0ee40e88a1e82c7092c28d88230d7e05cc34c859f0b460f2c23785450112058c2d682330d6d068e125851b0d7e1a642d1859f08de11520cac34b0352153402e819504ca068c271821711d109de13282170345099e1d781d08083051c02041f186ca48020eeccc51441073612583ed039a23ac12581f08307069c0c141a383461e9a058c267016103f61c380fc83ab047c58c41d183a603f203fc07f03a1072636084e4837330040e78bea825b480c5264123872628f2078cb5d07262d8a075c4df01e1029e20382a725e20b7a04fd1031d89019e19b875a80970fcc63b8d7714b90036510904b143d002e0058411017203ac02793110016012c033800d013e27ec0438fcf13e627f4091837a813f002c033800d0d86027c4fe834b0a92402c333828d0d11027e22080a6801b002c4ff800d13f6021c98389f313ea027c0ee400d80160fd4006879f13f900360ee80870c0600344f9404b8016012c4f689f90676106c66283f313fa021c4fa89f30ffa480c13b841c81d7002c20880eb0171044e46d862881d707540dc80eb02260fdc1a5812d01ee072420d83370646480c3cf828683930fdc025879f159903de2a48e9522b61b0c07b84d3242a1662089c0eb03aa06e4005834b025a15248ad8e950c5227f2075c32903aa06e400588b106960d649018cc1039203ac089828f0cee4c4c3d280050f4629da147cafd179e2c3a089cabf15724c1c55e40eb801633041a588b10096137c078914b01d60aa4155821702260a3c1c186770bf63ddc17f87a507923eec002838914e10e0e57e929f041e2b6a147c00b198229a455f8ab9051e36ea0e4d203001627fc4fa930718da07244fd435983aa0d2c194835907060f949898f77066e29b4413800487cb0de45734383956a0de619b8f7686b3002c4ff85db13e10ca60ea81a324910c8e5718fcf15c90bb67e78b2e83df456c20b908e83ab06e40ea81ef07ee0bb41918b0b06522bdc901880b15c10ca61fb83af253e2c1c56a8c750f3e2c22191c3230e322bda191c3f7051d0bb663181ee851f1e1c7dc427793e20ee44fd41ef801627e40ea81b9001614c40058c7913ea480c4f883b90ffa27ea0eac5fb001609dc4fc41cf8f0e4a720dcc1b9039e07540f78087105214d455b834b2626001453741ef810e2bcc0f78aef1f9e04b457841ef8d8647a40c5900b15d2215c56741d580962b0c2fd83b3074e)) (q (ReplayFast.packedGroup 6 0x300c5ed80a7074e2fb202cc33b07ee002c02c8261034a1e7c557891100090266017804b1eee0aa403c833b24060fdc006879f17da4a7c1078b9c80f30fdc19d833707ad012e12a83f7001a002c03e8f77066a044402580790bf602b402788c9042a0cec06082ff013103065ee808716f902660e7920d06d62f2a03cc33b00f217ec0e883a7075a2e8a03cc3371746021c0784059823e021c59a404b801a002c7bb8335022201f4125825507ee40bc2f383ed06fe311c0f7402f8166002c025819d034a06a4006805900fa02640748079070e029c10781d101f200bc0608087021e2872060ca171486278c51392a10976217a04cc00b001a01f404c807980f2471c13540998fde003203cc41b07e629446628a4c80b302cc005804b033a06a403c809900b2047a03cc04b001606a405980790182048c901804b001606a40598079018209ac660879e81830cc45308cc514cd01e6025800b033a02cc0d4800d00f20cd406081230186026402cc05903a203f47ff81fd18a9030e125902f0bce0fb41c0837f05160d8402081ee80f3012c005819d016606a4006841b06620fcc66081d10ffa01e402c4071828a01c2025c0c30096050400580c3235a02cc09383f50906019c51e41278016003406181630166049a0b1c145069609dc8f541418016030c8d680b3001a0da40a083f307ea33040c187fd0152299a0a0c41100160034061811d00ba02cc093812d868a01da093c1230835047602e91ad0696086c2a68a97032a32f207cca47010e2882074c11f010e281a061c0b301f21a140748127025a0fcc0e880c3010e0472096d02d0185049e00580b3001a243409383f307ea120c0e880871445049e00580b3001a049c075876b25a1049e20d812703a210641d683a71461049e19b802e81d303e4059836901d202a409383f3198a04b2093c79f01f104760ee8a1c81d3003400580b3028e02a407584df05fa0a2414582ab0036072c7508217023a08540748ec513bd04760e980e925a103e605980f9023a049c1358a5f148e106c1f981d1010e0772093c0f9023a002c059800d00fa049c1f981d101320162093c00b016603e408e800d00fa106c20c80c101320bb40e880fd074e07f2091c337067628da08ec00b016600341a5890d0222299c1fa880b147603ac26f82fd0ed60a9c10b82130fce27a207cc0b3001a03e408e826b14be106c1c983f314ce1fbc528411d801a002c2f383ed023a0d1403b838106fe0a2c1b08040823b002c059800d00fa1ff4660841b1182030419b8c9b146d03e60058147001a24344308a6701f203ac17e82e905160aac528801b039631b451740f98bb628ea061ccc5148502a60d1800a80e3092c2f38c7307010166176811e801b002c0068059033a012e1a28322801b02a40618071009600346318b7903a2082494f8b9a818701c4025800d01860fdc631841e8187012c631807100960164006800b01862e6c94f8beb240602ba061c1cd015f021c5ec40a980e2012c054825f00b20fdc0068419015a013c4648c63037102a6025800d00e2318c5a74071801606a4130804b801a02cc02581d107e601c463b8a5c80e3002c02c80b3038e02a2025c00d00b202cc1948071015e021c52292030096293a057c00b00b202cc2318a63010e291490181a1149d01c600680b314ca0fd416f800b00b20d1405981a914ca0fd420c807114ca0fd4054c79f14c501c6093851b13c205843b59118801b048c0068071023e02bc0c7800b035235dc0d2825f07ee016420c83b5015a013c4648219023a07345b68cc516dd0036057840b00b20d14038800b016600340d481a51aee07440548a18801b0164038800d068a02cc6bb81d1143228749018a17076a0cec785400d80b2002c03880b3015e118c6bb81d11432003407c407180e2002c13081a90186058c0a0805882c701649018fcf1aee3ddc19d8bec8187002c038805904c206a40618141810e4c446bb804f1192318c5e540c3801602bc0388261034a074c0e68218811b152420581811006077c2ce84d5053901c60578059001602341a280b3010e35dc0968071028228fc153911904a60bc42388fcf095e1f2c5238a27049606ec061833b18ee011c2b781d902c5050602c80af0166021c6bb8071011a04b41a281d30016480c13383ed039a094c514833b0376106c1e38225027e05040d282188283092c0e981411e2e05743458219027241a20b1c50303b502360578059001606a41a881631aee102c2a480b304ce0a9c88c88951f6a0232133cfcf14a1030619d8a0c815f030402c800b08221b640578267023e35dc0e883f7050e31dc5be428787ee206c7bb8c9b16f60cd45b6824b0749099e0578255018235dc0e983f700164c4447d8fb9034a00ac1338083043207a404e870d04f231dc48c40af81820a1c08f80af05db02cc50e886314450a1e04380c100b235dc0598183072604b60968a428307294c9018a4881830aa406041278a360fb4110862b0bde0efc11b927c8183030409380b30246288440d8a22824f030402c80870166049c901852f148d049e7e78d7714a103060058059018202cc0e38a230176317c50c83b501f3480c50b40c180b2002c0d480b3010e074c28d83511aee0584061920301820f4c52940c38ed6446451f40c18a3606a40b0844d04960d4411081830396) (q (ReplayFast.packedGroup 6 0xece12e83a71e490736114924c838b016c36b8451038a33140e643afa0960a1a1d6c371118a0cce802833686030b447378fe3067501461ae83eb0cfa0ffc3cb84fd00a20f9c27d861b07c60c0419984a30e21047e08f898e8003000475b42078002081a009c0010025016e000805a874f00042ac43a580021d52076c00101d90976000825c872700049734389800235ba1c1c0011a650dee0008c9e86f300045c8436b800226721b0c00112f50d6e0008aba86b30004505435180022d2a19fc00113950cf60008bf8867700041dd433780020ef2198c00107810ca6000833e864f00041e1432380022f22190c00117010c360008b9485ff00045cb42fd800226da176c00114810ba60008b8a85bf000459942cd80022f4a154c00117a90a960008bd6853b000457a428f8002292a143c00117c909de0008be684d7000451a4269800228aa133c00114ad0986000894084bf0004563422580022632110c00116e5084e0008b7483fb00045bb41fb800225a20fcc00115a507de0008b0283df00044fb41e180022bfa0efc00115d507760008b0083b7000455141d5800229ca0e8c00113c9073e0008a88839b000455541c780022ab20e2c001154d070e0008956837f000454841bd80022aa20dcc001139906ae00089ce8347000459e41a180022d1a0cac001169106460008a58831f00045dc418b80022ff20c1c00117f5060600089d082f70004582417380022ed20b3c001177505060008bb6826300044d5412d80022d6a093c00115bd03c60788fc0823f000405b8b7081b7146406d411d8c6a155a088c46d1b71043e1f586cb085103de0008a0b1456286c52d809b14ad0236000808d016e016c059809917ce296410781308133331400080b7011a02cc04c8be314aa4a7c1078b928133000405b8099011a03dc4868ac681ef000404680990d8602cc05b801300b6043c486840b0a920d2c6a485a10b3e03dc269852700721d92087c001011a1b0c05b80871792290494f818b171502660008099016e0d6c04c80b3000202dc2e08001016e023410b810f010e2bac52088b71536058c0028b32821f00044328a83143600140ea8163158d03f6000808717410266000808d016e016c04c8be717fa083c0008c6d172d026600080b3037e00040598217002603f410786870b72019c968809915e903f6000886514362dc45418ac7000a04740ea40939e9631747cb408d800202340878001011a03f407c80b717f22c045fd8093198a2fca049c00103860004009929f172a0d2c000826917f21f0c2a481810c6218dc2ce83bf08e64b42046c001023e03e40888001011a157c07c8127016e004c48186db0166296412a8cdf07f63ee40498f1f1bce0ec400190da811b047c07c808d00020442046c001023e03f407c8127016e2fd45818bfd011a02cc52c408d800225545cb834b000209a400987c30a9202340c08603177216741d884af0cb1049e7e7811e82470fec147411f800203e408f80b716e9047e000811f016e2daa08fc00101f202dc0fc8001023e1564343411f87f60da408dc255064d043e05b8be481fb03e407e810f0236331400080b717f1046e000930702233f3c05b8be6821f043c00080b716e5043e0008257016e462c5b540fd80021a8407c80b70daa03f40878bf317f2070c8e7852b069600040098148821f00049838fcf17cd03f6000825716d6462c5b940f9800202dc02d40f18d060b32061c571100903060008ac7160646c457540bb82f6064405d88f9059e3d1205dc2db038900de75080371ff902be0578aa10b922a02057c5c70b9e2a1a056c001131a25ec4e689d101362672054c001037902660008ad318da2c1203cc00112824a7c4ce4045856a0112032c3b1224100360fb8078801733ac000c00d0f8a0194006800b000203e44c18c6d041e25d2032c00d0131002e05687a1015a003400588b50176030403280a9015e030c430820f0819030e006800b116a02b40608065017602bc1fa89d90a36088412583ed0d3e17bc1df8c5f08360f5419a8166815f003400588b510ce02bc7ff89bc815f1b2428d8553174e176411b83bf099617fc2cc40a9815a003400588b501760fd40548c9b18da030a056c00d015a003400588b501e2000400688b507e602bc4ee886101f903c600680f081fb00046bb89da81f3260c983897e81e300047ff89be81d308244cf40c3841e267a057c001110e106a054c00113b60e4c4e940a7998a268a000c00118ce0302000c00d054a03040009197014e002c00681aa814f002c000807d001a2754006800b18f222d2000c00d015e002c000806901520fb40b980a6815f406406180a901d24abc05740e9800201a42af80a6818700346bb80988183003480c40018002002a054c00d015202b60d5800a8153002c00689d9001a046a053c3f31aee078204cc8b5001501e60fd89da80e3021c4dc406783a645ec1c04059833e3f7a025c32107cd00be2a6821b00ba32f2006c02f00960164005819d00ba04b4631800b001a058c038800b001a058c02e814707ee021c033841b08320cd48d582b100f20ecc5ae407988d2323c00d406787be019c5d6407187ee202c5d14059809600bc005819d00ba04b4005800d033a058c03880a918c63ddc19b8bbe809700bc04c804b1eee0aa403c800d0bf60fdc19d80590f3e) (ReplayFast.packedGroup 6 0x2b4874900901fa08c411382af06c206e41b58181013608940f3847b2572429c14840e1a4060384104816e81c30a9c1d084ad09364a5c1a1807106c206e41b59151030102b62048c670166057407080fd064a0c5c027810b214e180c1b0836b015a096410881c28217102463380b302ba03f4148847b09e21fd408586d90daa18ac0fd410b88ee11c42cc90e106c201c40c08533021503f68c283a109e20a42070c0b1003a05740598c670812083410486f902e62fc48c283cd18ba0a4423d80fd0d3e092c0d68ff71d8a03840df40fd8daa0e9c87880fc82e7319c10686f90162057487e8173003a057405988550daa11440e1417382ba083487e831718ce02cc37c80b1003a0a4423b81c300e60c240a140b182ba05cc102836503e22fc415780b10d62442c0bb417382ba10248749009046208cc8ec818702e60ac4026801a82e746140b983a0830f0a9c901900f095905de358919102e713c414b415d82ba02d420490a7042a02cc0b7c22502c7021c17e415d842e319c10a820f0166180c05a815b844a0d841b5883f038505561238161047205720a9c569061215b20a7c47309d244cc277414782720b047034143808e053c97b8dca827304b409782d7057e37e2097c2db05b212fa096c187209a0b741638f5c8227089c872410b9f5a3e942b38f8681ef02dc00540f3816e01c2074c6750225022e365810a80e301c44a180b5067d01c6074833f01e6275c03889d3260e48dc04380690c061e344dc40718116275407989d701d20cfc107899f18da01a4323807081e703a419f840301e601a407b89d30c4e021c85389b881ef03cc03480e9067e3f3c4ea86c100a201c2079c33f01d203cc4e98fcf12aa27544cf80c912d503ce19f8551253e267a074c0f313ae03dc4e9811f235203a2079c0f3067e047c09683eb0d8209247f685e10c8a267c94f806912d60cfc360827f0f1104b619f811f01e60fac2f6412387d6179207bc11f067e4414079c9d501171eec12a86870d12118404589d707fa1a9c8e7929d24ae12342d384f3005601ec3ac408b84aa022c08f833f0f7603cc03483fb253e444c055899f0736154482589d281e70cfc3c989b92096145a045c08b067e021c7e789b913a603cc4eb840319ae267c94f879300d1022e19f808b13ae1b144e98fcf04aa1eec82589b90f2601a4048ccdf07f610b2045c6850f7603dc07989b9010e047c344820b133e4a7492b91cf011602440f584f302de050a079c3fd067e0fa433a86890c520d5407940f78d421b4a07acecb1e9205c471340e1a5de038477e82dd1dfd038616382c91e31037e62e815281bb02d4499408183ee017602d81fa80931b343314041867e14340d5402f80b61b6a007d2290a764882005c0b3001e023410a82090016099c143929f0619002e017800b0352003c04682090166016c108804107060d2c8cf81d300920bfc134812306f1012602e82770092068a02ed29f03220d64024c0ef0d120c24760402f80160d2c0d4800f00b605148d6854d00ba086c0b191eb005e1b541968265195e0aac283400b801e002c046401f8a1a0682005c01f0166003c02d8211042a082436d8041010212d42bd92751e66037c024800a8103082410a8211003e003c040888124d1020602d86db010246b400586411e65020602d86db233e3c9c1a2825c8093410c688401f80de01d40098209033a06948cf80b300b6085436d800f028e007c02480dd01be020206ec4e920864992040c2472489012600f82f105e60aac024876b08a201060ed81d1253e073a00fc4ef04ba3e047c78e651c220b64103826a801f016c007801300ea06940d4806f042a232436d817309de09747c08f8f05b23842007c0810696007c0078041055e0a9c06c832500ed03662ce859f027211cc3a24041869610148d5839d248e0d941b1804101c208da007c00f0696101428185190a26056c0aa801500ee03641ce83a1248e0d8c31183e303fe3f6206cc5130a32101415782a7064a036407a8363073e055c1f188e8803f02041a580b3080a016c06e801f02c2140c28c85710b0a491c402812f055e13b407a8211100208341b1839f0c0603dc34492370315037620287db02c2036613887d901e9007e1a592c900b6007c067c59d0b46152436a401f8a2614641a58405028e01dc0e680cf23b2006c00f8c5d214e46141f1832511d10206202814700b6020406c817301ba05840e6868123b205dc0c7855d0a3e36e4113844b05f247b41dc812d214d063e0a3847508ee0e0426682b1077105de236803d0425037602d808101b210140b081cd0d024764020801f08ee31742ae851f1b72429c8c2822708960374096c12d0db6414c31f8201041a0712096c627042e22240e240dd8cce438206cc2a7068a05dc178811102c1020606c808103e20d140209294810303640078405028e016c74f817301ba133405d82b1061e207400d88bb191e0d948ec87f5010208a41ba83ba81bb04e4239821281b3003c02d80dd01c2036400e812d2232084c05d8173831e33140b94213887e13ba096c23f080a016c1a2812d055e0c3c18a84eb0776429c3fa92e9076621b428186890552021c10943b380b61aec36b867107650eee1cc83ef070216b433085f8825b10141d09185221e133407ec0fd02590ee600d816118ba007a1dac30f07cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1920d7c2bb00c906b615c806483570adc03241a585ba01920d0c2db00c9063616b8064830312dc032415f834e057a0b9c0c1086501463608050824f1274093402d805a05ca088c5710221036e0d380da823b101c08e417f87b204da0bcc13106cd05be01681730e461cec0b8849109e614fa0b3c2cb00c90306229804d0172002c10a84070c4e016c85380c082bb06bc07b81b480333fb400c8696829b083c10b90fa80c310147da82b1029a018403641478b3a050403840f381e604e20a0d06d039a41b42b285671e5102ee05d82f300c904fe19c8064826f016c0204131838a0fac020411b83de046c098820f03f104c608d805b01024a7c14e821501823314718835d02720f2c3618c7d02f5046e02d80810db61b540ee8fcf02620754343904b0b72046c0ef83fb053a0d2c2a4921f06ba480c8e381f909ea224c1bf838100ca0d6c35784bd01de43f47684131810207747e7821104bd04b60058040824f0b9409b400d801a01a2091c2f1025a0192084c5a708910216266806480ff0a14032406b86ba3642032c127016e021409f80650212157c03f4065824e01ac03280c912c501ae084806b0282049c43583350d820fac098898704921d4409185e11fda269c2dc850325b215ac034852b0efe1e244b14131824e1b0404389a7016a014443d893a80d701ac09341098262059c4d8810912ee051c0a08253024e412c4d3879300d202440ae41678262049c038918d12c5051e0a38167024e47a43c84167826226b2048c6750f4a3f3c048415f8d8e100c0c64147810a04fa084c085024e04240938799028e26c48d68ae4828f049c42c807d198a46b45704085828e04c404289b102de01c409380871f9e269c43b8140828f04c4093814702bb02d449d4147828e01940988987235208540a0414782620572042c12702de04c40b3814702f228dc0af8085174505e63738126810b049c098808482df05bc0988107127505be0988257024e33144d881470282462c0d040c59b2a0abc0624167816a049a098c0b7024f04c4005812682c7059c7d381631f65059e0b3864b0ca23e720b3cfa90c9a3e3a0b1c64f1f3505760f4815d130d057e0a0813102b70ff413186a724ce180c0ad4141935e02dc0a0415d841201920adc78d00d102160a389af07fa095c33b8fb9010a1e941469256828f1b2c324868502b60c2c05b85d7028d056e05b8962828f26c44c39105135d04fe0b38109816e26ca07ec25707fa3ee48258fcf04b503561e68e4e819b0ffc30b40a191221de4627407f936201f6662807080d702dc8828987016e02d42a88065010e24ec4d3929f0c8e01a2032c321016e265a02fc26d2379007e00f83508097033409240418172010402f81470082017c025821903860dac39f804f00ca0d8407e80ef0fed0196035873e8097017c02081470422017c020804d03f608941b581b91f9e0174034873f0c22075c09881ab010e0bf40258cef1a4e4a441f6840f0cfe0284032919102be0812032c07f0b160f9c1bf831102fd012e1f6824b009e09bc207867f06d60944050852b18ce0d840bc813f048a01fc025405f841a070c104822500be019461e820100fa021c17e80e507da0cac0db81be80bf082402f80658302035402081b902de4c1c0d291b280bf082411281c3008206e439f80650c06080431c8069010e0bf40e5807d0d7e04e48a281d70b7204c41c0917b05160a2402f8c33036a3b1203ec04100fa06e2032c1b919de3e540cb808705fa2394034832500ca1afc03ecfcf0355019629581c3037204e436d84b907da15a42b68503066a1a7c43485b900ca04c2020c0b903f6083c020818102ba0daa020c04102121b0c10b8c3d0c0608540ad404180fa01040d5415d98da057403440418d0a0104344411f8d9a1cda056c11f03a22ffc2e98bd880f346a410a833c80bb01740d5800b03ed017602d836b0272058c0dc805d0d7e06b202ec05b027201740f0805b15260fb417e81eb00f202b20f5c05b15260fb417e88ed015907860dc836b035b06048d4814704c1058e364805b042a089402e830b02c5051e0c083a5236603561fc81a080f3035403c8068827301c407b81e0825f013405c412d825a04e409781471bed02be05781ad1561079e21e828083a7458474241d18b92173c5ed41cd9e42158c79141c587d6016a0dfc4b51b5e49d20d6c685015e2a7c2e98a84835329d42868a78834b31ec03441a1809a01a20cec34900b5063e24e91f4830f3fdc5ef41778d9e313a0b9c491226d042e1488c5d08cd03861f490d88163109c92340ad810e0892026c0b50099026e1b78300809b02c402680b3044a0134070815d0812028404d818302163f3c8c2818b055e142204dd0e902ba319c056809b010e0b7a04dc09b010e0ba204dc09b02e502b687480e102ba02b420490a7230a0abc95c838082e7021c16640b1809a02c2085c1fd010e0a92026c20918ce0e0c070815d01660e94026804f01f9013605980e10302323c056900904661a9429587d3009a0ac400d8b8903f503860598c670e7e207c3c5804f0c0603f439f80b182ba02cc05080b0815b02cc63380ad0e7e207c3c580b5009e180c07080fd84220d841b582590385038605080b302ba02b439f80b5016306e41128fcf010e06ac45282fc815b02d40ae80b318ce1024058801d01c2) (ReplayFast.packedGroup 6 0x2c52018c49d0b22139c21e81b100423c741068643073223444454029893a192487082610abe16442c2800f1e1e119478884f30922192405e903501a21c4c0f487690baa16943038539221a3c5200cc06503ae19240078ef91e2e3b24870831712a2161c712803f0de61bc438e8757206a00b4794400f9d0636dc0078649003206940eb81c500ca3a140238e7f1cfa127408d9080803300646db80251c6d00660188e83001e0114746864d1d163a3c04b8e851b6e006473f82e305ca39f402382a71b6e006473f849d001e00a43248069060a016c743817d0b0a08446e44031801e3a0c0148db70136025c7428e83001e0114746864d1d1611bc04a8e7f05c639f471b8e83001e3a343268e8b1d1e00a43248c870062109421080b70e9a01a43bb9205225216bc1d140459b6e03f404e80971d0a003c0148db71d060b8c73e80450dee1d3c018409d823236dc07e80971d0a003c0148db71d060b8c73e809d1d1632341b687390e9e08c204ec0971d0a0b94171800f0c92451c04e809f0dde21ac07b86fe813f11bc24d891707d2482c37f409d812e3a142378db7001e00a43248e830296026e1b4823104d61d4a04bc00f1d0612bc3278e8d012e03b4741800f012e00a404e82e1013639f204ece83001e1944745864f1d1a025c71b84a70b5a12bc01486491b6e02ec23d807b008a1bc437b870b0e9e027411881e906d24ae42fb886b0295025e07e8db6801f36dc71b80251d0601ec04f81a500ca3a1473e8471001e434c08c8133012e02fc736400f9b6e3a0c04f81a51d0a38dc74690f3037a0464099800f03da39b20decdb71d06027c0d28e8503ae011c23f8e8e813f38dc6db80951cfe0094741809f093a0b8c1728e7d008e0dbc10d8753060a1bec7438045023205f4747409f9b6e025473f8e37004a3a0c742837b1cfa0b84023809f21e603b402286f721321d3c3b1821b040a0dc42b381d31d16077c743409f9b6e025473f8e37004a3a0c114874b0ea61c2c37d9221013e0112076c11901d9027e0f48119013d03f600c8e7e812b00646db403186de08c2014c649005243cc71b40299d0607440188db7070e00a2018ce8303a23a143278e8d00620e1c7418db71d0a006471b8e7f094e02543288e8f07563a2c89184ab22721b040f482091cda41dc92e84cf1cf902566db80191cfe0e1c7428e83034a025409e820d1d4219041a0855b10b202dc02381d300e102566db80191cfe3a1404a80eda1ea3b1204ace831c6e069404a820101da39b204aca8b012a02d44f340ed83d2497439390991b1100c67418e37071e39fc2538e85070e03b43288e8f1d1644c425591391d1207a41048e6d090a0dcc0188ec51d0e040c22c85610eae1d7c11940ed9d0638dc1c78e7f01da0804750830d18ce025413340ed827a3b140de40299c6e009400c8e7f05c639f41728047093a00a4747817d060a3a1a014ce8302320834479908d1d15006674181c51d06082c14d80190052081c0914029803203f408c80ed053600a47459147016e01a41ff80f7230a1bba014c0290405081e2138e8e81fb00a402286f120823a0c71b838f040d00667478029003239f407680fd1d16080e74183711d0608c43a59041040d03f6332829b1d0611ec0a5836904621d2c82082130912123c24b8e851d1239b417380fd0cd1052e09b8ff281db00a47418e8d053e09ac3a3401985363a0c14182eb01da0d3c00c8e8d071a0e84034401985360a0c1778e830032192432f8e8b06da32347f1821a80330a6c14182ef09360bac076834d00523a0c45c8c8704ba046426e88f3008a3a2c37886f70b5a41043a7808905023cac10982311cda123c1b48e890dde17f427c84ff07d6092400c820302950a061058e8284bb0a6c14182ef1d06451c745836d191a1ce43a7825c81db00a4076873d04d71bec74e425d8462082e1c78e3681db0a6c14182ef1d063234745820b0c92197c0768e8c84170a6c14182ef1d06323474582eb0416046408d846f1d0613a48a384451d1a0e3414f87430e9e08c41b481370bed082e7418c8d1d1600a402286f120820a7c7468e8f0416081c24783872275077e27c825c82af005c0f683848237164474740fd8266048a07bc34d023d020649e80b705d901be09f80fc802703dc040806f0026412c10a81dc81fb06042b7406f80de01d607b81de80df02cc07b826b00de004c03a808103ba046c0f786870d1203f42dc850302f60d2c2a49203218a402c2cc8157246101d607b807505010a1614e808103ba02440f7428183f20a7494f81ee80eb0824009406f8026016c07b80b30db6082403a806f072614941c48d8d1c66385c7cb8f851cd21e9401181d704ef000c3788e9c84e3440c228426b842a004a134c2ed05d2333c1914263812a02aa130c471218d097625080c684b30964038425b84961e2465c425983fe06044ac42538cce1fd2128d23712b909167778eff035a3c6211cceed03863ba211bc30d20960ba2119c2b5098508c615a833a84530ad41984225856a0ca210dc2b5064d084e15a82a284170ad41504207856a42aa102c2b508550196169806483ff12ec03241fb85aa01920f8c2d100c907ae1db806483c30b3c03241d785b201920e8c3b100c907361d4806483970b2403241c5858e01920e1c2c500c906fe161806483730afc03241b5857a)) (q (ReplayFast.packedGroup 6 0x5cc09a8075013602cc1c48141046e09a494f83ae826b1b0c805866700260d2c09a41738abe0566059805c80eb157c03a921f00b901d60ac80748283050434341598082002c060904b03b901d603a8040828302042e3826681a7034c00f90c680333b1400c8dda827316740a0813882af3be46f380651e3d04ee70d80651ead04ce36984f10aea09947e940f381e607140328f3a81e737f40d68df2813f06d47b34097892a055a022c0451e7a37ac0e28f34808b011403281b51eb501166fa81ad1bfd007e09d80f308e2137400f809f1e15007e239813b08e2137400f83170032011477e401f827604cc238846d09ae137426d8173003e1b6c02d8158803f025c0208315033a007a0b9c34902b311cc09d847109ba034400c8159008105be3698f1e82b3109c78f40f382b2135c079416d82ce0784704415989ba04fa0a5c1a102023fdc7c6412f827607d208dcd4103423552084ce09037e3d92009c0b70025041600382b28207040c7a381a51e99040e0fd80651f1904060f081d71e8d03f67c781a11ef903de07b8ff701d903de1f4812e81db03b47a58f7d03c2382a076c0ed1e86075c6f940ed82ce019470240d38af213ba068c09f1dda3c2c0f08dda8167010402d817304120232000c1dd0002412c0fb400180020a12050c18103a2196204ec52507263cb204dc0b30081025e77c8f09036a379a04ac123084e00a404a81c503963e3a04acdfd1ed206947b340459bb606d4776403d848a08e40d781f11df900d60ee825f1f9e07da018ce1103e237ca013c317004d00a67058e11038637f2013d10309b1006600c8029093a00c40138317006a40ec641800706260c3c18a8193007a36946f08dc71b5a05c40228095032a068c33383911bc9025660d8c17068e0fa41a483e700d20d7c1c88de50cce190c106910e808b2ebc022807f1ba900f681d800700ca025401e8baf1df1025618a849d19060c5c23f866f0b2206c408c84e721c23bd422b8e211de63bc475e8e4b09e605c40b781050d42079c77b403d80ca0c5418b8c83032640ec003803d012e313c0ca872f1c423bcc0b88ebc807b019418a903b000e320c18b8667256200f400f834b09ee01a201ec3490e5e23dc03440358052009c18b80310032003c1588405061e0c5401a8065007a025404d80a10cda4ac404e8d95003f064c79687d5003d028618a80650562101404a809b062e025c04ec34b189e010204dc317032612743378591036243844688e211de63af40b88194807b0c5418b849d017a00f423f866f0b2206c408c813309ce438477a81931d7a115c7108ef31de212440b8802d09e62cdc390871d0dbe17140694097a1c23be201ecff71df100d601a803d1fee375201acde11b4a306c60b840501c202540c98dc702e200d40ca409582661b84853403d870e00f2022cde1008a369201ecda5007a36b2022c1931b8e05c401a8b36807b0dbc05e802b00f60cdc13c874c804f00c401381d70612377a013c00f00623c3c2328dd9013e11c4014849d003202f40b080950cde098427384ed03ba3c443638119026613cc58790351d821c4c013849101a21d5c2ea81c1020218540b640318052127400c800f0a0611b400a83d10062025c27384ed0b0a15c408c809b013a027c01e8045063e10147fb8369203602840eb8f13066610c2050cde303b208843dc81dc813f027c0eb81671ba9027e6ec80651dd5027605082868137127423684e70ae216141c380390142011204bc029006219bc04a403d8a0a3172018c46d093a161c01e84a48053025c01481c5035a375423880310b0e317404d853d09ce3794340838d01f20d4c26280688137071401a40318052071404b8019001e377c0b08031006b19bc6f34031838a06b46ea847112a2378424780311fba139c2778de5093e04641c68dc7206a00d411e4029812e00646eb80651dd211c401486670a7a3f740b08031868e0772014c0651dd211c400c800f1e0e00a42c38c5d06d23c2423f866f0232139c22190cf02123c12014c1611e1219bc21381dc8033003c05e8649003200a408c8133012e026c04e81c500ca3c1c0188ebf1dd211bc24a89511e123c0c2c881b10886433c7808465206a13cc06887130c0e175204ec09703d619246e38dd71bca124c3268dd51bce378c23889510b2206c46f08443013a433c6ef409d892e00d405e8465206a13cc389875702b2181c081409b812e0744324800f0a7a026c6e38dd71bbe00d424b823d2069026e324849b038a0194774900d2101025e04b8dd9038a3bea04bc1b903ae375a04acde703ae3c5a022c077008100a601481d7038a3bec23f8f088053375c0dc802880633c143268f068033192400c90fd0062075c0328eeb08fe3be2018cdd502ce00a66ec847f1bcd006624e8649001e046409980191b8e00a46ea816708d6376418b8da50062139c236846f1bbe378c02283151bc1011605e8491005a13cc39087290e1245b2018c5911bcd00a632480291bb243841848ddf0b0a379a014d0e1062e25442c38da51bc2377c81a8fc30059006609981190c92075c032801900523af4760859121c100a608c8133003201940eb800f017a00a4775849d0b2206c477a864d1dee1924273846d1de210f418b8cd3026607ac0188e2102321924108820d20ce3bcc0c98491005a05c427987290e12) (q (ReplayFast.packedGroup 6 0x3ae200800081c70fa400040b7816e000206fc6cd0001033e3638000819b100c00040b98d82000205ac6cf000102ce05a800081630d1c00040af8d960002054c429000102962138000813b1094000409b8846000204cc4210001025604a8eed03f6376a017c02f000102560d281f11ba9023607c868080bf017c000407583ae3e3202dcddf1e1e075c78d40579cb6064c7c440418002091c07c8179231a079201ac341000100be21381ac803f19740004019812a000600c812d00010066107801900820854046401981820062005c4ef003e139a000c001008200bc00981370139000600582150001002e000800b01820234020400b8032083c000c041001600d408c80410002015c05984f480af015c0bd403580ae00d400c820d038d00d6020805700b600d40ea8211013100d6000826d0a961484317811d00820d2c03a805700b60754108803501361df4120810d121e140204dc0410696004c26b813908ee02ea01ac041002604dc83c88cb08ea04e2000c05700b6000400c81831f9e08240fe40018a92015c02d8041069601d401a809b002604dc34386890b72140c067800106ba0dfc1c086af042243f201ac1370069016e2af813702b2062a02bc05b0136015c1339307051d015e1fe86a100ae04dc36a80410696004c95e852b0291016e350805b0031028e09e8ea10245006600c80410016026c0f781dd03f246a40bd4079a076001c85f405d844a1bd46c440379eda07147cb401980ba085c020834b006e004c27a919f00f2029418c8ec509be028c00c40a5839e071c63681da80f301041a5800b0026322c07580d0806f010402e80e30696150c0058079014a00dc7509101211e224a052c0410696004c10b81d501a23a7c00c83190147075c2d8407981c60d2c00984f50a9a2a5c270818701750176020800b002604dc05440578082004c09b805700ba157c00580a880af015c020805b0119015e10481370316026c0c8807905fd010e0d28efe807b016c05c804300ae0d1c40b8c71041e06bc01e80a3014a02bc106815c815f05bc06f8f2703e23be2052cc710a4a06cc18d40a3868e108c63887950359018612591a51fda1e242d687d8807b016c02b83470172018401e820d036d00f602b805b00c2108c0218347017231c4051879504ca083c0d7803d200208ac1048f5323490186051805b00ae0d1c1078423017231c403084050412092c08b8fed073e18cc3c440a380b6015c1078347017231c40218209041a14a405181b11f36069470d40a380ae016c0218347017231c410781af0a5220bc7d34057841e015a044c13f00e1018631d92f880af010c02d80b9080a015c21480cd07d6082407b819d20ee41cc1068201036a114405740578086016c05c804d080a109401080610f820e7c30186390112046c05d870107ce41cc2178c5d05220c74104820d0b66015c051813302ba051a051c6cd105d015e02b817c8113010c06981af0b26061c068406180b602e402683dd06c6028c06981af0b2616140588cab00c20abc044847101a1028e1b183dd00b6109405180070012010c05c804d024602ec10482af20e6083496e80a510de32ac03681890da6096c0858693036e051a0c4c0bb0d9a06240cf80de8313013c05d907307c200841268189105e015c13e925714f5029605d9073014a16042b980e4814b048c1b180bb25ba0e5c00381bb032e41ec12c80a483770e5c08586d31fd205744168071027e411a0b9c1a5031a3762052cddd1e1a075c78c40a3841e028c02d80d5008602940d78baf018d029602182930175028e3f981bb02e60294051801a8377016c2028043017210a4149819c836b3e9c7cd818d1f15067607b80ba82e7016c202839f0f821fcc212802107320bec44c40c78b260342021c05b018e141410492a90c760fa476a835d080a365489e80430c4a08348bb811a818f4aa431d805b06ba1fcc47083e91daa02e42028347062a0c3c01083990412365489e80c720ee083441081b712a502e605b805a81531b5c04e405b841e05cc026805b2552082410682010172004c005827324ea075202dc17304120104009805b015105ce107819d11ca05ca0d8c0af03fe02b20d7c20d09dd06b601881a3045e07ec7c741a3834a01947a740318062382a0cec04100b600bc03a86d4832b075c0dc81671bd105ce04d817283270614023417f998a256a0bec251126105ce36a805b0171056e277801f1fb9046e08d815b1a8a0694612415b83ae0634617411b823630a20a0ce5707223dc209ac9590c122572072c16101bb01044b680e501ba25940a089710d8204d206ec96d01ba01a4020817312e2056c026893282e70104028817c81cb010406e806902e62594072817d8f2625ba0b9c96d01ca04d6825896e81cb0374034896d01ca259402083eb07fe02d42148933066a04d4038808712be3fbc28191890422252a0a0c041016a24cc04391a912be08244b040e5808202d4028893302b625c206ec96d01ba25bc0a0893301230954825809081bb03744af896d0082092407289610c8a4c1c4b84141816a0102072c0dd12be4a7c49980e518da25c2072c26f02fd03764b6804101ca258430881bb03e60372072c96d00823f3c983808712de25c44b283eb08061b040728c6900e210a43018341014104d61a3834b218504960ec812480eb) (ReplayFast.packedGroup 6 0x11601c804500921a2428186870b72008c06e867504ae1e94983800512fe067c8bf8161105e019c4c840498072004426f80b506861a2428185990a56204a022c03907f202cc9838945042a24dc04380810d12038c18180e8807302cc01c80b5019e276c0488948807300e494f8045134a004409c89bf2096083c4ed404587f63efc02780110686033405483cf251d00e60598011068625240668179127a412c499821f1289008e02480118162004401f804d004601140b78ff6804702d401c802301a205da026c011016a00fc09180230175004601f805300b202ec00880238322038c0a84011807e014c02c80b3190600240268009002202ec74f80cf016e03740d383090286008a026c04d0175016605b849d00b216142c980d301b2039202cc07901d9014e0298123008a01dc7fb4053824616142c98045009b3a7c05b80e48047008c0be403f807e01640298291009a00f402d86ab01b6086202dc04d016e037202cc0b1007e03b404e80b1007e064406380ba80a70134058811e809b05bc01f80b700a610bc74f8ff7007a02d410b8671018202c4026810a80a702c405a80f70152094c05d403f8686480440292c90af2035200bc4870982414400b40378366011a016c1b703320572011c13500d100460088023005a06fc0e28f7480230044011802d1ebe075c084402d8022008c6fd8e0303720422011c011005a029401b401180460044016c0a51c2d004600880a50045004600880651f2d008e008828302da01640328e02802300440118d6d1a1e11c41e84023807e004402d80750046014c04a8e9f062e0c54641807900e600b2011c053012a3a7c18b830f01c23fdc7c68eaf1c5e3e84731807b017a008c0ec86ec80eb016c0528f5480b700fc02d81011e81016e01f801100a6016c03a80e11fee3dfc0eb814a80b700fc008805b00eb01e403a402d9d5e38bc7cf8edb1f4200b47e1843080b70be418e831f079e00fc00882af00a6016c03ac0751efd016e07580a9016e3a7c2388ff7049e20d408e80f10b5a143c7ed859301c900fe00880531be2383461a847105220a540718007207603dc86c80f1061e4384054859300b50046029803f1be230d4704818d1c0600447098095885e03ac187901a802338240c68e03186a12bc0298095002236c474f8dbf030e320c0398184812b169c74f8dbf1c1219440c68e03016e0dc422480b103fe01c201fc095034206942578f75007e320c07d8ed7062e0c547158e9f1f223aa433d91930e4100fe0d281a11eea356c02980f71d3e3aa4090803f01c60d741da403f9d3e3aa418b8e2b085e00fc0958f92812b12bc081408d811a02546fe81b91c0902560eb81c51ec102367be8e0b037e3d9a03bc0e3032101667a3816d1ee9010e021805880db1264005404380da0714021406d9bae070c6ee40318062068c7c781fb1e9501860798f4b013e382a02ccf191bb6072c77e4047812a3bbc78c80651bb9002605280090132006402380d3008a31742c2800b0d021a2c24040478012029400c846d0b0a026405787650a3d00260238c8300121a2c0ca8099013a0294010811b01763a7c62e909306ee001c6c887010566033c05a858d00ee090c09e80b304123b140304047814a01aa004c0b7008e16342b980df032a027405280bb1d3e3174849837f023a0024003915b19060acc0c78059016601b202cc7bf044e0162023c1950132027405280bb1d3e3174849837f023a04340038c6519060acc851808d0d02039c197808900d202bc349804f028602cc0f187dd008e015c0ce8f791cb23b3c42e8dfe833b07441c58fbf13cd015e02b8f7a832b0264052849d08da161400580af0a3e044427d806b0d7101160228195008a06746f681ab1bed067602281bf03c23cda0c3c09b120103462be80d0823f030c08e835d17e2051c08a80cf023e03dc85384a72572082483b411586ba48041ae819d023a038c08a8bf102361a0c10e92a8822b03dc005815b111d030e1ae819c80d701ac08a80c325920456035803d030e02ec08a813718b9045608d81230176047c07b81b501c64aa41ae811d028e045440384a70bc6111c80d41b598ba02ea0c3c06b0b0a16242b88147030e03b2035c0b701ee01ac08781b1826e0854097c071198a20ca085c6030cce19940be8271024501ae07b806b026202a43458693023a042c0da812f110a1e22097c0b7016601ac0d881bb01ee04c405486930d160474085812f259106ee07b813101521a4c345811d021611dc0dd852309f220120ddc4770532001c07b813101521a4c0969271028a40f426841b5855a4a5a0d8c06b01ee04c405486930d16047488c810b8262042c05d81af8016056c3f6406b81ee1a040d7800b023602ec62e80e300d506be96481111009018674c817c8027004c0db400180c200020d6ced50001067689e80008093012400040c5818a00020afc15f0001035606a8000823f047c00040e181c200020bbc1770001065e40880008117022c000405180a20002087c10f0001064e13a800083232244000418b8f3200020c4c5750001060e0e4800082f71a8c00041798f3600020b7c877000105662e880008293216400041478a0a000209cc8d7000104de44e800082671544000412d90d6000208ecd950001045e627800081f3469c00040c98192000207bc3ff0001)))) (q (q (ReplayFast.packedGroup 6 0x91c00a80690412268c108895b097200440a9802f0a563f5402f802d0c0626f40338654802302dc002898100e200444ad8155097203bc0254015816e4a7c10489a28017001405b8031128e01c44c98087137a00644c0801d12b6002c034929f041a029a005c0b7000a1924038811d018604541218035002a002a00ec0b7000a01c432484b902d60074034811d018641dc954401d84aa444c6648171024a245200cc005016e00c44c98071128e021c4de82550f8e192406e801902fe12e40a9852b00be056430180230caa0d740ec80690252444c66480a1004a09da00cc0b7000a19fc324820d0336268c11f929f00d204740618019022a41dc00e91108063001405b807c801b02dc00280710972192493d800d008200be05b800500e2140c03583350add00b600280b701d601c44ad8011097249ec4128152805306040e88652804f474444d402381c6201a010c03509a1007617080948033038c8e64017806a4a5200ac0b12101004e0988c50802300140ae400f84aa02dc12b8948800f001c075810e800303ac098800501720144060818b04fe00fc0c18001006d001e01a80068017060405b80050112038c00581d100d2047c1ae8019014a0c3c6bd874080173dcc0528f8e8013002c0048018800f02940034009802e004410a820f042e002c01780b7062a0c3c07583170162320c8bd81510012003c11a822d0eda00b4045804703520052007c0e30c01002605b815122f60c5418b80b119060ddc0048027002600b407c811304761a040824009816e0574762800f001225340ec8f24802f02dc0058011042e083c10a80eb017645ec03480051906054404480e3032e050c0bd86650cd625744a7861900ad004600380b5015e02dc0d8400b8cde001e003808d01da002c00880171f02075c7084017834a06347024011811a03b400580fd1c15002e03c81471fed001e02e80070062002c7058f8f00223e747c781cb1ece359c14180b1016e008404a8e9f01d60c5418b867102c63e6c7568f991c5a116c2d38121002e014c85387f512b2024c3ca821100e9005e243805d1db2117400b867b02e21c9407f87310a5a1872008ce0b03963d9c6b380b700420c5c0c38e2d19060c5476c8f99091605c402a400b800e01740058011005206940e28f68802300440188021030e025474f8c8308a200740d28dc5030a386a00ecfa7030a3ad2008cc41034a35ea005c007006202dc02e8011072201a407b90a70ed610bc008839102c6002a008ce1d034a3ea2005c00b034a386c1d68dc480173e9c1d68eb4800f001c14d8061016202dc005801100d201b47ce866702b500460d68ff68017001c14d80b1016e01741c78069035e199c1d04007816202dc02e80230076001c030801d1d2e004403480450016056a008c05d035e0e84005d10f0cbe04640c28f6e800f008c003830f202602c4005803b016e008402e820f013600440318d1d01c20e647ac80b100161274336803302763b341b881ed1331018e09b8ff6802302c4005803b0506004201dc023000e02c4010805d1ace3d9c0059013061e03847fb803a804702dc02e80231c163d9c18b8e2d00c6320c76c83151f3205c42488055817e00940348055098e1c0c047914280c70174058800b217e00ee33683870162002c01d86671f3900ee7cd80b10016192424e85a700663b6404b87bd024e055a019c03b0299008e85f802300c202c400580118cda019400880b100c2002c1c38649004204ec1b683370e961dec620849d00ba0c3c18a82b11c32026c1cc8e1d091a053422781ed1ba5004603080b10016017400883910cce3872011c0b1016e0174030800b004601a41c886671eb1008e05b806101620c3c0758d1d00420384158809b0066006c01180630366055a011c061016e12740008023025d017602e8e5d006a01ca03ac561015901ce73080731cca06946d9407380ba397401a8db318fe32047308065038a395472b8ff700f2038c450405d860e39540398e65060e395403a8db3000a04e400f876b026238f409080771cd211dc6dc8e6b0aca017203bce65016e00142b3807080eb01d4732818d1cc101d61838e5500e7398419a80eb0152038c039813105c61abc08883091cd101ce0c681671cca3fdc72a406d872a0e347304037816e00da033c5b90239011e7a881608087078c4154009808612bc036831500ce378402385611bce00246ef4047982e011c60d80951d3e029418a8de1062e36940028671041e388c0138ec51b8e05c453f4067800a02dc04481a500cd01b60b98ddb03423c2a033cf0b014a3c7a021c4af008600d4091405b800a053c05d4059817200fa029c0351905013609887948093251408389da808b05047b3403f82b601b4688400b893a002a01cc9bf0756276a011c005042a08442774005800a00fc008c0b700d1001605b80110686001427180bb042e008c06680cf02f21dac06e81490022138c1a1815f034e028a011c023000a00e410b89db1f9e08444ca4039800a085c1fc80050d4200fc106800d2365008e00280230072277410b930713b100e601180b3128e4a7c0224005804600e4059894707f6095400289dd04c601160c989a2800b00e4011895b0166251c3e38045000a2602022c02300724c1c4ec80b50166251c92b804f0a9a045a01cc0390d42012402281351fe1) (ReplayFast.packedGroup 4 0x1a43b0800d137d004605b86490016252406e800f0496000c0a287cf02d2021c04189bf016e0014038864901ba00441fd8069022a030c01a81811d3e00bc0b240119f72131c7df400f800a02dc00880708007001405b800b00e2000c0078011998a2772007c005016e000c0388cc5002247444c04003800a02dc005800f00e2192400880130f9e260c17b801504460f1c33c80ab1f7e00ac001807b009e1bc413c83f10e42006419a813f002e3a74034929f134a006c295816b02a642540ba401b81d602dc00b8069065e456c19682fb05f21324155801b06fa00e46154019800a02dc03884b309621b8a00ac005016e03ac005800f00e20044009864901ba092c00a8089030201bc2b68503060614ac0c4922d0b72006403486550cb6180c0f589bf018a1c4200cc3fb199209ec0144015800a02dc005800f00e200440098649003201a494f8015134a14ac0b5820d12b9006600280b7006a008415381150085005607580b7006a004c1fd929f22262694027832f22b60cb426482f505f60be415583c900360d5c1be89be802702dc00280710cee1e940134011800a02dc005800f00e224d44a4853324561a940a980690c06329c0c0400b800a02dc00580b90c9201c406e80130a0604b401a806e8017001405b864900e2037401889470016)) (q (ReplayFast.packedGroup 3 0x1c4ed80b9003e001405b8003000e003400789db031625fc05c8369009a01fc02c812d000201a404281cd062e320c18a80f4801f001405b8071000e000c35080b30091001e003800d816602dc002800d00e233144a3400d800a02dc12a800300e2331400989d913ba083c060851c801703ac0654003816602dc002800b000601c4324800d198a4c1c06e894700d20514125800f00d604547ea81650ed6066c02d400f800a02dc324800b001a0374038930700d233144a380350496060401e802f1272062430590ea801b001405b800b020e01c2005c0b70c92002c4a480dd001e000c00889950412035c4d2895d253e) (q (ReplayFast.packedGroup 1 0x4e400440038166001405b80070006276c03881071289001e05b80030166251400680011376037400580c900d24a7c4d04001816e00340988003001e) (ReplayFast.packedGroup 0 0x2dc001800101660014040800f137e04cc060887b133100160068003015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32513 : (runProg 6 (evenMask 217) (s32513,get4 s32513 0) p32513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h38 h64 h76 h80 h92 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u96 := (R u32 Z1606 32)
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u10 := (R (R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46) u142 142)
  have u6 := (R (R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46) u142 142)
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u5 := (R u38 (R u14 (R u6 Z256 6) 14) 38)
  have u8 := (R u38 (R u14 (R u6 Z262 6) 14) 38)
  have u22 := (R u38 (R u14 (R u6 Z267 6) 14) 38)
  have good : Claims4 f s32513 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 Z1395 92),Z5222,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5870,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z2998,(R Z6857 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4502,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5345,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R (R Z6292 u64 64) u75 75),Z2574,Z2574⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7504 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z959,Z4699,Z959,Z959⟩,⟨(R u38 Z1930 38),(R Z5500 u22 22),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2731,Z6538,Z2731,Z2731⟩,⟨Z3386,(R Z7655 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z1180,(R Z4824 u8 8),Z1180,Z1180⟩,⟨(R (R Z2186 u74 74) u108 108),Z5667,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2875,Z6674,Z2875,Z2875⟩,⟨Z3857,(R Z7807 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z88,Z4310,Z88,Z88⟩,⟨(R u29 Z1477 29),Z5245,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2471 80),(R Z5994 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3026,(R Z7108 u24 24),Z3026,Z3026⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4578,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1788 u39 39),Z5401,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6392,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩,⟨⟨Z1005,Z4722,Z1005,Z1005⟩,⟨(R u103 Z2019 103),Z5520,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2782,(R Z6568 u64 64),Z2782,Z2782⟩,⟨Z3500,(R Z7673 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z1233,(R Z4846 u8 8),Z1233,Z1233⟩,⟨(R (R Z2239 u75 75) u108 108),Z5769,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2891,(R Z6711 u64 64),Z2891,Z2891⟩,⟨(R Z4010 u8 8),Z7834,(R Z4010 u8 8),(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u12 12),(R Z4363 u22 22),(R (R (R Z163 u2 2) u8 8) u12 12),(R (R (R Z163 u2 2) u8 8) u12 12)⟩,⟨(R u93 Z1497 93),Z5293,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3048,(R Z7323 u75 75),Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4659,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R Z5433 u22 22),Z1824,Z1824⟩,⟨Z2650,Z6430,Z2650,Z2650⟩,⟨Z3293,(R Z7570 u24 24),Z3293,Z3293⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4779 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2061 103),Z5574,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2815,(R Z6602 u108 108),Z2815,Z2815⟩,⟨Z3644,Z7743,Z3644,Z3644⟩⟩,⟨⟨(R u29 Z1267 29),(R Z4889 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2267 u12 12),Z5785,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2952,(R Z6803 u68 68),Z2952,Z2952⟩,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4447,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1568 29),Z5309,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6160,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u92 Z3082 92),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z928,Z4680,Z928,Z928⟩,⟨Z1845,(R Z5469 u22 22),Z1845,Z1845⟩,⟨Z2672,(R (R Z6468 u24 24) u108 108),Z2672,Z2672⟩,⟨Z3319,Z7625,Z3319,Z3319⟩⟩,⟨⟨(R Z1144 u70 70),(R (R Z4801 u8 8) u22 22),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u109 Z2116 109),Z5615,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R Z6642 u108 108),Z2841,Z2841⟩,⟨Z3794,(R Z7775 u64 64),Z3794,Z3794⟩⟩,⟨⟨(R u92 Z1344 92),Z5198,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2324 109),Z5852,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2979,(R (R Z6825 u24 24) u68 68),Z2979,Z2979⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4254 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5229,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2421 109),(R Z5960 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3005,(R (R Z6864 u68 68) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u12 12),Z4510,(R (R u10 (R Z483 u2 2) 10) u12 12),(R (R u10 (R Z483 u2 2) 10) u12 12)⟩,⟨Z1752,Z5358,Z1752,Z1752⟩,⟨(R u49 Z2578 49),(R Z6356 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R Z7508 u24 24),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z969,Z4704,Z969,Z969⟩,⟨(R u38 (R u6 Z1940 6) 38),(R Z5504 u22 22),(R u38 (R u6 Z1940 6) 38),(R u38 (R u6 Z1940 6) 38)⟩,⟨(R u38 Z2742 38),Z6546,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3417,(R (R Z7659 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1186,(R Z4831 u8 8),Z1186,Z1186⟩,⟨Z2193,Z5687,Z2193,Z2193⟩,⟨Z2879,Z6684,Z2879,Z2879⟩,⟨Z3927,Z7815,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4341 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1485 93),Z5252,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u108 108),(R (R Z6002 u68 68) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3032,(R Z7151 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u143 143),Z4584,(R (R (R Z745 u13 13) u16 16) u143 143),(R (R (R Z745 u13 13) u16 16) u143 143)⟩,⟨(R u103 Z1797 103),Z5409,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),(R Z6400 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3235 u64 64) u191 191),(R Z7547 u108 108),(R (R Z3235 u64 64) u191 191),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z1015 u24 24) u28 28) u148 148),Z4727,(R (R (R Z1015 u24 24) u28 28) u148 148),(R (R (R Z1015 u24 24) u28 28) u148 148)⟩,⟨(R u103 Z2024 103),Z5527,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2786 u102 102),(R Z6576 u108 108),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3506,(R Z7678 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z1243,(R Z4862 u8 8),Z1243,Z1243⟩,⟨Z2244,Z5773,Z2244,Z2244⟩,⟨(R u49 Z2908 49),(R (R Z6765 u68 68) u75 75),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨(R Z4023 u8 8),(R Z7842 u64 64),(R Z4023 u8 8),(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u12 12),Z4374,(R (R (R Z167 u2 2) u8 8) u12 12),(R (R (R Z167 u2 2) u8 8) u12 12)⟩,⟨(R u93 Z1533 93),Z5297,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6120,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3052,(R (R Z7331 u64 64) u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4664,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z5439 u22 22),Z1828,Z1828⟩,⟨Z2654,Z6438,Z2654,Z2654⟩,⟨Z3301,(R (R Z7577 u24 24) u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4783 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2065 103),Z5578,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2821 103),Z6610,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3691,(R Z7750 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1287 93),(R Z4893 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u173 173),Z5838,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u173 173),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u173 173)⟩,⟨Z2959,(R Z6809 u68 68),Z2959,Z2959⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4451,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1592 93),(R Z5313 u22 22),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R Z6246 u24 24) u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3089,(R (R Z7391 u64 64) u75 75),Z3089,Z3089⟩⟩,⟨⟨Z933,Z4684,Z933,Z933⟩,⟨(R Z1865 u108 108),(R Z5488 u22 22),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2676,(R Z6476 u24 24),Z2676,Z2676⟩,⟨Z3325,(R Z7643 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z1148,(R (R Z4808 u8 8) u22 22),Z1148,Z1148⟩,⟨Z2136,Z5635,Z2136,Z2136⟩,⟨(R (R (R Z2862 u24 24) u64 64) u184 184),(R (R Z6652 u64 64) u108 108),(R (R (R Z2862 u24 24) u64 64) u184 184),(R (R (R Z2862 u24 24) u64 64) u184 184)⟩,⟨Z3818,(R Z7786 u64 64),Z3818,Z3818⟩⟩,⟨⟨Z1360,Z5206,Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z5856,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2985,(R Z6839 u68 68),Z2985,Z2985⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4275,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5233,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2435,(R Z5976 u68 68),Z2435,Z2435⟩,⟨Z3009,(R (R Z6873 u64 64) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z529,Z4564,Z529,Z529⟩,⟨(R Z1759 u102 102),Z5377,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2588 49),Z6370,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3198,Z7523,Z3198,Z3198⟩⟩,⟨⟨Z984,Z4713,Z984,Z984⟩,⟨(R u103 Z2007 103),Z5509,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2762,Z6554,Z2762,Z2762⟩,⟨Z3430,(R Z7663 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z1196,(R Z4835 u8 8),Z1196,Z1196⟩,⟨Z2199,Z5693,Z2199,Z2199⟩,⟨Z2883,Z6690,Z2883,Z2883⟩,⟨(R Z3982 u8 8),(R Z7823 u108 108),(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4349 u22 22),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1489 93),Z5270,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),(R Z6008 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3038,Z7165,Z3038,Z3038⟩⟩,⟨⟨(R Z776 u75 75),Z4650,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u103 Z1809 103),Z5415,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2633,Z6412,Z2633,Z2633⟩,⟨Z3246,Z7554,Z3246,Z3246⟩⟩,⟨⟨Z1022,(R Z4768 u8 8),Z1022,Z1022⟩,⟨(R u103 Z2028 103),Z5566,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2794,Z6584,Z2794,Z2794⟩,⟨Z3559,(R (R Z7686 u24 24) u64 64),Z3559,Z3559⟩⟩,⟨⟨Z1250,(R Z4866 u8 8),Z1250,Z1250⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨(R u113 Z2933 113),(R (R Z6774 u68 68) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4027 u8 8),(R Z7848 u64 64),(R Z4027 u8 8),(R Z4027 u8 8)⟩⟩⟩,⟨⟨⟨Z317,Z4405,Z317,Z317⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5301,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2518 113),Z6132,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3066,(R (R Z7337 u24 24) u75 75),Z3066,Z3066⟩⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z4670,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨Z1832,(R Z5448 u22 22),Z1832,Z1832⟩,⟨Z2662,(R Z6448 u64 64),Z2662,Z2662⟩,⟨Z3311,Z7606,Z3311,Z3311⟩⟩,⟨⟨Z1091,(R Z4789 u8 8),Z1091,Z1091⟩,⟨Z2075,Z5582,Z2075,Z2075⟩,⟨Z2828,Z6624,Z2828,Z2828⟩,⟨Z3730,Z7760,Z3730,Z3730⟩⟩,⟨⟨Z1304,(R Z4897 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2316 109),Z5843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2964,(R Z6815 u68 68),Z2964,Z2964⟩,(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R u80 Z388 80),Z4462,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1604 u96 96),(R Z5321 u22 22),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2551 113),(R (R Z6266 u75 75) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3099 u108 108),(R Z7494 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z942,Z4691,Z942,Z942⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5492 u22 22),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2680,(R Z6484 u24 24),Z2680,Z2680⟩,⟨Z3351,(R Z7647 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1167,(R (R Z4812 u8 8) u22 22),Z1167,Z1167⟩,⟨(R u10 Z2152 10),Z5643,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z2867,Z6660,Z2867,Z2867⟩,⟨Z3824,(R Z7796 u64 64),Z3824,Z3824⟩⟩,⟨⟨(R (R Z1382 u28 28) u155 155),(R Z5212 u22 22),(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,⟨Z2382,Z5861,Z2382,Z2382⟩,⟨Z2990,(R Z6843 u68 68),Z2990,Z2990⟩,Z4233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4295,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u92 Z1461 92) u96 96),Z5241,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176),(R (R Z5983 u24 24) u68 68),(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3018,(R (R Z6880 u64 64) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z534 u12 12),Z4572,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1763 u102 102),Z5381,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3206,(R Z7539 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z989,Z4717,Z989,Z989⟩,⟨(R u103 Z2012 103),Z5516,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,Z6562,Z2773,Z2773⟩,⟨Z3493,(R (R Z7667 u24 24) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1200,(R Z4842 u8 8),Z1200,Z1200⟩,⟨Z2232,Z5701,Z2232,Z2232⟩,⟨Z2887,(R Z6700 u64 64),Z2887,Z2887⟩,⟨(R Z3994 u8 8),(R (R Z7829 u64 64) u108 108),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4354 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1493 93),Z5274,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z6016 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3044,(R Z7312 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4654,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1820,(R Z5425 u22 22),Z1820,Z1820⟩,⟨Z2646,(R Z6422 u108 108),Z2646,Z2646⟩,⟨Z3261,(R Z7560 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u92 Z1030 92),(R Z4772 u8 8),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u38 Z2042 38),Z5570,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2808 u39 39),Z6596,(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3637,Z7735,Z3637,Z3637⟩⟩,⟨⟨Z1254,(R Z4885 u8 8),Z1254,Z1254⟩,⟨Z2259,Z5781,Z2259,Z2259⟩,⟨Z2946,(R Z6798 u68 68),Z2946,Z2946⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4422,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1564 29),Z5305,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z6150,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R (R Z3077 u28 28) u64 64) u188 188),(R (R Z7370 u75 75) u108 108),(R (R (R Z3077 u28 28) u64 64) u188 188),(R (R (R Z3077 u28 28) u64 64) u188 188)⟩⟩,⟨⟨Z921,Z4675,Z921,Z921⟩,⟨Z1836,(R Z5452 u22 22),Z1836,Z1836⟩,⟨Z2668,(R Z6460 u24 24),Z2668,Z2668⟩,⟨(R Z3315 u96 96),(R (R Z7617 u64 64) u108 108),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z1134,(R Z4796 u8 8),Z1134,Z1134⟩,⟨(R u45 Z2089 45),Z5611,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2832 103),(R Z6634 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3767,(R Z7768 u64 64),Z3767,Z3767⟩⟩,⟨⟨(R u10 Z1327 10),(R Z4901 u8 8),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u109 Z2320 109),Z5847,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2973,(R (R Z6821 u24 24) u68 68),Z2973,Z2973⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨Z406,Z4493,Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5325 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6276 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7499,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z953,Z4695,Z953,Z953⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5496 u22 22),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),(R (R Z6491 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3357,(R (R Z7651 u24 24) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1172 u24 24) u151 151),(R Z4820 u8 8),(R (R Z1172 u24 24) u151 151),(R (R Z1172 u24 24) u151 151)⟩,⟨Z2179,Z5647,Z2179,Z2179⟩,⟨Z2871,Z6668,Z2871,Z2871⟩,⟨Z3849,(R Z7800 u108 108),Z3849,Z3849⟩⟩,⟨⟨(R u92 Z1388 92),(R Z5218 u22 22),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2394 45),Z5866,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2994,(R Z6850 u68 68),Z2994,Z2994⟩,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4248,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1401,Z5223,Z1401,Z1401⟩,⟨(R u109 Z2411 109),Z5871,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z2999,(R Z6858 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u14 (R u10 Z465 10) 14),Z4503,(R u14 (R u10 Z465 10) 14),(R u14 (R u10 Z465 10) 14)⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨Z2575,Z6350,Z2575,Z2575⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7505 u24 24) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z960,Z4701,Z960,Z960⟩,⟨(R u38 (R u6 Z1934 6) 38),(R Z5501 u22 22),(R u38 (R u6 Z1934 6) 38),(R u38 (R u6 Z1934 6) 38)⟩,⟨Z2734,Z6540,Z2734,Z2734⟩,⟨Z3388,(R Z7656 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z1181,(R Z4825 u8 8),Z1181,Z1181⟩,⟨(R Z2187 u74 74),Z5668,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2876,Z6676,Z2876,Z2876⟩,⟨Z3866,Z7810,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4314 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1481 29),Z5246,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u80 Z2476 80),(R Z5996 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3028,(R (R Z7111 u24 24) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4579,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z5403,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6394,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3228,Z7544,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z1010 u24 24) u28 28) u148 148),Z4723,(R (R (R Z1010 u24 24) u28 28) u148 148),(R (R (R Z1010 u24 24) u28 28) u148 148)⟩,⟨(R u103 Z2021 103),Z5522,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2783 u102 102),Z6570,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3501,(R Z7674 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z1237,(R Z4847 u8 8),Z1237,Z1237⟩,⟨(R (R Z2240 u75 75) u108 108),Z5770,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2892,(R Z6712 u64 64),Z2892,Z2892⟩,⟨(R Z4011 u8 8),Z7835,(R Z4011 u8 8),(R Z4011 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4366 u22 22),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u93 Z1498 93),Z5294,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R (R Z6027 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3049,(R Z7324 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4660,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,(R Z5436 u22 22),Z1825,Z1825⟩,⟨Z2651,Z6432,Z2651,Z2651⟩,⟨Z3295,(R (R Z7571 u24 24) u108 108),Z3295,Z3295⟩⟩,⟨⟨(R (R Z1065 u5 5) u22 22),(R Z4780 u8 8),(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u103 Z2062 103),Z5575,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),(R Z6604 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3647,(R Z7747 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z1278,(R Z4890 u8 8),Z1278,Z1278⟩,⟨(R Z2268 u12 12),Z5786,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2953,(R Z6804 u68 68),Z2953,Z2953⟩,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4448,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1569 29),Z5310,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6164,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3083,(R Z7383 u75 75),Z3083,Z3083⟩⟩,⟨⟨Z930,Z4681,Z930,Z930⟩,⟨Z1847,(R Z5470 u22 22),Z1847,Z1847⟩,⟨Z2673,(R Z6470 u24 24),Z2673,Z2673⟩,⟨Z3320,(R Z7626 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z1145 u70 70),(R (R Z4803 u8 8) u22 22),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u109 Z2121 109),Z5616,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R Z6644 u108 108),Z2843,Z2843⟩,⟨Z3799,(R Z7776 u108 108),Z3799,Z3799⟩⟩,⟨⟨(R u92 Z1346 92),Z5201,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2325 109),Z5853,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2982,(R (R Z6826 u24 24) u68 68),Z2982,Z2982⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4258,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1443 92),Z5230,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5966 u68 68) u75 75),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3006,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z524,Z4561,Z524,Z524⟩,⟨Z1753,Z5360,Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z6362,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3195,(R Z7509 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z970,Z4707,Z970,Z970⟩,⟨(R u38 (R u6 Z1943 6) 38),(R Z5505 u22 22),(R u38 (R u6 Z1943 6) 38),(R u38 (R u6 Z1943 6) 38)⟩,⟨(R u38 Z2746 38),Z6548,(R u38 Z2746 38),(R u38 Z2746 38)⟩,⟨Z3422,(R (R Z7660 u24 24) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z1190,(R Z4832 u8 8),Z1190,Z1190⟩,⟨Z2195,Z5688,Z2195,Z2195⟩,⟨Z2880,(R Z6686 u64 64),Z2880,Z2880⟩,⟨Z3947,(R Z7816 u64 64),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4345 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1486 93),Z5253,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z6003 u68 68) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3033,(R Z7153 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u143 143),Z4587,(R (R (R Z747 u13 13) u16 16) u143 143),(R (R (R Z747 u13 13) u16 16) u143 143)⟩,⟨(R u103 Z1798 103),Z5410,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R Z6402 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3242,(R Z7550 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z1016,Z4730,Z1016,Z1016⟩,⟨(R u103 Z2025 103),Z5529,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2787,Z6578,Z2787,Z2787⟩,⟨Z3521,(R Z7680 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z1246,(R Z4863 u8 8),Z1246,Z1246⟩,⟨Z2245,Z5774,Z2245,Z2245⟩,⟨(R Z2916 u185 185),(R (R Z6766 u68 68) u75 75),(R Z2916 u185 185),(R Z2916 u185 185)⟩,⟨(R Z4024 u8 8),Z7844,(R Z4024 u8 8),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4381,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1535 93),Z5298,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6122 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3054,(R (R Z7333 u24 24) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4666,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,(R Z5440 u22 22),Z1829,Z1829⟩,⟨Z2659,Z6440,Z2659,Z2659⟩,⟨Z3302,(R Z7590 u108 108),Z3302,Z3302⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4784 u8 8) u22 22),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2066 103),Z5579,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2822,Z6612,Z2822,Z2822⟩,⟨Z3725,(R (R Z7753 u64 64) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u93 Z1292 93),(R Z4894 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2313 109),Z5839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2960,(R Z6810 u68 68),Z2960,Z2960⟩,(R Z4043 u8 8)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4452,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1593 93),(R Z5315 u22 22),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R (R Z6247 u24 24) u75 75),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u92 Z3091 92),(R (R Z7394 u64 64) u75 75),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z934,Z4686,Z934,Z934⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5489 u22 22),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2677,(R Z6478 u24 24),Z2677,Z2677⟩,⟨Z3326,(R Z7644 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z1160,(R (R Z4809 u8 8) u22 22),Z1160,Z1160⟩,⟨(R u10 Z2140 10),Z5638,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R (R (R Z2864 u24 24) u64 64) u184 184),Z6654,(R (R (R Z2864 u24 24) u64 64) u184 184),(R (R (R Z2864 u24 24) u64 64) u184 184)⟩,⟨Z3820,Z7789,Z3820,Z3820⟩⟩,⟨⟨Z1376,(R Z5208 u22 22),Z1376,Z1376⟩,⟨(R u109 Z2358 109),Z5857,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2986,(R Z6840 u68 68),Z2986,Z2986⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4286,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1454 92),Z5234,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨Z2440,(R Z5978 u68 68),Z2440,Z2440⟩,⟨Z3011,(R Z6875 u68 68),Z3011,Z3011⟩⟩,⟨⟨Z530,Z4566,Z530,Z530⟩,⟨(R Z1760 u102 102),Z5378,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2589 49),Z6372,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3199,(R Z7530 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z985,Z4714,Z985,Z985⟩,⟨(R u103 Z2008 103),Z5511,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2764,Z6556,Z2764,Z2764⟩,⟨Z3488,(R Z7664 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z1197,(R Z4836 u8 8),Z1197,Z1197⟩,⟨Z2205,Z5698,Z2205,Z2205⟩,⟨Z2884,Z6692,Z2884,Z2884⟩,⟨(R Z3983 u8 8),(R Z7824 u108 108),(R Z3983 u8 8),(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4350 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1490 93),Z5271,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R Z6010 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3041,(R Z7166 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4651,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1815,(R Z5418 u22 22),Z1815,Z1815⟩,⟨Z2639,Z6416,Z2639,Z2639⟩,⟨Z3258,Z7555,Z3258,Z3258⟩⟩,⟨⟨(R u92 Z1024 92),(R (R Z4769 u8 8) u22 22),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u103 Z2029 103),Z5567,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,Z6586,Z2796,Z2796⟩,⟨Z3613,(R (R Z7687 u24 24) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z1251 u96 96),(R Z4867 u8 8),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2253,Z5778,Z2253,Z2253⟩,⟨(R u113 Z2934 113),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4028 u8 8),(R Z7852 u64 64),(R Z4028 u8 8),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4409,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5302,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2519 113),(R Z6142 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3073 u64 64) u188 188),(R (R (R Z7342 u24 24) u64 64) u75 75),(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨(R Z907 u2 2),Z4671,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1833,(R Z5449 u22 22),Z1833,Z1833⟩,⟨Z2665,(R Z6454 u24 24),Z2665,Z2665⟩,⟨(R Z3312 u96 96),(R Z7611 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1122,(R Z4792 u8 8),Z1122,Z1122⟩,⟨(R Z2082 u102 102),Z5584,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u103 Z2829 103),(R Z6628 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3732,Z7761,Z3732,Z3732⟩⟩,⟨⟨Z1307,(R Z4898 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2317 109),Z5844,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2965,(R (R Z6817 u64 64) u68 68),Z2965,Z2965⟩,(R Z4047 u8 8)⟩⟩,⟨⟨⟨Z389,Z4466,Z389,Z389⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5322 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6270 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3105,Z7495,Z3105,Z3105⟩⟩,⟨⟨Z943,Z4692,Z943,Z943⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5493 u22 22),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R Z6486 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3352,(R Z7648 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1169 u24 24) u151 151),(R Z4813 u8 8),(R (R Z1169 u24 24) u151 151),(R (R Z1169 u24 24) u151 151)⟩,⟨(R u10 Z2156 10),Z5644,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z2868,Z6662,Z2868,Z2868⟩,⟨Z3825,(R Z7797 u108 108),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1383 u28 28) u155 155),(R Z5215 u22 22),(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,⟨(R u45 Z2383 45),Z5863,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2991,(R (R Z6847 u64 64) u68 68),Z2991,Z2991⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4298,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R Z5984 u24 24) u68 68),(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3020,(R (R Z6882 u64 64) u68 68),Z3020,Z3020⟩⟩,⟨⟨(R Z535 u12 12),Z4575,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3207,Z7540,Z3207,Z3207⟩⟩,⟨⟨Z992,Z4719,Z992,Z992⟩,⟨(R u103 Z2013 103),Z5517,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z6564,Z2775,Z2775⟩,⟨Z3495,(R (R Z7668 u24 24) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1228,(R Z4843 u8 8),Z1228,Z1228⟩,⟨(R Z2236 u108 108),Z5702,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2888,Z6704,Z2888,Z2888⟩,⟨(R Z3998 u8 8),(R (R Z7831 u64 64) u108 108),(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4358 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1494 93),Z5275,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z6020 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3045,(R Z7314 u75 75),Z3045,Z3045⟩⟩,⟨⟨Z830,Z4655,Z830,Z830⟩,⟨Z1821,(R Z5426 u22 22),Z1821,Z1821⟩,⟨Z2647,(R Z6424 u108 108),Z2647,Z2647⟩,⟨Z3263,(R Z7566 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u92 Z1033 92),(R Z4774 u8 8),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u38 Z2044 38),Z5571,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2809,(R Z6598 u64 64),Z2809,Z2809⟩,⟨Z3639,(R Z7740 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4886 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2264 u12 12),Z5782,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2947,(R (R Z6799 u68 68) u108 108),Z2947,Z2947⟩,(R Z4033 u8 8)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4429,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1565 29),Z5306,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6154,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R (R Z3078 u28 28) u64 64) u188 188),(R Z7375 u75 75),(R (R (R Z3078 u28 28) u64 64) u188 188),(R (R (R Z3078 u28 28) u64 64) u188 188)⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨Z1837,(R Z5453 u22 22),Z1837,Z1837⟩,⟨Z2669,(R Z6462 u24 24),Z2669,Z2669⟩,⟨(R Z3316 u96 96),Z7618,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z1139,(R Z4797 u8 8),Z1139,Z1139⟩,⟨(R u45 Z2095 45),Z5612,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2833 103),(R Z6636 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3773,(R Z7769 u108 108),Z3773,Z3773⟩⟩,⟨⟨(R (R (R Z1329 u28 28) u30 30) u154 154),(R Z4902 u8 8),(R (R (R Z1329 u28 28) u30 30) u154 154),(R (R (R Z1329 u28 28) u30 30) u154 154)⟩,⟨(R u109 Z2321 109),Z5848,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2975,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2975,Z2975⟩,Z4202⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z4494,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5326 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6282 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7500 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z954,Z4696,Z954,Z954⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5497 u22 22),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3359,(R Z7652 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1173 u24 24) u151 151),(R Z4821 u8 8),(R (R Z1173 u24 24) u151 151),(R (R Z1173 u24 24) u151 151)⟩,⟨(R Z2183 u108 108),Z5648,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2872,(R Z6670 u64 64),Z2872,Z2872⟩,⟨Z3850,(R Z7801 u108 108),Z3850,Z3850⟩⟩,⟨⟨(R u92 Z1390 92),(R Z5219 u22 22),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2395 45),Z5867,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z2995,(R Z6851 u68 68),Z2995,Z2995⟩,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4251,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1404,Z5225,Z1404,Z1404⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5872,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3002,(R (R Z6862 u64 64) u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u14 (R u10 Z466 10) 14),Z4506,(R u14 (R u10 Z466 10) 14),(R u14 (R u10 Z466 10) 14)⟩,⟨(R u38 Z1723 38),Z5349,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2576 49),Z6352,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3158,(R Z7506 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z962,Z4702,Z962,Z962⟩,⟨(R u38 Z1936 38),(R Z5502 u22 22),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2736,(R Z6542 u108 108),Z2736,Z2736⟩,⟨Z3412,(R Z7657 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z1183,(R Z4826 u8 8),Z1183,Z1183⟩,⟨(R (R Z2188 u74 74) u108 108),Z5669,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2877,Z6680,Z2877,Z2877⟩,⟨Z3868,(R Z7811 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4318 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),Z5248,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157)⟩,⟨(R u80 Z2477 80),(R Z5998 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3030,(R (R Z7117 u24 24) u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4580,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1791 u39 39),Z5405,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3233 u64 64) u191 191),(R Z7545 u64 64),(R (R Z3233 u64 64) u191 191),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z1011 u24 24) u28 28) u148 148),Z4724,(R (R (R Z1011 u24 24) u28 28) u148 148),(R (R (R Z1011 u24 24) u28 28) u148 148)⟩,⟨(R u103 Z2022 103),Z5525,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2784 u102 102),Z6572,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3503,(R Z7675 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z1239,(R Z4848 u8 8),Z1239,Z1239⟩,⟨(R Z2241 u75 75),Z5771,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2893,(R (R Z6736 u24 24) u68 68),Z2893,Z2893⟩,⟨(R Z4012 u8 8),(R Z7839 u64 64),(R Z4012 u8 8),(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R Z4367 u22 22),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨(R u93 Z1499 93),Z5295,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3050,(R (R Z7325 u75 75) u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4662,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R Z5437 u22 22),Z1826,Z1826⟩,⟨Z2652,Z6434,Z2652,Z2652⟩,⟨Z3296,(R Z7572 u24 24),Z3296,Z3296⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4781 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2063 103),Z5576,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2818,Z6606,Z2818,Z2818⟩,⟨Z3649,(R Z7748 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4891 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),Z5787,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2956,(R (R Z6805 u64 64) u68 68),Z2956,Z2956⟩,(R Z4039 u8 8)⟩⟩,⟨⟨⟨Z343,Z4449,Z343,Z343⟩,⟨(R u93 Z1590 93),Z5311,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6238 u75 75),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u92 Z3085 92),(R (R Z7387 u64 64) u75 75),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z931,Z4682,Z931,Z931⟩,⟨Z1850,(R Z5471 u22 22),Z1850,Z1850⟩,⟨Z2674,(R Z6472 u24 24),Z2674,Z2674⟩,⟨Z3321,(R Z7631 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4806 u8 8) u22 22),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2122 109),Z5632,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R Z6648 u108 108),Z2846,Z2846⟩,⟨Z3800,(R Z7777 u108 108),Z3800,Z3800⟩⟩,⟨⟨(R u92 Z1348 92),Z5203,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2326 109),Z5854,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2983,(R (R Z6827 u24 24) u68 68),Z2983,Z2983⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5231,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5968 u68 68) u75 75),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3007,(R Z6869 u68 68),Z3007,Z3007⟩⟩,⟨⟨Z525,Z4562,Z525,Z525⟩,⟨Z1754,Z5375,Z1754,Z1754⟩,⟨(R u49 Z2586 49),Z6366,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3196,(R Z7510 u24 24),Z3196,Z3196⟩⟩,⟨⟨Z980,Z4710,Z980,Z980⟩,⟨(R (R (R u38 Z1945 38) u46 46) u166 166),(R Z5506 u22 22),(R (R (R u38 Z1945 38) u46 46) u166 166),(R (R (R u38 Z1945 38) u46 46) u166 166)⟩,⟨(R u38 Z2748 38),Z6550,(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3424,(R Z7661 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z1193,(R Z4833 u8 8),Z1193,Z1193⟩,⟨Z2197,Z5690,Z2197,Z2197⟩,⟨Z2881,(R Z6687 u64 64),Z2881,Z2881⟩,⟨Z3951,(R Z7818 u108 108),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4346 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1487 93),Z5255,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),(R (R Z6004 u68 68) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3035,(R (R Z7157 u64 64) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u143 143),Z4588,(R (R (R Z748 u13 13) u16 16) u143 143),(R (R (R Z748 u13 13) u16 16) u143 143)⟩,⟨Z1799,Z5411,Z1799,Z1799⟩,⟨Z2626,(R Z6404 u24 24),Z2626,Z2626⟩,⟨Z3243,(R (R Z7551 u64 64) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u92 Z1017 92),Z4731,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u103 Z2026 103),Z5548,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2789,Z6580,Z2789,Z2789⟩,⟨Z3524,(R (R Z7681 u24 24) u64 64),Z3524,Z3524⟩⟩,⟨⟨(R Z1248 u96 96),(R Z4864 u8 8),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2247,Z5775,Z2247,Z2247⟩,⟨(R u113 Z2921 113),(R (R (R Z6767 u24 24) u68 68) u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4025 u8 8),(R Z7845 u64 64),(R Z4025 u8 8),(R Z4025 u8 8)⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4401,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5299,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),(R Z6124 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3055,(R (R Z7335 u24 24) u75 75),Z3055,Z3055⟩⟩,⟨⟨Z883,Z4667,Z883,Z883⟩,⟨Z1830,(R Z5441 u22 22),Z1830,Z1830⟩,⟨Z2660,Z6444,Z2660,Z2660⟩,⟨Z3304,(R Z7596 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4786 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2073,Z5580,Z2073,Z2073⟩,⟨(R u103 Z2823 103),Z6616,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3726,Z7754,Z3726,Z3726⟩⟩,⟨⟨(R u93 Z1293 93),(R Z4895 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2314 109),Z5840,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2961,(R (R Z6811 u68 68) u108 108),Z2961,Z2961⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z347,Z4454,Z347,Z347⟩,⟨(R u93 Z1594 93),(R Z5317 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z6254 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u92 Z3093 92),(R Z7489 u24 24),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z936,Z4687,Z936,Z936⟩,⟨(R Z1867 u68 68),(R Z5490 u22 22),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2678,(R Z6480 u24 24),Z2678,Z2678⟩,⟨Z3327,(R (R Z7645 u24 24) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1161,(R (R Z4810 u8 8) u22 22),Z1161,Z1161⟩,⟨Z2150,Z5639,Z2150,Z2150⟩,⟨(R (R (R Z2865 u24 24) u64 64) u184 184),Z6656,(R (R (R Z2865 u24 24) u64 64) u184 184),(R (R (R Z2865 u24 24) u64 64) u184 184)⟩,⟨Z3821,(R Z7790 u64 64),Z3821,Z3821⟩⟩,⟨⟨Z1380,(R Z5209 u22 22),Z1380,Z1380⟩,⟨(R u109 Z2361 109),Z5858,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2988,(R (R Z6841 u68 68) u108 108),Z2988,Z2988⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4290,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5237,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R (R Z2456 u46 46) u64 64) u176 176),(R Z5980 u68 68),(R (R (R Z2456 u46 46) u64 64) u176 176),(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨Z3012,(R Z6876 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨(R Z1761 u102 102),Z5379,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2590 49),(R Z6374 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3201,Z7531,Z3201,Z3201⟩⟩,⟨⟨Z986,Z4715,Z986,Z986⟩,⟨(R u103 Z2009 103),Z5514,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,Z6558,Z2769,Z2769⟩,⟨Z3489,(R Z7665 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z1198,(R Z4837 u8 8),Z1198,Z1198⟩,⟨Z2209,Z5699,Z2209,Z2209⟩,⟨Z2885,Z6694,Z2885,Z2885⟩,⟨(R Z3986 u8 8),(R Z7825 u108 108),(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4351 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1491 93),Z5272,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),(R Z6012 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3042,(R Z7307 u75 75),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4652,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1818,(R Z5421 u22 22),Z1818,Z1818⟩,⟨Z2644,Z6418,Z2644,Z2644⟩,⟨Z3259,(R Z7556 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u92 Z1026 92),(R Z4770 u8 8),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2030,Z5568,Z2030,Z2030⟩,⟨Z2802,Z6588,Z2802,Z2802⟩,⟨Z3632,Z7733,Z3632,Z3632⟩⟩,⟨⟨(R Z1252 u96 96),(R Z4883 u8 8),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2254,Z5779,Z2254,Z2254⟩,⟨(R u113 Z2939 113),(R Z6793 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4414,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5303,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 Z2521 113),Z6146,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R (R Z3074 u28 28) u64 64) u188 188),(R (R Z7361 u64 64) u75 75),(R (R (R Z3074 u28 28) u64 64) u188 188),(R (R (R Z3074 u28 28) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z4673,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1834,(R Z5450 u22 22),Z1834,Z1834⟩,⟨Z2666,(R Z6456 u24 24),Z2666,Z2666⟩,⟨(R Z3313 u96 96),(R Z7612 u108 108),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z1128,(R Z4793 u8 8),Z1128,Z1128⟩,⟨Z2083,Z5585,Z2083,Z2083⟩,⟨(R u103 Z2830 103),(R Z6630 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3756,(R Z7762 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R u10 Z1315 10),(R Z4899 u8 8),(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u109 Z2318 109),Z5845,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2967,(R (R Z6819 u24 24) u68 68),Z2967,Z2967⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4486,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5323 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6272 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7496,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z944,Z4693,Z944,Z944⟩,⟨Z1871,(R Z5494 u22 22),Z1871,Z1871⟩,⟨(R u49 Z2688 49),(R Z6488 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3353,(R Z7649 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1170 u24 24) u151 151),(R Z4814 u8 8),(R (R Z1170 u24 24) u151 151),(R (R Z1170 u24 24) u151 151)⟩,⟨(R (R Z2157 u46 46) u170 170),Z5645,(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨Z2869,Z6664,Z2869,Z2869⟩,⟨Z3847,(R Z7798 u108 108),Z3847,Z3847⟩⟩,⟨⟨(R (R Z1384 u28 28) u155 155),(R Z5216 u22 22),(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,⟨(R u45 Z2385 45),Z5864,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2992,(R Z6848 u68 68),Z2992,Z2992⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4299,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1474 29),Z5243,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R (R Z2461 u16 16) u46 46) u64 64) u176 176),(R Z5990 u68 68),(R (R (R (R Z2461 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2461 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3021,(R (R Z6883 u64 64) u68 68),Z3021,Z3021⟩⟩,⟨⟨(R Z536 u12 12),Z4576,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1786 u39 39),Z5399,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),Z6384,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3208,Z7541,Z3208,Z3208⟩⟩,⟨⟨Z993,Z4720,Z993,Z993⟩,⟨(R u103 Z2015 103),Z5518,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2778,(R Z6566 u64 64),Z2778,Z2778⟩,⟨Z3496,(R (R Z7669 u24 24) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z1230,(R Z4844 u8 8),Z1230,Z1230⟩,⟨(R (R Z2237 u75 75) u108 108),Z5703,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2889,(R Z6707 u64 64),Z2889,Z2889⟩,⟨(R Z3999 u8 8),(R (R Z7832 u64 64) u108 108),(R Z3999 u8 8),(R Z3999 u8 8)⟩⟩⟩,⟨⟨⟨Z151,(R Z4361 u22 22),Z151,Z151⟩,⟨(R u93 Z1495 93),Z5276,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z6022 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3046,(R (R Z7319 u64 64) u75 75),Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R Z5428 u22 22),Z1822,Z1822⟩,⟨Z2648,Z6426,Z2648,Z2648⟩,⟨Z3291,(R Z7568 u24 24),Z3291,Z3291⟩⟩,⟨⟨(R Z1038 u68 68),(R Z4777 u8 8),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2047,Z5572,Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R Z6599 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3641,(R Z7741 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u29 Z1261 29),(R Z4887 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2265 u12 12),Z5783,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2949,(R Z6800 u68 68),Z2949,Z2949⟩,(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4442,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1566 29),Z5307,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6156,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3079,(R (R Z7376 u64 64) u75 75),Z3079,Z3079⟩⟩,⟨⟨Z926,Z4677,Z926,Z926⟩,⟨Z1838,(R Z5466 u22 22),Z1838,Z1838⟩,⟨Z2670,(R Z6464 u24 24),Z2670,Z2670⟩,⟨Z3317,Z7620,Z3317,Z3317⟩⟩,⟨⟨(R Z1142 u70 70),(R Z4798 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u109 Z2110 109),Z5613,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,(R Z6638 u108 108),Z2835,Z2835⟩,⟨Z3774,Z7770,Z3774,Z3774⟩⟩,⟨⟨(R u92 Z1335 92),(R Z4903 u8 8),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2322 109),Z5849,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2976,(R (R Z6823 u24 24) u68 68),Z2976,Z2976⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4495,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5330,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6286 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7502 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z957,Z4697,Z957,Z957⟩,⟨(R u109 Z1917 109),(R Z5498 u22 22),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6534,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3382,(R (R Z7653 u24 24) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z1175,(R Z4822 u8 8),Z1175,Z1175⟩,⟨(R (R Z2184 u74 74) u108 108),Z5649,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2873,(R Z6671 u64 64),Z2873,Z2873⟩,⟨Z3854,(R (R Z7802 u64 64) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u92 Z1391 92),(R Z5220 u22 22),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2398 45),Z5868,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z2996,(R (R Z6855 u64 64) u68 68),Z2996,Z2996⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4252,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1412 u75 75),Z5228,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2420 109),(R Z5958 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3003,(R (R Z6863 u68 68) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),Z4507,(R u14 (R u10 Z478 10) 14),(R u14 (R u10 Z478 10) 14)⟩,⟨(R Z1736 u2 2),Z5350,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2577 49),(R Z6354 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R Z7507 u24 24),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z967,Z4703,Z967,Z967⟩,⟨(R u38 (R u6 Z1937 6) 38),(R Z5503 u22 22),(R u38 (R u6 Z1937 6) 38),(R u38 (R u6 Z1937 6) 38)⟩,⟨(R u38 Z2737 38),(R Z6544 u108 108),(R u38 Z2737 38),(R u38 Z2737 38)⟩,⟨Z3413,(R Z7658 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z1184,(R Z4828 u8 8),Z1184,Z1184⟩,⟨Z2189,Z5670,Z2189,Z2189⟩,⟨Z2878,Z6682,Z2878,Z2878⟩,⟨Z3911,(R Z7814 u64 64),Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4329 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1484 93),Z5251,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),(R Z6000 u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3031,(R Z7130 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z724,Z4583,Z724,Z724⟩,⟨(R u103 Z1796 103),Z5408,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R Z6398 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R (R Z3234 u64 64) u191 191),(R Z7546 u108 108),(R (R Z3234 u64 64) u191 191),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z1014 u24 24) u28 28) u148 148),Z4726,(R (R (R Z1014 u24 24) u28 28) u148 148),(R (R (R Z1014 u24 24) u28 28) u148 148)⟩,⟨(R u103 Z2023 103),Z5526,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2785 u102 102),(R Z6574 u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3505,(R (R Z7677 u24 24) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1240,(R Z4861 u8 8),Z1240,Z1240⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨(R u49 Z2895 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4022 u8 8),(R Z7841 u64 64),(R Z4022 u8 8),(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4369,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1531 93),Z5296,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3051,(R Z7326 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4663,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R Z5438 u22 22),Z1827,Z1827⟩,⟨Z2653,Z6436,Z2653,Z2653⟩,⟨Z3298,(R Z7575 u24 24),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4782 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2064 103),Z5577,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),Z6608,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3651,(R Z7749 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1286 93),(R Z4892 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2304 45),Z5788,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2958,(R (R Z6806 u24 24) u68 68),Z2958,Z2958⟩,(R Z4041 u8 8)⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4450,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1591 93),Z5312,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R Z6242 u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u92 Z3087 92),(R Z7390 u75 75),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z932,Z4683,Z932,Z932⟩,⟨Z1856,(R Z5472 u22 22),Z1856,Z1856⟩,⟨Z2675,(R Z6474 u24 24),Z2675,Z2675⟩,⟨Z3323,(R Z7632 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z1147 u70 70),(R (R Z4807 u8 8) u22 22),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2133,Z5633,Z2133,Z2133⟩,⟨Z2852,(R (R Z6650 u64 64) u108 108),Z2852,Z2852⟩,⟨Z3813,(R (R Z7781 u64 64) u108 108),Z3813,Z3813⟩⟩,⟨⟨(R Z1358 u74 74),Z5205,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2328 109),Z5855,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2984,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2984,Z2984⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4274,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5232,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2424 109),(R Z5974 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3008,(R Z6871 u68 68),Z3008,Z3008⟩⟩,⟨⟨Z528,Z4563,Z528,Z528⟩,⟨Z1758,Z5376,Z1758,Z1758⟩,⟨(R u49 Z2587 49),Z6368,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3197,(R (R Z7511 u24 24) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z983,Z4711,Z983,Z983⟩,⟨(R u103 Z2004 103),(R Z5507 u22 22),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2756 u22 22),Z6552,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3427,(R Z7662 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z1195,(R Z4834 u8 8),Z1195,Z1195⟩,⟨Z2198,Z5691,Z2198,Z2198⟩,⟨Z2882,(R Z6688 u64 64),Z2882,Z2882⟩,⟨Z3963,(R (R Z7822 u64 64) u108 108),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4347 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R Z6006 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3037,Z7158,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z758 80),Z4649,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u103 Z1808 103),Z5413,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z6410,Z2628,Z2628⟩,⟨Z3244,Z7552,Z3244,Z3244⟩⟩,⟨⟨(R u92 Z1020 92),Z4732,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u103 Z2027 103),Z5549,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2791,Z6582,Z2791,Z2791⟩,⟨Z3525,(R (R Z7684 u24 24) u64 64),Z3525,Z3525⟩⟩,⟨⟨(R Z1249 u96 96),(R Z4865 u8 8),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨(R u113 Z2927 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4026 u8 8),Z7846,(R Z4026 u8 8),(R Z4026 u8 8)⟩⟩⟩,⟨⟨⟨Z300,Z4403,Z300,Z300⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6130,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3060,(R (R (R Z7336 u24 24) u75 75) u108 108),Z3060,Z3060⟩⟩,⟨⟨Z898,Z4668,Z898,Z898⟩,⟨Z1831,(R Z5447 u22 22),Z1831,Z1831⟩,⟨Z2661,(R Z6446 u64 64),Z2661,Z2661⟩,⟨Z3307,(R Z7605 u108 108),Z3307,Z3307⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4787 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2074,Z5581,Z2074,Z2074⟩,⟨(R u103 Z2827 103),Z6620,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3729,(R Z7758 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u93 Z1299 93),(R Z4896 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),Z5842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2962,(R Z6813 u68 68),Z2962,Z2962⟩,(R Z4045 u8 8)⟩⟩,⟨⟨⟨(R u80 Z387 80),Z4458,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1595 93),(R Z5320 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R Z6256 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u92 Z3096 92),Z7493,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z941,Z4688,Z941,Z941⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5491 u22 22),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2679,(R Z6482 u24 24),Z2679,Z2679⟩,⟨Z3328,(R Z7646 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z1164,(R (R Z4811 u8 8) u22 22),Z1164,Z1164⟩,⟨(R u10 Z2151 10),Z5641,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R (R (R Z2866 u24 24) u64 64) u184 184),Z6658,(R (R (R Z2866 u24 24) u64 64) u184 184),(R (R (R Z2866 u24 24) u64 64) u184 184)⟩,⟨Z3823,(R Z7795 u64 64),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1381 u28 28) u155 155),(R Z5210 u22 22),(R (R Z1381 u28 28) u155 155),(R (R Z1381 u28 28) u155 155)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5860,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z2989,(R Z6842 u68 68),Z2989,Z2989⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5240,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u176 176),(R (R Z5982 u24 24) u68 68),(R (R (R Z2457 u16 16) u46 46) u176 176),(R (R (R Z2457 u16 16) u46 46) u176 176)⟩,⟨Z3016,(R (R Z6877 u64 64) u68 68),Z3016,Z3016⟩⟩,⟨⟨Z532,Z4571,Z532,Z532⟩,⟨Z1762,Z5380,Z1762,Z1762⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3205,(R Z7538 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z988,Z4716,Z988,Z988⟩,⟨(R u103 Z2010 103),Z5515,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2771,Z6560,Z2771,Z2771⟩,⟨Z3491,(R (R Z7666 u24 24) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1199,(R Z4839 u8 8),Z1199,Z1199⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨Z2886,Z6696,Z2886,Z2886⟩,⟨(R (R Z3990 u8 8) u22 22),(R (R Z7826 u64 64) u108 108),(R (R Z3990 u8 8) u22 22),(R (R Z3990 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4352 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1492 93),Z5273,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z6014 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3043,(R (R Z7308 u24 24) u75 75),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4653,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1819,(R Z5424 u22 22),Z1819,Z1819⟩,⟨Z2645,Z6420,Z2645,Z2645⟩,⟨Z3260,Z7559,Z3260,Z3260⟩⟩,⟨⟨Z1028,(R Z4771 u8 8),Z1028,Z1028⟩,⟨(R u38 Z2041 38),Z5569,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2805,Z6592,Z2805,Z2805⟩,⟨Z3633,(R Z7734 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z1253 u96 96),(R Z4884 u8 8),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2256,Z5780,Z2256,Z2256⟩,⟨Z2942,(R (R Z6794 u24 24) u68 68),Z2942,Z2942⟩,(R Z4031 u8 8)⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4418,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5304,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2522,Z6148,Z2522,Z2522⟩,⟨(R (R (R Z3075 u28 28) u64 64) u188 188),(R (R Z7369 u64 64) u75 75),(R (R (R Z3075 u28 28) u64 64) u188 188),(R (R (R Z3075 u28 28) u64 64) u188 188)⟩⟩,⟨⟨Z920,Z4674,Z920,Z920⟩,⟨Z1835,(R Z5451 u22 22),Z1835,Z1835⟩,⟨Z2667,(R Z6458 u24 24),Z2667,Z2667⟩,⟨(R Z3314 u96 96),(R Z7613 u108 108),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z1132,(R Z4794 u8 8),Z1132,Z1132⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R Z6632 u108 108),Z2831,Z2831⟩,⟨Z3765,(R Z7767 u64 64),Z3765,Z3765⟩⟩,⟨⟨(R u10 Z1317 10),(R Z4900 u8 8),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u109 Z2319 109),Z5846,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2970,(R (R Z6820 u24 24) u68 68),Z2970,Z2970⟩,Z4190⟩⟩,⟨⟨⟨(R (R Z402 u68 68) u70 70),Z4491,(R (R Z402 u68 68) u70 70),(R (R Z402 u68 68) u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5324 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6274 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7498,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z946,Z4694,Z946,Z946⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5495 u22 22),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R Z2705 u181 181),(R (R Z6490 u24 24) u64 64),(R Z2705 u181 181),(R Z2705 u181 181)⟩,⟨Z3355,(R Z7650 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R (R Z1171 u24 24) u151 151),(R Z4816 u8 8),(R (R Z1171 u24 24) u151 151),(R (R Z1171 u24 24) u151 151)⟩,⟨Z2170,Z5646,Z2170,Z2170⟩,⟨Z2870,Z6666,Z2870,Z2870⟩,⟨Z3848,(R Z7799 u108 108),Z3848,Z3848⟩⟩,⟨⟨(R (R Z1385 u28 28) u155 155),(R Z5217 u22 22),(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,⟨(R u45 Z2386 45),Z5865,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z2993,(R (R Z6849 u68 68) u108 108),Z2993,Z2993⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u74 74),Z4303,(R (R (R Z87 u68 68) u70 70) u74 74),(R (R (R Z87 u68 68) u70 70) u74 74)⟩,⟨(R u29 Z1476 29),Z5244,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2470 80),(R Z5992 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3023,Z7087,Z3023,Z3023⟩⟩,⟨⟨(R Z537 u12 12),Z4577,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1787 u39 39),Z5400,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z6386,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3209,Z7542,Z3209,Z3209⟩⟩,⟨⟨Z999,Z4721,Z999,Z999⟩,⟨(R u103 Z2016 103),Z5519,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2781 u102 102),(R Z6567 u64 64),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3498,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1231,(R Z4845 u8 8),Z1231,Z1231⟩,⟨(R (R Z2238 u75 75) u108 108),Z5768,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2890,(R Z6708 u64 64),Z2890,Z2890⟩,⟨(R Z4002 u8 8),Z7833,(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u12 12),(R Z4362 u22 22),(R (R (R Z162 u2 2) u8 8) u12 12),(R (R (R Z162 u2 2) u8 8) u12 12)⟩,⟨(R u93 Z1496 93),Z5292,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z6024 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3047,(R (R Z7320 u24 24) u75 75),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4657,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R Z5430 u22 22),Z1823,Z1823⟩,⟨Z2649,Z6428,Z2649,Z2649⟩,⟨Z3292,(R Z7569 u24 24),Z3292,Z3292⟩⟩,⟨⟨Z1042,(R Z4778 u8 8),Z1042,Z1042⟩,⟨(R (R Z2055 u8 8) u39 39),Z5573,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2813 u39 39),(R Z6600 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3642,Z7742,Z3642,Z3642⟩⟩,⟨⟨(R u29 Z1266 29),(R Z4888 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2266 u12 12),Z5784,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2950,(R Z6801 u68 68),Z2950,Z2950⟩,(R Z4035 u8 8)⟩⟩,⟨⟨⟨Z340,Z4446,Z340,Z340⟩,⟨(R u29 Z1567 29),Z5308,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z6158,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3080,(R (R Z7381 u75 75) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z927,Z4679,Z927,Z927⟩,⟨(R Z1844 u164 164),(R Z5468 u22 22),(R Z1844 u164 164),(R Z1844 u164 164)⟩,⟨Z2671,(R (R Z6466 u24 24) u108 108),Z2671,Z2671⟩,⟨Z3318,(R Z7622 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1143,(R (R Z4800 u8 8) u22 22),Z1143,Z1143⟩,⟨(R u109 Z2115 109),Z5614,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R Z6640 u108 108),Z2840,Z2840⟩,⟨Z3793,Z7771,Z3793,Z3793⟩⟩,⟨⟨(R u92 Z1337 92),Z5195,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2323 109),Z5851,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2978,(R (R Z6824 u24 24) u68 68),Z2978,Z2978⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4498,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5336,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6290 u64 64) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7503 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z958,Z4698,Z958,Z958⟩,⟨(R u38 (R u6 Z1928 6) 38),(R Z5499 u22 22),(R u38 (R u6 Z1928 6) 38),(R u38 (R u6 Z1928 6) 38)⟩,⟨(R u113 Z2720 113),Z6536,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3385,(R Z7654 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z1179,(R Z4823 u8 8),Z1179,Z1179⟩,⟨(R (R Z2185 u74 74) u108 108),Z5666,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2874,(R Z6672 u64 64),Z2874,Z2874⟩,⟨Z3855,Z7803,Z3855,Z3855⟩⟩,⟨⟨(R u92 Z1393 92),(R Z5221 u22 22),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2409 109),Z5869,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z2997,(R (R Z6856 u68 68) u108 108),Z2997,Z2997⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32513 ok32513)

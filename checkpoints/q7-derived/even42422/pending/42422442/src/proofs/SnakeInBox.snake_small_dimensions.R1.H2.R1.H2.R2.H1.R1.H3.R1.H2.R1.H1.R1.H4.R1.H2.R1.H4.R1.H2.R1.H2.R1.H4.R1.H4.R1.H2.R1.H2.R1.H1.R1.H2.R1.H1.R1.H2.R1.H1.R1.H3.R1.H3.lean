import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007723) (lf 1130538757541249062) (lf 57349)) (node (lf 103914386137229) (lf 864780749122306076) (lf 135253218738246) (lf 103914386137229)) (node (lf 106115288604825) (lf 6641584554839210524696) (lf 106115288604825) (lf 106115288604825)) (node (lf 14430036119) (lf 138550008840236) (lf 14430036119) (lf 14430036119))) (node (node (lf 13356032135) (lf 3473689) (lf 90169080578056) (lf 13356032135)) (node (lf 31338833174565) (lf 819750800632234030) (lf 8781587028970692018232) (lf 31338833174565)) (node (lf 12819292335) (lf 6346436651858344083484) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1008906379606097974) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603766799) (lf 3342661) (lf 1153022669072302092) (lf 25840603766799)) (node (lf 130304812884133) (lf 10939662414) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 92369580261406) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1130484879457419272) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830433718291) (lf 3424633) (lf 1153051256911921172) (lf 47830433718291)) (node (lf 9002857885867424759972) (lf 1008900880973791248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 7896026211044618059816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929871) (lf 1130538756333289492) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 936856485035114564) (lf 1204363)) (node (lf 8191210140077751713934) (lf 810734798842003486) (lf 17181802604) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 783709905562746904) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 918829986730311726) (lf 761939) (lf 761939))) (node (node (lf 110512261111943) (lf 3195173) (lf 8707610875103090622472) (lf 110512261111943)) (node (lf 128104447402149) (lf 98966986162228) (lf 1153049061109858372) (lf 128104447402149)) (node (lf 1153027620231151800) (lf 9297933718055750565916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1008911877164236864) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95668115988614) (lf 3490127) (lf 127552879132686) (lf 95668115988614)) (node (lf 16040452263) (lf 15033172035) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035209) (lf 95668115193886) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161895) (lf 1130533257969762312) (lf 7584161895) (lf 7584161895))) (node (node (lf 100615985504407) (lf 107212987154448) (lf 9076536757075279380502) (lf 100615985504407)) (node (lf 101717107957911) (lf 1135006070465789968) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192781) (lf 7896125290236420390952) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 12349300792) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1130531063778312272) (lf 4630814725)) (node (lf 99517413531813) (lf 878296496611885096) (lf 8560118002699601379364) (lf 99517413531813)) (node (lf 9224227824150015983770) (lf 8265006119719660945432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 8264961099116549947444) (lf 1826971) (lf 1826971))) (node (node (lf 13624270987) (lf 3440941) (lf 8707800026287440527368) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 918839882200670272) (lf 9076870055333542608976) (lf 8560118005452542083208)) (node (lf 13758963909) (lf 98966515908636) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 1008918473160114252) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3440993) (lf 1153022669206519822) (lf 10134659219)) (node (lf 7717937171) (lf 918817891967762448) (lf 7717937171) (lf 7717937171)) (node (lf 100344827939109294114947140) (lf 8265060166213724373022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 936833944040112140) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 138551552344080) (lf 134151425392676) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 123151745400848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761491) (lf 6641611587432091074604) (lf 1761491) (lf 1761491)) (node (lf 7852679221) (lf 16846258284) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 140754334629998) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 864785697394393132) (lf 7674674288259443916838) (lf 88859811120685952419553314)) (node (lf 12685058221) (lf 8265105198911463276568) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8265105214304626065460) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049483) (lf 3359035) (lf 101164465455116) (lf 95118293049483)) (node (lf 59926403915789) (lf 1135017068199903304) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1134992876326469660) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 15033172046) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 3309933) (lf 135249863294996) (lf 99516339626131)) (node (lf 101716973740197) (lf 918821190502694928) (lf 101716973740197) (lf 101716973740197)) (node (lf 121509793800333) (lf 138549069316126) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 1130533258372415502) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12416393353) (lf 107212584894488) (lf 129754720993336) (lf 12416393353)) (node (lf 3825639465) (lf 7526974227183351070744) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269451923604) (lf 105564659515436) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805928259798) (lf 882795697320525860) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 155659) (lf 2072701) (lf 1130512370469748792) (lf 155659)) (node (lf 990895282651873420) (lf 1008895937198424092) (lf 130855843250256) (lf 990895282651873420)) (node (lf 864792845361676440) (lf 8264898033328603856920) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1843415) (lf 7527091332868290822190) (lf 1843415) (lf 1843415))) (node (node (lf 22541666230281) (lf 3391773) (lf 108860778528776) (lf 22541666230281)) (node (lf 57728185999399) (lf 11677319203) (lf 8707908139066776682552) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 7379454319987958022172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 138550679928886) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43432789794827) (lf 3293511) (lf 6051198666989325418510) (lf 43432789794827)) (node (lf 25841409253391) (lf 138551552344142) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 774706002561171486) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 738675560167014408) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830433718279) (lf 3187075) (lf 108861718052886) (lf 47830433718279)) (node (lf 9002857885867424645268) (lf 819750793317302288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750412365) (lf 7527136365566029725736) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 1130494776001740822) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1597587) (lf 141304157438144) (lf 1130533261996294212) (lf 1597587)) (node (lf 417827) (lf 918823944785068062) (lf 135256305746036) (lf 417827)) (node (lf 1548443) (lf 7084360455804573614104) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 1008901980485697582) (lf 778315) (lf 778315))) (node (node (lf 900803497552822404) (lf 3326245) (lf 8707691939896383438856) (lf 900803497552822404)) (node (lf 101716168335497) (lf 12080144436) (lf 8781587036667273412678) (lf 101716168335497)) (node (lf 614467) (lf 783712102304301084) (lf 614467) (lf 614467)) (node (lf 876611) (lf 138551351017536) (lf 876611) (lf 876611))) (node (node (lf 44531361898505) (lf 3244369) (lf 135249460641806) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 917571) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 98966650126366) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1130538755527983112) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 100615985488019) (lf 107214061027344) (lf 7674728322658879438870) (lf 100615985488019)) (node (lf 135802505339063) (lf 900825483422728208) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750363153) (lf 963862685006020648) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792527921232) (lf 13154607172) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 140754334384208) (lf 13221568645)) (node (lf 99517413499013) (lf 918826693899681832) (lf 7305793448880598712356) (lf 99517413499013)) (node (lf 4362575901) (lf 900803495874592792) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 105565196386356) (lf 2056395) (lf 2056395))) (node (node (lf 24740152582155) (lf 3359023) (lf 1153035862943596552) (lf 24740152582155)) (node (lf 7181017131) (lf 1008913531800387648) (lf 1153055660864077932) (lf 7181017131)) (node (lf 47834058006599) (lf 8265006121918684200988) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 963882477960216652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3539297) (lf 1153051256509267982) (lf 1220629)) (node (lf 12282388627) (lf 10200743952) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939107644646129676) (lf 963857187447881758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930667) (lf 1130533258238197772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10330428896601853558792) (lf 1597456) (lf 108862791794726) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 14362001424) (lf 31339772813337) (lf 31339772813337)) (node (lf 2007251) (lf 9297942734051098345516) (lf 2007251) (lf 2007251)) (node (lf 7852564533) (lf 16846323828) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617434119) (lf 3408145) (lf 76974940848136) (lf 2617434119)) (node (lf 100617059377319) (lf 94568939372588) (lf 7674728331454972461094) (lf 100617059377319)) (node (lf 16980091053) (lf 1008889886931681304) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 123157382692916) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093893) (lf 3375425) (lf 127552744914956) (lf 112710479093893)) (node (lf 11068532865973856059404) (lf 112163272900684) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 117658213859356) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9298167937122211463254) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339658901) (lf 3285391) (lf 7305649324896429572116) (lf 99516339658901)) (node (lf 134702322573477) (lf 10603446288) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 7379472340983537303592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 9932333076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 221195) (lf 1134996726496591896) (lf 17181376568) (lf 221195)) (node (lf 4362543129) (lf 9297861658262689251352) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 8265060173910305767468) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805122822326) (lf 1130533259848810532) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1138821) (lf 14020088513050138345532) (lf 1130531062167699512) (lf 1138821)) (node (lf 10551960965571011592206) (lf 10940022812) (lf 129757942218856) (lf 10551960965571011592206)) (node (lf 499739) (lf 7527046284777389129752) (lf 499739) (lf 499739)) (node (lf 15101255833) (lf 819750797209681966) (lf 15101255833) (lf 15101255833))) (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 130851011411976) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 864790095440904244) (lf 8560181070686570725444) (lf 57727112224777)) (node (lf 175926223028280) (lf 756690506821730332) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556802128) (lf 8265060184905422045248) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 81605370651179753903570950) (lf 3457353) (lf 6789077437138304417806) (lf 81605370651179753903570950)) (node (lf 11142328842320922066958) (lf 14362001443) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027399365) (lf 9297933719155262193694) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 1130504670667014152) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 3441021) (lf 134150485868566) (lf 47832447049751)) (node (lf 65424767508519) (lf 95665028186128) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843434569) (lf 864783494948585512) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040935654) (lf 1130517865746268182) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 1130517868967493702) (lf 1409359877)) (node (lf 1466531) (lf 89620801781790) (lf 7231871364596804927524) (lf 1466531)) (node (lf 1564827) (lf 8264952076524132401176) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 963865985285799982) (lf 1827037) (lf 1827037))) (node (node (lf 900812294652502148) (lf 3260711) (lf 8560172030501967134728) (lf 900812294652502148)) (node (lf 11342749833) (lf 1008913531129298998) (lf 1153049061244076102) (lf 11342749833)) (node (lf 1663171) (lf 9297942725255005323292) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 963880277192065096) (lf 1990885) (lf 1990885))) (node (node (lf 10035389073414974177288) (lf 3490135) (lf 7231862345302922264590) (lf 10035389073414974177288)) (node (lf 12953428137) (lf 16913031292) (lf 12953428137) (lf 12953428137)) (node (lf 15772262603) (lf 7379562407478526738462) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1130481581190922252) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782210711) (lf 5235040272) (lf 1153052356557783062) (lf 118209782210711)) (node (lf 100617327796375) (lf 109958679560208) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556937) (lf 8265105207707556298792) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395719213236274) (lf 13288824902) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 1130537662458789992) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 107213658914856) (lf 8781541981979301953572) (lf 8412490009117514285188)) (node (lf 8389107765) (lf 8265060162915189489688) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 109963242962996) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740152582149) (lf 3522863) (lf 1153055654153191432) (lf 24740152582149)) (node (lf 11611234443) (lf 12885426211) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9298059818845317169180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 123158993305676) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004497941) (lf 3342691) (lf 101165002326036) (lf 29139004497941)) (node (lf 29140480991253) (lf 864776894657298448) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082829) (lf 10603839518) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930661) (lf 10403037198) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1261038683667202056) (lf 878296495538143256) (lf 130853024677926) (lf 1261038683667202056)) (node (lf 4362543159) (lf 138546787516432) (lf 4362543159) (lf 4362543159)) (node (lf 1810629) (lf 7896017206044386557996) (lf 1810629) (lf 1810629)) (node (lf 16980549813) (lf 16846340214) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 81372987424776) (lf 10134560903)) (node (lf 127005875364007) (lf 94568939651116) (lf 9076734924254977064998) (lf 127005875364007)) (node (lf 4362592303) (lf 10201464856) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 105565330604086) (lf 6510338135) (lf 6510338135))) (node (node (lf 918820095354028164) (lf 3506497) (lf 17181016076) (lf 918820095354028164)) (node (lf 15906218155) (lf 1008918479804039244) (lf 15906218155) (lf 15906218155)) (node (lf 44535120437257) (lf 1134992876326748188) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1135030259722092640) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147957909) (lf 3441009) (lf 7305793440084505690132) (lf 12147957909)) (node (lf 134702859493557) (lf 963862685005709328) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523139599) (lf 94569274638376) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127393965) (lf 1130494775867523092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269899) (lf 13087473688) (lf 129755526299716) (lf 1269899)) (node (lf 101717107974313) (lf 7084261376612771282968) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104419007622332438) (lf 11543363628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986815033) (lf 828753601303609382) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138823) (lf 9445872513900345131228) (lf 1130537659237564472) (lf 1138823)) (node (lf 855771350710796430) (lf 774708756708950046) (lf 17181769832) (lf 855771350710796430)) (node (lf 516123) (lf 6715398552731947221016) (lf 516123) (lf 516123)) (node (lf 1646745) (lf 9298023799943902789678) (lf 1646745) (lf 1646745))) (node (node (lf 79791760605869320014209030) (lf 3473695) (lf 7305649318299359805448) (lf 79791760605869320014209030)) (node (lf 10920940896786378424328) (lf 963869287243235380) (lf 8707800059272789360708) (lf 10920940896786378424328)) (node (lf 17248559295) (lf 7379472334386467536924) (lf 17248559295) (lf 17248559295)) (node (lf 15101305041) (lf 105560633098304) (lf 15101305041) (lf 15101305041))) (node (node (lf 783713206178758790) (lf 3490125) (lf 91268994875406) (lf 783713206178758790)) (node (lf 11745452175) (lf 123158389456992) (lf 11745452175) (lf 11745452175)) (node (lf 13490495625) (lf 7895990176750040891422) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 936833943771676680) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546408279848181766) (lf 3383707) (lf 6789140491931134230550) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 900818886352863248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434513) (lf 900812291967615016) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040902830) (lf 11007123492) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 1130537660177088582) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 10940039198) (lf 9002758795676143108132) (lf 88253503491431971867082756)) (node (lf 2056371) (lf 819738700300075032) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1135002771931398190) (lf 1810587) (lf 1810587))) (node (node (lf 9597722763) (lf 3309867) (lf 8560181037701221892104) (lf 9597722763)) (node (lf 12416524425) (lf 12214362166) (lf 1153049061915164752) (lf 12416524425)) (node (lf 11953832472922519257092) (lf 7896017197248293535772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 1008916275210747976) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3490139) (lf 9002749776382260445198) (lf 1204243)) (node (lf 12886327464) (lf 774702701744422928) (lf 12886327464) (lf 12886327464)) (node (lf 59928820162629) (lf 9298023791147809767454) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541313192) (lf 1130494775330652172) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7896026202252887867526) (lf 123151745310736) (lf 108862657576996) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1008918473160097808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034097864) (lf 9298167911833444024360) (lf 15034097864) (lf 15034097864)) (node (lf 16577880243) (lf 16846028880) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1130537662727225452) (lf 1105927)) (node (lf 30239724216359) (lf 13087604776) (lf 9076861023945032040484) (lf 30239724216359)) (node (lf 12953559221) (lf 1008889885857792024) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 963869282075787316) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3506485) (lf 6051198665889813790732) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 109964249645128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 8265060165114212745244) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 117655261069390) (lf 7315693605) (lf 7315693605))) (node (node (lf 10182836931262867980292) (lf 3342697) (lf 127553281785876) (lf 10182836931262867980292)) (node (lf 64324987297813) (lf 10469212176) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 9298167906335885885470) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 1130512367651176462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893321) (lf 900809545872900120) (lf 107764488110136) (lf 10268893321)) (node (lf 35737953542185) (lf 6198808653873847435288) (lf 35737953542185) (lf 35737953542185)) (node (lf 1613973) (lf 8264961094718503436332) (lf 1613973) (lf 1613973)) (node (lf 7986896951) (lf 747687708499165220) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 7305586267904576503816) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 11544059948) (lf 1153029269094957112) (lf 8486285992611741450374)) (node (lf 4228243487) (lf 8264852999531353325596) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 112162400469046) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3195205) (lf 7305649320498383061004) (lf 1171471)) (node (lf 15906218149) (lf 13690830915) (lf 15906218149) (lf 15906218149)) (node (lf 12101532530700077023240) (lf 7084306415907579953182) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274567) (lf 698134917183275016) (lf 7047274567) (lf 7047274567))) (node (node (lf 12147925125) (lf 3539313) (lf 8560226080294565445652) (lf 12147925125)) (node (lf 103915996881045) (lf 783720896249823248) (lf 103915996881045) (lf 103915996881045)) (node (lf 61028331806735) (lf 7084360464600666636328) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930401964) (lf 1044920335634071572) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10478020865789331144716) (lf 774708756574732316) (lf 114362497499206) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 711652311524687896) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038151) (lf 1008900882047959084) (lf 14967038151) (lf 14967038151)) (node (lf 206716105719864) (lf 1044926383417786406) (lf 206716105719864) (lf 206716105719864)))))) (node (node (node (node (node (lf 90117) (lf 2072827) (lf 140748629696550) (lf 90117)) (node (lf 846763051944411276) (lf 918823944650850332) (lf 17181491270) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 7084306412609045069848) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16577650839) (lf 98967723868206) (lf 16577650839) (lf 16577650839))) (node (node (lf 1122313) (lf 3490073) (lf 91268592222216) (lf 1122313)) (node (lf 22542605918217) (lf 864786796906020910) (lf 9002947957855609290808) (lf 22542605918217)) (node (lf 12819292319) (lf 6420223628153316507676) (lf 12819292319) (lf 12819292319)) (node (lf 123160269340830) (lf 9298167919530025418806) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 43432789811215) (lf 3162439) (lf 8707800028486463782924) (lf 43432789811215)) (node (lf 130303739076749) (lf 7516831811) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 6420241643651337650206) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1130485978969063432) (lf 7986798663) (lf 7986798663))) (node (node (lf 17044108140551) (lf 3449251) (lf 90170020102166) (lf 17044108140551)) (node (lf 9002857885867424759956) (lf 94565516541968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465358) (lf 8264961092519480180776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856897103) (lf 140754333892628) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 1335435) (lf 141304224555201) (lf 1130517868833275972) (lf 1335435)) (node (lf 303139) (lf 819741998096760862) (lf 134156391448686) (lf 303139)) (node (lf 1564861) (lf 9297942723055982067736) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 7896125293534955274286) (lf 761931) (lf 761931))) (node (node (lf 110512261111941) (lf 3227941) (lf 1153012773199069192) (lf 110512261111941)) (node (lf 12416524455) (lf 98963563241524) (lf 1153055658179723332) (lf 12416524455)) (node (lf 1597507) (lf 94568469331996) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 9298167925027583557696) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3539279) (lf 129751902421006) (lf 783713206178758790)) (node (lf 12819226767) (lf 15033983072) (lf 12819226767) (lf 12819226767)) (node (lf 15638012041) (lf 7379508364282998194206) (lf 15638012041) (lf 15638012041)) (node (lf 7584161893) (lf 1071941932593037320) (lf 7584161893) (lf 7584161893))) (node (node (lf 118208171548823) (lf 107213658325008) (lf 7305658333195195957270) (lf 118208171548823)) (node (lf 135802102669491) (lf 12080021520) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395921) (lf 8265060171711282511912) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 12349038648) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 1130533262801600592) (lf 9463472261)) (node (lf 95119098552453) (lf 878297596123529256) (lf 8707691955289546227748) (lf 95119098552453)) (node (lf 1548349) (lf 864774698855563288) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 100067638165556) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 8781587002582412951560) (lf 7453250302387237781643)) (node (lf 1400875) (lf 105564055650368) (lf 1153055658985029712) (lf 1400875)) (node (lf 13758931077) (lf 8264961085922410414108) (lf 13758931077) (lf 13758931077)) (node (lf 1925283) (lf 112157702864972) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3473761) (lf 8707800029585975410702) (lf 12013707411)) (node (lf 12282405043) (lf 83568118398992) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 918821192918990878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1130517865075179532) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301653) (lf 286736) (lf 135250937036836) (lf 31337759301653)) (node (lf 1515577) (lf 7516831760) (lf 1515577) (lf 1515577)) (node (lf 1728659) (lf 6715398563727063498796) (lf 1728659) (lf 1728659)) (node (lf 68727329415221) (lf 15973179502) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 1130538762775740532) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 864785690951942188) (lf 8707691956389057855526) (lf 88859811084653856798556166)) (node (lf 12685058205) (lf 963853890657894424) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 963869283820683316) (lf 1810637) (lf 1810637))) (node (node (lf 112710479093899) (lf 3391803) (lf 107761535320076) (lf 112710479093899)) (node (lf 11068316684945203691532) (lf 13422362691) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453701) (lf 10469621788) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 917582) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537312403) (lf 3162479) (lf 17181081620) (lf 10537312403)) (node (lf 101716973740181) (lf 86866653331472) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 6420241649148895789096) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130537656418992142) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 828746454143238280) (lf 1008913529116033048) (lf 130854232637496) (lf 828746454143238280)) (node (lf 3825639449) (lf 702645109988229144) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 109962706092076) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 891802890870751259) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 286739) (lf 14020088513050675347548) (lf 936849887965347896) (lf 286739)) (node (lf 8117414155484147122316) (lf 89620667564060) (lf 134154378182736) (lf 8117414155484147122316)) (node (lf 516157) (lf 756688307798474776) (lf 516157) (lf 516157)) (node (lf 1761481) (lf 819750794927980590) (lf 1761481) (lf 1761481))) (node (node (lf 40133852274697) (lf 3440925) (lf 114358336749576) (lf 40133852274697)) (node (lf 57727112241161) (lf 11678277678) (lf 1153051259327840312) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 7527028272577902870556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 8265042170506912530496) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 25840603750407) (lf 3342663) (lf 8559955861018387841038) (lf 25840603750407)) (node (lf 34637770711055) (lf 1335374) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012103) (lf 7895981169550786134046) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 747682759421771784) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 3219847) (lf 114359276273686) (lf 47832447000599)) (node (lf 1499191) (lf 864786790262095888) (lf 1499191) (lf 1499191)) (node (lf 62127843434573) (lf 864783492666884136) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666995246) (lf 1130504671606538262) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 7158066364012550996100) (lf 141304157438144) (lf 1130537660042870852) (lf 7158066364012550996100)) (node (lf 1351843) (lf 918821190502998046) (lf 17181868148) (lf 1351843)) (node (lf 2056381) (lf 7379508360984463310872) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 95665028448302) (lf 1007711) (lf 1007711))) (node (node (lf 900812293645844612) (lf 3162407) (lf 1153022668803866632) (lf 900812293645844612)) (node (lf 128105521160359) (lf 13087703092) (lf 9002947965552190685254) (lf 128105521160359)) (node (lf 680003) (lf 7895990175650529263644) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 8265060189303468556360) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361882121) (lf 3195219) (lf 17181032462) (lf 44531361882121)) (node (lf 11745468585) (lf 1597552) (lf 11745468585) (lf 11745468585)) (node (lf 7181279307) (lf 819741998834958366) (lf 7181279307) (lf 7181279307)) (node (lf 7047028777) (lf 140747891343368) (lf 7047028777) (lf 7047028777))) (node (node (lf 118208171532435) (lf 107214463729680) (lf 7674737329858134196246) (lf 118208171532435)) (node (lf 101717107859607) (lf 105558351282192) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843385361) (lf 1008898681950814248) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986913395) (lf 13154345028) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1130533264412213352) (lf 10000375941)) (node (lf 125906229502117) (lf 918841537642201128) (lf 8560172045895129923620) (lf 125906229502117)) (node (lf 8389140541) (lf 109961363914776) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 900818886755680308) (lf 1663131) (lf 1663131))) (node (node (lf 42332338626571) (lf 3408175) (lf 8707908112678497615880) (lf 42332338626571)) (node (lf 3154468875) (lf 105564055928896) (lf 3154468875) (lf 3154468875)) (node (lf 47834057990151) (lf 9298023790048298139676) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 117661435084876) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496403) (lf 3162467) (lf 1153052356020912142) (lf 15944596496403)) (node (lf 16308953267) (lf 756690501989793808) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114897932) (lf 1008893184392675358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 1130537656284774412) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1261021641035644936) (lf 734172511369134104) (lf 114360350015526) (lf 1261021641035644936)) (node (lf 3825655861) (lf 123152819290128) (lf 3825655861) (lf 3825655861)) (node (lf 1728661) (lf 95669054717996) (lf 1728661) (lf 1728661)) (node (lf 139104664576181) (lf 16509747227) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764917767) (lf 3440913) (lf 5534662808028219293704) (lf 4764917767)) (node (lf 100616656707719) (lf 107213927071788) (lf 7674737338654227218470) (lf 100616656707719)) (node (lf 16980091037) (lf 9298167903037351002136) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 12080513076) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3408193) (lf 130851279847436) (lf 112711552835717)) (node (lf 11068532865973856010252) (lf 963882483530252364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453641) (lf 1008892085954936860) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 123159664394326) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537345173) (lf 3342703) (lf 8560027921910960783380) (lf 10537345173)) (node (lf 134702322573461) (lf 819747494782369808) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 7895981175048344272936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 10403086356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286299) (lf 10200834072) (lf 108864805060676) (lf 1286299)) (node (lf 3825541145) (lf 85772107743256) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672326) (lf 112161729380396) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1112522164304265398) (lf 1130537657895387172) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204357) (lf 114852565098911132447113276) (lf 1130533261190987832) (lf 1204357)) (node (lf 10551960982613777399830) (lf 10469531676) (lf 130857453863016) (lf 10551960982613777399830)) (node (lf 1007677) (lf 7895981166252251250712) (lf 1007677) (lf 1007677)) (node (lf 14430052505) (lf 9297978763947629002798) (lf 14430052505) (lf 14430052505))) (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 134149546344456) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 900818892459933748) (lf 9002902928456405270596) (lf 57728185999369)) (node (lf 175926223011896) (lf 92369446043676) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321425) (lf 112163071557696) (lf 15101321425) (lf 15101321425))) (node (node (lf 81605370723237347941498886) (lf 3375437) (lf 7674521152677973508110) (lf 81605370723237347941498886)) (node (lf 11142328850567594852366) (lf 14362632278) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 94568603549726) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 882790748243132424) (lf 16040911047) (lf 16040911047))) (node (node (lf 84022336846697872777953286) (lf 3473789) (lf 135249997512726) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 1135002771930857488) (lf 65424767508503) (lf 65424767508503)) (node (lf 44535523123217) (lf 105564391079976) (lf 44535523123217) (lf 44535523123217)) (node (lf 131407344877742) (lf 1130531059885998102) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1130531063107223622) (lf 2483101701)) (node (lf 1351717) (lf 86868935335966) (lf 7305658340891777351716) (lf 1351717)) (node (lf 2056383) (lf 9297969744653746339864) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 117659421818926) (lf 1810643) (lf 1810643))) (node (node (lf 1006739467) (lf 3309863) (lf 9002893888271801679880) (lf 1006739467)) (node (lf 15637749925) (lf 107214598438966) (lf 1153055658313941062) (lf 15637749925)) (node (lf 1728707) (lf 95667980976156) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 109958679609416) (lf 1876163) (lf 1876163))) (node (node (lf 1225023080250851340) (lf 3539287) (lf 7305649321597894688782) (lf 1225023080250851340)) (node (lf 105564794618024) (lf 702645106632753168) (lf 105564794618024) (lf 105564794618024)) (node (lf 13758980235) (lf 864777995108745246) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 1130484879725854732) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6715326495144419672198) (lf 13086867472) (lf 91270471270436) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 1135017065582231568) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159329734856) (lf 963862686750916648) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 13288562758) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 1130538761970434152) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 1134999476013858856) (lf 9002902910864219226148) (lf 8412526037914533249156)) (node (lf 4094009373) (lf 918817894384107544) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 7896125296833490157620) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957921293) (lf 3375413) (lf 1153056753664835592) (lf 24740957921293)) (node (lf 15772000427) (lf 12886237248) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821735768159698950) (lf 109961632350236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 13691125836) (lf 7047258149) (lf 7047258149))) (node (node (lf 29138736029701) (lf 3178857) (lf 107762072190996) (lf 29138736029701)) (node (lf 31339638464533) (lf 900805692213133328) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871749) (lf 963857189192777758) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 16845488142) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84122774184073) (lf 810737553325326360) (lf 134151559610406) (lf 84122774184073)) (node (lf 31339772715033) (lf 917520) (lf 31339772715033) (lf 31339772715033)) (node (lf 2007261) (lf 8264952087519248678956) (lf 2007261) (lf 2007261)) (node (lf 1135041812513980596) (lf 2097179) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 6789068426640514777096) (lf 11208302727)) (node (lf 127005338427527) (lf 107213927350316) (lf 1153035864956862502) (lf 127005338427527)) (node (lf 4362592287) (lf 138548666662936) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 7527172402059630149686) (lf 6510338127) (lf 6510338127))) (node (node (lf 918828891447050372) (lf 3522881) (lf 6125057699778824273932) (lf 918828891447050372)) (node (lf 130303739125925) (lf 112163273179212) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 10469900316) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 15033303136) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3457393) (lf 8560172037099036901396) (lf 99516339626117)) (node (lf 101716973625493) (lf 1008898681950502928) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028331806791) (lf 6715398561528040243240) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930598604) (lf 1130504671472320532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1286173) (lf 734173611149213724) (lf 134153572876356) (lf 1286173)) (node (lf 101717107974297) (lf 711652309242986520) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248573974) (lf 8265105209906579554348) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852597305) (lf 1130504672680280102) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 1130538758749208632) (lf 1204359)) (node (lf 999886538786652302) (lf 783715955963707422) (lf 130857722298476) (lf 999886538786652302)) (node (lf 1007679) (lf 7527055291976643887128) (lf 1007679) (lf 1007679)) (node (lf 15101141145) (lf 105564793733166) (lf 15101141145) (lf 15101141145))) (node (node (lf 79791760605869320014209028) (lf 3490079) (lf 1153011673687425032) (lf 79791760605869320014209028)) (node (lf 11342766245) (lf 963869282075697204) (lf 9002947964452679057476) (lf 11342766245)) (node (lf 12953559225) (lf 7895981168451274506268) (lf 12953559225) (lf 12953559225)) (node (lf 17248821469) (lf 12885540928) (lf 17248821469) (lf 17248821469))) (node (node (lf 86871016292486) (lf 3539277) (lf 101164599672846) (lf 86871016292486)) (node (lf 16040452267) (lf 1135030259721961539) (lf 16040452267) (lf 16040452267)) (node (lf 128106595131529) (lf 8264925058224903012382) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1130517864806744072) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301523) (lf 112163272884259) (lf 7305649325995941199894) (lf 87421443301523)) (node (lf 93696104703966975552176150) (lf 98961281417232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 9298059825442386935848) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 16845668388) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 1130538759688732742) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 10603749406) (lf 9076545771971115532324) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 8264961083723387158552) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 11677859886) (lf 1827027) (lf 1827027))) (node (node (lf 11476770955) (lf 3326251) (lf 9002902895471056437256) (lf 11476770955)) (node (lf 15637881001) (lf 13087719478) (lf 9003074071839315427408) (lf 15637881001)) (node (lf 97926681079912863791333380) (lf 8264952078723155656732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 123158724870216) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3318163) (lf 9076536752677232869390) (lf 1543675923)) (node (lf 12886311080) (lf 783709901133381648) (lf 12886311080) (lf 12886311080)) (node (lf 44535388872717) (lf 105563719991326) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 828747552983023628) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7896026205551489900678) (lf 123158389325840) (lf 114360215797796) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 112157702848528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159329734856) (lf 123156577386536) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 15570526312) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 3391755) (lf 140754334613612) (lf 1006706695)) (node (lf 30239724199943) (lf 783720896249823267) (lf 9076870031144286797860) (lf 30239724199943)) (node (lf 12953559213) (lf 83570400542744) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 1008905279020580916) (lf 1843421) (lf 1843421))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 7231790286609372577804) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 963880282359513160) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 112160655638556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 14362001486) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657363) (lf 3178861) (lf 129752305074196) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 756691601501437968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 123155906297886) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 936833944174329870) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12416393367) (lf 900827138058944536) (lf 108863999754296) (lf 12416393367)) (node (lf 35737953542169) (lf 6346382606463792283672) (lf 35737953542169) (lf 35737953542169)) (node (lf 2007189) (lf 100067101294636) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 1130494776941264932) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 7674521149379438624776) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 11543273516) (lf 7674737348549831868472) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 711654510547943452) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 1008906378532208694) (lf 6375989279) (lf 6375989279))) (node (node (lf 17043571204107) (lf 3227973) (lf 8560027917512914272268) (lf 17043571204107)) (node (lf 12684992653) (lf 13691805772) (lf 12684992653) (lf 12684992653)) (node (lf 12101532530700077006856) (lf 7895963155152276619294) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274535) (lf 1130480481410842632) (lf 7047274535) (lf 7047274535))) (node (node (lf 6641530511650192507012) (lf 3506547) (lf 1153035863748902932) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 810742494416699408) (lf 134702859460773) (lf 134702859460773)) (node (lf 61029271330887) (lf 8264952085320225423400) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298226494919463764140) (lf 1130531059751780372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164980977407000588) (lf 783715955829489692) (lf 127556637229126) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 9297870665461944008728) (lf 106115288703145) (lf 106115288703145)) (node (lf 16577716439) (lf 9298167914032467279916) (lf 16577716439) (lf 16577716439)) (node (lf 206715971502136) (lf 1130531060959739942) (lf 206715971502136) (lf 206715971502136)))))) (node (node (node (node (node (lf 155653) (lf 2056435) (lf 140754334040102) (lf 155653)) (node (lf 990878240020267148) (lf 89620667285532) (lf 127557308317776) (lf 990878240020267148)) (node (lf 833265998702641304) (lf 7527028270378879615000) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116066455) (lf 7084369475098456277038) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13745036271623) (lf 3522841) (lf 101164197019656) (lf 13745036271623)) (node (lf 57727112241189) (lf 918829992434565166) (lf 9076734934150581715000) (lf 57727112241189)) (node (lf 12819226783) (lf 6641584557038233780252) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 123157516910646) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3211591) (lf 1153049057351761932) (lf 43433863553039)) (node (lf 8707709974640019669132) (lf 13087146062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 7084324430306089467934) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 10402988040) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 3506553) (lf 91269531746326) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 1135001672419213328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929432590) (lf 819747498674798632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856897071) (lf 10403102742) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 1597579) (lf 17249042656) (lf 1044942876092203076) (lf 1597579)) (node (lf 319523) (lf 864780749256523806) (lf 135255903092846) (lf 319523)) (node (lf 1548467) (lf 95667712540696) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 112161863598126) (lf 1007709) (lf 1007709))) (node (node (lf 110512261243017) (lf 3260709) (lf 7305739390291907379208) (lf 110512261243017)) (node (lf 11342766217) (lf 1135006073083625524) (lf 8560226107782356140102) (lf 11342766217)) (node (lf 565315) (lf 6715398554930970476572) (lf 565315) (lf 565315)) (node (lf 876645) (lf 123158187999296) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 3178833) (lf 130851414065166) (lf 9346855575561)) (node (lf 16040452239) (lf 917539) (lf 16040452239) (lf 16040452239)) (node (lf 8560226109437932765320) (lf 810734799580200990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161865) (lf 1130534357481406472) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615582834823) (lf 94562496643088) (lf 7674674279463350894614) (lf 100615582834823)) (node (lf 105015777091751) (lf 100060793061392) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418129) (lf 918826690477129768) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171728) (lf 16845832248) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1130537660848177232) (lf 10000343173)) (node (lf 125905692598437) (lf 810740302842593320) (lf 9076626836764408348708) (lf 125905692598437)) (node (lf 4362575925) (lf 9298023787849274884120) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 7896071253637961613364) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3506477) (lf 9002947931467330224136) (lf 1155085)) (node (lf 3154485291) (lf 963875879145463872) (lf 1153056758496673872) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 100066027552796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 13690847308) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3490145) (lf 8781587005880947834894) (lf 12013723795)) (node (lf 12148170899) (lf 1008889885857349648) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 9298077834343338311710) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 1044920335097200652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 1335312) (lf 17181212708) (lf 31337759301641)) (node (lf 35737953558581) (lf 138546787237904) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 7084333445201925619756) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 16846274670) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 140754334679156) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 9076626837863919976486) (lf 88859811120682653817520134)) (node (lf 16980091061) (lf 9298122867041077215256) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 117659824472116) (lf 2072797) (lf 2072797))) (node (node (lf 112711552835723) (lf 3506491) (lf 108861046964236) (lf 112711552835723)) (node (lf 11068532865973856059428) (lf 13423370312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259987013) (lf 8265105201110486532124) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 16912449614) (lf 15638241477) (lf 15638241477))) (node (node (lf 12147925139) (lf 3211631) (lf 6789140490831622602772) (lf 12147925139)) (node (lf 134702591025331) (lf 86868935032848) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132676) (lf 6641602578033813061672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 1130538755930636302) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 237595) (lf 83570400190488) (lf 134152767569976) (lf 237595)) (node (lf 35737953443865) (lf 8264843990133075312664) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426781003847) (lf 918828887218683948) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928128694) (lf 891802894427799588) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675347516) (lf 1130517868027969592) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1134996726765027356) (lf 135253889826896) (lf 1302559)) (node (lf 499763) (lf 92369177608216) (lf 499763) (lf 499763)) (node (lf 1761433) (lf 7896026214343152943150) (lf 1761433) (lf 1761433))) (node (node (lf 40134926016521) (lf 3473693) (lf 127552476479496) (lf 40134926016521)) (node (lf 31338833158153) (lf 11677491246) (lf 1153055657374416952) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 7895963154052764991516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 109964048269376) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43433863667727) (lf 3375433) (lf 82472901722126) (lf 43433863667727)) (node (lf 61026049777679) (lf 639043) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512009) (lf 8264916051025648255006) (lf 13490512009) (lf 13490512009)) (node (lf 15638257863) (lf 1130494775062216712) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327059) (lf 3391869) (lf 127553416003606) (lf 30238650327059)) (node (lf 34638441930791) (lf 900815587817930768) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523155985) (lf 7896071247040891846696) (lf 44535523155985) (lf 44535523155985)) (node (lf 110620845065368920025317422) (lf 1130511268676403222) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1089541) (lf 17248813248) (lf 1130538759554515012) (lf 1089541)) (node (lf 1368227) (lf 89620801503262) (lf 17181884534) (lf 1368227)) (node (lf 1564851) (lf 810731501045317656) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 1135002771931119662) (lf 680011) (lf 680011))) (node (node (lf 7379454317793297612932) (lf 3211559) (lf 7305793433487435923464) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 100066497511478) (lf 9076734941847163109446) (lf 128104447402121)) (node (lf 1614019) (lf 8264925057125391384604) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 918844282663174216) (lf 1892581) (lf 1892581))) (node (node (lf 1224988445433233416) (lf 3359063) (lf 6125057700878335901710) (lf 1224988445433233416)) (node (lf 12953444525) (lf 16912769148) (lf 12953444525) (lf 12953444525)) (node (lf 5167996939) (lf 8264961087021922041886) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 140754333794312) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985488007) (lf 112161125400592) (lf 1153035863883120662) (lf 100615985488007)) (node (lf 135802102669479) (lf 12885426192) (lf 135802102669479) (lf 135802102669479)) (node (lf 62128917192721) (lf 92366493564968) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 16845930564) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1071984265065775208) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 92364211773480) (lf 9076680879959936892964) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 918817892102406168) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 7896107282434980642868) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 24740957888523) (lf 3457327) (lf 1153049057083326472) (lf 24740957888523)) (node (lf 90068884478223274941366282) (lf 1135012670153392192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98530627489893313900199942) (lf 105563585773596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 1008918474234003532) (lf 7315726437) (lf 7315726437))) (node (node (lf 29138736029715) (lf 3195235) (lf 8559964871516177481748) (lf 29138736029715)) (node (lf 8929043885775664726162) (lf 783712100156669968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082885) (lf 86868935426078) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 1130538755796418572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1261038683667218452) (lf 878287699444989976) (lf 127554489745446) (lf 1261038683667218452)) (node (lf 35737953558569) (lf 1135030259721961488) (lf 35737953558569) (lf 35737953558569)) (node (lf 14161584277) (lf 7084360466799689891884) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 16510050422) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 78074452492296) (lf 4765048839)) (node (lf 127005875314855) (lf 1008900885470511148) (lf 8707800042780114944038) (lf 127005875314855)) (node (lf 1564735) (lf 123155503644696) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 138550545711156) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3440961) (lf 134149814779916) (lf 112711552966797)) (node (lf 11611234469) (lf 1008918477656555596) (lf 11611234469) (lf 11611234469)) (node (lf 57729259986953) (lf 9298167905236374257692) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 14362214486) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 3375473) (lf 8560036929110215540756) (lf 99516071190661)) (node (lf 103916265447589) (lf 900812289282998288) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 8264916056523206393896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 16845537300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1302683) (lf 10939990040) (lf 114362363281476) (lf 1302683)) (node (lf 94298575369917379513745432) (lf 6346391613663047041048) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12617996332616565440534) (lf 963864884029276204) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913385) (lf 140748495478820) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1335429) (lf 141304224719085) (lf 1071957876786708536) (lf 1335429)) (node (lf 10551960982613777399822) (lf 13087506460) (lf 134155988795496) (lf 10551960982613777399822)) (node (lf 516147) (lf 8264916047727113371672) (lf 516147) (lf 516147)) (node (lf 1843401) (lf 100067235512366) (lf 1843401) (lf 1843401))) (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 135249057988616) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 918833290969448500) (lf 1153030369411907652) (lf 10920724715757726105608)) (node (lf 12953575609) (lf 6420241642551826022428) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 963875879145553984) (lf 17248821471) (lf 17248821471))) (node (node (lf 96217938911371) (lf 3391821) (lf 8559964868217642598414) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 14362001475) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 6715398556030482104350) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1130511267736879112) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279848181778) (lf 3506557) (lf 17181098006) (lf 84023517546408279848181778)) (node (lf 30239992635415) (lf 11677319184) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192783) (lf 7527172394363048755240) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877742) (lf 1130537656955863062) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 1130533262130511942) (lf 4630585349)) (node (lf 29140078370853) (lf 107212987826206) (lf 8560036937906308562980) (lf 29140078370853)) (node (lf 1466539) (lf 98966247473176) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1008901981559586862) (lf 1810635) (lf 1810635))) (node (node (lf 5033271307) (lf 3326247) (lf 1153029265873731592) (lf 5033271307)) (node (lf 128105521160357) (lf 12214255651) (lf 1153056757825585222) (lf 128105521160357)) (node (lf 1613893) (lf 7379508363183486566428) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 13422411848) (lf 1876131) (lf 1876131))) (node (node (lf 1225023080250851336) (lf 3359067) (lf 8560027918612425900046) (lf 1225023080250851336)) (node (lf 11678351528) (lf 711652306021711888) (lf 11678351528) (lf 11678351528)) (node (lf 1053954476615417994) (lf 8265006123018195828766) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 10403020812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 117653516083216) (lf 101166076067876) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 13422362640) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027423944) (lf 117659019165736) (lf 14027423944) (lf 14027423944)) (node (lf 16443662515) (lf 16845946950) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 140754334580840) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 11274616867) (lf 9076689887159191650340) (lf 8412526040113556504708)) (node (lf 8389107757) (lf 112160387203096) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 8265060178308352278580) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143965709) (lf 3391797) (lf 78074720927756) (lf 42333143965709)) (node (lf 11745452171) (lf 12885450816) (lf 11745452171) (lf 11745452171)) (node (lf 127008023044231) (lf 918820091125661724) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 138552156323916) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004465157) (lf 3211625) (lf 108861583835156) (lf 29139004465157)) (node (lf 64325255864357) (lf 85767141687312) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 117658348077086) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 828747553117241358) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893333) (lf 819744752580083736) (lf 135251071254566) (lf 10268893333)) (node (lf 3825655849) (lf 16912449552) (lf 3825655849) (lf 3825655849)) (node (lf 1810581) (lf 9297969755648862617644) (lf 1810581) (lf 1810581)) (node (lf 2023543) (lf 2097307) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 82472499068936) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 1135001675037114412) (lf 8707908129171172032550) (lf 6715398561535624495238)) (node (lf 4228309039) (lf 7084261378811794538524) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 109963377180726) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828892453707914) (lf 3547567) (lf 6789140486433576091660) (lf 918828892453707914)) (node (lf 12684992677) (lf 1135019264605519939) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874249) (lf 138548935098396) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 138553498501216) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537312389) (lf 3482023) (lf 8560181044298291658772) (lf 10537312389)) (node (lf 134702591025317) (lf 92366493253648) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523106831) (lf 9297942731852075089960) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413930598572) (lf 1130512368053829652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537050976269) (lf 756694358065217564) (lf 135253084520516) (lf 33537050976269)) (node (lf 106115288719529) (lf 7895918115857467949080) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430134471) (lf 963864885774172204) (lf 14430134471) (lf 14430134471)) (node (lf 1693418338862825528) (lf 1130511269750145062) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1335431) (lf 9445872513900345000124) (lf 140754334187576) (lf 1335431)) (node (lf 999903581552459926) (lf 878297595452440606) (lf 134156257230956) (lf 999903581552459926)) (node (lf 417835) (lf 7895990173451506008088) (lf 417835) (lf 417835)) (node (lf 123159665246360) (lf 900815588220796974) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 92919001325703) (lf 3522847) (lf 7305658325498614562824) (lf 92919001325703)) (node (lf 101716168335525) (lf 1008905283517022260) (lf 9076734940747651481668) (lf 101716168335525)) (node (lf 17248559293) (lf 8264916049926136627228) (lf 17248559293) (lf 17248559293)) (node (lf 141302345474257) (lf 8265105220901695832128) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95667109314694) (lf 3359055) (lf 108861181181966) (lf 95667109314694)) (node (lf 12819226791) (lf 15033172003) (lf 12819226791) (lf 12819226791)) (node (lf 15638077641) (lf 783713204097630238) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266164902) (lf 1044920334828765192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615582834835) (lf 107212584452112) (lf 8560027923010472411158) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 1008905279020367888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418185) (lf 109962437656616) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 11141341222) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 140754334302278) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 13087522846) (lf 7231952429390097743908) (lf 88255274414891845003001860)) (node (lf 2056363) (lf 100065759117336) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 138550143057966) (lf 1827019) (lf 1827019))) (node (node (lf 13624254603) (lf 3375405) (lf 1153030365385375752) (lf 13624254603)) (node (lf 15637749897) (lf 900825489529700416) (lf 1153051260938453072) (lf 15637749897)) (node (lf 11953940559313576148996) (lf 810733702350274588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 13422690376) (lf 1892515) (lf 1892515))) (node (node (lf 3422724115) (lf 3375457) (lf 1153012773601722382) (lf 3422724115)) (node (lf 1466419) (lf 864774695634010128) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 7896107270340352737310) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1130504670935449612) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 13087146000) (lf 127554355527716) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1135019264605519888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 11275206696) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 16846225512) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 1130537662861443182) (lf 1543577607)) (node (lf 56628540203047) (lf 810742501865848876) (lf 9076897052742051069988) (lf 56628540203047)) (node (lf 12953559197) (lf 1134990677303214104) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1135006070466002996) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 90169349013516) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 109962102440008) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486466154191170060422) (lf 963856087936253980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 123152819290190) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190675) (lf 3195245) (lf 130851816718356) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 783713199668314128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 1134993975838375966) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930162339885) (lf 1044920335231418382) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 101715094446217) (lf 918823944382414872) (lf 114361557975096) (lf 101715094446217)) (node (lf 4362543157) (lf 6420169582758764707864) (lf 4362543157) (lf 4362543157)) (node (lf 14832672917) (lf 7896071249239915102252) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 828752501791981604) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 9076473698983914684424) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 13087637548) (lf 1153030368606601272) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 9297870667660967264284) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 12214452278) (lf 15101321431) (lf 15101321431))) (node (node (lf 25839664226315) (lf 3260741) (lf 8781388846397831544844) (lf 25839664226315)) (node (lf 15906349229) (lf 117653516173379) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614661) (lf 8264898036627138740254) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 698136016694919176) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 3211639) (lf 9003056024455457079316) (lf 1237015)) (node (lf 134702322458773) (lf 918828887084204048) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197523471) (lf 98967321215016) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413527748780) (lf 1130533258775068692) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10478164998020038606868) (lf 810737553593761820) (lf 129755660517446) (lf 10478164998020038606868)) (node (lf 106115288703129) (lf 86871619387416) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038103) (lf 123156845821996) (lf 14967038103) (lf 14967038103)) (node (lf 1024123) (lf 1130533259983028262) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155655) (lf 2056427) (lf 1130511270958104632) (lf 155655)) (node (lf 990895282651873428) (lf 963856087935901724) (lf 129756331606096) (lf 990895282651873428)) (node (lf 864792845495894168) (lf 7895963151853741735960) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798001593970114710) (lf 7379517380278345973806) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13745036271621) (lf 3375389) (lf 107761266884616) (lf 13745036271621)) (node (lf 31338833174537) (lf 107214061568046) (lf 1153035866164822072) (lf 31338833174537)) (node (lf 1581121) (lf 7084306414808068325404) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 12214730806) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603750411) (lf 3227975) (lf 1153051256375050252) (lf 25840603750411)) (node (lf 1433647) (lf 138546787237955) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 7527046288075924013086) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 16845438984) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 3539321) (lf 101165136543766) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 11543085072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 100066832859176) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 16845553686) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 1335443) (lf 17249042624) (lf 1130531062973005892) (lf 1335443)) (node (lf 352291) (lf 864777994370547742) (lf 17181818990) (lf 352291)) (node (lf 1548459) (lf 6715425574329711493144) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 963865983540903982) (lf 778323) (lf 778323))) (node (node (lf 756688309476966532) (lf 3309861) (lf 7674674271766769500168) (lf 756688309476966532)) (node (lf 15637749927) (lf 12080930868) (lf 8707800060372300988486) (lf 15637749927)) (node (lf 581699) (lf 7084333436405832597532) (lf 581699) (lf 581699)) (node (lf 843843) (lf 12885819456) (lf 843843) (lf 843843))) (node (node (lf 44531361898509) (lf 3211601) (lf 134149948997646) (lf 44531361898509)) (node (lf 96218744414351) (lf 1335408) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 8264952079822667284510) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1130537656016338952) (lf 7584161833) (lf 7584161833))) (node (node (lf 118209782161559) (lf 107213926793232) (lf 9076626829067826954262) (lf 118209782161559)) (node (lf 105015777091735) (lf 12214255632) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192777) (lf 112161460944936) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 13153894427) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1130538760359821392) (lf 11074084997)) (node (lf 99517145063557) (lf 900812295390167080) (lf 1153022670682914852) (lf 99517145063557)) (node (lf 4362575917) (lf 105563317338136) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 9298023803242437673012) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559947) (lf 3522861) (lf 9076734907762302648328) (lf 15944059559947)) (node (lf 3020251147) (lf 1008911876090257472) (lf 1153051262549065832) (lf 3020251147)) (node (lf 1630279) (lf 7896071240443822080028) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1153035863346249742) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 83570400100368) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 112160789856286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1130531059214909452) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 548880) (lf 101166210285606) (lf 31337759285257)) (node (lf 31339772813353) (lf 638992) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728709) (lf 783720900679024684) (lf 1728709) (lf 1728709)) (node (lf 8389566517) (lf 16375832692) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764852231) (lf 3375377) (lf 140754334695542) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 918841537910636588) (lf 1153022670817132582) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 117657945423896) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 1008905280094470196) (lf 1810589) (lf 1810589))) (node (node (lf 95118293049477) (lf 3350935) (lf 114358605185036) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 112155421147171) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 40136939708425) (lf 963856089681149980) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1008923971792142422) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657349) (lf 3244399) (lf 7231862348601457147924) (lf 86321931657349)) (node (lf 99517816152213) (lf 1134993975837704208) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 6715389554328785485864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 140754333843470) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 253979) (lf 89620399128600) (lf 135252279214136) (lf 253979)) (node (lf 4362543145) (lf 702645112269930520) (lf 4362543145) (lf 4362543145)) (node (lf 47834326425623) (lf 7896125292435443646508) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 1044925283906158628) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1106053) (lf 14020088513050675216444) (lf 1044936279022436408) (lf 1106053)) (node (lf 10551816850382935736334) (lf 10469269532) (lf 17181573200) (lf 10551816850382935736334)) (node (lf 499755) (lf 6420241640352802766872) (lf 499755) (lf 499755)) (node (lf 15101255881) (lf 8264961095818015064110) (lf 15101255881) (lf 15101255881))) (node (node (lf 40134926082057) (lf 3490077) (lf 129751499767816) (lf 40134926082057)) (node (lf 57728185999397) (lf 13087653934) (lf 7674737355146901635140) (lf 57728185999397)) (node (lf 175926223028284) (lf 8264898035527627112476) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818512) (lf 7896125303430559924288) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 81604190059559036492267526) (lf 3424585) (lf 6051207674188580175886) (lf 81604190059559036492267526)) (node (lf 11142112669538808283150) (lf 1597518) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 774706004842872862) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 828747552714588168) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371475) (lf 3416479) (lf 129752439291926) (lf 47830836371475)) (node (lf 31339772698647) (lf 963865983540641808) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412361) (lf 8265006128515753967656) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503516619794991923246) (lf 1130512368188047382) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 872488965) (lf 141304157438144) (lf 140754334285892) (lf 872488965)) (node (lf 1400995) (lf 107212987547678) (lf 6789149506826970382372) (lf 1400995)) (node (lf 1564843) (lf 7896017195049270280216) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 11677581358) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900812294652502150) (lf 3227943) (lf 7674728314962298044424) (lf 900812294652502150)) (node (lf 12416524453) (lf 963870381587324982) (lf 1153035867104346182) (lf 12416524453)) (node (lf 1630403) (lf 783712104586002460) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 112163608428616) (lf 1925349) (lf 1925349))) (node (node (lf 10035389073414974177288) (lf 3424599) (lf 6789140487533087719438) (lf 10035389073414974177288)) (node (lf 12953444521) (lf 16912449603) (lf 12953444521) (lf 12953444521)) (node (lf 7181295691) (lf 100066161770526) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 698136016963354636) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118208171532423) (lf 112155286855696) (lf 1153049058022850582) (lf 118208171532423)) (node (lf 135802102669463) (lf 109956397858832) (lf 135802102669463) (lf 135802102669463)) (node (lf 101553901283135817486237712) (lf 11274928168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986896947) (lf 13288128539) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 1130534363923857512) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 1008913530189774888) (lf 8560181053094384680996) (lf 8412526040113757855906)) (node (lf 4094074909) (lf 7896125281440327368728) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 900818889037381684) (lf 6510321741) (lf 6510321741))) (node (node (lf 15944059559941) (lf 3506479) (lf 1153052355618258952) (lf 15944059559941)) (node (lf 11745468587) (lf 1135012667535679552) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 900805694897848348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 9298167931624653324364) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004465171) (lf 3309923) (lf 90169885884436) (lf 29139004465171)) (node (lf 1482805) (lf 810733698323546128) (lf 1482805) (lf 1482805)) (node (lf 130306155323595) (lf 1134993975838097438) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 140754333827084) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1261038683667218440) (lf 774708756306296856) (lf 129753513033766) (lf 1261038683667218440)) (node (lf 35737953558553) (lf 15033171984) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443400341) (lf 810742496161595436) (lf 16443400341) (lf 16443400341)) (node (lf 139104664461493) (lf 16509788278) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 1152999579059339272) (lf 9597689991)) (node (lf 100617059360903) (lf 1008900880973979692) (lf 9002947947960004640806) (lf 100617059360903)) (node (lf 4362592311) (lf 1134990677303492632) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 8265006136212335362102) (lf 1826911) (lf 1826911))) (node (node (lf 774704907278172292) (lf 3473729) (lf 135249326424076) (lf 774704907278172292)) (node (lf 11611234445) (lf 1008918473160097859) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874309) (lf 123155772080156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 138552827412566) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268876933) (lf 3408241) (lf 8560117993903508357140) (lf 10268876933)) (node (lf 103916265447573) (lf 92364211552272) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 774711502401011752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 1130493676355878932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269907) (lf 10201096216) (lf 127556503011396) (lf 1269907)) (node (lf 106115288719541) (lf 6420178589958019465240) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 94565516820524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913337) (lf 140754334023716) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1597573) (lf 141304224719037) (lf 1130534360702631992) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 756691603313459230) (lf 135255500439656) (lf 86441664369572064459407374)) (node (lf 516139) (lf 94568200896536) (lf 516139) (lf 516139)) (node (lf 1843353) (lf 8265006131814288850990) (lf 1843353) (lf 1843353))) (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 17180983304) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 918841538447507508) (lf 8560226106682844512324) (lf 10920940896786378440712)) (node (lf 141300197744825) (lf 7084324429206577840156) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 1008911876090347584) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938911367) (lf 3457357) (lf 90169483231246) (lf 96217938911367)) (node (lf 11745452199) (lf 14362894422) (lf 11745452199) (lf 11745452199)) (node (lf 15638012101) (lf 7379481342685233922078) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 1130512367248523272) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546404981246148614) (lf 3539325) (lf 6125057705276382412822) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 864790088797028368) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750412305) (lf 900812289685913640) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040935598) (lf 1130538756467507222) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1130534361642156102) (lf 1409392645)) (node (lf 55528894341157) (lf 1134993975838007326) (lf 8781397866791225835556) (lf 55528894341157)) (node (lf 1466523) (lf 7084369463003828371480) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 123156980039726) (lf 2056413) (lf 2056413))) (node (node (lf 80396297311661228071944203) (lf 3457321) (lf 7674737322161552801800) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 12215148598) (lf 8781695128555888640080) (lf 128104447385737)) (node (lf 11953940561512800755778) (lf 810733700068573212) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 117661166649416) (lf 1925351) (lf 1925351))) (node (node (lf 1225023080250834952) (lf 3391835) (lf 8781388847497343172622) (lf 1225023080250834952)) (node (lf 12886327468) (lf 756688302966505488) (lf 12886327468) (lf 12886327468)) (node (lf 1679437) (lf 864777997390446622) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 16845471756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900690) (lf 123156241842192) (lf 107763145932836) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 112155421147152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034097868) (lf 1008898683024703528) (lf 15034097868) (lf 15034097868)) (node (lf 16577880275) (lf 13959913552) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 1130534364192292972) (lf 7231862348606289805445)) (node (lf 1368103) (lf 11275624488) (lf 1153049058962374692) (lf 1368103)) (node (lf 8389107741) (lf 963853888912998424) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 112162266251316) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3424565) (lf 81373255860236) (lf 42334217707533)) (node (lf 15772016811) (lf 13087801408) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 7896125283639350624284) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 1008923970718318670) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182836929063844724740) (lf 3309929) (lf 114359142055956) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 1008892084880637968) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510062301381) (lf 1008893185466564638) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 1130511268139532302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094462601) (lf 864774695634100248) (lf 17181229094) (lf 101715094462601)) (node (lf 3825655833) (lf 5829873772398985314328) (lf 3825655833) (lf 3825655833)) (node (lf 2007237) (lf 98967589650476) (lf 2007237) (lf 2007237)) (node (lf 7986896983) (lf 2097403) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10134610055) (lf 3211543) (lf 6124994647185017716744) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 1135001672419401772) (lf 7674728341350577111096) (lf 8486322024707362447522)) (node (lf 4228309023) (lf 711654508266242076) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 8265060179407863906358) (lf 6376054863) (lf 6376054863))) (node (node (lf 918828892453707908) (lf 3178821) (lf 7231862344203410636812) (lf 918828892453707908)) (node (lf 11611185293) (lf 13691543628) (lf 11611185293) (lf 11611185293)) (node (lf 12101532530700077023300) (lf 6715371534432717832222) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986815079) (lf 16912449648) (lf 7986815079) (lf 7986815079))) (node (node (lf 12147990677) (lf 3506545) (lf 1153030366190682132) (lf 12147990677)) (node (lf 134702591025301) (lf 11274616848) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232238784527) (lf 95668786282536) (lf 52232238784527) (lf 52232238784527)) (node (lf 1067481769849749676) (lf 1130517865612050452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 51129237020685) (lf 878294296783290396) (lf 17181474884) (lf 51129237020685)) (node (lf 106115288719513) (lf 8264852997332330070040) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430134423) (lf 117659287601196) (lf 14430134423) (lf 14430134423)) (node (lf 206716105818168) (lf 1130512369261789222) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1597575) (lf 9445872513899808129212) (lf 1130512371275055172) (lf 1597575)) (node (lf 999903581552459918) (lf 810737553727979550) (lf 135255768875116) (lf 999903581552459918)) (node (lf 1007667) (lf 8264925054926368129048) (lf 1007667) (lf 1007667)) (node (lf 778333) (lf 109962840309806) (lf 778333) (lf 778333))) (node (node (lf 110511187370119) (lf 3178789) (lf 7674593206973476683784) (lf 110511187370119)) (node (lf 92919941079177) (lf 1008913530995081268) (lf 1153035866970128452) (lf 92919941079177)) (node (lf 17248559289) (lf 774704905331245084) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 117660629778496) (lf 17248821457) (lf 17248821457))) (node (node (lf 95668115988618) (lf 3457359) (lf 114358739402766) (lf 95668115988618)) (node (lf 11745419407) (lf 15033720928) (lf 11745419407) (lf 11745419407)) (node (lf 14027399305) (lf 9297942726354516951070) (lf 14027399305) (lf 14027399305)) (node (lf 1908841) (lf 1130531058946473992) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301511) (lf 86865915133968) (lf 8781388851895389683734) (lf 87421443301511)) (node (lf 101717107957927) (lf 98963563118608) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535388905489) (lf 918826688195428392) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 16845684774) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 1044949473161969744) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 774711505823563816) (lf 7305739405685070168100) (lf 88255274414894044026257412)) (node (lf 2056347) (lf 864774696573861912) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 7084369478396991160372) (lf 2056415) (lf 2056415))) (node (node (lf 11476787339) (lf 3391789) (lf 8560226073697495678984) (lf 11476787339)) (node (lf 128105521160329) (lf 918839888039215168) (lf 9003083079038570184784) (lf 128105521160329)) (node (lf 11953940561512599404548) (lf 9297969746852769595420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 138551887888456) (lf 1990891) (lf 1990891))) (node (node (lf 5570207763) (lf 3408225) (lf 7674674275065304383502) (lf 5570207763)) (node (lf 3691421747) (lf 900803493189845008) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 109961766567966) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1130512367516958732) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 138546787147792) (lf 129753378816036) (lf 1253401)) (node (lf 9076653869361651826838) (lf 13690830864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12470512451469747699730) (lf 138549740404776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389566579) (lf 15838961772) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 1130538762373087342) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 819749701120606252) (lf 1153056755543883812) (lf 88858040197222780681601030)) (node (lf 16980123837) (lf 10201186328) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 12080234548) (lf 16980386013) (lf 16980386013))) (node (node (lf 81000834017453136196747268) (lf 3277113) (lf 91268860657676) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 109964249923656) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035945575395639430) (lf 1008892084881047580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1135030259721961550) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876947) (lf 3244397) (lf 134150351650836) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 900806791724777488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 10604118046) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1130531059349127182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876937) (lf 918841536568459288) (lf 127555697705016) (lf 10268876937)) (node (lf 31339638497305) (lf 7084252369413516525592) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443285653) (lf 8265006130714777223212) (lf 16443285653) (lf 16443285653)) (node (lf 13798700558169410289718) (lf 1130504672546062372) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 1153003977105915912) (lf 13355901063)) (node (lf 1384489) (lf 810743601377476654) (lf 8707800052675719594040) (lf 1384489)) (node (lf 12953575583) (lf 86871887822876) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 117659958689846) (lf 15101321375) (lf 15101321375))) (node (node (lf 17043571204103) (lf 3293509) (lf 9076536751577721241612) (lf 17043571204103)) (node (lf 15906218125) (lf 117660831105102) (lf 15906218125) (lf 15906218125)) (node (lf 13490512069) (lf 756691606333358110) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 1130481580922486792) (lf 7449927751) (lf 7449927751))) (node (node (lf 17044108140563) (lf 3252619) (lf 1153049057888632852) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 94563234840592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465414) (lf 819747496393097256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1130537656821645332) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606860) (lf 819744752848519196) (lf 134153707094086) (lf 10478164998020038606860)) (node (lf 101716973658265) (lf 6346436649659320827928) (lf 101716973658265) (lf 101716973658265)) (node (lf 16577650887) (lf 11543642156) (lf 16577650887) (lf 16577650887)) (node (lf 1007731) (lf 1130537658029604902) (lf 1007731) (lf 1007731)))))))
set_option maxRecDepth 524288 in
private def p35996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x507e24083b6a83b05040da541b8d5a1abc3c954198b3204143c39144a82f16642d685a51d81505606b8cd892b3239c4ac423b844600e4170823aa82705dc1c1541181720472a07c0b901e51fa640188288fcb1f9435c87e8a81b1dc4412540b82c6500aa04c6810371501e08e82d101720c1246ec98311b950163ee8c3ca807199c249420983d60822a00c0b902354ffe1b1817aa7fb08bc168802aa7bb01849ee4497892e20b29fdc7090f214fe61c88264a7ef0c1c3ca53f5803a1b229f9c707099d4fc619087150f29133e25384cea7df120c0dc53ed8e261e429f5c4a700da13429f4c3250f2d4f9e1a18440a30b07648c253e5a5fa213a450c8a127c7262c42853e1a5fa254a9efd3c112494f7625384cf012a240e48193db9312213a9ecc01b0042046a9ebc4f509d23c5a9eac575175d4f4e84987ed21294f462ca85ad16dd4f3e80c83531efd4bce3fe92f28f6f1b2440287b70c994f3628b8730a7971c2439953c984464d4c11f53c78c2a20ba4c6c4710915210e4c68843127e1a2a9e2c449091926064c887f7108b21144c0480b8ca2202a9e1c4a50975436e01c804121b54f064c48902a77f18e43258566a77b088c11d480d8ffa20329ddc0710151202e3fe880aa76f1ba440a93b70ee94ee625286d109de12ea9dbc827065a1e5a9dac3530da600f411e53b3859e02fc08c53b18fa2207207bc1a30d02088207ac0f5002203da981c48326054e969d2868aa75f198c2608566a75b079c23b818504254eae0f38479021a08529cdc47127354ea622a875f10214e9e34693a5891e152e4a2894711e108760f6821c8a8b1514311854aa72f19543aa92f2a6d317bc40fc92f112d036e334881e8163200c40e881f0f661ba436440098012001429d80da815f02c400780aea30b01c4057487f8042006c340811a906f214441ac00d106e20d22a8c0bd0aa203ca1dac07f0769137e4c1887e876b12bc302871709bd09f611683ab055609ea090c05d00be018402d8059024244748c491c9063e08b49d091fb04fa1c6490087f123b60a8c1d5827484fb4e848fd822d274a09f48ed83b50fe24802886c6d30475048602e805f00b6016425793971f0a44348c2831f0e36048426f93690d02120c10e53978256017c02d8059272e447c8e5831f0e364e849b493a5240a0ed48ee87f124194e9611682a3075609ea9d1c5ff09b94e86116870f054e09e29c4c3b527114e7e05f832702310d2e1a58440a73b0d0c1dc539b8896123a9ccc2db066d237e4b488dea72f01649c3c4af270d4e56256822b00aa00aa9c9c5c10c994e462ac85b4a71f26244b1538d8de2015426248ff927623fa9c5c98b11414e263d987e6a70f180428284d8a70b1c349b9538382861102454c5ff0fcd210642088a8818707c40615381863a0c5c2205377895e13629b9c4af09b52276257937690972274346884b1291224e9b98892a6ff16049bec84711314dee3768776a6f31cfc3c853778e36136a96fc66125bd4dd62338206a6e7266449e537182ea058c01542078cce081a9b7c71726db12bc26f536ba6b21a329abc1eb26ad4da6116871b04f94d9e3b88de2a6cb17042f0485f92fe217a9aac1eb26a924764cc891ca6c7055c47e887392d221ca4afc97f12bd4d86401881ea6bf262c47c535d8e3609ea9adc95f12fe23ea496c9991259247e444893e908f211c48f48bf931e22fa9acd2ef127d24c64a38930925f2114497534b83d64d2a9abc66b26ab1174104535391fe24ec45353518cd215b2970c66b25c14d2e336934aa69f23e44c58954a69b07b40f8811aa69711ac10453498f8e114440753478e161cc239dc17709251ce639c86ad0e754d1611a91b4a6871ae435f8790a6831ab43578790a67f223c4ca533d8e221f8a4b9c84712e54c5e2299316a6774bbc993c44f264d4ce61e0843506514cde0748208a66b08bc1188440915722ac4c488f6a66714cc326533184fe0cea997c80308d21dc4410532d8e4e1e9a982c7fd26094cae14291c2a65301dc08d53278ffa19643e3880ea64b211c4368132a64723ac444c98f11114c864b6848a90df23c40998849909221ba10fc117043d23564c788d4a63f12c4259864ca63b0cfc1af531ba5e21ea298cc75705d14c5e32c875710214c561a19310a627040c33d92eca6230b3c2308440a61f079432c81fca61b05240e6496da5de23aa426c7fd08aa1d5c3d2896d12de2134421891d131a204430f92e6a617118c984c16909252d7e5d7810d16bd4c1e426892d0bdd4c1632c880ea60707b40d0821ca6031b8c39852ff913e4bf64c488aa8f33043497e47978f2e1adc3cc52fd8f0e44924a5d125023f047c00c812091e7212c47948d190962342419c83312961aaa97dc485066d23364ba88cc9193266446452f9828200aa97bc1ed043d4bd612382c0a5e71e9440892f192de4bbe4c7898ca5db079c239848f042a4bae47492e99332224a44dc94711354b9e3118582a5cb1aac4a9898912954b8e20b82e8a5c307ac07692df88ce082296ec47125b711240f2848f01a623c40ff888f9092223a96cc1e501a607fc96bc13325ab22244c78868a5a71654968c6730d19081e0f5816b040d124e0f582068923124c2058490a59f0794329844903f94b360f3867508e6084a348c7870f4d1a3e348861f0d1d4b2e1e7846f0921) (ReplayFast.packedGroup 6 0x2212438c8f510e124864a389449233251c49048e7928e2462441c947110520ee473883a907f239c41f485991ce216241ec93b1079242649d890890c324ec430491792ea245a488c975122122de4ba88b690db25d4436490f9306243a46bc98311ad22e64c788b88843263c21040b7931e02da48ac98f122918be4cc862e91b7266446d48e392fe24a22dfc98b0b7d20c64c488308f6325ec3d846ab92a21aaa45dc94f0d5518be49a862e917324dc31745bf925616fa210c8e308410b3645c82cc907722ec166400d9076003241cc839001920c6418800c907b20f4006483f907e0032a73c6bf0ee95396383806d0aea133aa44c1eb29115266033949890b701b442d43bf895e0efa9aec4af26b95096115942484771b6411d53f380da4fca86dc03d21b503de0f680f681b7200c06d53ab8cf64eaa9dac28f27694e1e03f9386a73f01e49cf52df83d64b7a0a3c1ef028d1eee40287ba85b308bc16c4279845a09e213bc22d04ed14d62588534840707ac101420583d60812105c1eb04150956115825484a708ac129424f8456093a128c22b04a109d611682748e8b201c3a2481d9006207240dc80310352066401881889bb12bc26e434d84620d32126c22b0499086e0f6821a844307b4110421983da0862410c80310414c1622b9304898b12b426246058e2e181213ec07d04f951f6117947ca90b01e4a42538d895a4e32997c669265d538e2ad84c4a9c300ac35d8278a9bf066c01554dd854a02aaa6dc50d26e524e615c80a691cb18bc21088e51271136625785e309b152e601f94b8a9b305ec01080eea9af1c4c9b9489d8a1a01d444e54d58a1a12bc2ff83bea9a7515c26754d180e60a9405345638dd6158aa67c33926220ceaa66c67f0c394c56240931491cb251c472547180e60aa4a3848b591ce22d2a43c289290d532e299856a873f0e7c22044bb8076035c25d54c989c2516aa63c6c70d7a1f82a5ec06f2979531638887e0a97f01c4a5f53e1a7c21cb2a61c0490a3210b2a60c1b900420472a5fc1b90026029a25ec03f094e12f445648f9807e129c4aa84bd931623e425e54bd814e52ee008811ca89b513439643ad845a0eb438c827684f708b413d8279073e4e02a38c22d28e1375638b8dd4a973129436884bca96f0a8c72345fda64612222eec5fd0fc117362ee85cca96b08941868262a967129425e4265844a0992a43c2250df6521aa3ec74128f952c615183ab080d51761129499061a5172352c6a50e59391e11683ab1c8d52be05e864ca95b0e2c3f254718e3251c2a55c7b3293f1c643f0495990b2256439641dd83ba527aa1fc07f287d52a62e5864c8c0b12bc03f860509b950d60349434a94f0af439a44db895e01d426d42bf83c20afa4aec98b12b9529610681b490c72624431496792fe259aa51c0b3021d25a603081c102760e5c2f4896910b552860ef949f808a02b2470c99911c210829edc70d27b5527635b8732874708941c583a307de099c1838332a91715f4a459498a9370af405754998dfe15f42675497871e216aa4ac1df008a02a2a49c4af0e1a143c26d5491845a391aa47c30d291b133ca45c11310ca241aa44c667040951d628d947490eb262443a5487871e09922b1c4ad009e158a1b7c365063211021b1c36f06c6110204dc22501350ea639e876287470e8c1d482ee832f04ec0cb543f8e1a12bc285943ea90b0c7c9d054838d761af40155481860e0472a3fc4a7072e511c42d9455a8aa24222b1c563098951ce2b085550c994f6e3729472a74712bc385850b2745258e9ed8962a8fb0c6417880bf05b125364c5894d0d5551ee40a93c6a8f31c2c3995477845a09ea280c70d0a0251d63728736a7f3089402f809b8e0a4fe204cc73f0eed000604c8001013551ce2808730a8e30eb413d546f894a00d425e546d8e121e52a35c889112951a616b8440a7c74f8c47c5467806a512aa32c7b30fc1518e3879461854e1cca42dc2250e0e099213ec70f04f902de42d80b685f7129c17d84d0a8bf1c1c11284a7267a1f9435f85e30f261344183945d92125154131545b83c2516615c80ae85f7178c3f242ef85f60bbc2205457a6be2412a2ac93b1165514e31e8564a8a30bfc2b180f2a89f1c443f585fd8d7e1e6a2fbc5fd0bee1932a26d3c112a5512e25286db09795126040889c800b01740cb8005012d50de1cb9436a88f1c0c2f484d0a7ff012c01080bb27fe1102a22c09710af24ec42b442d83b201c405643bf8e2e01d426e43bd877a10b41df54438dc61cda9dac223276950de1129436a88322bc432c97f10c950fe30084dca87b004c00781b2a877003c0da5439844a0a1c13193e5012d50de37d806904c9135e25784d6a86b089409d81c3071e09944b4c197116221e64b48878857f0afc29180aea6bb01ec26d4389848e05e41c2c389084a0e12723c08126b937562ff84d69b9b375472384551b9937562258445088e37520ddc043014e006407941b78376006c0db5433a86650d48de828d23bd50d61488293236950ce8469085051e4202a18c22b009a0932a17c4730cea4e92a16c3eb07ce30a23bec14102f51de63be86af0ef150ae2d8865d0add50a63fe865501ae4ea43af82e91326230e4ba88c2918f23d44635427858a0c4aa12c6f104a917362e6864c909b16644265423817203baa10c7b30fa5)) (q (ReplayFast.packedGroup 6 0x1fc43f9923b247214343d99233298a15d491b84cf0f42513209ec2b904fe138428c813d0a1a48fc2ba894f292e52b4922413d8df6018c13f84e1290e22cc97e890912a65394286924929d61fc43d092550fe622bc92840fd8572027405080a504fe13848dd80fd221e44b489a912f0df61434899851922621b443f8830b071606e40a0910911f204f43d087f313110c2e3f8913b292e4ffc3f9878d227103f615c827f013a13848dd80fd233a465c8cc80650df643d48cd8575292e1a941c59319061543d615c80a126de468207ec2b9013a028405280a304fe13848dd90f52a2643f48b2924f246a490492584a70aea019ca7282252a02525c482890b071622d40dc8263027205048b5803f106a03f41eb8b42a2cb09fc8dd9165246648bc918857500ce1be426793c112a653ac3d087f10fe648dc91d878d2471459613f91bb2a0245a491f923d0aea53943689497120a4f041c5935f12a606e4a75802102821e8c8b29243007e0bfc92c516980ca09fc8dd924d03720e2c13288b322d22424a7287f30bb6494a926c06504fe46ec0a0916904ca098c04d838b061a493292cd3c30a6e03ca926d1bb0fe651d4a7293c112a62624a7587e5249926268dd87a30fca497c92d925913124972a3ac7e524a945a645688b326be2424a729249297245a287ec519013943d615c809d0142029413f84e12376544ca8b90f50a3243f487f923328ea48c287fc2252a2a54442529248a1fb43e4879857500ce263ca4b90fd0fe20e2c98c90feaa2302cc03295012a2a492401d9510a1eb48fc917951521e9545e927923521f6545603280b3024e15d4a729497120e0e2c43281b7041a0442a89c50d013954467f188f725fa20c4132813929f70e2c0dc545f816600eca7d413d8e5a53ac36791310bae44e204ec09d015e0a9409e519f82ca051a7f1c03b28bd22be929878d8f66531209ed117013a02bc2b88fe3027a46ec15c827f230646e42ba91b329fe46d2352d19d232e467c032830d0f42098c45792fd12ce254c352878c9fc702747f180aeaa1f1b942624fe3857a3f8aa80c6fb0e0e493a4bac70b0e6d02760f09501225e15c409e8975013a010ca8782ad226a1fc489d87190fc21fcc3d99138aa1f443c89691bb2266077c88481e1225e543ca859134aa1f1c1c0358289290e1fcca7f88ad25fa44e49af89530bae44c401f950da9d6162c9dc55018ae225d404e813d2a02542e15e8738aa03010ca8094dd80e65372a80c1e12a01542622e8492aa0f11fc10c5501a376460c8da91b3071e5402a81c483043154068da91bd23660a2437d806504ca22cc48494e5237153fe1c79496a9d302f40784fe5868a051a4bad1bb29fe46eca818fe529d244cc30b81df03c2175c884912f22720e141ab897527fe54024bac6e512e93f9603a93491fc90ab61568073015554163859464aa07077c2b891bb03c2175c1c286172372453c8da91c10aea0d5ca80ce5b0b522e6a99cc0430155027688b91bb013a53fc99c54fba9f6517aa7fc5712372138c8db54fd8c86159aa69c03b28be1be4a6954cd854a01cc9d454758df215d4033803b29a6517aa30c8e311f546868ce91990fe2468204ed117013a46ec99cc57129f24ce2a2ec67f04354f560328225229e43748c1813b006e02cc41a5339a7aa46e22b8c07526ed027688b8fe3027a46ec99c809d00ea01cc0ef81e10bae53e4a3a87090e1615c25d2cb6f0b1e2dca2b8c3bd070a46d48d98571061615d45d24571a1f245a49289253024e15e42b85339809251847f1d1bb1fc601d4a2e4fe5a26a07842eb912f0fe644e27f1d1bb26ee5172472c533018515de24093388ae30d5c5cd430b871e0e448d041f7907a22ca0fac53b278504fe9e186a3099d04f603893b7002607640da81b90906533497b40098aea15c42bb924f1fc63f9487c924922d248cc05984a528be089403288f711f620c4431885f027e04f4004810f03ee07d4184830b11c953ee41888f6a9f3445c09390dca9ef4d3ca7554f591d21232a79d4eb0da200fc4aa94f1a6be52caa77d2e9042553b637c84cea9d71b4439654e9a26a13a489954e3a4a61fb492a5497a7e651fea2a885aa8c30af405553b780e24edaa2fc53b27714ec69d893f2a8bb46f427491b8a6874d0ca625447890650e633f92f6a853198410253ff8aea15cc89b53cd8af22eba9dbc1d901514ec648588b504c54ea6190871504f10036439800ca72f1c6c26e53498e1a137299bc10710694c66388945ea62f07c49ff427b854609ea96cc05f287144363fe93969333114c96c44bb894a12ea2eec7110bb9263e37f945c93171154a1449898e7e4eda4c1c455263125fe25694e29273010c49c497b80de24e24bac709294d25463709460929f01b4a3f4947894e511a4a2c06d292d088e111910c92771ff49d4493790064ec249ac6e5279907f60f281fc841f079c107421583ce0852495c66b266d204e3fe8812847f088c11f4239844608e211ec223047907fe0f281fe83f307940fc41fb83ca07ea25bc4a5096d12e625284b8897f129425f421783ce085a109c1e7042508460f3821084cf0894133425f844a097a268c4a709a1098e112826284c30894130421f890a087a494c7fd262d23d63fe9348901f1ff440744cd894e1332269c4a709a520463fe8810912323d4448488591ea) (q (ReplayFast.packedGroup 6 0x12d42b35549a642203aaa3c17d07795516245954392da2042a9ec4512a79237646e8896aa831c5413b553f8b86051a4c3c8f3130d54f61af88d71322203aa9dc7270f5154e69a5866d05fe4d82a9bc747102154d61208380aa6725cc3d355318f7a0e0aa97c5290b0554b60b88382a21b1694886552b922a151aa94c67f2605549e0a881fcaa4b4bbc47a55238c52151a2e4c5c90c9954863309508aa3f062c1cc551d8e1e09da468c8d11245546e48b888caa33239c4ca55178dde093aa8ac991108a1feaa89c5350c9954464c989170a8d540637487d30d7e1dcaa7fc051049953ee373824ea9ef19849aa54e38cc208228d1c07f26ed427623d83f7094141e64368898a0ef468c83c806d00d641da83cd1a3213a01a483c51a380ba017c03091a2966b2d0c59d810d1669534e37388a1808e0942000c1c7245e228400054b98082494c9a9944aa5f301dc97c54ad8e0e098aa55c6d300662144427938b25fa088c11e856f089a0b14a5254a9812e048400054a58df6017c2b78265067e11d421088cb91960c4aa38c5990b4a51c2a4bc07b29ad12f61c584bd04c9521e378851112fd520615d9244a8eb238445e82e88ac3013c2b084c4a66f01341284193909e21d497e8851044a46841c7813b0d4e097c99b8192a8e34f0ca2bd45727e543ee28890faa4bb014492e54618dbe18d2a2fc68125ed1ed63da834ca29f1bc402a914ea89b1a7c2db53ff80a21bbc1be8252a7ab316c2c48c68a77323ac246474385da1d0c16c5389806a025a9c2c2af06ea094a4acc02f0dea04ac3d08959012917d62fc85f50c9944be897823ca633127c98c485590e621529b7c1c1012d4c66151833aa4671bd43d085732465497e372851312ff013c4bf51658542459292ec2b50dce496e1b98252a4a70d54929525980fe4e1292ac6df2785141e3868506a4a71b7411e41f58dbe07d2927c6ff249d49462898734a49f00bc095857327b91d162988744a49b0d0c1dd512fa25e055a925c70104c54926380805f02520c3404a93e504c5491628e87388a0f141c9ae47378e1a142c39b5243a47e09ec356825304a20d84176938108820e9413a523f85ea0db4126523d8e3609e291dc2ed088148e602d94991206024a91bc073015948d6418885d01b948cea2684cea46301bc05c8988a45f00fc1a9823ca34301a41c78264a33b1a7c2dc519b8dde094a8ccc6ad26e5465e15b804700e645928c1c6e704a145a648088410479459e36f93bd26a652ca8b2c70f0dce453ea3b827904a64c54128513b8de2094a89cc6f104a144d617b825083af01c40eb80a6a267011c12651318a6e16d2897c873114944b6024851b015543fe0b484630cd6124a87dc55b0b7543e6192811ca1ef0c94a084635808252ca2b7c6fb0516098a2b4c5690c6a15ba879d2fd1312216c01094fa93131c1c03692fd2902098a4a7d4f71fc5249e37c895512a64d7c9e093b90b1a133a492c5d52951064e09d81c30325241e38c93888007000c88b48658e8204f209fc03b0a7604fa41ac68b117224fa09fc5af124e24949af93c1027d1c0e1a1837e875f1c6413c411185ae1b2204ec1470055000e001809d237604441d785230aea019c270947123861c0c267890526be0aa403991bd0a3207848db8fe30d4a43721d7c003013a148c8da91bd0fe21fcc8e194ab23810e8ea2b9498827b02ec16c41398e124422001c003222d028633595088007027429180a1013a46ec0018111027246cc8de809d0a3213848dd94e5121622d4482870700ce129c09e8127236e460c1d79487074646d209ec09d09c246eca72890526be15d4033890b116a14648db8fe30e0e129c09e91b5106a0e8e2ed8f991f3643748e087ed2386471424f83a2906b46ec1d7d35f27aa453c01f93b90a6e14e4896430b8a724ee209ec289292e0f5c59b4139a366019c27094e5121622d40f0813d2379044604e850d237103f69dc8009a8c216ba001c0a1013a13848dd807103b21a94a7c80090aea019c07e8003246a534c8794003813a12d403391bb0aea129c03886a529f21384112870729ca2414483890b26be219445a8989106a1b440888003296503f607e8519246103f60338575094e01c435284e1044a1c1ca728905120e242c43288b51312146487b8835225d0026004850d2465002607e84a5096a076403884e1044a0194286924f21f25404059803b061643ec87f894f02720a2400481b9247e0ebc2ed94e281fb143407e512f81660442896d1bf05fe06ea887c3070669442637087328747101c1d18408a1b34c542034835a6be0194112820d036a06dca0e81390716099c0838835221243dc01f90d8a2133f8c01b9166a1fb127c19c50fb894a0194112945ea1eb127c19d498980e21a9487d80b3022208340da941d027245ac01b883e9033197c40c494f80ca0894106810d036a06dc09c838b107a22cc13348f991124b3a457c3a103711ece0349486861712940598fe300760c2c47b46a58086029a185c8631062044409c94a4827b46d4a43918281430af405040fd8a324922050c09d04fe13848dd82b901fa028489a9235248204f4286924e827b15d4a7f40a181fa0ae413f809d09c246ec050912d225e0e3c185850d2265028607e809d014246ec09e86a50de61be49b692328d4b0ae4917851924621b44031827f09c2) (ReplayFast.packedGroup 6 0x3f6478e4f6b84fe06cc2148f091ed63f6491e4f6b84fe06cc2148f091ed63f6637095ee9e133f647848f0b05023c3a214cfdd036609fc32584310c7210dc0f690f520061b84a3c87390e6604e428b86b70e1e4efc17f85670ee610a4a41948d023e01dc19683c1080e186c4168feca91b09fc21d843106520ce424f8fec885310ec21484310c72003c02b934d0bb60ca487e881ca77f1b8409c87330e1e1ce428b843b03d610c40f881ed1ff20cd49df832901de003ca0050f584fe192c21486390dda57dc17c804d2ba201542b390f5103a1de2801d48d1e093fb67958fed0506400a7fcd49d2c053fc6416881c9fbb06cc782827f1fba0be419d960504fe49147d082931f753f9e7f38ff89fbb09fca4694810a3a1bac7eccfdd051a0a1c7ec4fdd9fe20a0c7ee548d9f320a447dd523da01e0a447ee4f6b85263daa7fcd00f05163fc27f3c293050e3fe27c2c28f05263c227b5cf1d051a3f9a375c70f0dd525460e980a68c8f1bb41818250836725440d9876b1f3906ce0d98fa104fe0a043234951836609fc7d08fbb051e191a0d9c1e103651dae38789508c8f1dac7cc41b384fe1dac32381ef03da3e1403881b307563e643b495fe8ed7011cafb47698a461ce2323c27f247a00b4024804700860114a4686af0d6e191c16d876b0ed23cd47cc8fa90dbe57e47db853b1ed608fc45388ff24aa3f8c27087351f753dae7b5834f06b254047e34647a47a010c022804904fe57e432586390ace1de43238fd5102a1782a46d23d04fe523432580490c72010c02295f90ace011c21484372bf6127c3bc8409102a0e1ab01c6e10eed523691e800f008e09fcb01948d065a09e413f80af1f32148caff548d815e1384007804306720c1c79a850d0a46147c7d88fbb269a3edc03586f91ea215d4093948cac07580cb02c49f1fa9580e356827f015e48f402180492c061dcc28f93beac0748f4022804704fe10a421b84092bfb1f441c3523d84fe48f405355fb885218e43bc87770dd2207291ec27f015e13844bd95fb00e657f421d84312c0204e4194833505fe3edc03a8073247a3cd40938f50ac033e64affcf9d050a3eeaafec27f2bed57ee13f95f98a3e02baafbc2f92aed4e163779384a25f1b741ac912eabeb1b9c159873490a7217c42955f389ce133aaf8c04b01dd1a9e32581eb0c7207c407a80ef009e1592091c31f024506361418094821f089443192fd04c6097c08786a7031a20c2af2c6cd05161cb2091c1f103da01e409155458cb2115c408548fa5d6123291ecf511e6a3ec47e18f9d016615cc37f8067291d3d6e040923c92b313d4369829112b13d0646188ee976f1964aa24b7f96aa2dfc06c8bb69e5f3cbc7a08125024e3c627a0cef902523d02797cefd1e5e04ac7ad524f89d6493a006c00d02ad1bae37087348a2b1bac02485152bc9577eaef8fa8a8db1cfca3655ef8e1e1ccaaf6d35f09710aae38782ab0e6540863879020ab8f0144ae3548d81665232810c2a10e653c4e78984f309ea4082789cf1909de3c4a04cc6eb0131156630684dc8133156404c53f7a7ee098aaf5c06109a157a637595e4abcf1bac28895e58ab21312a41c1ef03e2520aaf1c30d1c41576eaed823aa9af1414a6b55e180ba070404855df9f6213947dd55dd8a7e13cc9e155db914e215ca544fe19fc201540248f089fc33c4c0238fe0ab5319d4ad441978bc60e2c02e81c1032d57663878278abaf17fc1dd55d588e61232ae9c187042124de3328465126d453e38d8081229d57461ba824eab9f03640ff551b8b12193c06c81ff2a364b92ae6c667018202e4326842b0411572e3299526ab934d2c0259594835f06ac0d7802aab8f0df4ace52e58c9e55623e5c7cb0f9e1b223aec089026d1d3e3ae874f25c95716241868103620872ae1c6711d3d570632995a6ab7f120c0d0821883471a040d1821cab7b120c0d68218ab77194cad3891f0d1556e62cb86732b6f194cad395b5923e1a32ad9c1030b2e0854ad8c8930d1d56be34781332b5b21c44a455ab81d2082aad4c21505d7224c34542e785d6103c17355a788a6034c0ff55a58cea34eaad1c5b90ad14a5e94b90bf09ce4a92135c26b07794b96972872cab4311ac40e555f8cda557aacac66d2b29567e2239560ab3b1bbc12a55978cda565aacdc16b291155e623195789277193c9b5893aab3309a41de559782d256562358492aad311ac9a5855d01b5235e3e384550eae20344c8899311ae230cab4559385460ca2abac65f2ae9564638c8276ab1f0314101558d8ca223d2ac5c2c51315562623e8334a48308d41f08727093e49025d7c595175d561e22f88232139561622f9360ab0711641fe84a0ab0301e413a557f858a1d6406c82e8aafb0b140868312aaf718149cb83b8aaf305a410155778dda0942468c31311a2160aa98c1492a6155d64119360aae71954408557188b21282ab7c89b06252306226833f078e08d41ad88c105d555b6376824e9137226c467556b8a8e18a43435569846a0b94ab3c41d06b9559612795638dde1bb44105561858a0ba2aafc46b26c1557632a893aaab711ac10348c191ae2302aaac8bf11aa5552aacc5290a8d555e33e86a0aaab0ba420e835eaaa75494475426f84de507aaa8c83d1175553e1db83b9034e1772a95d52b12dd54f619f83cb2a795536120837eaa97)))) (q (q (ReplayFast.packedGroup 6 0xf3c634566f8eae37a2b36c56d0a2215aa58cc5992a752ac62258b1915622bc4527957312da40fab35cd572ae63502b34c345005555be9d584792add0e561878395041d599e48b96231d2d5996335820aacc710a41c356618f7a0e1a353c84911e118e631c864b0d4e15aab2cc4932cb20822088d33502221102b2fc47308de34b2b2ec04d2305596e0269422aca311c4b28561188e65842b2cc04b01e5595e10484930096503ab2ad3230921594e88b912105220a148369635223159462378e0eac9f0d1c22047e78d621ab43f3564dabf60e1a169c441266a0b4c364564bac9238a40818d1aac9304040828d4aac8f087497b964580ee0472b21c0a70a4948ee23083612475590601081b8ac7f19ac907855d041158f697f823cac771694b1cc5b7241d58de2ae85b6ac6b01cc13a563390da22dc09b8299018a08cc1824f1389823c4c8fb5631820619ec10a562f8b6e58b6a0b920eac570d84220562982ee082a628cc692ae63142b13c30d052d4f8633393e0ac4b035cb11c58d2ab1588606b8132a64311bc990561f847a4bfc132561d8cf20852b0dc8eb11123fb2b0ac10325d9584e0808185041d5846081821486e33a9477a8e6908960dc4b09961511d65842b0cd60719dd262e225955d1316265c20b961791e6123ab09cea50896584c47596159112198c7688fed0cce33ba9b4c48308810dc677a8ea510520dc49b488eb2c2658429b4c7471d4a112c9b45613878612429b4d2ef102219649b45135809a44d2b08c44b09224e6c24783e707a20fa471b84731b763a1463682691ab651461a1900ea6d333bc39dc4630e754b1e0c8867904250dc61b892c70f7a4da4a28861918d958363aa85a5263655ca963cea526d24b1c6779305132e23cc248939b07ce38dcb02c32b1b754da6b028ef2a58f3bcc91087552c1e3b42791c8f321e90dc67798ea508960f0c24888eb11124bbc1b895731da2130479192c719de05dc2f0851d0c861592963c4c10a3a4da2791cea508960f0c24888eb25de3bccab98ed109820dc444484e12c1a0fc47918dfd0eae4b1c96487ed243e182c3f24f2384fe3a9422582412c1e33bc32c81ff03fa4c148e291f7006e3c8ab07c46102ee03b410555738eaa55cab06cef31b76582e393921886e31ef41bb8371260a203c4068cef0caa1d5c1058ed101da37f2b04c6592b4d581e4948659267e569a1f2c3e5092158166fe96038eae4882a28cea523d20f3c1f28e851b760d0ca2855fb886a0c12afcd3bf19dd57ce18282cf067157a62318492abcb0414770547181ae1d720c9c0690325490e2d59470924f138c493413f89c604fa14ec29d24853d762748f5c9e471b7479155db8df65792ae6c1eb2b9956ce33995b2aa37114ca8d40398072576aa45c067291548ce2749232929f13bc4a74f6b8dba3daaaf0c0612be54b962c492e4aba719e4ae955398062578246bc3e111ad54d62349538aa4f113ca9354a9805e52a2a28c4612a694946372925083eb00e40fa51678082459a457c145115d1ec602794508b7f12ac2df41e98ffe1ec205bc1e9016d0b3611382cc9077089c41d55d188a65232805c45720153d563778f54a4ab010492a46eb854e1baaa56c06d2959573e37795d0ab4300fca25473b8cce1cea483c603120d48fe157923e9bab12bc6ea494780d6251aabac47f287124ae0f5892a843f07b410f553188ba081a181c6ed06053f761b58fdca273015489c550188be55d2a69c66d2b410ade15b94d2a72f02049cb542580aa5092a78c47f0345527632785a10d19523632b95cea907195c24693232b9d511632993f7889e1a2c48f95caa7eb0824ae480f2a7c3124c10480b926e14f760ba820aa77f115c32c888925de07f4a989304a77b11940b887d107054ec6134941ea6d315942b48643018a17840a481f8a47b111c244474f8eb21d3a7f6c6571fd948be33886530d1543d61f48490a09b4da4109503f879a1242812c21520f204d2810c463040d003605980370019405633c81870425403e0d08483076d402e32c81fea00719ac1044ff98ee2036a7f6c0d503fd3f9e3f490489fc3011c15895f68607013418182548abf154c2af864c873b025ca78885087370e7420a839a8f171cf43c54fdd82861ed22b7c05f0add3f669af94609f0b1a7c4124f799e6a04947a84f6b86b208f27aec06d24653d5615795d09e8b0abc1c14f3ba7c2098a797c2db04453c4e36f8f1296bf2d7c5c64f0b80da3c2a789c0411e25263e036898e9e47512c1ac91689e3b1c1c03692fd27ed0a8615084289e33007c9fa4f13a7864d4c9de4f0f9e12071ca2288a69e171c1c9d840018dbe0002784c6df245d3bf62ba93dc9df31b449e14b7f89fa57a2323d36b102110a602686468367127c41340fd80aa57da016cfbf036609fc32586391fba10a478486ed2bee0be402680550ace3fe407e8123005903f67f38f1d1e160a24787402d9fba3c2413f95f700aa0134016800f00a20be4119842903664ea47b580fd1df22dfc8058293207d3be680a829320992dfe77c857916fd3be67ae82931ea92dfe797805b16fe403c7a290251ef214ec27881c7012657b44284b7f9e5e192c31c856703d60a4c5bf8f3a81fb3cbc0168f191fc23bf477c8f230a7615e478e87a11e2603f27b5c6ed20413c2621481b304fe3c247b58f0f1f0a) (ReplayFast.packedGroup 6 0x41ac1dd821927431c6403c8278a0d707b41a18461034206b4b7093a128660bb42208f071f4a0a4c7de4e0fa0d6307c707808907a64212835ce852c9241acb51839322514406b6a9100ae1307c47ce8fc302320c347a857078e161f8ab82c06f28215c0e39287a6adff3a14b7f8c1f1a360224a1ec3d3030a461c842943d00e2029ab7fd6ff238e0f4c6365701850646d2b7fc2591d095bf6b7d82ed08823c1c1438f9eadf75bec146828723655bee841828121015be6b7c8289050e4232b7cd1cd0526420ab7bc79723a25bd63c38ee0ace359c423096f3904a1282a5ec367088144562d58134a22352f410c506ba0d6444414991149d170dc474556e188c201c4b7080a6ade30a3c8d956e388c25344b70c2492dc55ac60918f50ad07022c745567780e206e2b38cc511d49594609a87a710e321c44bc560fa73e11029fec46108825ac40b693fca7673e8488d844100ee4ecaafcc013037155e61ea91c69d7311fc23084a098a3121c6288ef49d5702246d54c519d560cac62883c3092223ac97781a7069e0dc40578eab089657e40f5882f080e4c5475d96f1011a3cb2628ceab0656069c628899711e65a0c2484c51834e0d3c1b895f9015e112c417968318a242ac333960f011255e2755d5f908c20ce41208eab06860fc40bb837e9d57069c22595f92ca23aacb38848f11d64bbcab996769d575944225848911d64bbc19c81a7069e0dc4afc96e105723144755882f212d3aae0458eb92ae6199cb078eaaadc3069cb704c5188965bbc62856f1aaf25bbe335960eaddb05f410e56eb81160742b14c6672c515ba632a853d10215b9e2c98134adcb11bc1e7848cacc34c3c98281492cc15b8e022837eabf3069c1a795f906e259fc4159097065602bab70d693105e47a2afcc82f034e0ce41a795f92dbf0ae484b967f98da0dc40458ebaabf320bc23091e92d2659fc1a184712bf24e6c247844919d957e647595f91de95b76225880e8fd31fa47eb56db91862262b6cc8e909215a66b2596529987330c2249698adaf05c41c256d5824a42aab69d34d1ea15b363a382e8a613166498456cb8b1a3b72763c5a51d8d567e248848f07a2111c6ec5309ac6233660819324834f33640b481a72b2a3bd2315cf412b3d0e569748101072a18ac10a4cd9834e33641a183f32611036e17487470eb2036c768563b889211c4b17d68f1fd951aea358fec99b35b3466c83ff067533660d38ef5105a11947fc962f19d658ec66c562f834e5b3477a8465105a3fe41e1962f2d955b36b6696d1905a47a2b67c24706fd5b361e88e84ad9711247408ecd08de5b262fe8fecacd71184b35561b9da2586c24856c781aa4b5ab59c599026559ae182881507094ef6b29951d22314e3e3e8932ea6134ef477a4d419dbe23a49749630956305b41bf4789a71e1e221e6c4491fd9069e40481a707e60ffc1e1882f1faa124447488eb25d24bbc19c833b079a4b845588d4108c21214984962d9fae4cd26a0c44b2cbe59ac6a096312ae63b721e6c1a707fe0cec1e68338aa6f096414b54df83b608720d3c809069e0dc40d385b921fe3bcc415962c99cb11ccb1841a7a9be0d0ca9b96b308960cec13493b1201e05f40d38d0d08e6123c47488eb25d22224109867919c93436b638d0cac33586477956c79aae581c63c56c58e4a1ea2b61ce812c0e330ab60c2d508815afe47492e92c623b82319c6330c8615b2a6fd53708963a14a6f846f2d1d5af617196ad84660e12672d6ad19c95ae61f38490ac6708c4b3455799b6e55cc6d1530988c21214abc930901c2039c3188637043e5a9c015553788c25acc2258809069e0dc475d8ef3079a05a4b328ed12c1a0cac3948dba879b3bcc404834f06e23aec2d5882b059e118467786592a6e3a141958dbb0e5202341e655379faa3f5c98a43cd889640fc1e688eb11de58cc9779536ad670cdc230844b1c6e3bcc9cd88eb25de55cc76896b302d25992b59ce37273623ac977888908c2112cb5e8cef0cb24efc987900b102210d40a480c50e8e5accb5c56bd88e211841a1844b091e57e4475439583ce4ba4464839511c1537e6fe960919dd1a9e3538134833f067ca6f56b9a73623bc45b88eb25de20241a7837119de5ae498282330f7a0e12b5dc06f01555ae67428ebb1b760f3412c808d052959f6b3e8e34accb03b4b3256b798f2040465656b58292020c0f156b384820c12b58c46108820dfc12493fcad1319e4b445325a64a2262b57c84911895ab6b048df2ad57164c2648580ad5311e410a56a783de0d1498856258cb2115cb4f81fc8f77045c3dd5519aaba5464b1255ab82e656aab52c10108f25872b51d11b2b02471ab50c259238d5a7e99f9304ad3b230c446569bad2e55e2b4cccc31fda39dab4bd2f70172591ab4ac07d04f158469ad87629d8305840b9802a9a833504760867b2c215a4e1f483d118755a463de87f6ad1f4c8c247568da5d6123ab45c47307d2523c80a5689ad0a123ab43c4c10ad1504e2319412ac233504b088ec0ad0b4bac10a568387ce0fa460456258caa1d7cb125681835e0872b3fc3e9183d59f60808d56acf714ccb235677a5c259dab3cc18b039959de2258c51079e39da21dd22724321e749104427886a109c21d81108f7704540154347868e1eeab3ac381070601441285673839a220c47856719d02)) (q (ReplayFast.packedGroup 6 0x36da6abcdb71aae3b7423b81852d9e19ec08188971f425ce426f858d018a5c7cb9d8ecc9bb33764b4c8ee12e623bcab0cd6191bf95cf633d81030b323e82b9dc66b0292082ab9cc12d20f2083ab9bc4df112d360e1258d8307ae3022b61c37f2d860942b9ac06f28015cce3768774a8d3201ca344979918e25e2b98c1030b324c94b67572f8d6e1dd2b96c1ad035200aab67c4772c61593e402964ea82b10d416a80ef00965b3a12ec12304ba50541f783f106654e4e3319392ae57003c08e5729ae365042a0ac123066e097424f9414adbf3a146dd82591c6d505649b96de9bd3505464e80d51bd10dde1bb94d2ae47127c87856dfae4609741a797292e5620a4b6f572b84ba5c8c2034e179c2e31aa352c6a5008600640775729824609741fd8334987730ec0448d82ae4f01c4352462b8c565c42a0ac0d3282956ae33584632b555c9644495a6ae4709741fe826eaa3f1f74a8f417388c605ccb675711888e123aa09c7d128255c060a481caadc3225c578c4df039921363c3810510992bb65768af100554cdeb61933706fd5b0e1bf86ef07055af624183b8a6d30d0c9b4425d8e760972b10c58d2c415ac60a49594ad5b4ba4ae9567587021bb4b3a5551818a4d5a70bc0891b71337e0448dba90cb21942204887a0f204b212eccef03ca097423296e11c6e5b0c22980d3058a221cb58833d06865b8c47086251de6569c44688c32ac21d1c3ac88210cd23b42620d56f19bd09766778ef50cb2097471b92dd2d850976091834f2d7a09747518e171bbe034cb049711111a21b4096837118810976b5e96ac84b7097412d9550ad5b38dc22c81e52dc2048cb918dfb19da31ac22982c52d620cf444397011bf60b1423a83d71f462382443c453110e22f40fc96ad05c55ac62298381070608cc0a496b0ae4738dc22c81e52dc21ff422b96c301a60b14b048887111a230c171823307020cf41a196e311c15c861f5808903a15ac6b5881f8ad5b0524b56571f87a602240e456bdadc2048cb8f8ea31c2e377c22a960901a60b1444688c32d795c7e22c81e52dc238dcb618453058a54b419e83432dc65c7c47087fd1de95c7e0698453117a5af60b896bcabcb579471b571da64643d2b41c96d091d3106b418c40ae37003ca11571992da4c12b70c7d12dc15c2e29c9254ae1311fc97b570186863a0ab7fc3eb039d5bf634081b104415bde38b87e2adc711d4742556f8f0e55ba1cac3951d0920de41b8096adc31ef4b618cef1dea5a7eb4f9608ad87048c6fe56b1ad3a0b8a6ecd6c31bb134366868d58a7434e841dd56a388f2356a676cdfb01a633b2b4cccef01a637f2b35c88d11860b9ab33d6f9210a471c14591deaca70fa44f143ad820a04ca1bbc3772b29048e1d681232c9320b449b560facce2232826c6792099564638f82c0aaf320b49b0554f8cca20829fec82d29a54ece02f8264a22303e4099506b8cda4d2c17f88209f4311dc81247cf8506471a28dc285238d09be0d38ea4834b0694137412386620cb46dd812307de0eb424a849f0f9e146cac082752bde01f471b82191f420be4b2496529f43048c24a83ef0a36560413a807d04320eb424f87cf2bde118440d83752d31146e091849507de146a091c32d02453ae635d86c10f2138d61ea8e848247048c6dd4e0f88fe1282091d3fd075a200c230812303da11fc7078e351d720d0c83584412dfa471c176970121093ae6125970b210938d688896e100e210d435280a704920114b354e0f9d72048a125c3d507d630ea091d3fd075a200c230954f0932383c1a1824b2dc638d4a1982ed05ee11040918f799ef23c12125c34308c20ee4b3e96e104963e849d9908505de0494870424badf6092cb7c4e0fadfe095c13b95912b0209d4b1a870f00fa383aaa7c93707594ff69fe847f1b76553c742834320d6403aaa7c38b1c6e096477995792a9e1c9c1ea91deaaf31ab413b96f6aa9f0964a3195788f9f11843e7876f10354ff6b51971909323a146dd8d5b06860eb440184611c6e2c8c77981010e4e4ff471a96b12c1e44829fec3432cfa553c0d2819d2e124ff271ace3528c55c66b518461213a3a12b51cd5b071636ec71b810104b20f54b51571784b25a8ab8ac0d503f55c4e31e80e10185598622b8fec98a3598444b43ad98a20eb47525711820a3a5ab87c457261d0eb61d68495075a11ec74283311b7612641ea91e8ae1b475c1c891e8875b31441d68ea4abd318dcaf4570b811231b2b6ac4e5216d0eb619683acacfb0d0c1db56718116073ab30c4df039d51e622b9660a77b087403b92f6a73f029c352804504053a2e31d821c9c6b1184b6a424b849651e26c7c04301510eb6b388e8b05463d6c1d68c5108c259f470b8d8f277a0d0c1f983ab1882022471a909521123c1478390750bd2110474e95c51a6a4e7c080906c9c6b385c8888d351c6a0404414912aa77b0a8c6c78e1704ae09d4ac0807d043234d40808f532d6248ec9de567d85460fbc24f827704ea5604387807d043244ac90c8dbb0e4e59f2745d6711d160fc41f783389d173a2c6dd96710a360ce271ac06f023200444bd451b893e3f5424f91d71fae48ec8e282850506486484b87390a42146c287920f23ee480c36f8041248638d412c8e809d1759c4628833105763a84417834f24321c9474556d584961b8c1c0506b8686) (q (ReplayFast.packedGroup 6 0x2366ab0969d2919036e6fe8cef1b76236474180da983f5b8c71b40db81a6117c23f8803034e32b4200849f01b6307c0a890f11d2e458a06dc0d308be0b1406d4cad81a602c465694f10fca3a1474883cb23cd3a0e1fa80d3016239a471b8ef3195a56fc3cb8ee12e521e1c8754cad98da05441f18e8281b7114c7798c6d02a207e444688c301b50d4622981e5111222fc21081f905c70d441714c7984d215da0fbc06d03ee52b2620cc79195a5adc1628c4119d52bc699d93b891172bc44454fa1a67623ac74ec3dd09193a5e98b95f09d0743848a88e6f809653626d5c4571b552366b0c8ef49107220c46c4e35ab7e06849d0900e9bd31b9c1294ddf9122265c18ad3271cd10c4618a841706210dae1b593269b572224977930f06ae4c126c1c359260935063a3953a999301140bd4c6bacc24cfcab94c6988ee4b1a62cc7c72d3d2fde35687d29593222447584911d492ac6069966b2c11293e44481fc91bb015489d4399832219e41cc88dd04250dde37187d286d72654447952684bb004c00d80a6834f02c47344173809a466a091c023002a03c2058c173034e0dac05883c307de3a5a058c12302e611941b5825d034e12041a1880303d6110416a9469266a0ddc9d88269065e0ee4416959502c25724acb866d08ca534cae380b11592594c8f440b1816200ac385807105810dde091817306d609740d383770675146e28d91de86ef56541a1866d287a571c2328481100607ac22082d527ea0584a3493352b924d2cacb826f270259f41bb8ff1236a471c141972721090ddeb3e83430772293c3e5802b0e1601c4b7c8dba86d7069c091836b07de0fc419d436b84ba0ddc197882d02e6119412e81a70686048c401848106d643c4091969886ef048c0b981a706860ddc33487cf8fa250f21bbc17308ca09740d384810246200c1a18d4106d70dac0778ab103e24cda1b5c04d00960dfa1b2c0f521e1069e0b981a72b2e59d40b981a704ba2fdc242826f093e05cc12e8bf7090a069c13784652b2e360c9a595950cda07b440181231d060cbc63590851f4231642cc91dd0aba20841b595c71fe24e043e791b484df11941bb84a0834f09741b281a72d2609bc1838123069e5a6463441a786ca09bc12e8bf7090a048c0d181a71d3a1f947378cc90fba43ba6a0c1231bd2377a1b2c12306ca09bcafc436584ba0d946c1826f024636aa1b2c26f02460ff46fe83651a8243821b2c25d065e38d2137d3bb04de5a4c0b9812301ea19a412e8bf7090a07b42328803105a2074b68836508820b5418c80ef25ee0864009800f281109be13793bba776127c49b8172a77709740b993bb1b06048c07a832f0d4a42147d08c590b3247742ae8d589b070cbc6c153bb84ba2fdc24281a307fa0cbc3f28e3523ce3a867428e918fba3baa71ace351b7531a68708407055e0a8c15d82b904fe437486f90e92c7a41a25fbcbf702e631a49a58123105a5a648784ddf8b6e4eec8734cc99bbe034c6644cfd9d423a4432b87592c1e5742634cbf719fa05cc6349675ad263a5a7f8c53708ca200c4048307069e0dacae38815270211048da91e1238e0c6418d86d92236478c032873d0e02098c456895d27161d8411e879f008247742ad91d89d2f20b41bb91e89d0716dc9dd91dc98d32fdc0b98465024603d43348c691fe134d669a8e971cdd2fde5fb8e83024605cc9a595f9ad325c8a741c17317ee4d2c12e8cfd02460cbc6c18dabad3243825fbc17317ee36ac24f83769b57048c5fb817308ca03d43348c69093e2072634c7d102e52fde0b9825d19fa11941978d8317ee31a47418e8497ef031467e81230d4a42145fb8fa099fb09bc091817304ba0cbc1fe95f92b2e3a14779969921c236ac1ea8cfc9b574384b9883d51b553a5e74b8ea0abf303147428ef31dc25cc46ad5337ad824cda7a2cf45070d537675195f901e530ee22382e897ef30ec62c973117ee022467e4c6998d23a02a1ec4652cea2082527c9e307d6293aa0ac38300a20e0299bd5f1266d4eeea0b96cb1d993a8e00c800f01e53a0e6ad8c6d1b763b84044973c9bb3009400b80ee9563505407781f10881091e1238ab09ab311943e8954e99bf5c6ca004371808653720b9cef502e609741b881232e7611641fe83fb104a58646358c6d19be425a6abc08b026931ae2428c6a9a83034c6774d0d8cc615b432185e082e73bd40918d5704ba37641a1817298d74e7c08b807104310dc61b88d0d1d46069c6358d59024637ec223847307d235042444e17ad86011c1bf4d0d88b2097423e8d0d07de5bca686c3711ab23a0c68683fd07f6385c778973d1dbd34361b88e8304ba048c6fd832f1de236e468683d5277643fc76787790eb247829ddc3711d063bc46ac812319da5cc476f4d0d9b723a0c6ac8c6b1c2e50f21b8d73f2e765cfc12e8d0d0686048c0b9c34f10560cec9d88ea5034e58641b8967f02e64eec84b573f88b234341f7825d09025bcab9dc25d060e048c1a7882b06760a8c15d82b9055e09fc8eb9219212e4714b1ec56f0da600ccb1e4d0d8e76343274bd7311d2d37666ab8dd9105647a4b49d73b2d2639bab9dcea5079e31b26abc25d08b211f4b794c6998d23e846ab4dd984de097423e88252b0534360918dd91a193aae3af8ecc98b33aac62c573985aa038c472571f88de12227d0cc690112) (ReplayFast.packedGroup 6 0x36e05881a71cd236ec6c18d5b01b63a94222847307b2065218ac4672cc9036e6c18ef3034e036ca3483152a623fe4768955f0e8e19b419680b11cd236ec63683df0112169422e8d5b1c6e5a8c0809025026a18a430f886910d6245426f8547018a082c0a481d0862b3bd4a3480db1de6069c0588e691b761144393960d262d07260e49737041d036e6c18d5b1de602c47348cef089e0c5406d8ff91da216947f680d5111a21b409981031dc1036e0588e6901b637f218accef1b06356c77981a71b7602c47348ef5156237f46ef83c707860c5439387c72a290f1e22d8dbb016239a4196909d1c6e3a1408083c72e2d377e0588e6919de3bd432c8c6d1bbe549a558c2351561360ea358d832a6a51ac6c180b11cd2069c6dd948d1d4a0f642228ef31dea124447592ef266d360e0588e69034e36eca468ea507b21114a358cef1b063fe4b0d4d83816239a475283d9088a3bcc77a865909224c3c47588ef18da222497788b71b06186475d8729011a0a62a46d46b1de6069c6dd80b11cd25234a9a92e11dea3b4422887272c195236a358ef3016239a4677844f291a3fe476885a51fda0354446886d02660cb4af2548d99de11fca35845b1de6069c6dd80b11cd23bd4250865907860c5439387c713222654422888f0fea549c63694f1213a3a82a35c1a7067651a6a3480b11cd2069c6dd8dfd046a3bcc22e8ee10b325234aaf946b269658dc8dd548d834e02c47348dbb1bfa3bcc46b8ef4a8d3069c6dd8dfd016239a411a969928d12ac63ab8ab0a7bb199c23380e727b9520e0809024a8eb0f1cb504df99b6e08d46fc4cedaa2e55b4a18942529fe3432675d5890941036e0d38ceb01b602c411a8ced08be4714a35d5172ada206a676c0db046a02c48e294692ada580c6764ceb81b602c46758df901a608d4a34d0f1286247129ddc0c526954cee8078fa3863e56fa0d3c27f01b63e8c0d38487016239a49dd8ef3092223ac977933b2a6a3bd299dce69088a4cdeab99317a5c23b427d1c27f01b6069c24380b11cd24eec7798445092223ac9778dfd061e3bd4a6987bd2abe1d1c7d1430f8eae0c3a7d1d34b2b2a03140a495549d5703a41024c1f85fe0cda58ec445091d234e22588108f6f1c5c3db48cd8faa1fda441c92d0bd9204e31e967a901b167c09b480188ee3a121cac2c5089a1082187c7c7101908de2288812834f069c7558ea501b60cc4197823684b7220c1af4237a62e557c3a394d30f7a02c460f8e85046e10049a580c51bfa39a471b8d5b266e1134162833f03ce3e8ca3a42379d0a307c0588dfd1cd22c745908e371ab631b499b844d058a0cfc0f381012c260e5444a8899117a234c21088cd2ac20b941af87ff10020c3c06880c9046e053412d531788d63bc27e9d6af05d13b3e3cb871c9d57036c0d38ea510cb557ca69846b100607ac23f8e0f269656541fa8fdd065e0cc443241a79d4a0cc477a832f01b64c5c60f8e851c6e069c19f8dfd0ffa11547798757058a3f4c7678eaaa62f036c22e8ef188f60fd42504ecfaaa251d2755c779244237ee7558ecf1bf61d647784eab9d561d54b374eab9d5637e27fcc4691ff14c3e1ed96552a4d48f6a3596309fe318642dc4fa188d21102740c44f1f4139ee0608d2c9b07360c9874e77a67623ac1ee84909cb725ccb814d2d8cc615b4696856a9cab1bb43b94d358046007408c47858f0a1c843d340218042006c08e4d2d898216e2693c6630c9a15542f04c6b88ae31aa0cad6bf0919036e0ca960501b532b60a4835a95e314240544ac98b72483a3c8c6bd0d861e420ccc449091d0656564882d15e1001e0cc800703292bc671b80db15e211a47fc8ac9016232b46778e691d4a4eec768844f2d9133f6224962e95e32b2471b80b1195a33bc7348ea527763bd42248af099bf1144ab94cc387b617f4a934ac9959236ea620c5290b1a160a564c33101b51f267f88e3686d719641b540db81b637f20fbc4a703ed0d460c381cc858f21bc24840db8f9220b406d40f7810608ccac840db9b7633bc3e4931701b603dc163846f08a602c41a88e552d1e52321a8c2c708de114c1e294831da10b1e0698cc31d0239dc4468759122e310207bc0d319f9036e98b80d30f92036c69a965f01ee0b1c1e2923d11d60d4487891e919be0ae4157912b212e471409482dd241e157491042c78162349c73397311cb503de6968e81261239ea06dd3170f92036c07b4155a3ba482c1aa91ba81ef034c22980b11d0a39a47528c6d078a11bc0a8923d264607e206dc1bf01b61214069845303ca1f240588e851cd23bcc58e8ea516424eec770833f08de2b24acf85992b4e07e447488ef0c4a053c0aa88e110da0b1c099813701f2016c07b88310fca3a4442792c5012e13842dc54098b6e439a9ddc3dd1d494ee608195d2a62f034c22987c901623a9473483dd09225b4447583f911124c5a9d0c7470f7a208299bc3cb1d094c5e0fc815118d94b1e45f96cc988339dc73d88cb8cae588a3e4c0db065e36ea06dcdfd01b631040588e69119638da3e0c7c10f921aaa89dc70d0d91232e06d964b2d46232c7f8d6f51de5036e06d8dfc9d2f1e1c2c140db99de38dc05880db1cd1232e16283511195036e06d8cad1d2e0b141a888eb08a63a7274bc0db1d490d46069888906a21894ad34e8389065bf2656c4711d49))))) (q (q (q (ReplayFast.packedGroup 6 0x409c01a809709c25db425783ed069e136446f8245000e1b2246fd59d2ee9136600780511ef61364a1a43eda7f222c446f839110060fb4243882720a93b3e15987ef0bae4142003c2b31ff6017c13f82f706563d1c01794a9012213840928f5f1d9e047c03d820d26ee178c0034f898fe2001217dc80710060bea7bac80727d93d3615982b10fe23c7a79cc80710061e7479082fb85f25cca002c2b3087210cc1db82b104fe201400282fb2dee3ca217dc80505f65bdc80042fb80be0bec38b90531f2e1ecc0e288b310ae1c7481688a98bae5e2238ec4f327110bee2578807100a08ac36486ef05f622a4bc442fb900a22a48294005856610e421983b7056209fc40282fb2eee0014bc6978b2eda1facbb885e30e3a13b4279901e8e3b0ac4bc78f16800b41dc40280050fc63ca2002cf39000a1c7279cc8050fc63e5a002c38f038a00144a287b32065001640288b1116621e442b8005012e178c01a87eb20591c76402977a85f70ac483b82b3087210cc1db827f0de61c747fd8f0d1f123fdc80084ed1e72213c9e082fa9e73071427694a9012e3ce401882f71ee2571cbb9471d856241dc159827f0e3a1c448298f291f2e40ec27687b3038a22cc42b94a9012e1fcc7a6803120c60bdcae38f808e3b0ac483b82b3087210cc1db871d1eea0e3c7818f930fca3e3c27686f30bc61344482935f0fe63e542eb8f8d0da251ba7bac6f305660ac413f8265116222cc43c885712121f942f1979120663e3c78b9435038a3dd400284f30bb2407abc8c2b104fe1344bc784ed1f265db4a1a85d91ef55e3e158827f1e3e3c0c27294351e2a1764780578d9e5240ec273902caf173c347fb84e71fe95c1e4029706af0f5e1c80d97898fe6418abc3c7f12edd5e1682397838fe24032bc0c7f1200d407680e87f120cd5dfe30091a2aefb5df427484ef203d5df681884e520455dee3f190008f371c4c3cd57798d5a1f82bbbc807100a08ac25686f10d915dd63f79050aee71fcc7ff57718df21bec7fb576f8fda4062bb6d033204e139c78f576b8da21b3c815574f88be5d3a14fc073008e0a7c0554bbd8b421d543234bbb977a2f443af8bba977b1d643ab8bbcaed31e7c39e82e10ec553f633194fd0bc13cee37d8f3aae3f152cb8f57678b5a0404bb0576588e619d49d3576388aa1d5c32357618cea1944af8575f8206165cafc575d87a25c7abadc67f08fe0872bacc0350dae52ca9e4c6df279108fe01e86dd047d05ce1ba8172886310dc21883b6aeaf01bc054411381660c34089565d856659720c6c03303195d5617b9138acbb0bdcb2e54a78a42529a9f5c70727d54b3e8da91c705064212733d68f259d37e66fc8e66aea7117488153c9a79212fa9a9d353097d206e22f881a832b11fc0ca5751830a11dcb17574f90462072ba6c46104825932ba5c6590d0e4d64982552d86860fcca96574993025b72ba3c44b0eae550cb8857458f4a5d0e4b98942ae831234b9fc54b0d1d26163298b58926324c44c2573d8d0a20b2b9dc70d09ad1d163b387448f9b1db43e68820ae571a14b94c82d1ff15c9e338868aaadf0434ab7572380f25762b8dc24d049e003c3569476a0d711a483557158cae5c5210bc477042d5c5e22e8e0e9ed700f47b557038dc60aaaae5c44f2b955bf601991baa94b0a2ca5254ab851652aa879c07721e5043e031810e8c8f1944323557b80fe55eaaf4c1eb06e657a4b0d45fd889217f2b5fc6012d7d5be6238846f1c295b8e33a8d00a9c308b4a7045fd8bfa07fab6cc6750ce23552b66c5d707055b2e33a8b68a02b11cc80a56c980fa50729e2c47327892e3e5c78b5cad530404b5456c189fe1872b5fc07f09b95ade00c800f01dd224e449868cad5f1c6c36456ad89ea2db2b35d66b0bc15a8e34796a18a961242b4cc53f21cd5a4e3368820868b004c1a281652d8558a62319628a33f170c8cf536983da4da2b41c44903fd4fd6336934b01724fd2b40c6e30dce0e02b3fd2eb2e2159ee6668e9301aa2eb23e5c4650f962082b3ac4632c660e0c1c0822b1d8159be115822d058159ae9c68384acd319d44258210accb5ab449e519f868a467a450c6ed11410bae33a82eb0421597e02484c4971f2e246348b8eaca7481490587f323b9174e328864f1779146e28d91b48b93174c2e442d388c20b4ab25d1b505c24782b20c449088e112c650563da236477409390e0a0db41b4b1e90e7024a422ab1ec127025241a2b1bc075008e02aa449c893042541b688f90d5025641b2b17c67505d6084ab15c4732d09586e1b6962aac334ba4b6c561380ee01e4b3e4a8382022a0ab07c46303d6583699a9669088158164b68490ac07112cb4196dcabf319d423995f18d1a224c10a55e58e0250d2acfc0d72b5d5646238939b2e223442ac4c9210d1d1a9e3538490aae319c42f555558032590210bc6790322085aaa8c59d2d895366ae893232e21236606c875911b152363ac80d905cd51ae0c396e1202951a6a1894ff040531460c38c50a66f05ac105531788964bb28a0c6ef0fa53c3e01a8f0ea207199c10441199a6a0464364510180ee06d2812c6ed04a9059e073816704053aae88091409bbf0044b954d838022003c08d4ab1850246ea08ccf19004a04624c1c5b722050e6623b839890d719ac0b38eaa878f22fc4c141a787f655c20cac6812d01) (ReplayFast.packedGroup 6 0x147c14f502f900e4fc2815c1e1015d3cb6796901b8516401280cc05124b540261f6905aa00f41543f69064a0030a1c9fc4ff59d6a1e1c75e4f8f904a3cb27c2c3ed207913667c284d88e6b1c2439a4f8d900620927abc0050c9218dc2b384290ac9136626c8fbc99ef1fb479444d989b233dc7da84ed1e0d36169eb8f1b09da40c267bc4d909c200140238d85200237a467b9033015e01cc0388f8f1fee01bc8048f5899ef001480088dd008e37a46c2806f00e201cc67b84e51f7933de270863f086610e48138ff51eae3e34a2d8cf7200d405e2b5938ca003138400280af09b2400480b8f852065405e6c2807109b23e3c0398ff700de3d6400290098c7e10cc21c8cf703c2402267bc22107860a241c783b716d633dc0818d7ea0033614219807100e6001421c900109ca405c1e183b720564064215843920363e32815c42b08723fd480dc1df2d9940661c782891b0d405e215843903c2077cb669006a0033ef47c2c4e1000a1ce26c2c04709c200140554611a066409c271904083ef08940fb44d989c2001426c96371b091366308824509c21364813938d1f0a15ae00286490c6e03f4baa856a9f0b136412288031f0a415226cc61109ea200c45890010fe21fb426c8375208a3e1483250018c7e12bc1158637100e192421f86f10f6e200c8238f8520cd22c64028fff116240b27ffc7f10fda401c1ba902a9e731cf43ce87629b0b08ac3088f150de218fc2578637100e192421f87b71e52091478f85d70fda3c9a308c61109e608ac7ff8f8109c213bc8008f0d100a201c25786c90e263c9431f86370c9210fc3db8f291e3600142198439270e3c0c1e083971e721cac6c25001800a58da7ffc61109e613847cbc6ef0dda1ab436884a526ba466402c807f010201d47818f0d1e423c9c77f86fb1eea3c9439e830d1f263e567678f289f2708943d583970d56099e45a82668c23001412286111e3e1384b1b424584561b9c122461189e2138400290411f2a3b3c82993871f263e5ca488ffb072e3dd47ff807b26ee12d4002843d0c9210cc31b82fb0b6a16e42b68611009a0bdca1195e908093ffe7af8ffb087a10cc8278329061a38527cbcecf086610e4a2483c09f2b13849c39011000a10cc21c8f931f2a3fec1db8287071e361a7cad4912bae4e5a7c5c05d038a1c727c4cfc90fe63e927c1c03506153e064038805095e5aba7bfc5d92d99001614d80049207240c2664f7b8c063dc6402949e800b0abc0024f4d86ea3ffc76787ed20013b3e40288b0931f2014b7b48df86ea3c9a458c7170bfe1f82454c6d109e651ba3cdc7ed243d1e363f6905e8de7201c3cd4375900a200c1ba914089a320143f087e30bc60e2c25e4005800a0acc7de411380be04942be8112897b51fc9f5437d8c061f82122c807100a12bc89d40059f4a001415888a906fa3c341228f14873b013417b940e848b0ac41ce8f170c02237c4028244873b1bec158827f09ca1fc4794839d29d61fcc79c8f270c061e34792439d8da2139403687f11e521bec4aa895326be4bf49e0826304ca1344183838b0bc6513c792898f1dfe01dca088efb007652ca1bec8a91f4a001413f8805100608ac3f887f311621bbc8a0837d097a0e7462484f328de23dc48092fd10b23b3c30187e50fc20e2c379871727663fda767d0011f02017c0e3871c9893201c324843f0c7e18dc816901f095e1eda25ec6d10d9a0bec814439d89da018413f800511523e943f887f311622014401914106fa12f47b88ff50062071c1ce44bd89da01843f8827f18921be480e902f1f06180c25e87e4989309fc40188250c1231241c587e51fa1312642d88ad26be51bc7d648b1900a200cbb5906320ca3ffc30194c500be1f8482e8717207248cc7c2904491533e9445485d72ee522a676788b12eee3e9445487110bae5ddc379827f085610e42ec8f45284a0be417b8f4d1ef63dfc0df81c71892493c7994f7f89da018404b92d9109e215c9e0895727e61fcc3c395db20b13dee01780311e653d363f9905c989313b43f990451efe416428881c70f3a3122454cfa50fe222a2767cfa50bae0ac43f98f2691bf1fc479448b1800a237c03f88b091bf3e943f985d7207122c630084ff26ed21e6017812b01290fb64018f84848b1c5c3f04005856209fc402843308720edc15980051e223fcc8088f8b0df6091480d88791162401c1f688df2dee40221f6c80529d60bec99e83ed2025237e37d805f12a6255c97e93c110ae216c268818b0e3922c61588f110566404443c86fb00be09fc4038649087e18fc31b822b095a1bc4bbb87b70e22402480b88b112a6255c97e93c110ae216c26894ed031615cca54900d290e3cf2458d7770e22405c31f822b095a18dc4038649087e1bc43db900900aa0ac478882b3202221e413f88b10bae4062458c6fb0d9e3d74396900d0f3a579c809487989e613b480390090e2e5dda122c2b1000a3c447f9805f1f160acc808827f085610e4a1b88b310ae091443c84f3200e1764b66942490f31fb480c95c71ee600c49b74245856600148088ff304fe3e2ca1b88ad26be0ac478882f905ee404c79e8245200e13662eb976e87db1e7480b4245805e1b34aee40078a7e4f0a002c2b3056209fc4038805045600143ea8f4d1f123fec7c9805f07221c149fc81c5116222cc43c88571d9e)) (q (ReplayFast.packedGroup 6 0x413c39e88330f563b3c82946f3864a1bca1cecd17048a02b417d85871eae04a40958f5f073a3d1a21fc43f1162345a21fc2fb08521e8c68b80ad09b23e0c9af89552bb610fc1498f4d1fe510fe21482fb0f4614e42c38f57000a3692214cd17048a12bc05682fb0b0e3d5c26c8005100e2014115843f085240a482580350a763d24026879b20ae1c4c36486ef20b21edc7fe828b00be0e7417b8f61049a04a404a885126be56843f98f7d06e6404a3dbc4291a2e1e6c82b800501024ea23cdc4291a2e0914825822b0f6e3ff47c086ef20b2020438d936d0bfe1e6a3dbc42905f610fc814853b1e92345c122904b015a00d42c38f5709b20a2c924839d1ec110fe68b824505f6161c7ab87b705f6161c7ab80051b4e345c05682fb0b0e3d5c1498f7720260dd4756442d8f3e0ea2056c0ad128e091478b82b705b6407c37382fb0b0e3d5c26c8005100e08ac7bb9135206a3cfc36b8539000e23ec4af842d0f3e3c0a216c807100a0ea481b870915e61b22056c947015a3ed2214c2fb0b0e3c6a056c2fb0b0e3d5c21f88df015a3ddc79040ad928e08ac624804705f6161c7ab84d9000a10cc21c850d29aa02b4214842d292214ec7c38e731f3e0e5c7e84429800a3f042148f3691bf10fc17d85871eae1ede7bb904a887f10fc7de8fad008e001421984390f6e5244056c0750a1a5354056842d03c20eea3dbc2fb0a723e7c17d85871eae136400287b7051214346ca47b780ea011c002850d015a07847d2443f887e12bc403880504563c7c79287130d921bbc79387ed1f2910fe17d84d9000a1cf43cf843f1e3e3c5436686f50a721edc77d894f1fc623dc47d895f11c61d845c68eff11be3c3418f8f5a91bf3c542528225051220cc78887bf11bd2e363cf8b8c8f6f0bec78a85390efe161c7ab8005087a10cc89a839d0d5a1bbc77f8f270af21edc9b680811e1a0ca4af147b78bfe33da21fc43f0f6d2e362bc8d9a8f6f2e34023800504a20bdc4a3822b0f6e011c002825105b61b3403a82fb0a723ce44b088ff1fc60c2c01f8f330a1a52825c6c04705f61e7c39e84d9000a409c36b8539087e094489a82db1ad23d1a21fc0750d5a536a17dc43f171a0bec1228fbc8367200c0d9495180e2254217dc43f05f62e364a38f8485f70bec21f8f7507da418238cc28b00be3cea17dc43f1c3a345c5c686f505f61e7426c80050e3214147d282931b311c6617d86cd09b23c4479689550e5a1fcc3f887191e4d3cb678a82fb0d9a1364002935f000e3bec79691349c3b345c70e8ecf207538761ba871f07da401a68bc9471f692e364a38f310a3e011c3bf84d9000a10f431f8433053e5aec0558ff71eb20ca4038830d1c3a2e3411081031a2d3cc600285089e5b14147cb4f03a7f640da756d0590fda3b3c90f42fb85f64022284c5092c6d312681486ed0f6f3ffc624443f928e40c412290411d5a251c8188245208212bc4038649087e18fc31b822b0dde1edc1ba97849d5b41143f68ecf208d35a6b088006928f251c4838fb8928f201c78193fb1e063eb44a385390a76241c7ab80051eee3d249a09134928f3c0c7d689071eae251c7bb904b27d240bc7fd86d709b200147af934129ca44d44828f4726be001a4a3c9071eae131c26c8005128e3ab429280471ad201bc30c80a69ad3241c26384d91eae251c7568525008e3c0c00288030f2e4d04761913504a215d41968f31104e35a24a3cf03205e241c7ab8f77128e200c3d18ffd20b60a240d990129ad3201c78193f11f5a019c7f188f726be4f044aa84d9100a40149f585e31ad2531480e4d699f5a1b4437c84d91ece35a47964f1b9eae3dda033c0670aea049c09f4f039f8a241c7ab8f770ae63eb44838f571f8214e47624e558a762ba26cdc53d024e16ba6b4c04703c225ea4bac0670aea53b24a3cfad120e3d5c0028e551b363c0c3738e550dae35a401f890709b2001481c94b306ea23dc480900d278221644ed8f1b008e148c21689751f22251c82349db80c2276a781cd69029218dc3228f030dde1782794c30b269e3cf2781ce55120e3d5c0028f031b364102781ce55120e3d5c0028f030a721e8c6d24f039caa241c7ab8005226a3d0c29f8da69cab241c7ab880710063c0c72a90429e07241c7ab84d9000a369c6ce86151b7616246d74d69920e3d5c0028d691e0614ec6d34f039ad2001478189071eae366c7944f3d8df21e8ca754f29800a3ca480c83730dda53fc17b8f489e5300149ff8f4b1e7a40cc2148f28a067404c3f9904a9e97001482c84291e953cf60288f3d000a366e29c8da69ad300144838f5709b235a482086e71b36410c819853f226a3d0a819c8031b2a3f9e30a8825209135a60028f0327fe241c8228f5709b23ddc8218fe71e8635a40ef90329fcf14fc6ca86151fce41243f9849f201940ce17b81ba9b371b9c40388030ee535a64838f57098e13640028803226a0bdc37385251b3636543af8d68800f00ec0034f77900e200c72a4f3d800a1b9c89a80052bee3d22794cf3d1e961fcc7a34f03920e3ddc7818f57000a369a781c0050a7214ec7be84291e653c06030803113b7071c04b490787da3f5a38cc29305123e7c00293ff0dde13644038805045640cc7948f01120e1c647b88f030d92182c30681c313b540ee1f69066a07318dc32281490bc13cb6796872ca067) (q (ReplayFast.packedGroup 6 0x5d143474f25882e102c1744abb95761f7458b426784ce242a790c7332c85236622988d896631c9c88240b5966202d450a4f1f8eb2546a4dec6c10d6612c42568dd90ace15a43348774937726ec4de419988e6066278dc44b2ae53c6622593a49e2f405497595d49e2b061c8ca4a35830e462a4d9ca350b2a16b44d94f118ca61124bb24f0d895e12b4786929709ca13b48574f0d895e12b494786ef25493c0e48b89429dff176caca454b8a96123277dc5890d193b3ea92893e9d87194c4cc4ead8d1239ce48f95ca9c430fbc2504e1d82a207326d5c4792905369639d87d29b33162caac4d958fba49924b6c96d2ba935a623587d29a2f261c3fd4cf788d6082a624c6670bc12ede3ee91a6971b116454f438388ca0e0a57fc4ad09661f4433285e095e70f9c8ef4aed89ce4232575c82d01b50e6619f83cb0fba0e62573c44b2a912ace99181fc953f0d0c1f78382952f112cb724a7386860fbc23d83b694cf5744525c91f0d1d28f6b7d92ce946b26f42cb8b0493c705f40e0822101f204ba4efc93f0d0d276e9a68f789383096455949bb946a0404543499b947a0404547494f9662253c579875f14e5253e3aa875714cd238e23f945e900f0b8440348df8c62124a449c7012341201e29f8a668f3701049e4474d937a27043ab89a68d3719d423b88928d2f0f3c225971f0d1d17ee412920e83bf185457284af0bf502d625780b503be17ee2fd869b0d2e3ec427180cc8d3712bc7da84e50f363ef234bc69b100e03322fdc4ad1f5a47dc7d4869a83bf02d427084af095a238c3cd85fb23d647bc276908703be1a3c49f92ef260a1a5c0f087f323b11a5e00f80170151077e46f85fb095a12bc8f580b50f3647bc276908703e620241a781df22a6054434b89e303c247620efc029002e077c0bd4697869e1acc36284ad06ae1f4c8f945fb816a238c3cd84e1003e17ec27384e5211a1d348ef8697018a402ca4a88891122456449f89970d1e4c141ab88de8d2f02d42fd84e511c61e6c27084e7211a1d348ef88090052007c00b802521d200ec4a79495276e02a48ac918d037e04ec4cd893f0d1e237c576834f0d2d266e6d5936325de4c1436d84be929f1b0435985370a7e1dcc908474d803e005c3a645fb816a1e6c27084af003e005c8fd84f3211217ec8ed874d83c202a22fdc0b5095e1e6c8fd8fb5095a577c258894f0b921fc490085fb0e99253e05a84af0f3647ec3f991fe928f4bfc92948e3816a238c25784ad128e47ac27491ee928f138c27791fa91c71e6c05a4807895e12b48fb84e324051e6e27086f38d761acc39846ef89e65b5234bc8090d661b143e984b1095a12cc33185e10ada05243a3879b2e1d132e1a184612a99128e11382290841062623c9766819b1bcc7db8fb90d36483a05acae50c2a2c8c265868f019a02d4256893f11124bbcb87900b260a55140a480c50f7a1d1c68640cd8d2e033449f888925de402c29f9544819b132c34740b589961a3c4cd869709962b9432c81e50ffa128c49e893f12822474496888925de137c422970f20164c14aa28149007e031400387bd0db61d1c47b88fb0c32182c4af885f11ea1efc4ef8aeb152e052c338818915d2033453380dd2e9a02cc05a8a4b0b02160c31783eb1e7217943fc4189ae1e052c80580c50292266c2519609018e299c418974d02420624b7f8a4a8d2f132c34b86ef1012209234ec78726591a5e40386ef095a1a5c34e8fad1f524c7a403c4ad23d91d3635d86c50fc1132e2658ae48d371a6c34a931e8997132c30a8b228997196426588070e99132e32c84cb0e9b24fc47144cb8b0e12b4444900b018a4bbcaa287470ad22bea066c0cd0e9a20c4419818909961f6c2f948e38c1622c434548df937602c454f48b18ce619c457f480788ae222497796e920151ede3d58ae90b422c123d5c5890b2a2bca3cdd33f2a891e363de81492c491bce34f8fd50d3e1a4c34c8fd7263d1bbe25691f68daf3c6408e43a58a421ce21cfc3a5073d17fe35686b70eed077603981dc8b5f0494048456b80b604a427a809489b3017426c453d8da61cb226cc033038a0a3404b443f80620a1c80093e513b510a63e8952c873b11543ab865110210dd622e93e085f71ba440a9420800f1b5c003424589c6515cb8540ad8cbe5d3a002c907015a00144018fe7202d03f622b8bb6800b001405680fd1f8202b42c390170c2a02b42c38245202e200c28c8f8e848b161c0569777000a200c122851705f61c54baa856b0c2a20941ce8375203641521cec7a320a90dd66d2853d1e9d0bee056824509fe145c2c380052eaa15ac30a82fb0f461e7c82742fb900620947a782fb0a7a3b0a17dd0610ae640f2122c587202e02b626c800504560bec2c38f57015a345c122842906ea3d6c38d80811f021b2c37793a9063e51249b685ff0c260e7445887a30a723e0c47d88e3087e16bc82e85791ec516be2d785790f1916be3f68f64887f367c2d7808918990e768139051209e3d7c82984a5006a14e49e1873d0dfa15e43d588ff15ce22ea1bac4291a2e091405682fb0b0e3d5c26c822b087e409c7fd80350dae14e4112805f278623dc4808859073a0254143901106ea41443db904f0f361c0437947b7895e201c402871326821b223cdcf5f1ff610f4219904f06520c342bc8e208de7409c36b84a50de6) (ReplayFast.packedGroup 6 0x1c7c00288031e0e3ed47e28f531f3650cc030857d0da648cc6cb8fb90d3e2872517c005085610e403982a529420dfc5178fa51f360d4c7b6409d802e530c024809c945f392c7da8fc50afa3d4a50ec32f10550ebe1d783bb04e90df61be8f9a942b00cc02e809693ef36744f0c00513ee27847ef49f7800a0a3c1448fda93e3508c69649e1851e0a147f9437d9f4a0d547e443779f7a06cc39c82a706fa0ddcb838fc91fa21fbc7d249d195ba1d5c57049cd800a27347ef8feb06ae3dba4e6d3cf06aa0d647b949c983ea4f8c43c418d80be06324e0c285006615bc1118307273106ce0d98fd68c235df430849bd9db638cc3c38eec93773fd470f437d900a10cc21c83b9076e1c2c1be4377800a2014215880308723cf41bb49b38e365afa4d5c04500e2074c05442ad808a0ab24d3c59725a1268e23984490ca65a3c0ff49a187b63c5a4cec5ad274d266e059948a929f08d417348f9a30e42140e09150916322c460183dd180122c61f183e91af11dee009943a89670f6424840b587ba152a00bc017016a185c59140b5802e183458b877b0ca61a1425980b48ef712cc50a40b5942a2c8c05a834d923e48ba05aca1513922c8c1a6844903fe570405a46c588925d72359c48303420fcc92644b38e76005c35986c5040e35a425940cd81aa502200bc017164603344e48017164618543bd8adf0b262c123bdc5990b562b6200bc0170ef62b5a3dbc5ad2d451dee3bd894911e643d44f8477b93661a3a379d2e920291b063288f18816b005c05a8f3f2e5229f235dc5ad0d1d184e47c893e896311141ed848c895b112ca17434d802e2b5a0efc28d1e1d005e00b89c88143537c7074017802e02840ef8b2325c21edc2db920f104a19b43bd906a84f3022409a4017802e02d458781df164612b40ef8b23189226cc050868d127e2454555938f15f63cfc014cd590e8e4b92012c47b0961007e1f7939c802f0284196802500521aec00f8279069a1acc39987d514b21b0455d8017093e582c379401794b21aec359801f04f21ccc00b96670c2602aa360c3f7077a0764b33434d8faa53c44cd8aba80530cc40504025869a028419680a10052007c00b8025066253821a6c34d1162028419686c1151d22c635d86c529e21f82360c0a1065a1b0435d86b30d8a04644a78b2b1d7222c4892494f9342040451748b18f0e2c3a1a6c0a10d761acc198832d0e660d345218a870e4e485a3f5d1d5244a0c34894434d8d761acc05083310e660d3490b872714b10d36050833114a20d344cd89c123a90d36050832d0d821aec35986c5023226ec89441d7ab5a1a22050c7eb03be2c8c0eb834d129e22c432980a1127e2224ae5899d1356269c22981fd02922bfa4cec1df1646194c050893f1112569c53e40a183be2c8c05085870d1d253e4e889cd133a56e44f048b1869a02d23f5c34d142912c61f7924c869b0d34333845d004a59621a6c7eb002e0d34359873b04aa1174675801f03ae005c05381eb09621aec13d91c5212e475c1418a58915f22bc220434d8142199c39d81eb09624c7c22e80290d8a1fac778834d129e077c45885b8929f11740f584b10d82009423f8441065e0b62458c1df0c161a0a3f5c45d0cce124c05093550aba077c41285db10411dee22e85db092512beb92893e83af1deca7880170d6612bc12886bb003e1b1445880f92a0e56fca3b87eb157629648e191d505020a0c8f381d7212922c63bd94f1002e1acc257825101421aec36288b10fc2253c4cd8abb2386475452c8283050a4254a53921693370fdc0d083bc929f1aec00f8fa328ed22c6a7886bb003e1b14012811d2b7e1fac55d9128900f43948dc82e123f91dee25780a103be2c8ca98877b100e29044d189f72dc656ea403c6bb0d661ccc00b8251003e50cc055851f28651dee35d86b3095e1ccc1fb849f0d76007ca3b80170d6609448e2921923ae0a1452c44afaa6212ba379c6bb0d821b143598119137644aa257c32f0142161c0ef8b23095e53c44e488b114fa56ec50a44af895a12bc4e446d7a6d623d2257ca1514fa266c4cc44ad8ca62852050c0a10c32077c59189b301423ae436086bb0d6612bc36280251e4247e4904832f0dae201c88f40a195ca0284379877b1e190286256801f137a5254050477b83be2c8c2c785a7160912b600b802501e61b0435987770ef62bec2568f2c8f571994ac2477b83be1edc591474d904a4272258c77b0f5618dc40184b1095a1d3450e856d1bb218dc9aa855d1f811d3653587ab0ef603e42c386371006077c59184b1095a1d1c2b680c52b5e1d323bdc7ab0d82200c359877b129e4022535c7ab14d612bc7c24a6b8f5629ac1f68f6694d72c3c2be8eb91f89287636086b30ee9201e2be8b0e8f57200c36086b30c6e12b425887ab0eea15923d5ceb9095e200c0ef8b230d821acc00b84ad004a1dec07987ab206a415c81490431e9215cc72a47ab802e00940798005100612b450e87ab2376408c4038f42943b2c24574875f14d526a627484f5215926864d089a9020628724d0c10d020a26827a3c48304393cfe57d8a1501aa272279ec5db06fd31263398b0e896712b4259816b18913ab652595ca95572c3c50a89f1155619cc7564f3b88e65c42799ceff29a53cc6238848e9e431aec35984af003e005c2568f209e5b47b4b4c92069e4f)))) (q (q (ReplayFast.packedGroup 6 0x1af411686c704622c8cae2848316fa2e0c58b4b7d84fe08b400a801d046208ac5c24b23939e2c8c13f8b1707ee0cea58bc0d704fe005400e80a7162e2ebc23d849b16fa02247838f0526692df606289cb26ae277258bc3ef2661273e13f8015003a2df450c8b23174a029c4e780891e0e3c145d88b1714c12ec623d849b26692ebe13f8408974b0fcc1fb8a5d14c211cc222848911d24ba4b188a6896fb09fc1168015003a08c41158b7d170b4b3c80780a696fb120cae286bd045a1b1c1188b7d170706843f083c096fb07b413f8015003a029c4e780891e0e4cd424d833a96e309fc1168015003a08c411583c32df6029c807827f002a0074115822d2df602ac062802316e209fc00a801d045608b4b7d80ab00460a0414791cd0a42472c093811b22312dc68d98289237a14848dd811b29f12cae2408328964709fc062822d002a007411580230a364b3c0558521023658f258bc48726612c3e51f80d313e9272e4e580d3139d2c262c5952e960b2bfc5d78bb095ff16a42d3858f17852bee134939c95d316b42cb8dee95cb035c06a8ca295c32eec5be8b830eaa2e1256fcadf0b5a16545a14adf968e165c62d4add8d0a2b749ea8c5295bb16542d08c4c95b319d45de4ad78b5a165c6a64abb8032003c0784aab91165c3a457c47f0cfe4ef4bad957503da200c22f950110461284a3e88ae951f523c1094a878cae03542fe4a7d890a50e2535c4c90b091d1616b874494b358c42cb8cd894a316a43474a4d830e58ba2dec5bd0bc1290e24289b6948356b409a4a1588ba1984a718a15092528be97b93bd08592876b3b8013276d2856bad87cb2ae927de2259543091d27862f484f8939b1d1c6ac45419e0615024dbc67f2872005c10e498f88e6256eb708212924f0fa42258f1690ab119440e43ab8f8e0f74ba44301875658d2179c2f3060211023dcc70b0f720fb23f8c0db136d1f2e05c804b002d1eee97b842304111d8e1c291391a191c56b2a95a68e23197c33f846b0926538cae49439043a02e400b46d582a20f6cb2a81f88d93070450a46358dbe28549f186348d5301ec9bb4649a41a44a40949094801b5c3c006900a8c8b1c54190839f04ed005e00b92f886eb005c1ba4195802e0652321c0172ce90b4e00b82d28c23005c3e5457d802e58ca2a9c0172c1914c600b960e8a13005c76044d5802e5cb20cfc017033d134600b87ba8223005c0884427802e109a216c01727c106be00b81ae8857005c9b843ed802e1b22015c01700550d1e278970a86130bfca07418d80be52ac0c6410f904a036a017d38d0a6615342a985550c7a14dc89c82db11ba175c2ec83ed005e530c8cf939500b201cc03a806f239247e487291fd23fe45548c4821b223a089436a8037027602cc09380dd10ba2184087883112c20c243548a4d142e55bc3b1402f87da4e342a685550e7200bc1a391f921ca42248fd812b2d590d1e00b85d7271a14c4299854d0aaa18f432188dd0de208ac6ea977f068e467c364939509aa01ec10d906d166e2db45ad8b71030e462c83a84f5231900be39c85d7005e5dfc0ed91fb23fe1fcc8ed402f91ba175c89c84612a5a183430b81bf07da17649c685330a9a155431e834f233e4e54017807b043641b45b68b5b16e22dac5d28191231500be8fc90e5211245548c4802f025604ec0ab88552a710fb69c6854d08561ce41f6442b802e17642eb938d0a6214cc2a685530aaa192c31e86430a6e44e416d88dd00aa1bc4002822b0e7210ac6ea914f2efe0d1c8cf86c9272a1c4c02c807b20da10b49e9908c885b1344112828b242a484c908912122b243a4902918d0daa10b40598579006e04ec4ad89b1106113468e691d12396446427a93cc885700148fc90e5211247ec149812b051613d48ed91c9053a48ec03c807d063a086c5af911c87db09fc1f68225271a14cc2a985550a6e44e416d88dd298617648cf939500b201d4037842b23f243948fd91fd22aa462488e80b3024e1b343d180370276037442e88611062258435487628857089429b82db094e10ac8c6912122b24814874813b006e02cc093923488570a2426884e908551346a2d91dc885710aca2d911a885715d43938eb287db4e3429985530aaa2374a61919f272a01d4039806f2392472c8e790df239a446427487a30aea25d49ef8d9a875f04a477e437780a245921b8c29b229d06ce158850881871c1c0369243124e14f204ecfd703660ddc04e80c307da0dc4bbf8371086610e41db898f075e175c215904709de40b2215c42b09de5e0a215c5d72f010ebe1b8843308720edc4c7978686e310e46c2871f0c22175c0248433276e0edcbc38f8d0c121f92061c09d06ee1c7c0d98fd7000a030c1608f8d13c2001434f8fb91f3e3e6c7d286d30fe23f44a6a8fb51eba13443888fc4818706cc1bb89f7013b02740d984330872030c0d983af06e23f5c1bb857d139a10ac7bd97868857001421c842b06fe078c7c38c2b1e0e07047b6457d800a10e4215837f28921c7c402880307da1f4c2eb86e9286600147da8f9b1e0e3eb47dc8fc100663ca21d7c1b306ee176c7c44371813a3f5c0d9837728920dc41f68d8486e310cc21c80c380e60a948c283ae813b3f5c0d98377289208b438f843d0c9210e43228321063e0fb42be8073054a0dc4a508a2f01860274308457d9b0a) (q (ReplayFast.packedGroup 6 0x2c2a088c44f1985034600a801d0046034419981590eb61ef408882010c8603bc87082bd0fe643a2100c201154d0df63c8832884030df43058159004e0074088833306fa029410083b503691b760f5880308d64cd21dac231045a0ed2100c1590eb608ac1168231076e507c241820086fb044400a93b702b208b41188111002a0074054900f0eb608aca0f82019a6a08044ee822b02b21d6c1168231283e34d410089d11435080688d8355222d04461158333045a0564160875b04fe034400e838b0222437486f90e120d21b741aa8033047a227c97e885b200243949d190ee82230ccc0ac875b0f7a1b0c35a8015003a008c0778643139e22943ba89fd02222a8455287571f8248842bd93c6822308ac00a802301de22943de8111066e0df42bd41118f8e07ac35e86b50d8e08c41158481065e2b341ee8fa5236a04441ac820122a122960f5880308d615ec45249cf845608b416086bd0d6a1cc23adcb7d0eb60564199827f01a208b400a82310456008c1c583b9076e273c07790dd21be43842ed85d721ae438c86d86df1e12227c45392fd11fe216ca5990e509c218124e7c22d02b208c41dc86b50d8e273c4018da4939f07ac35a8015045e007411880230a62110423594208eb7005401180d121da03bc7e4857b1f8e279c011801502b2007406890ed01de190c7e4857b23ca1d6c4e784811a6a449c4e983dd150628924e9ca1f020229fa4e7c75b0046005400e86431f9215ec11591c123ca3f1c116822f04620edc220817d0402457c1a98a5d15222a9450f84732e22580c474861f29dd1d6e0118015003a190c7e4857b045647048f28fc7045a08bc1188483201e1104100915f06a62a441f489d282b30ccc13f80d10d6a08b400a86c700460e2c1f883f9139e03cc0ac89e90fa6474c52295c505760ae490a90930df6017c13288ad25fa4d7c4a9875b1412449a3adc22d23a61b0c35e86b5003a1d6c192936d0eea488c8ff921d09da1e74aed4a4586661ad436383f113d21f4c0ac8023071603441fa83f9139e007419b811b002a008c183822d23a603cc13f912700ca0ae412f9093115a4d7c504c12924160aec2ad9215115247ca4f4c01500460e2c068833307e20fd41fc89cf01de07ac4f44159802a008c1c580d106660fc41fa83f9139e03bc0f5815913d3200c4f3c46b114b2dc499a415986660fc41fc89e9002a008c1c580d107ea273c07781f3078609fc4f38a91154a124447688f109be24840ac81492dd628245494159802a00741158a091526022cb3880a9210241c401e8f6b0276229443981589413182c54c8615153a1944b9349e78f8e2cb24e7c9e72696273a4feca5d0f8e29d24e7c6b50d8e1f4c87689e913fa273c04382b920d127f611690df0456437413f835921ae0aec15c90e920d21bec02f808b04ca22b42ec8fd921c527a64e987c713d1279e11690df0456437413f8015004e05ec86b803d139e0d6487682bb057243a483486fb00be0994456935f1152175c87149cf845a437c11590dd04fe0aec15c90e920d21b4c37d805f2c3d15ee0f58b168667295c19980d1045a0054118822b004615ec07780f303d619ac19d847b08ba54241db933512a25bec7d2457b845a08ac86e90df05024382199c0d106663cdc79a8bb106750cce00a802301de0cec0f586b5045a0054117801d0d8e08c4115847b08ba0fdc1f78441014e200c7cd8f9f1e0e1f4c1418fc9148a1f1c52940d1939e29e406b857b01a22c3c524845d066527460828a2c8eb70074011811c81a315ec3ad820d1a6a03444e8911b13bb040454549d18af60fd419b49cb8cea19ec770475b8af629e406980d7018a0074011875b023a28e40f69647287218c431f866f266a110c50880c526964d545698b2d16162a2c58f84710b2e19449d34807824a425a3adc423090627cc8018a288af729e406b80d1139e18e42bd86c30d6a08ac3ba87910676592c15d882708762c9a31cc0d3018a4d2c508457b865e2c3c22e8a48897758ac24843b58906531c1dc40d194f20f0c4e7822d04620e2c5918b7d07720edc5c2822b097627f406880d3018a0054117801d04622e9422089cb076a02a430288070af60b8484086390116274231cc9e70eae27a22bdc3c30d7a08b411591bf239e423c42d88ad2716494c90e93012cde48442768a46876b08bc5d28231045612ec2208639076912ee7cc82e11f7d0ed627080d301ae0314116801d0456008c22189cb13ba15ec231845d09820ed44038a0905c246cc88b91b713122a543ad88f709752a564f48aa507b62b32504c22d003a08ac01191bf2246473c8f8898911ee49522bdc01d0456008c5058a0d0eae448c90390f90b62486c1da8a051412201c2bd86468c732e9406980d7018a08bc11885870c721104b4389dd94062774231845d152a0f6c55f463983d618e45014b8596462df44fe80d30d861ad400e8ba50eea272cb69933493fb034c0938125170a1b0c35a822f04622e9422089cb0eea005400e822b17760b848408baf2375272e232846b08be27f44e583db14012eee00a801d211e481c5d7c51f01512e9636186b50456200c7cd877505c23f025c2c1ed03d62e0e4f98103140929260628b0f200629225bec48108f60cda5b8c481066d2c8e59180d314212c8e062959a939f2dc44e74b1788f6117499a49cf939e) (ReplayFast.packedGroup 6 0x1af435a9747087614dc2e7827f0c86486439884e11e25190e3ce89f68b9f08ac8e2822d23ae1af435a873324320a1452b443b890a110c3bf86c30d7a1ad43b98a1b08760cac39944438f22489c24c838d81e2209a100c787161503c64e280f10f262b4a078c0f1102d048e99591d481e308049a580c50dba03c41c6844704021b7423580f10886165c55281228887080436e80f114d22a94a9a438d88da123c47488f125d224841c684430d762c02221c46d2c6228e21c6c8ef10da12144d6420194221e4c11788030c860804242823103da110423480d1002a008c0778443102e08b432985cf0af6437c0ff888911d624fc248848f134e0e34556457b8ca6034c2bd8a6915d211bc33993a68403276c40b864b13e619d44f4820113da2e0c9764201818a205c33a8a0b0b5a190c117822b0402280c234864f293a0c14afc894312921d1c19580f912e623cc3d289f50efe40fc45289fe93db276c22389f90886190c07888030d7a1ad4116822b1ff22a9419593350e6658044fa49e98c96282c4ed89f308e64c24502464b93b6205c32984490c96268c0ff8a31111224fc9698a2c8c97276c40b822f0456031406a80d313ba192c51449dd889211cc33a8f11091e049cb4249db902e1e4c117822b1402289456586750b5a56dc530846913b6031406a8aa10609276e3c988170cea2b2c2d68a012b6e298423486530d1a24fc4448231045607fc0fd844f029257f4548464b943211a455e46438f2603c43219729066d190e3c9864b0c862b4a325c64b15a5205e0788b1e8f27205c36e847d0f25048e9a586c30d6a048ca9a963f0eed205e3c98803065a0cbc00a802301de117c23e93350d7a1ad4116822b1f323cd458787332bfd1e4e40b8a39102e1e4c5458d35020212648954793902e34d422f88030d861af411693350f262a2c4eacf9d1ea20c347e14123aabe048a4d6cb1f16162a2c3ccc597075918e60828ec28b9f280453095b9158515ee4ff80d314bd05662278fec81e315ec07886dd0c72173c242848113aa11b40ac45cf81e21e642e78a8a8f3315ec31c80f10dba11b44f683e902b305642484639aab603c22bdc57b10462b4a2bdcad301e211ac36e88030d861af4363857b102e11f43f187931a6a18e2100ca650401190e2388a8a8c371694b6383cc8acb112436a40f18aca03c44018015045e007411886430c36208c23d845f2b0e110477880a713b5186e00e802302361e44452822f045603443cc8469060a1dc430d48a5845a08bc595461b803a008c08d88a521aa035430d8abe914b1e4411689ad01aa437c875830d1515190e36386bd0fc61e4400e80230aca046c116822f0c860ca4236847d15a62b3450846438f22007401185650236200c30d8ad31046117c31cc22d1faa44ac916922723ae4cd418684952e1a2a0230dc791003a008c08d8643159a1e622b2c0f10cbe200c117823103da19fc40b86390d42159430d844108da121419b8ad3265e192e3258a108c37277440b86bd0d6a11a419d80d1114a186c0ed81d90e6259ba452c01d004e18240dc46398c72205e0f6880313d118e6569869f03da03c432f880321e2205c99a84690c7229e240bc42308da12149b0833714221dc4325c449091e23ac44483cd15ed15960f68803045e08c41158815102e0c1497d844081e3048c34f822f1006005401180ef08d208c407887710cbe048c411932f0bae159432584410d7a1ad400e80270c2a185c6ac86090e6222949f789dc914b005400e80a90d7a4dcc4528ad915b747b4377920495b316ac2c98b00959b1124247815991d24ba40ac45cfab2a19fc36e847f0cda0c1c40181ed0d86008c19b92e120d614d42e7864c957b1dc41824aa5893220b2550c771157d2a761e896a093f7283408093248f33282c4fd89f30f32281254cc5951e212a56224865703f92a4e22b86511cce0d64b014a85893e475a1dcc609077127561f483d113a9299606980d514c926b65428a29020226b2538d60512511e361f88afa87830e043c6837e8773284453886c70d7a1f8459683c1045a08c411583c307d20f741dc89ed15262a9a1e0c659045e08ac54c8a7907822224977900b2a8a23d40628747152a2a9a1e0c449045a08c443e88eb2baa123451c846d2a520ee41e089ed02fa0dac0e789c5154e02241f88a569533196438a89c494e31b1c35e87e114221124118822b165a2c4c55b8a990cb211bc3ee86c50bfa03f453888eb0f7a1f1c4448aa72e1e05241c3846114f20b848e14a9987a22ada54ac46106092a4e211817106fd25b6328844b07ba25b447a4a83a6b25c9a53fc675275929d632896dc94e35c642464a6d8fba1fda529c675149319443454a4581a607e24ecc66d19ed261e24689870ff1229655e89d91526229456d4a1f88aa2ef250dca61143229d45368a7114ca112c56c4a0d8cea5aa2504c5c728e527a623f845f2669279e116801d004e08c40da96bd0371122e4c98997118623cc61d84170915277633f801d0046517410e8485023905660ac8a3893a71af435a822d045647148eb828505064864a539096876b47148f48353076927463ab8a18939f28343ab89f8931f040cb5948a5888a268451c475b8f7a0d7a321c47314710ed61aa9624866719e40c3898e840327e406b8a028247005401180ef1ff2048a0acc9c52c62))) (q (ReplayFast.packedGroup 6 0xc1c916849f183e487c3d1920d0d3e43ea01ec02f238600f4111d4c9212900f62708033242e0a1412b805f09da13d4900920d007a004400794d705be227c97e8263060e04743f541939ed602462eb9228807b3f347e88b7f243e00f416d82e121de25fc2ad86ad1d4615442e885f509b900f65bf921f0066485c1429161007a095c7e68fd10446227c45192fd12be098c1838193244a1fac4ba80910a6e1ab426241938e261e5426b86af0bf2280a017c033242e45847e68fd100aa1bc4157913504a243bc16d8037032613849c685d10a6e08e484a828b09da480401785f50d5244a4bbf81250166464ca9c885301b908e6270902a832700cc90b8193051608e20c9c0550de20abc1288fcd04a6173c24a95f7243e44d48779385245200cc90b9161032608e684a81d38a32516a0c9c6cf245a064ca54885712ae1cb43d1920d0d3e125a0c9c1bf0382101c1d39192831b1bec37a91d5244a020415193a8813351248ea409189fa4d72019c5170066542c84a4033a2c200cc04c920d0a2e44a40488738822748e49124091825200c402d827f05760acc15391e7238647542aa8353012221440c9938b232608f4a1f86a3240213ac1d740998a2e44a492f948121de479c01b83a5212a1554089827f05660a9c8e183530131044e92f90ef0dca494439a85010e1e489490091d5050e044a04cd1d52252016c92f90ef0b5e2144427938b25fa08e411e823b05b61a8c90f826301321faa03bc5751206024a019c07700f24754019818c80ef01dc0c6d1c30a2e0acc39c407780ee52148ea407780ee4804283818d241901de0e9909505061b947e68fd1031a483492f851321de01dc90f823b113e4bf4a5683070b7204743498011140501de28993908067074c84a8283006601dc8c985d90bae458491481c1027644ba0c6c18d242e074c84a828305ba0aec8f3836909c213ac9009349292e176430085e3244a4584af2919286d3063490b81d3212a0b7415d91e70aaa0a0c019805f012e21449c5925324520da42ef916086d3063490b82dd0576479c0e990950066017c1418555012e213c9e0885127160d4c11e86a30db24b6490f830727b648049f9857306d115560e385d922c10b760c692170a2e063490b81d3212a0a0c16e86e51f9a3f445b68a47025643bc02780b90ac2131401585550b86193443f93492402262444f85d905bf175c8b08f6b24510b7637284eb0e6e48020e9c06f057a44b20c6c18d21de013c05c87b1243e1e8c16e909500de074c27088ba83a701bc02782850df61b4c396895512a64e2c97e92312402140c05580a90572479c9da91a103a50b760c690ef01721ec490f87a3050a1b4c07c8fcb1f9e00cc27a95db0e3225544a9830727164bf4111823d05be0b74a528f5d240201eca08418d81f23f2c7e78a25212a017c27a812b12b20632512c06f0a322892514d0fd2459289602488bb81560ae48f3889d8bae0dee3f9922883a745840e9919286d351b4912400b84fe28948b0800b2452573ca8b837b06d2479c70b815785264252005c03f0dea1b4425287bf0f8e1fcc45d91e7044a002c8ea81571c8e464c0e0889d212928969ff94ff24520dcc3f991e68f1314e43d086f509de1b4425b85730e7a1e2447b430ba99a48948f382a5051e470c0238fe1243e146428f91f5241a14e43f9922927fe466c1bd836922c2385c01f82db06164d6c4ba4a1b9392077c8778a198f9645824c0c6510f8e260447a4a0b87c61f1ca8a830e940b11acb494a03898a155e2ab854d0b8e1932009c013001e06e24ffc7092be9044e1868113288252b24fccd7d192636ec6da8c0d069b0d34ae549f588924e924f9c3dd088527b6225968c8c73165c31c42f3800a0bca4d0c44513410dc6002837086ef00141bb44bf807e12fa4f4c2931f1525d63668f388ddf13bc37749518cb6555a3dcc2310f711c4602289508dbb1b74388401f88f6007a214c52305590aa6232842883bb0aa40ee43a5857a0e923e6c4e912e910be33487cc847f0d6411f4427885e109a4edc005232d26b60028fe8924700147f748d1807e57b2452d55529b918ae238862a861f1134187481787ae547a3f8c3d72cf11e4e33b96aa8b9f001491d4001851a000214ec005053910f6002961a848f0ffc1234427887a109a2a5c54b0b9e36bc2cb854b0d0a182c0df80af0e7216e46ce808b0c8642fa2e7cdb50b9e36ba321c7251b79152e321854b0ca61e4c6038c8d1b6605aca9889d91b1a031423993091b511e4e3068c0c862b11ac997877101da0c549ff95f28c87194c327864319163014a988d8908e656cc6cf464b88d658fcaaf4643981a194c32195311925190e2a586530c864cbc3e887730c963214643879187ba5a8a325c16b0629190e2a586530c8611ac0b589d9018a192c3b9c5970b5a36b2325d73f0c96364479d8d6e8c971a3c49e894325d221b4634864b131e362a325c4731e76123c6b3844508523592321cc910c8616b4b9f464399023cec64345cf8b2e040cb32868e8a9719446df446dab7a1012207c4710c3e188c2c188d11246103cb0b44438a961a2a21dc3b915a508064018fa0837b0c1c36186bd0f2a0804913402795a610ec54586c70d7a1f84916822d23ae00740138485090206f48ca8397156d10ee5458609087619443f8443b8c1208ac8e2844308da) (q (ReplayFast.packedGroup 6 0xca03bc02f1fb247d202ac02f23ea3f64482403f805e47d40208001242e0a14368803f0572479c02a890512164e2c45a823d0796216a02ad3eb0bc6000490b806d29da0a1401791f5007e0ae48f380410df6015445692fd26be254c77c950d0a6e16d490640558002485c42d87b30716464c0ec8a1c807f00bc8fa80410002485c142803f241a3f6445694ad060e0cd40488f2e807f00bc8fa80410002485c14286d101862db2004c3a32449000600090950a461ce402a8001805e47d400491e7000213c401f40018012479c00091d500be00bc8fa807723860a0c15d9481241a272487780dd244a044c39b92010ae63c2c1228307243e0bfc19a4113800247543808283005e47d436f8035044a129437086e3243e48a41a385390f3e1cf447b88fb120220cc4af88410ec21f0c11e40dd8012479c00091d500ee470ca40920d05760a0c01791f50e1204e49e5921f0e721abc1a3850b11ee3c7490040778012479c37382b50e6e480400491e724ba458415a86e70002475402f802f23ea5974a4090ef241a04ac9e592250ae64fcc09f89050f3e4d7c39c921f245a568424f947b245100fea40920c801300048ea805f005e47d401a8287007e002445688b326be215c04b81c7022500fe01f91c3005e47d427084e724021c34afa400980024754143805f005e47d401a800911ee24049e08859012e02540df81c501ba464ca1f920127d6178c87940098012480403b943f232501de01f91c300024754143805f005e47d41c791a104be1c04183922528da487c003965d21dd002600091d5050e00bc8fa8077121621640048113a2c2176ca33922881bb00fc8e1800123aa0a1c02f80830c92044c28e89fe80ef00048ea8287295a0c1c01f91c327e601dc90f946d244a1e1c1598dbc80ef00bcbac91f4807f00bc8fa803f00ee0372089d1d5244a1fac92540dd8002475402f802f23ea00fc0ef9161050e0f0c01a808309b2025c04a9193037e50fc90080dd241a192450d89e71fb2178c48293ea81bb00bc8fa851d0122494c049c5db2451024645388ff2262495201fc02f23ea138427882632419000615380008013139c7804001a48a00248b0802f23ea037484a920d09e205cc04891e70002470c089803f290a597489490ef00b614ec04988d110a105cea4286488123037484a827d2326017401791f509e2044c0049161007e024c428935f2b4248a40c690ef02e6470c1a38090831b00bc8fa853b0971044e06e9095001245840e381c123ce09f48c940dd805e47d40049161007e3f344ed807323865764183811321de521489480b3074a483429d8127299a48940c680dd05c2487c37584e10a1e266c900418d8a761b7c430885f12c223ecbb481f5243e1384375411380e60634a428112831b148499c4113a25201cc906811329264802089c00922c21c3c0898523288648a2089c02f23ea138cad088f72782526402cd4cd24490026004842921290026922920d005e47d47e68083006a13c402c919300ba00248e1925d06ee4ffc8f380792452071432486db012621449af93c30a7214ec90f82a121dd002602c9193248a483408991e7290a44a40048a28822700bc8fa84f1038a0a3431a405980b2178c387807d02264db490041139f9a01f41bb91c304fa479c3879695032e00bc8fa9245241a13c401a8083045a018450d8649012a01de7ec885080b3491401791f500ee49748e1920d02265c8caec8f5b2252016403992010aea425427384cd120a4d7c1a3921f0dc20aaa089d20d005e47d403b925d2386010413e9193022642540ee84e10a1e48040359485225215d4266890526be512cb819228822701dc92e91c3031a4834004c129005e47d42788321244a15e404885392e161e7c00440778e7201dc285920080ef138401791f50226425401a91e70e1e01840c997232d2a44a48c981c50a3a48343248076832752148f38113212a065c270851d0325065e7e68fd1051a470c02891831bd20c741b39310832744a484a8061005e47d401a920d0c9215d4481809482271c447e689db2386464c15684e10a42143c906920100d6044c0c6d4852251044e01791f50aea1334482935f2e1602463b5921e80ab0af484a403d84fe4ea2017c5d9005d00cebbf9192805f00bc8f38033113a485a017c033242e00bc018c6f9031a4802017c033242e45847e68fd1005e47541518091212a00f401891c300aa1bc491f8371053a44d4128920100f201f487782ed09da44a48c98645024a0704089403d805e47541518091212a00cc90b86d30522074c9d49225032600f427f8511240248340309232832700cc90b82a3012242541489161032e064c43b403d805e47541518091212a074c9d492250066485c148803d21de158c90f879d22c214f40c9895483a700cc90b829122c2020403e9201232613b4364885103274e2c0c94091809214640f09236807b024401791d5054600cc90b91611ed6227c43a803d032e08e484a419789c20a8c2769201296e52449cb8197232500f68b08f6b114e215c01791d503a6425436494a9245a464c0df849f296100be01791c3007a074c84a825321de024402f8033242e0a148b08f6b114e215c43c920d0a22098e8ce922c84a700bc8e18033242e0a1401e81d3212a017c36991610bae48a47b5889f27164bf44aa82630e5a) (ReplayFast.packedGroup 6 0x273c1da8a5c807f016403093350c7e00fc03380232c8e28e2030c06703da28e201fc06701e21b0c35a832d0eea00fc0f689d11f7d00fe07886b50d860cb43ba8059045a4cd401f806b00c226b47fe8281202501ae1978a56807f03c435a86c3065a1dd4197849f007e416c3ab8a3e80cf019c02c820d003a008c08d822d045e0df2033c20d00b2271436186bd0d6a1b1c08c8a8b02023d447a9933480b31b1c35a86c308fe1af423e811909322714078805906621dd451c8a8b02024524030c75714f1016636386b50d8611fc35e847d023211ec24c89c5045a2adc51c8a8b14ae040412c913c807f1af435a822d200a248c142873320a900f61ee8ae6806712141004031a256201c878402f8cd22082005c729011a13ea004c2490af9001e1d983b10881000601791f50002485c00384e109ca13bc2799201241a425400494490366048a004c001242e00bc8fa800709e64254277920d09ca480400481b32385002600491e7000e138401791f50002485c272920100ee13cc84a807528924754a4a9161276a227c97e91a1006500260009217005e47d400384f30445001e01791f50002485c0049095006a0184906803123ce001c428935f1df23e0c7f18537243e43bc91682ff0ef220541bd4007800200bc004803d00c2149490691f5212a00d400392170ad644a403d803f00be475438d800a807f000401e802f0012018429290950062479c8fa921713d2464c3008035000e48342b59129012e21e40df81c721de279c50c4031800200f4017800900c2149490691f5212a00d400392170062030c02c895512ae4d7c42b8ef91f063f8c04a8537243e43bc2d2803f0c9101660049095000200f401780610a4a030c018920d23ea001c90b94eb0f42489402c8001007a00bc00480610a4a48348fa9095006a001c04a88790c9243bc03d90f680c300bc8fa8009212a00d40038001242e3f347e88067240201840358097037e020447b890125fa2104916809323ce024424f91d5138215bc8e18307055e0ce2049c009212a019c900800700d6000490b8f010fe6024c8b040918546127c98c840921b20ce2040c001242e002484a802f115247d2035c001242e00bc00491f5212a00d4428935f1df214dca26922c80cf141401e40598122214202ac8df0439002e02e936d0c02464a004c007005e47d400092170da2002490f800b241a1e8c29c80550e5a25549af84b680ab000490b86fb0dea01648ea4009807a01ac7f091c30012489402a8001242e00f428692010f9a4fa48944009805e47d47f091c3000e000490b86d10dea00243968fd912a9002e28f803c8013000490b80810079001e01e8001242e001c90f8009244a002c84a806701031e84035c51f2419002e00591d504fe000490b8fcd1fa20a4c14891e70132470a033c007243e002c8ea803d0012489413f8001242e00bc8fa80730102470c14791e70a1a147c0f09201241a24e42b990ef03ea019c47b912927820c7ca76830100d6464a040c00701b9002e000800b242d0026000921700124754005c28b050a42547f091c2801309fc00092171f9a3f440408099299a470c1489094800f09fc01e802f23ea000490b86d1000e47541458285051242548e191e7008e0784286851f12f6480490691290f4614e43e68067120a43bc9af82f7286212fc1b99160800f00f401791f50002485c00391c305224254a66850d0a3e489490087892419001e01e808104fe00bc8fa8001242e1b447e68009275248943ce873d053a013487780070a7e23dc47d88fd11fe4f044af887307521d8416d800b02264802040c001242e479c1858156801309fc0009217005e47d47e68fd10032003c03c8073010244a484a92010526479c91f813905ee0bb487786450012001a09cd23f049a09441b086ad0d5e4e0413b82d9073d026637682f92bee093c008800f06da0d8413d93810d6e0b641cf8274807f00bc8fa8001242e0c2402594f322c100f601f9095005e47d40009217007a02469af88a880ef000490b86fb013100f601f90950002485c7e68fd1115a241403b827f05260a2c14891e723aa470ca2492010226489401e80910032003caa0923f0e860e7a089cfcd293244a418f807929760a72061c05f00ba4754a5b919280ef214401791f5007e425401a922d00ee06fc04b805f00ba01848ea919313664802048c001242e0c1c190856f23a900c60008031242d01de4aa8851005e47d400092170da201dc39686f90dea4804061922480ef214400092170e4201dc90080c3244a1e8404840c3805e47d401f9095006a000490b9497225215ac048d19d241901de4828851005e47d401f9095006a0184af095eb012a178c2cc861d0d3e483201fc03f23aa0a7c8e182a500e6024201fc001242e00fc14480c2807f00fc8e1807701bb3f8490f4077807e470c03b9201056258da03bc02f23ea000490b86fb0da201dc396895526be001c877895327824bf401f91c300da52b4a769231225204141588b6c80ef00fc8e180470002485c01791f50f46483415881b3015e5aec9008b6d015644a403b935f000e43bc17b8ea32d6e43fc126407780da22b448294ad020a53b201fc077007e480403a8091a942458404880c3a8b6479a048c001242e00bc8fa93b5114e23fca3040778002485c01f920100ee22b415c91e70f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0400a88e284431a04068822086f71114bae43778e160dd61ba8732813f027c9a580e981c603a401543758dc61b845024373894a12a432785a10a8252721b0c2070846068a142c67105090c7634085c10cce07ac10d92f70f76034421994ae84d73b3c345420b8b82199c30587d11ab205dcb1485630bc10076151801d164105ae1ee87b6803b284c0b5801d04d62cbc105846b15aa081c4f783e906c2271a105c3671476271c18e8b0d0206082a1b3c68111c611fc9a59595002b005410e426b82d62c52105c20b108e250c347401d962a0b7c1358a3b0d02007417e8ad4803b007439d8aa8803b19441ee801c861712ac25481e70cea20d2142c67315f909f63398b0c82c317140d581611fc909ae33a83728417129c25482038ce616020b5ca1304d609f4aad8203061605aca98820b0ce20a144d78367094a12a4343893b127e0dd44d242858ce20c2c25284a9050a2b042d18687127624fc5318375922a119cac78542850b19c425584a714920c2449e893f125a4bbcab887ef14e9082ea98816b04060c2c15189b915de0a8c563866704160a143af937514dd0a1625284a9050a234a105c2a3018a035c105846714dd0d9e2c489b0840726fc57a816b05462c6c32786710b46129425483670d1224fc48a854301ae29dc233820286cf0a8c58d864f0ce2168c25284a9018a0d9a1b8c91513bd0c2e15186510caa2bba13ec26b06160b7c338837104fa0dce0f3837284fb0dc4106953105be26fc5678473160e165c13e4371965e54c416f86710bc61ff43288371144e112c1ba4371840e21acacd842301c6044c1b8821886eb19443fe84ab095220d420c93a485a712ac25382d286e712a425587fd0ca220d21a3c48501e20862185d55b04d727bc1358a12861312ac254868b061624f420984110c5d09ae184818705be19c41358ad506e628ec0c5817d165e2ae41a3950286e7129425584a90ffa1944225883506163e9c0e185d91ed10dc625284ab094e12a441a8fa71f5e0db627f86a8868f11acaca834701b90da63288a8311e90d8618e96a2861712ac25484430832106c41a426b88ba500c0ba814902fa061c22e818b0ce20d84a83899f1446199c39d940b26aa288406283691456038c015826b06161a3a135c4ab094e24f44a0892d09be55c412287d5142e0fd41354369894a12a432785a306cf1a2c781854286c304fc1a3c07b094a129c2ec91ea828711fc22e81eb2abe2194a9a947d066a11040a180f086130b7c50984a7095619c42f6892f12821a2c3478651061219c425384ab0bda24bc4a0868f1266221439d95950292073418e83470b2a26c21a3c3e315450c762d6859716050c2e4cf85ad14650c264df8597160d0c06061948885fb117423f8172812711fc049950885df09641cd42df85462c8216ec8231ff10a8e1518b2885430a8458a42a3961a182415185910e4a185425584a709522c5433b82dd121a243c48e892d12e216042bf85ed0bd61a4407c877f02fa1f543ee8a8d157231e42bb8739272e47ea16ec4a5094e1c942c884f685a70644634881f0bd909f651b827d160d064e23392df01c2124c073819284fb040c13e42b58fca0002156c04900ea02a2155c7470f7a2812151c61515c50a8655c829d8fca0242146c727011208cc14c42859326245c2a442838cfe198435041db9046117c23f975b0942076c30788ae84fb129c254867b26fe085213bc1030975099e47483e908965752131cb8d1571098632a875513ed097e1f494f484a7112491e42518eaa5512122c08907be074211dc45927cd08e611c81050202353211cce2b02063472118c0f1044108be3de87fa845b1a3cad6875c845735643e89662844b0d0c1c142239b4235ac3ac8db283eb040cad8821083c3247c0ac41df88ae191a0eec3d107ae0f2c61441d388964c84b6e41bd8cfe046410e4095808202520d9c973116e21b439380890eba0faca9d82e1053106be417920e833f11ac9fa417b805605ec0709102832f119c104419580da099c9f94015802a1f2a0c9c0151485063600a89b682e700545174157802a285200bc015002d04fe00a8374827300540ca4123802a184208dc0150a11046600a84d4822700540cf40f1802a134206ec0150859034600a81ae818700542154099802a0fb2015c01500550256a3086df22d1024e318821c81231f74000406b8eae01aa040c5950f0e043420795f880ef193c34d406b8b2a19449794067903a19a43bb40618b2e4e9a02cc651134d00fe0819316804716b4bb1401daaa6124200acb27002a03c4596401581e200fc4138015007e2714078801d0876008a013c787244d008e06d85ad15a6483c4e9822b238a3f5c7ea822d23ae1af435a86c7046228440de8027266a0bbc16982fd21e22a9c910823b076a2a4c44f83c308de4bf4248826111de1bec3809532803b03c401f801503d6119c0de80272c59005601f80f1066e01640308307002a08bc00e802300ce1d5c03580271fae14c2035c6b50d8e1f4c4fe922a80cf1ad436187752441018601f838c80b300fc07889c5002a008c0778059105e0ee4530960714010166030844b07720162030c6b50d861dd45308a010eae034c88340598d6a1b0c3ba80db01a248848788757139e15ec530403f81e200fc22d845d08b2127424d86b50d861dd411592210eae) (ReplayFast.packedGroup 6 0x4bbc44489f72c060ebc21487470f7a0444b41970f083e166406281490c2a343472684b501161c9427d41938752064c1658bc91aaa103c133455191d212de6aa840fa5d258c476d42cb88e635520c9c01d07522f2411f80df19d2061476540df8cc2064a00ec01d0752121c19b403d81165b9a00ec03d075208fc71992e105b62f2400e865908e24e6c4fb960311d623bc3a387bd111221b4b41970f018a052477686151792037c2d585991d61037e5e4848701be5d3419c40df88e2044425b8e4d020a355a00ec4710a6e112c66e8a0719ce04143c385992736103c97988e911de580c3a48751119221b44b98311062604d409987a70596021c37d80df10ba1efc146400d803a00322a4c01d1f25150e00e88368a8300743e0453f803a1d3a29ec01d1071145e00e883e8a2700744184509803a2532146c01d1065083e00e883c830b5c741e6403d8752121c11f833717920a34284844b0a2e144c6738ec91aa638c423386550202580c01e848f0f7a398c47488ef02ee58a4974886d018a083c096818501123a1c6d9853b86863d12289c5130a2f11cc2388d18851b2f241468ec92c7638c2146c6591792121c28b8c6b27364c3c23888eb11de394cb0189f707d2222445b84610f7a1d1c2fe970f018a0524ba68da1051a57ca284c5090a76339c7648655007a1cec731453b8a12144e225848f11d64bbcab98eca8a1311c42378cab1c1a119c1b943a98752319a1e3c0d50a090ea61e38e9f19d20ea4284450b8e4a1fe21d4ceed1792581c1d44509979233a411f850b023e18544de87970a1234646a98d3d1a920414289453981164452285cbc903da19fc23f95752eb603e4b238011017e55543cb89bd1f8a08ec20f877d22ba054472c85990c2a142c72645219cfe5b3c76d45179c6231ac71145138b56142a287c08b1019142e04587252ca113fe96b900a878f13fc74f823f0a162f246aa8eed29ee4b840628df71db64c244c78417078e21a2285c50b17923b2c76d95190751142e5e48d55023e1e5c4de8509a24a04040818e268a0f1a7c8fb4505820204cc433886925d22454a9196a889ff13fc11f450188c60dca27fc1571d3d08fe7758c67047e0b4c2158bc889fb4e6c71944dd87b6399226cc4711c6508fe11f8e9e89ab03c4b9c44d1818a58a2266d3151cc912fe3cb89bd244d12de7138e5908e20442255c9a71db512a62cb82d2887710ec674423f847e3baa253ce91000112963398c5687db0fb466e406b88aa01aa11fc23f1dde2f2419684979db637dc7768673004512569ab892b2816038c08c834688773b6cadc8df6885b149c0628d2c883f0dac73144138a4e160a208c0c502921ef43a38d0d098218721f6ced92c0e37b211fceef1792319c11f84111bee4b8439d841e847f00741f68df7162238cc6748eed0b5a1a3c209893f1286222497788b712e6402cb8793052a8a1e1406281490f7a1f143df87470e925d345c686ab052a210411f442b8b2e3b6a214c8f51cb1108e2d685a31d91107e7768e651d9611444de910c882733a47328e730781104677680230ce63b6a1f6cce92c0e3bb214acdb51cfe0f4c12c808905290f0602c8eda877316b416941978cce065a1dac9dd13450ece77480b11cc23b9c6f988d7065e36c21d8c49f23690ebe47a8cb887530cb46fb43a38ca209aa1cfc343267500f63e3803c87370d0c71a4275ab0209d403e9506871f0094b64801e86e71984a71849300960db624181bd017250e218ac67b0f0e04349d5937d16110c2ea6c875901b2574420b969d18750c26230824106860f0216fd5891329028633f847f08be208c05088ae85a70fa4b5142a3828a01f40dc42a18b2a5d8a131c88925de098a142c4790b2a0434bb0427d927a2922131c01d08ae1964b8781ff2ae604ec01b9234824f0cac18a401d85a62c542e081270d0209f4142801d04c62b5422482df0ca6079425584a9106a1a2c18482a308360a844a442d384fa0a1400e826315aa112416f865303ca12ac2549727106a0c244a4841b07d20a861e888f3073627ba13ec27d05bd0a1659782df04fa1ff400e82df0ca6079425584a91069049e0938a3a84c7098c0938a3b29e20a1400e82df0ca6079425284ab094e12a415088352b7e3eac1b68fb284c70b7c00e8653095612a41318b2f0ffa079413e883484c727bc0938a3b05be098c34085c104fa0a8e3328127147607b4401801d05be194c0f284ab09521a2c41a9445127e104c554888903fa35643e88149054617842af8af884c7007416f865303ca12ac2548285162a1a2c41a9445127a24fc20d8413083e2aa446d888903fa1f4440b814904c5049e09382df003a194c59787fd0615049e16f8675003a194c093830b0d16106c209893d127e58bc974888903fa052430689ef2a4e4eb40e18aa915720c243e88b8d15a90a8e16f874706e62ca2112c7bd0449049e00e82df0ca6049c18582a3094a129c7d596c11f65049e16f8675003a194c1c782d3158a1124239839f091a17f447488f125d2248410a868d024e26d21cfc3d107ba2abc1548a9a85a70e3c16f867505a60074329830b0836104cb93894911e60e6e56a8ab91d3a0aa4554438f938e0b7c33a801d0ca60c2cadd841b14f656a4080832d15190a1614282de871b0b5408c43838f0e11e4abe437d82a20f8c98e401588fe)) (q (ReplayFast.packedGroup 6 0xcbc01c84fd104619b49aa80c5013e2f247758d551c663bb42d689fa837713f4a9a81d509fa00e4970866d26aa027c5e4882303260cb40dd8eea83ab0cc401c41bb818a36d40dd80ed03aa27ec1168c1c83775b640dd8d55128627ec436875d183907565fa8d531a1633ec34781b3128506ee2fc868c83270a0c2118ee6828724f49748a0d1c65030eace83031409027e27e866d007211fca8495c926aa055c22f8bc9047e0b2c061805502860b3407180e90326044c2dc855d2a0e0cd404f8a0500f2571c28e9569093e0b020a1c03909fa030c3369509047e067c0ea9506818713f4401866d007211fca8495c926aa117c0dd80e30e76030c11188650942050c236422380721cec27e95c9047e06ec22f842f04aa19b49aa80e32a12030ca058bc902ae0b2c1118252859710ac2e78ee684a7127c8ee819301e20d1c19795bd00e201f43f28649147a472c1c88d80844700e427e81bb0cda4d54a84855d043f176c50241bb847e13f4401866d007211fc9aa815703d6117c5e4819f2cb216dca8380bb114a001c220823b0742087c1978329037651a43bf8a3d1b6236cc111842b1e4d08fe01c815717924b842db832d043f087c77640399dda3a7c5e482cb007233a42248496830b19ec2ef403985963a7c5e48185047e13f467480391bee034c2248edb05c61664242825318ce54a453e83af01f221bc247425385c6034c22483e90daa124473288eb11de1f446ac8889117e21b44b981b30e8e07e461d82e7026636d43d28149058608cc07c877f2b260e1201cd32f0fa21ef43b8867f03da3b6c732825318ce00e4a948e33090a0b3c100821d03361ed2129c3dd092223b426f844902a21b54b7580c504a63ada171c0d30892079426c8e3325b65c44315862511d61d1c4448d5903f20b8c73242cb9d3e2f2427e82cb030a08fc27e92e10b860cda129c4c1285506167768e9f047e2f242fa8ecb030a094c67484b718cd06160c28ce88beb3b2c74f8bc9047e13f430885c305970b2c2fa46119792169411f84fd137a1e5c90483370d3e54d22facedb1aaa4eec98445c3890a1b721d6c2ff21e1094e67482cb1aaa094c76d439588762f22189c5a305a508fe11f8eea85c722fc2228471058a0b8c1ca403988e20f7424888ef12e621b447588d511d223242228599020a1e1c34883ad0f4a04d418987270e4a00e4ab345af81ce00aa255c7210f1e258c38e423f9dda08fc27e8bc90b5a16bc21d97290aee3b2c67483cd111224fc25545af847e13f45e48cc72b8656dc6ee85af2e523a3a2d7c23f198e2f2427e85f51d2908fe7768bc909fa20b411f85ad0c9508fe5e4823f1d3e37dc2d78eca847f3bb427e823f024e170c2fcc64f1d95170e27e85c3047e3a7c41686112abe17e40b482ff13b118460b38d548bf32f240b382cb2db22674baf84451cb108fe19b8eed17924b8411f45f58ca6269c49f8889122a03540ac92e5139a39122a1c1210a8517ae393953b27421fd22efc4472c29170e2e18eea8b9f166476b45c5905a192a2e1ce9f179210ac1698c668b5f111c2d6864f01ae1d642e1949d0c52151c48d88f3118e16ba2e1c447127e252445f88f30b5f15f420b97108afb035c3ac82e88af71e1ca134579905a483a2bbc6530c9e335a2b5c08907be073a122c3e301121c9c122829906b30d643fd45638e461d4c3d445618ce604142aac7871611059e24282cf08ce059c02a834701e2044cb8992f680ab066c0ad80548aa31c9ca9b4521889e07fa282c91f079913f600e8eee899b1ac4a7344299576500212fc0f5085243c200ec25f0c2e007225bd529075e33f476544979db64c4c6aa440f87a226321e0c5a50a09097e1e0848704bd0f067758e9f089619441e096d905964e921e0c3c103da3a7c5e48651089620ac2158fd70956483c76d8497127e25242db867311124bbc47992e1274e33a4b878a7509220ebc1ab84cc87833bac74f8bc909fa23c449083c082cf119c0b3440188020cd21d9c0e926ad097e2078e9f1792097c19683b287db16acb62425f97920cb425b842b0ca200745e4825f07da269c29095b9127e115c44492ef101e204447a900b2e1e1ef43a38dd1018a05241fe832f0ec514863398ce70542326a166c66b26ae21aca8480e302b6044c1a3425f8ef216dc903825f1d921d7c6fa420f841e0b3226ec72707c21fea25fd1c72a3a477a17ac7471a590bb617682f5088112dea98801c885310a406b80d5193510a66f380d319ad107e33a884b1419103e41284be84bf1de412f9206850716b4763425f8eaa1d5c6f3423f8b6e087ea0b81938f2e26f4904411187ae469a00eceef18ce04441d48bc9003a0b2c6fb85512e21007611f8111003a0ea45e48df7032643d447588892c1233a20c9c67f0e76087c53e80f9022a064c477886d090e097c133c0c50601097e0998587104e0a0a0c9c4dd092104465e4823f075200740c9844b0222099c16584b704bd099e9708ce903da19649878615013a1332088cbc9075204441338a971cfd04461d4823f003a064c1d7811084cf099c47443af88de39fa088c487104e0fa42258bc9091e23ac9778889090a4b842438ce90cb2402cb8793052a8a044406281490f7a1d1c686861509865d3404e80af080e5a9c0788eaa869720141a54267a5d214846aa41118896123c477891111d6) (q (ReplayFast.packedGroup 6 0x263231acdff0eaa3802181ced3073a3b520d7c0dd0606094c5d681af0c6a19cc322864f177d19169d3868d088e25247918b388c6b0b4c5a1430382f6037418183af1bc2567c74943038606193c312c2d318a90c0eb7c83030ce6269c9d38949088e23cc60b92cb1bb50c0e1698c5e84ab046c4ec405184aa014402689d88087010c18141398fa2178206ec0dd065a04e2303cb9516d204345e345778c6a2e5209cc0dd0aee53c4312813916ee182c08f86850e722c142dc911f240a1cac5af45d5893e181a2bbc5d5027215da300c47b1c41175609c86250c022ddc2ea860b015d1756342882501ba127c3128f5b02721754a1982f91ab223741e2860b176918d65e393ab16d11756342882502720374a42946311c61b8c99785d48c0304e43128b7701ba127c3058739015e599a2eacb9517a62f1c5b48315177d174686491ad038245ea09cc60b072a1a142dc813889a7324c6df84d3201504e609c920e89a7369c06a8c9289331c1c269443f8fda4b0a14fc47b069504e606e832d02710a3e31894528273182c09c4239a3962ac48ee4139813a189406e8685093e126439c85b9072a477411c811f1bbe1a04a7893bd043a571405395812116472c09c86010c0617442ea91f900022b6c21f915684731a1406e85b90c4a1ce41ca9205093e238c88f82390c6a0a3c3928d9c851f48148ee8607051e0a7c8dd4635a23e08e483682ff240e1e743cb92088c4b0cc406e45d39daa0564736451b8a3604042e9451b9aa2041469042818a360a0414496f0850346f414091cc838b071483846119bbe04e623f868103da087409c80c10bed181e90291dd0512472a2fcd1dd21160a1c8e545f583de4e0a2efcc25020204145f945d3820638ba2e7c451089e332a2dfcccd1d5259ec805442b885648622d9c6852c7116be48f96608847165c21140ddae7a03742bbc60b0aed166e79189488aef1a145828ac8835f11bc2388b8882e720b434285b704a6483a06ec0dd02e64e3c0d745518f3647120d7c60b035d05ce06e8685105a24dc0b9453588de34ba26cc3e71b0d12fe2388e2e824719a409144b78ce614a42c48580884716b474c41dd8b2e397a06ec60b01ba108c4c281dd17522e5c5a88bab0b1e19cc346893f1112572c3068b3c83bb108c58280dd084626140ee867508e61a344a488f3163a3c445a741dd88462da430686850b72077224bc5d72b4511b6ac6935900b110ce3288653199510ae272920288471a142dc83950af10776ae281dc835f0e5434285b9035d00ce167803288333a4c72481591999100e2388b1c878b0f1420184e515d9100e8fd84f321110f168f591ef09da421a1d5c46709250bae33a95f083bb077420191dc83bb0eac0ee82ea875707741d5417382f605ca1d5c3e907ba309a175cc3707c638fa0b9c82f2c7103760b98bad01ba4b845df84670d0a4ff41058ba307ba111432782eb2d962da4239844285d7082c5d187bd0b8219b440181eb0bc61a04103864d1692149c5e383dd088a193c3398efb088624fc4a084150832106c23788d5108a0d7c45c87f70ff605343d685bf0dee25f43ef41978ce62f1a06ec60d0c1603740b992e1032e3a0c39d8bad078a2da20cbcbad16922f545df8bb5174e166c34b40dd832e01ec23380dc832f182c07c8685105205cc97085d30b821cec0cb83ab05d61f543038681280216cc037920f2406425c2758bb487572eb45ea83ab17450f165ea896d17450bae0b9817d01a20bac5b443b18b7217342b343af9d36041470d43ad800a52f2068c0e101a10e461c88c3d078a30d21cac5a90b2e3ad20bdc59702f508c6242823087230f3c1ed8e42863b16b42cb8ee286271a3cad6813681a3039c0684303808a2762178c0e10b5d05ce0b982f10e7611cc97083030c9e56cc762430388e619d4baf868b129223cc58e8e5e816b111405a868c85e31a143f481730cea4b840f58e930b46193c346893d25d2283470d9375188e4eb473893151c920f8cb68832b08110b8e73896cf1d3508061a48200837701d4578417b8b463b120b9d2e126ea05cc69d8bfd0626351a0b9d3752b8a1a04970846703d61704333873b28164f740dd81732b9a124c0bd8017086601ec32686070a6a1afc35b87e2859b02a49db806f043506ae340848525ee08740d580f085974e6c73642958b2a2d8a141c6510ce61e1c34397432659094e5df82238b122f1a0eac78718bd06ee9ee831c832700e45e4814309fa3fe404f81bb075a1eaa0a1c4fd0072208c7758143013e0e520a1c039065a13f401c8823013e2f24775814303260fdc1988eed1b6a16b439382a91cca0f848ee924523bd064e7768e33093e39fc1988db507aa096439384be8287208c22f819302860754674414384464e3c0a1422390064da41788d58832733a47768e330b5a39fc633868f128622dc0c9822303aa0fec6da422387ae02242a841938b5a319c3478943116e39fc1eb91dd0662187428f851d052a36d4119943282873bacb6c81930aee35540a1868c83ab3bb42d68e651d5a319a0ddcce901aa3b2a04fc0392a62027c79984fc813f06ec27e959500722f24411809f03aa31846d88df307d602c4a7f82231cc107565e4842b007213f45e495950cda4d5404f81bb0e7653fc0ea8c2f180e304c11fc3e1044708d41d841d5818a08b46da409f8072) (ReplayFast.packedGroup 6 0x3312122c4d30c9e1e240c985a30ce21a244a0884509be24fc44480b7048a1b641988c9306ce5c5236cc0892e420fac0a481cf171a05f43de88cd0049091632781930b4619c43448941108a137c4a188b710da1a14122833113f1091604485d319e6091466045d381aa04da269c64f0f12064c2d186710d12250442284df128622dc49f8889127a236c22d8685104a174c19886010f16134c67986d919891e2e7f696610816103440b8e888ba7174c67a83691981174eb3085d28f13193c05b8b59179248bc49f888925de57445c38bd304a22f5405b8bc916b248bc49f88892a4e2e8c5e98253128625cc1988b77139a54ea38cc1d1039e05240be809284bf2f240a1819304bd10760c587dd0bdd0b9622683df046a253c17280c5083a1c623bed30d2a111dd66af87531c751dae14e8e7c8ec70a7469747618fca0244738475d8fba34ba3a9c479149918962378e788b9f11cc6a340b78b9e02dc0bd86248af305ec2bc45cf835e02dc7494327864e2efa221c4490ca619d4239868b0886173cb174751923e4b4a3a7d2ef07391d0e2d695b6835f02dc0d78c548e5b02241e981ce8db30f5c39380890ff20a5c1cb81ce835f02dc5df817b035e0374769868f128637ac0d9832f1b4d12be529935907390d9e0a487d117190c9e6f595b91d890336257868e816f02dc06681af064e06ac1b38b492b7254645f595c918e50d9e0668c5e864f037460b41fbad424b4a066c17b05a605ec05b864f0e5a03341b381fb064e035c75387590db2181c34646d9927e24549728e9a864f0d9c5d641fb86ce03746f040cd81ba1a1407a86d9019a035ca0440cd8db2037407a872d0d0a07ec0668c9683f7200c06e80b70d0206bc242864f0c92328c756868f1bae24fc4a18941064e222443684df1bb607ec1eb89e32ce2182c6f146d981ba1b62193c1ed1d0606c411d832714e51cde3ac87358b6e4af2396c6850dff2094b1c46c781f256ba303c6731d3514f62258bbc816f14f405b8bfc8b67296462f453d8cea02dc32780dd0c0e1a3449f8c711692305c48a875901ae588c62f43fb8b4624ea0b9cd0f0ebe357205bc0b70d8e0fea05bc0dd0c9e24fc48a80b702e6344c6af80d70eb2588c6a8422f84d20b0205bc68502e6168c05b882d0b6502de0b980dd016e06ba0c1c941108a250c4b9953b0e4e0fac3a3822e816f168c3278307016e250c436893f122a060c06b94710eb2588c1978dae8307250c4368df1020609e41978d70816f168c33a894310da24fc48a893d123a4ba43278ee3164a37fc29496310206310425b80d7082e084409786ff0a8e02dc0c1817f010e1e2c4b3853c8e4718d449d87591ded05ce342817302f606bc4a1897301ba2f4c5c387592a761c861978b768e3b12049f3471b9d1224ec6ed43fb87f61a3a38cccad13b108be1178a048e27111c70046f98df239b2355c6ab19991c1620491e911620f7ca1646f9aaba23d46eb46c78cea193c3454629aa4e57446eb45a18f8e54f2035c78700d51626a8a88f48a1f168428788c52ac1143e327892111ce55aa1fdc5891aa10bf611a8c0c84470c5462f41d783ae143a0d7c2231c4a088c5df81af04460bf4328861307f63b146a384792b65184e3298cda85bf16b416f839c87f70d9c76a42fd835e088c1fd8d470d020bf41118bbf01ba3b146f5863919b50fee11184790d8e3b12111c3fb0b46088a1fdc6130df20fec38280d70c5238e43ac868f127e24549728e2c8c53193c314470587f61be4309871317250fee37c80dd0c2606bc5bc8dc71b9231ac3aa8c950d1e24fc4a192ef12e65634405953b1b821ef46b183fb0b82199c0bb860b2cd51be60d786130e0a1c6406b864f083e56bc07c810511c61be238cc70501ba380438c86fb0d1e24f448e864f083e343c2b08d088e331a3c49f8943111225ccb308c9f0eaa55443058c988e0b1c145ea871385be5572382c0dd170d1bee34082fc8df3562c6a746f79ac223d469446f18eaa1d6468846eb998a57446ed416582ca05e401546df87c6387236dc75901ae3c92309c17b0c251b665ac8a67170d19265728b5901b22e1a309c6850b6e184c08f83ad223d184e34281af0b6e03741b380f50f2e184c3248e3a8c271b6490490e70c26035c6ff46d996b22e1c46c8bd28c9338bc6598f1f1b95184e3c38ce311b237c2303c5a10b462d1a2e7c1c30c2515262c58648875b146c303422b88ca08aa005c5ab001501a6034854886fb0e545824379889e0df2061c3790759013602680c2854319cc15043a990120ea20cac707032908ee23d823a837b120c0de4535888a173a281c4730a690076404801c832703740c942ad8a060ab236ac4810f19122e223848a8da711cc54745498e0a1522368c3d714d91b3e23884731a411b1e712810d2b5106be36381ae82f705ec12941af9d8a06bc2cb82528d93194c22484428d8f06bc2d182528d2f145c48541af8d8e06bc34b46c7835e386a361c6731aa106be0d782d30d8506be0d7864f1d2506be36381af2b4a1a3449e92e927563a6a363c1af1a751b0e361864f18a91b0e62381af17fa57e40868c5e8d7b19d4ad893ac8d6f38944c58dca8d6b0e1c3a395fa8c5324ecaae875f0c525442355d5d11bc11a8e1f497408d2f0b4c612467788e25c42324c7870c9106beae281ae8c931d643d24645888e)))) (q (q (ReplayFast.packedGroup 6 0x197c40182cf0d3e1aac344832b2bde1b1c0f68a7d080e166c07c85230bf2186a363cc4717d62ff45a4847319f91aae167846910060cac6068727240a3eec2d28b3d080e2bca30dcb3717b2186c601468988d21dbc37188208ba7174c312cc25188e2facb1d8b488ba70cac39c85d318961c942da9204880f102438e84068a7f0f04a9a853e8ba716742d28b3e84030b3c24082008a7f14fc2dfc797244e07560ea8c248a7f0f04234865f26c2207416d85d705f20cac2df87470a7d16fe907859b8b1616945a1453f8b0e0f042da84e10a7e2f7c59e8c03187e195c06a953b0a5254aa29fc419092223bc4b987a9126e102492392790e4e459a29dc7271a2d10661f38c0c878f195c1e343c198da315420c8c730782305c5a4951918bd036606c80d701aa2f6a06ccb3301b22ce21e0cc5518e20f0429d815717f914ee29d8c7287830cb463987550caa14fca7b80c5184a0f045a4453f97d631ac59d8315168514ee5a48c6b17d5124e09d800c883310646368c4718aa31c4639844b2ae6265c479939b184a09842398bfd01be2d244c58c16883331545f58c7118e631ac5a4438d871a549a1f2c4192a4d0f3e31093068607143c310975085e71f744c0422b888e5a2a0fac59703e9013602680b71d9619c41798e93060608ac73c862503160f3c3648cdb08d619b42498491029259ca115c04d016e3b2c179830307ca336c115804d05e63a4c7698e5707b61edc5df43e5809a02dc76582f306063a4c329922f089224fc4a4888911e607f4a9383e50292395c6d3836788ca1f4429d43039d2619c476a8a49127e252497788f306064e6c1f28deb1c4a0cac6d342f3816e01341798e79053a3b2a179c04d1da61a1429f82f319b605ec2db868f0306369c39d83f51cae0f8c8ee42f3809a02dc29f83671a8e07b422f880308f63b2c329922f127e2224a938e5707de0d0c179936886cf3b2c1b38cdb1da62efc2d6868f127a060c9748da72d4a0cbc71243678ca648bc526893f08162224a9381fd06ce395a29fc04d1da61a145df85ad0dfd0bce6ac87d10e820e04179937a8a5b19943e745138b5a2d82287c4770fba4132258c4591c4110660a883e3111510361ed8e1c871b05444454351823208c2146c5b71f6d09561a1828c81cf11c425840118022003c073825484bf02dc04f825e85ab0224b7f42c588163fb2115c34302ee58a4a0983f104550a36977888928f1091616a871c833f0cac680404d809a0fa4026819f0b465a8a0ebc447088a375a0cfc04d0c9e02dc5e486710303166c3454085871a4da2026c0b7009a570c12281810d0a02120c0c04d016e570c12281810c9e2eb42d18689127e2454b3d8d590e8e588c74d4181809a39245d6864f016e00e4ae185a30d1224fc4448419048a3a9c4a0884509be24f448e8685105a060c1f194d32abe364c0eb87bd0dd21b447388483051a37843bb80d7089a1d0439f95af033e03e40c0428d9d3615841958e1a848b3a9c3278bad0b461a2449f92ef11123aa42df8cdf0e7639220ebc3511a75067e2d1864f0d12250c4368de128e2035c49f88890d56250442288bf15a2386c16281d705d21d1c50287bd0fee1fec3ed87d70a7d03de06b87590f520b9c07b8136830309a419440e1908a5a42042ceff27f90136026873b0109013632780b7010a027c33881810b461a244a084df01c21a14146866d0a2610341229509033e01342db81492a0e46ec0be85d90c3a176c0e691ed09c252e4905440d881a193c33885a30d1224fc45f8dd71cd634a436d8a4c881b193c2d186710d12144c206893f117e143c2968d1301ae11343ac9561065e3482296c64f0ce2168c344893f117e24f497496a5149a105c205857d0a570cbc6e5450f865e1dd2206c64f0ce2168c344893f117e36f46b88d7d1a021d6406b844d25c62932189c187039d0a3632786710b461a244a084df127e4bbc05b8685051a1be418983e3081a0fd441287790e464a2a206c6710fca024438d418197a603845c3875904a602dc042809f0ce2193c343893f122a24ec5ea934b018a0602070c0850e760382122d34b0dfd038605b8085013e09142d1864f0ce21a2c289840d01c21f9400087dd0ba50d46b58835081c3168c287934b2b92031407081190d8e541a287c09f0c9e19c434585a30a260cc4196850e881b193c338868b0b461034289c94109be24fc9778089051a060c1f581cf0e32061c6af450f9aee1d4c68044d383161cb2206c331062735f41b48dbe851b02241f58719039e061c37b42458c9e02dc042809f0ce21a2c5e9828d17aa0cc45bb83eb04890a361b4873b174509164a0934b018a211449f89150e4e1fec3de8a050e8e06069728bc6810b02dc3c482450c92168c32784d3069e10346798ce9141e328c33897270eb208b41898f27127a24fc4a18087010a24b445f891512e60b9cb1185470a8a158c3d4823d0a5614b437a889f27820a3428995e10fae06042f9440d8b46299c6fb8dff245e31ac49e893f1c02236c44487d11fda5c54205840d0292205c5c686ea89a7168c34284d319e63304651844d0eb208b428789f90c530cbc65944d38c9e292c31442458c9e1e240c985a30ce21a244a084df128621b449f8889127a236c12284d30db20cc464946d99fda102c20688170ba70cc46c344d381120fac0e7818b0ba6) (ReplayFast.packedGroup 6 0x18c4b4d41a7a0423332014c0290302069a177c597020a29044d341a785de069c39d8cf3097a33a4338804d0cd22d6467985ad0d1e250c436893d123a338c08287870a7200f42c18f27018a334c29387472cd912f65ac85ad0d1e250c436893d123a23242f180dd194606cc2d68ce3092e04143c38585007a15ec1888475097913463c38e9a834f069c6668bad1d36134429cc597020a56ba0d3c1a705df1cec5f541af802a06ba150c47f07de584cade41a7834e013200ac66b2a12005410441a78d0a20940d38cf316b233d415085ad0ce21a3c0c9893f0e9e328a0d3c47f25c2069c19a42a199e62d6467a85ad0d1e008c4a18ca310da22dc4b98331192602241f5932d0e4e589c13c42838ce6163c34340298302184414182a1009a2d240268653134e315449f80d5122a00a2150c28305422f4c3c3859505de2f4a1e9c331170d0bbe4e68f2685430a0c31c85970fa2356499787471bfe1e1c7934283850601345a4804d0ca6269c62a85af04a90a0e14186730ca607943428b4917aa2f4c5d687fd08ae0a843c3859525a6191c5c3893d127e1d1c0c9891d11b62224977900b2e1e203c06281490f7a34b4ba68b8d0a4e2ddc5d388350afe0f4c0c585e505dd0a0e2cb86390a72305c6238c7318e20cc41418c0c8a731a1432989a71282137c4a1886d127e4bbc444893d123a04142cb86390ce614e40c986c90f0e56bc2c18f27018a0bd629382f48a73194c7008dff08ae13fcb878811101e14e406281490e8e1ef46f184c11a191846308804d18bd18465e38ee30b5a1b6c772938f0c2237c236dcbc70b5a115cb038df1032619c491786472e9624fc4a187470f7a2224488900b2e1e03140a48d0d2e9a12d42608daf00163ad2364cc711d4e2f4c6ff8ef708ae402cb87880f102203140a487bd0e8e2e34ba68e8709a636f235bc5ad0c23292cae045a98b5256da2e0c7e5000238543ee8e3285a319a416844a99bee1f746ed44a59d961f7473c44978ce6338a168c7d11ab217042af9364859719c42524255809a31ca0eec2d111c906060c081dd1c05081e30c849683bb06045ca818103ba1b2416595971b96095465941dd830212a40c9846103ba32ccb778207097f013461244a99b96095465982cb21fe1adc71e42cb9c5e12a461242558ca612fa0eec461245e24fc4a488f32d721b1471e8d771c2a090412a418183022e8c16581810c2233042358207030230d40ee82d28c2311243088f31032623c4490922e859706045d181810db6252447982ca8db7060436d86e90ca239b2374c6e9090e5c9c1b080388dd3121c37586512e4e1ba401c46eb986612a472e46e9934e29443058e4a8db7121c36d81931b9a3cc447889210dd219443298cbe8dd3269c65b92dd1b9d1b6e33884710ba61b0465f46d9809a2d22364c4870af31a1425385b70af1129e3348771094d1b1e2cb8ce2888f111c651418183021aae243862b8d0a59220c0c73b0c562f542258985090e11c424788f112425c9c01c860d130a2d245e3867303011a2630680388c571cec31545eb8bd631cc77285970d4518ae238862b0d56064c33886888d57590424788f1124219da344c6c119e919de67a805919c51916342861c8c5718ac0c986710892194c23893a48c5711243298471091e4b744788921134e37c225fd2db2b7212fa308c65308924b7479888f112421842312c6530892267230dccf51c0257045ea4611934e373a2f5c44b0e25174e32989f48b7f165c347459b8cb25d1a145c2572a8d0a262128146850f0a2c143828905264282143d275050e432a145d28921520a2c931456380fe06d22a4c5e9039914eeb5c83e70a75057e1a4815f2a7d0f3e0a881cd079e0e322a2c5ff22111506229957e8a7f5bd471b43cf879e21ea255c87b0c42220a253c4652af110862c88a6a88331f942538e84842f04343c382171136509a1c3d67f04250cce1f4833282db111c1c3405188d619b4ab1805082bb05740b6802a880f1e9c114c7830f021502113c227045223821e0c65f10461a82124c24900550e1eab08f410c890d9630880a081a3034460642c982ee30d214ecd832ead09ee47492e919ca317a111d53b12f2253a065c0cb18d903661a1838681970f0406c80ca81bf1e5c89240d998e2036419680de81b331c406c80df904616fa06cc8030cbe117c41195010bfe02b437487770e7e1d0406f80f501b22d046088be101a60cbc3998b3118090366401865f08be208ca8085ff015a1ba43bb873f0e82036406fd4f70b7e07ac23e84a11d46595c13d832881970f040658c71188e315460b80df04460c2c5ee867711de25cc2a48be28447037c3ac934b018a18ac61240df988e037c62a85c3060e305c5fe8b490eb2111c79d84730b4a035c47588ef261222fc48a886d12e615f42a28133026e1ea4a9d87a5059203fc25540df98aa305c1858bea81b303641b240d1811a312a065cc7118aa032c1e08c470c4a11a46128b490b4a088c5fe8373187a4b7c1e880c5058e03e4a2e80d1053a027a065cc7118aa0f041958407188e07ac06f865f060e11a416d880313d62ff45a48c0d08325ae439381e708e6169447488eb11de23b49748973108a3394a9d87a70ac617ac3a586fd0f1e25944b585090ffe1f643d78c3d262a30d42228421107603ec06582c6880f0f0429f85d308d2)) (q (ReplayFast.packedGroup 6 0x11c49cd85d318f9018e026857b08661d4cb938d3918ea34dc49f894308ae2224977891103fa07fc408880f029203143a387bd2e9a343467c84b5098234c42d3808f0e5213ea006c10d0ce209f4010862b0e760e7403184712c82123c47488eb25d22224977826303ce58749d582130216063c28489e517ce0034637450988e2590424788eb111231743fe86512e8e128c19c8bda84c7098c5fc406397be2fc462189d7188a10cc0838062873b1cec1ce86510ca60e6c2198ca108f259fc80a439d8ea65c9c49f894925de23ccac88d371a0a0e7469c44d3829211e433885e30ea6061c310895b209a0f0c3ea924d2d924e72086c10d097f13f40a1893684170ce4109410d841609f40108685023e182c1be85b9223e04340808bc6895f357c689806b1aa112b66af8c7f16d2581c68944939aa21e1c6af447596ce124c688420b8042082c23a449398fa56e46a7447581ba344c5b486c315ae56dc63f420b84161a14412811f0c160df42dc83ad228d108622b86752b5258bc345891f0671107e2d1841e873719443298c7c8683013463142f7809a2fd216fc68d293a144a131cbd717da24a45fd41078b5a107a031c65308f219d4b1795a90d16018c083893f25de24a413142a1a7561654ad8429595ae0a545b2427d804e380a0d3c5ad05bd009e01080270542069c690827d02e254c40c986512e4e24f49748c691286244449f92ef11120ff422c82f708ae4efc0ff9545260a0cc41a180c50e8e1ef46b98e11171231ac70486191a1a381c005c4b500150bde0c986512e4e24f49748c69127e4bbc5a68ca52a5a1ef4407840b2b6632a213ec021004e0a840d38d210cea0ff422c8651037e54c413e8dc7192a296c5bc84570b5a1a3449e893f25d222249df83431b8611dc34d8339042909f613e86510d1656ec49f874f172109f665780231699069e0108d21034e0a84225867508e609f497492cd042a19440f387fd004e06fc345893f1112128c19c90211965069e01080270542348433a88090ca21a2c49e893f25d222249779021194e4c143de81a708c254b417b433980c6124c0fe42f7832631a406e8ca5171e0ed470242ef83260cda150c0270042348471e95970cea32cc329868b127a4ba4150819318d20aa470a4027804e380a16fc1910d35009e0108027097e0e6c177845905be064c33882f706722cec6108bdd184616b4917974b127a24fc3de92e9111231a4b878c1902922a7a19cc2f705de0e6c16f80dd032611640c3833906860fbc198834114a614bc5c94341927e250426f8341277e2d3416a8c8286832e4c16a8d7486730c0c0c38671171207d470542f785de0e6c16f80dd17de134c5ae42df88b20b7c33a8339068219445299751127e0bdc1a183ef277e10845a6434186822e4a1cdc2ef2dde0b7c33a8b951b9638ec0118e3c86732cec6108c0f0046308a181c18706050bde7098dc3095e384216fcd1f16ba347416f8d0285df348439d938f054319d41774247875a56a20f4c2f70aa1069e5c58dc51c32582465341818ca212b2013c33701ba1a1419c827f048218ac4178645238a138404a91f7098214440268c1b241e168c59d40218302009c0f48e031c3611fca7883fd00420cc40d3402188fe560c342882529e2200c0108334834f0e6c2e040218b8211641a193692b7e0a841238021034d07a60138e0303d2009c23a4421884232c223ac4bf184a11d428492e1172a134e297894109be24fc0c98459271e0cc465984d306860fbc9df8e3c89a738542698d768a132e5423a873b0a1214be34785ad195e48bc7184509927e222465995c11b9511d65ca80dd08ea38ec35b8dca88eb116400a8cb2884332bc16f8c94868338e46e486b719610bbe6598b952b76372a0f4c0270302386a014c6b917ed009e01380291745025e32986710b5a1a344a189730f0a21b449e891d124204143c385550f320bbc99687a70f4a160c21080c7019e048404b85430d9a18b4297885112ba14243b287bf0fae0d040f440298a72009c0c08e49066200a40c98cc11cd635f432985ad0e4e5c9c4a189730f4e1e1c72f402980524dd429c44118ca611d2014c0270a722e8c2bf81930ce203743428e6b186a16b4026868f127a247420887710052397a208cc350d1e24fc444804d198219c43428e6d2e96077cb878411201515fe61a857ba5c2013229cc0270a722e8c7358dd70d6e330229cc0271746009c2bd934b1cbe031429c457b804e15ec5bd8ba1173e01ac5cd457b804e39ac6eb82df1cd915866ef975687ff5c14a8342f987fe0be223ac5ad133110b62cb81050b05069e05f802a8053041429c8787085a160a013c02903021a140d3802708fe53c4ac1814308ea20945e98bc70ce2194c2ca87870d0e250c4b989cd0f4912f63ee8ba688eb11fcac183fd0d0a209417c868508fe560ca788143104a19c432987972e4e56ec49e89431bfe37c4574891d10da25cc08287870ac21e6421087a50b0648246f580c51bc61d1c293851126a1095e33895bb0951009e342882d1d4e3a6c3cb8026834f069c23f94f107fa560c0a18671097a2d642bd8cf30662328c6718597020a1e1c18888cf04ad0c46490891925ce1a1a12bd427062211d412b9451198915ee1fe94f108fe0e6c13a8c930fca33141ea82591b290be63e88d5905f25b5a25ec47f2616) (q (ReplayFast.packedGroup 6 0x50c110893d04731a3c006861906f9088600682a925d231a46ed41b98c6a37aa0d1d597001905961a193b082bb19d4345893f03ce1ff422b84a30841051e2cb810305d5048e1a181a50186057208dc6750d85030e0f88244808f00348108485001a030c1a181a10d660fcc0d2941f04e2068c98195bf0c7604540ae81e3028e0d1c02394650709030e0618485001a068c0098038818700341fe839f001a1214ac186850186565c41240c3801a53c424295830286004e3f280010fba331412b8ba6801b00441a7800d00261a140618123065a1fa498a8add0519030e009834f001a1a1408d87e902464c547ea80130d0a030a091c01303260044077411b80260d3c196800c81874e3c4174011809a004c230834f001a0b3c0088685023620941968123032603743f480c31faa1c72091c685069e00340088013009a046c412832d08c20b3c0c986710fd23f5438e8d3b1ac2140c360411b865a129a04ac93f111231fc5b495a71a2500c623b8c3c805716b42d38bb28027004c015804d002200c43388add02c900c602680b705ee313c1a08c1318ca19d450f402b8c56004c1a7800d065e00ac1a183ef0a5900ae12f804d01dd004e00989370e7600441a7800d060e00ac32284e1098247dc08d848109620cec13f8269012a475c8e282b1056600c208dc4fd018612b423a410ba7b24402061c1b71e2a03ba015c60b0271004e34288251ab2004c22c842f0fa20d3c006832f08fa3e34008849f068a14b421a8437068608840a181b701de187408580c302f20044b6c834f001a0cbc342868302362494299802b024628f42918280821706e41c29135114253f428e810a84431a1441287d1069e0034009832f0c1616e41be87392ca5046e08d868f127a4ba41108d010a96061c33a869b1afe040c108412388fa1164190831704e6048a110cb3716d64eb45ad4123ac9e1d1409141e9863a07160b08bd2837344e42ec83848357293c49f4165809a305c0268c551276095209cc6850b720df4907411ba7a21dcc5ba410b91f2042c0e181c4821746443f9918c81df178c3f294050001029e8b181c7212d00ee03980a68027592441440118d0a004408d873b0a6e0d3c006801306320c7c1928117022a004408585e3090a07b418386850c3a138426080ef1fae47dc91391d70e0200ec16d93110f3600248e2403b869e0cec13f8095238a596c15882af018643c484b91e922c600ec0e392d881df042c2f186850c3a1304331834f001a004c18c8117022a004424281ed08b23f5c250816504420d8c74585e0806b46b494381c322f5004e009804d00221a1456e963880271cec008810b0bc60d3c0068307002609fc32284e1098247dc04a91c505360acc15891d70063486484b88a9115615ba009c34f001a121410c8013068600441a7800d090a07b47eb9315299e11641f78cea8027042c2f19555002614dc008820d069e003418394bf0c8a425c27084c123ee00d425c88f710c600c407782db03d100c6895909700b643c401894a2823705ecb1c40118d0a20b4008834f065e0032008c6851f1a042c2f1834f001a12140dc8115022e0c6409c8463023614c49b48013012620bc008833a827306e41a7800d063e04e434285b7009a2b7407c882d093e0cb40d585d504720adc2fc41b98272013408585e3069e0034342882d104a116424f832d2a0e05ec2db873b1ab214b41a280f50a8a0d0c151967720da175459b41398d0a20b43428f8d069e003424281ed08b2098c0dc8115022e0c642a9821d0c7618c44128179098604e20d5c1ab17b1098e3428f8d0216178c1a7800d090a07b40dc8115022e0c64110c4590aa608ec00941b9869e0034197849f2a0e0d3c006832d0d0a06e41a1852d104906e61a7800d065a11641a2873b0216178c34281b92d6e0884b84863d275e1872110c10b0bc60d3c006832d08b20d140dc807d0e765adc0099677090a1a142c397090c7a2094696852d0e8e55dc21a8a3d06521dfc7938dbc8217042c05b84be821712fc342810b0442182c1be85fa84431a1430585b882cb116424281ed06de1282085c1ed0d020d3c006810b11c6045408b880302ca0b42091c1230eda02620d5cc0b166e10445ff410b80720d3c00680b7021618ac0d595c501ba198c0bc84c30c164d943de82210ca2098c4ca89210d161a3c1ca819684c74c1453a8ccc84433a247548bd508de17aa109c16117a633cc6ff95b91dc505862d68595178d042e24281612b5603c4b9c8220801b0034086827d00422ff408592e92d4a2d220fec5df1669063e634819125d224f4b9386210a1d042e49e8adf0d1d018e22c8600801b0434006827d004211642f1806308f2061c3a98621209a1f54085847b06860fbc2698025003e1dec03e81b503de0dfc0c0c00505da0a6cb61410b80c61cec3a9865306063312031c04d08b21a14031847b07de042c9c796f28217018c1f7847b009a11642f186852de60fbc1a1847b0cc611644018d590fa250f43b38b8d07020e3c2ee829b14e6507400c961305b2275411d40638bc606dc697818b07ae465424f9186801b043413e8021001a18ac031810b0e76063c23886710302174c5f4418f88e219c43608bfa8217310c5f88c45050a30fa040c5272a95018e031857b02161d4c221865119e20204670410b8ce20e6cb93894911e6) (ReplayFast.packedGroup 6 0xd241a840c98da21fc420e87bd029216f202ec44d0b5a1a3c4a1886d127e235449e92e907c619d408195b30536263c10884150382021c02e80c902fe0d6c1af851705c208a479342d9865e1012168c1930025077632881dc85831e1c3cc81ab0f4a031429387470c66193215bcd2d05671e1c20942af811659c439289e10a150a8eb5285ad2b610576328815c8537165c0818134852b3b142e78a591a8d0a3eb678ce51ce10a36ae284fc851309c467442739d1251d46df426d8cce4cda12fc103049f04cc83c8210849b4b5c29042319de20cd2102d43129fe0812100c7dd1ce101ee9bb91a300f608620fac36918e5029622280a483df111423880a483c3097c47541dd8ce21b5a0d7c32d0025048e1f98122835719cc216415588ba06ba086c00505d9005622e801481cb07bc100403383da00ca008c1bf002102561a7810c810303940ee4027869e009a026c1bf0099015e33881f4805732cc3c38ce28047168cada966080270254a9880230026015c33a81548027008c00986191bc5004e01180130c1a37da009c02b0cc6004c0118dff15fe138434285b9245e250c488893f111224f448e8653008e344c5c38dd71be2148408184c90e4a03143c9808109ed015e01182308057008c04a95311945008e30c802b00460a2433a8bb50e8656e4759402b8512008c023802b0cea16a43298ba310864c9a015c2890cea008c2d4802b00460a2432986750d1624f497480570b520254009832f0aed015e332809508be0a2433a80230b52011cab28ba30e720a240118453049a06aa015c2890046194c33a8bd100561a3449f8889012a54c430d4023812a54c4669809500460a24a988cf32a62169c347893d25d22d64506862880470a2433a80952a62078402b8ccf00462d4a0f0c0952a62004c023805703c232246678cd108be199439c956504d9015e04a9531008e1a1402b824f0e7209345a58c910b5a1c94139424f812a54c40238685197a32142d387290e7209ca126c2350e5646f202bd43129fe5094126824f2266015c00786ad0ab106ae329867503561a2c4a088450c8646f41a9835885130254a9880130512025400986c32a620882144cc7b16ca56e46a642738b724812136c727046a490492b419b8b4656d20aacca303360552131c4931a4108be1978c9283c332d47278b991a4619d43a141d78e1e0dd20d5c67503561a2a052c67113e502560eb8de103ae3a9c00981d72b4a025413681e0812b07840eb809508461a3a04ac1d71d4e0784131801303ae569404a8685105a557c3a3804700a216b44a189730f521c7c49e92e92d52386ca9d87251b263a3405282e307f208ba136c0231d51098e00981d71a7507865d681d78026078413182731a2611cc02381d7091e09b4474427384c60784009893d129223cc68992e908e633940f08047163a373a0f0c1e104e6098a136d2e919ca09b2139cf3b11d24ba467288f1124209b635d8ee284c707840238263038a1a3a131c94911e611cc58e8ba283c3004c14a879103c109562578d20833b193c20f415f833a057a09cc5a30271025600980952b4a33346f082551d321d0c5d54255ab722eb204ac01304aa025413183b5178d098e1da8a9917a502563298013052a1b0c04a868c84ab31fc6518b591e7623a49748ce519c508c60098d1283c3004c0238d2883731b3c58e405780ae53ec1e2415b898608c2009c1b92a62056c00981b929e210ea0dcc0130d11056e0098bc906c22d64a788bad008e2e8c5e383dd02b62f4a0cdcb870b4637aa0b7c889127e5c9a0aac653008e2e1c6f58dd702730784346409986d22f52009c6710026026409c95312ab605bc0aa8ed307f63bda0b7c68510561de40dc922082ab16b4a9886852ab620ac3bc87370b5a5d8c76a41398132004caad8ae12a621a14415877904a61cd204cc01301ea1a142db817b0272026487380d5064d0266009817b0ce2328c6798ce319b6193c32480988273004c4c2817b0ce22efc5e38bd3170e015404cc5290eb20dc42a340558c922efa009c0132a62015419b401384aa11fc2f181ed008e1a1400981a1260656fc1fb863d0c7e04e419a80211bbe508c696902502de51f422f876d0ece4274220834b0132205413683bd0f720b0405285b906fa05520b7c3f7104a13340cd84250776527c1db413987ee0cbc99d8139084a33aa09cd3030c7606840af95bf0cc60d1c139816f0986098c17d85e08027004c338813884ab1a14416825484c7130c7f8828e83f7098c67a40138bc60e2c009419b880212820adc65303f501564358055033613540894055890a0d1c10e815b00aa18ec14442858d8e2d62139c3f7063e0ef2138c7dd1989098e1e582f280d73aa474d8ea700d63782122c64f0c2508865b4874318fd011e122834f008e0434010827104420e6c1314271869e011c0108221001a0aa408685e30ec50916810800c84731b1c3474139848a376a023c047090e003430c82390d0a20bc09c42398d56011e1108047047209c439d8c7484e3003411080472a6231fa131c0952e4d08e632981f30442011c04a823884bf222497487fd03ce0854113833884af0014381422184421a14412800d04ab186409c4221801a0884a98862a844308e4110800d0c1a24dc0a182a90cea24f49748c69048b3a1c5d3874319890886006860d126e))))) (q (q (q (ReplayFast.packedGroup 6 0x18600a82c1184900f6a788154802b002c010808101ce202404a801506d213f401e95cb0c16222449f8a5100b23ad201ec8090cee338c4a1810510da00f43058cd2802b002c01080e70102013400a80950016008407384510ca220240408077032601ac03083b91dc501de04a831d0102039c005802108a21944404804d0d0a19c4b938077127a3a6c1d78ea700d6247474b864701da0bd204ac00b0042039c04080950ca2065c9fb8b58816b1d44ae54095801600840738081009a025400ac0150169039e00580810226039c0ae802102de33d40b8cef70b5a3ab20b7c00b0102044c073815d0042200c18e816f0d1e0c7402681ed127a24fc48e88892b9633cc24b8ce319d2041434082b3272505be18e804d0d0a19c41a68cf319c61a3c0828787127a56bc793891d018a1d1c15b415d809a005404f86632a12052422e940b26ae03a4062831d0d1e250c4a0886d09be1e6477185ad0fe256bc73e80f92b79039e0898081001600840b782ef02260204005802101ce3aa40ae8ef681cf0204005802102e20f6c07387b711e23b8c49085be82e302044018671009a002c0f686851d4e108c74d83af09a21a3cad78f27062224f44a180c50e8e25dc48e886d1a5a18f40d5416f85de0d346668cf302bb0f6c3db41138102044c005802116b22614ae58bd3111224fc9698bc682270254040804d001600845ea8bc717a61e5c0e287870c9603fe1f180fb893e478a04ac081001600845d68471088a0714351408181f6020400580210ca220241a781f5004e319c4ca860b1242025207dc00b004202041758012812f03ec5d6409598960a0c62f4081812a03fc0408beb012e041e60b8b492b72317a04bc2db012a03fc0408c7117d627ac5a48193012e317a040c0130102064c005802103de194c14287908103004c342815d08b60cc408380810e9a36fc005802104ea3a24139825915090206005847f1026004c0c980210d0a1dc40408d2d018a03ac089950701f205c4329816f0a4105c614295ae820f004c0c98985038a5c9cba1810682bb004c34297291d5103fe04a800b0042091409c8013032607bc0058021012a03fc09cc245016e2fac62a8b49059604e207fc2450016008400981930ce205ec346894312e6041c07d800b00260cc40bd824500421a1407f87970b6e0fdc90491dd07c236f43c38dae820f004c5d68bc706622ddc34e8bd281ff002c0098193016e00843f29727000224fc1388889089e3fb425240fb999a59ec74986530336148204ac00b004202543288451058203ec07f86511692018462f40ff988e4d5c5a48c5f018a269cad6879881f702540058021016e02d61b4809e812b0b046398b4918be04142cb8b4926960314ad7407788e202d2030c67308e2018202bcb6917fa34a4ae5834d1112355449f860b14a234fa013cc732b1a30d2005c0271abe002c0c980271a2601dc02b82551ac101de08d822080af009c005819300ae344c04a85ad00a2047c1d6879704c656bc89b82e11e4d002e33880fb00ae16b401380771a52011c0068171271e5bbc6b0839b18fe077c3468747127e250c44492ef1222402c98280c50f7a5d3430c8d0d1a02002c69f4077804e348407d80570b5a01dc5fe80ff0b5a1a3c4a1897310da24f448e834d18fe07ac2f1868510061a0c0d58d5080ef009c02b85ad00ee03fe0ee8d6080ef009c07d820718fe194c02b85ad0ce21a3400980771a762504422932f0f7a13741988d0081f702dcb6c804d00ae009c6a38d2117fa03eca4e8943129225cc47980ff1ac231ac9cd8c7f2a6234ea07fc0130b5a0be46ac8d411a0103ee0268d291a8e2ff4327949d00ee24fc69d88892a62056463f40778d9e092202bcb69004f015c013807701f62834974893d14a2003430c8ebc81f72f4c03bc057004e0254151800d004e11e404a8011008e0d3c33a807717aa03ecb77815d16b103ee5df8bbd08ae112c5ac9531175901de006804705524e3c5d38bbf04a6064403b40878d0a171202bc10704fa091c71d8a890312041c12380571c7a09f471d85ad03b9015e083819d048e38ec2d68a8904fa19d40dc86210ca632cc1038c25030e1a3c49e894312824ba4496891109be21141f180572ba617bc2f682af0626073407f80fb0fb6133c043814d0d2d06e60ce8107048e38ec2d6827d0cea1a14346893d127e2524974888911e60eb4ae98c25002606e43b8932f03fe32ca0c4c1930026372c612805d1c5d041e1238479020e56cc7714107848e283444c8847020219d408381890b5a188c32989fb018a3a5c671934b1dc9091e5ca8bd305422f1a0cec247033a09f402686751c4a38ec612949d127e252444488f302b206e46594249888a26720dcc27d037254c470d419d833a09240c48ed28493283444c886d020206740268ed51da6315408385ad0026194c099846905da336a123cb950db2092412395311309091e23c824684932eb45df864f172a02dc5e4972712922e8c4798402834b5c9c35d8984818711841f980c302460d0c38181a504910bb6062826c8103020405c8e7a85834dd40094207a5c2004a064c4c1019106ae33286850f321e1c16080c5035613044ec8527076102de05b80dd002507fe22781ff018a081a175c36903250b8e0f386710206051c02b8529096e106c2f388b884531374393840682ff) (ReplayFast.packedGroup 6 0x34ec28282de804f0054009804700160cb40108bd500470ed475440218016004c023832d0af10056009800d05a2011c008800b19ea31fc00a818f1989005640180e50185004e0108013002a2e8c7358e49077230d2009c2d10ce2004c32880150022002c3428ba3198239ac72480230b5a077c1da86251cae1a343a38d2908de24fc721888925de057c0d0970f20164c140a480c50f7a34b4686863d02b5004e00980218042194c00a800b174639ac2d680cd065a375a009c021002a004c3298ba31cd639b461a85ad009a0334b958dd68027008400a801305a248bc49f8889174639b472483cd2e56395a010c011002a330200ec32d182d005600a801d0042004c005832d004e0b44917894911e60da4754837b1d11009e168801103f6331200ec015003a0086010802700b6064c1b58b4918b2305a013cc7302e22f52010c015002233d40088497074500760108015003a00f402c805b032613f401395c5076a015a02dc34d03e901665a48bad00ee0d34146403d802a00f416883691d5205ac77b403d81320b4200ec0110a6a33d46668651007a57141b4801c802b004402d801500b201840088193069a48bca028139187a250499783cb01c10166005801305a219c4917893f12922224479832d00225cac04b837b1cf20f345d3401580b6004402e8059002a018608382131d5901663298061004e01ac01c95c500ee0ed402c40779692110c5b4406b8ce20d345a495bb182d01860088193069a5cac09c405d8016016c009832d00260b44917893f11122524479867100225cac04b805d02b205ac769405d80220b4433880970026002c19584b316ed016e02e801100b62fac5ac8ccd0d8e0b4a02ec01100b62fac5ac800b19e60a143478943065a328c0d9822e80b700445ac805b002208e202dc05b00262524479801100165ae41958c9280b7002c0098011065a333202ccbfd1a260f6c38a403da85e31fa013c011199a2eb46f086072b7500860098015865a002a008c021002a00445d18e6b0b5a0b4c0108015002201340058ba31c9239ac2d69357018a08b41978d7c8043005401081e905a5008600a81bf0042009c1b483a9007a194408d826a804f00845d6846d1d3500860138059063a008402d8e89002a00440df800b0d0a2094347893d25d229fc6b082d92e2d016e005801500b6027c01e805d00c2357a02ec01500ba1af4743405d8d1e002c00a804d00d624f49748a7f156a376c02e8e7c80b7178c3f2805b01223a1a02dc00b065e00543478941108a137c4a18911127a24b4338804d0cd60f8c0c182af1b0e03246ce402180423bdc00a868f1286013400592e11c0206cc1978dbe8043008404f803d002a002c02d8d5f0d1e250c436832f1b7a022414d8ee280b7008404f803d002a002c02d806180c21a3a02dc01500160134035868f03060cbc6b88a5500ba36ba010c0150d1e250426f804d0016016c0108d5f030e15ac1978dbc80b70054347800b009a016c010806183060cbc680405b802a1a3c4a084df127a4ba40c393b90ad601dc6d74059804e3aa475385ad002a021c0264027838a009c00a8bad174e0f2402c8bc9007a1af45b44059802a0134335818b0d1e250426f877c804f009c5d68bd517a6064c5c3801500161a3c49f8941117e2354422832f16ee02041724027804e0054026800b175a00845b44027975a2f4c00a800b13861a3c49e92e92ba6061c4a0884509be250c4b983e3039a0c4c5e38153029a016c084851704521c82010c45d092900560108015004e00540108c710b5a0254030802100b22ff40058c4726ae5724aca803d01c6027c077811902c60d1a030c021001a30d405b809f014a01840fa40a58042315400a85a3012b00343c88c3480c319b40108c550c9e005405b82cb0b461a3449f8915188e4d54aca8c5f018a31c46cc8747043d0166010801500c2009e0068c73004e2654490805918bd0186030866b004200542358095188e082423980c50b65025600a802118e216b40068c350d1e250c4a0807712e62114606953b01030aac26e4077865e002a035c32d024d01860108015016e027c62a864f0cea168c346893d127e247432782e318bd0086010800b0026059c03092e11a8d018601082d10ce2002c0098167002a193c2d1868d127e4bbc0d78d3b00c2358478d8d5e80c30084005801302ce0b443278671002a168c34681af1a76252447981a3092234a41ec819e8043081c00a80210c9e004c233800b2a6209b474980c50026059c14a4021804211cc168867100c201ac03b81912c5d01de7448e790a7a3a1a035c061004211cc005801308ce07ac035807702d24c541f9825680ef39ac72b82611cd901ae23980a505a10186010975f08e60b4433895971cbe092477140218042079c16880130016051c2cb8103134e106cb34893d00c214a41968e9280c32474338862f0bce080a010c01300160cb474d401585822d22005c06b00c200540058021196638bc71d8653016901ae030806b001600f400a8e2f172a165c347894310da013422e940b0cd64d5407480c50b824444ade406180c20b4400a8c2480c30054612800b00d611fc03080130ce2005400580210d0a38ec6598b9502c2194c346893f111214840ac80c51c4a204c69687470ee2077c71e406b802a386c00a800b00422e5471785970f21)) (q (ReplayFast.packedGroup 6 0x127c24d8f5501b6066c0a68043005a024cab686ed2aee10f4007831906360b5c0338144812705ac0a691390466206c084809302e61cec0ad409382d6053446b818280871d1c0214007865a077cab695170226036c24e80072a9e33b40d24007865a077c89994fb2ada05640a9811301b60cb40ef94312ada1274a7f91330126001ca7d81592a2e051c0b0802f02ae05520acd08f23c20a4c9084007aada3efc89994ff29f600140b1819f050e078cb8d8317000d051e4049469226653ecab6823302de0a1c0a3815882df55b47df9469226653fc002971b062e001cb0381e302dd044e19681df2a2e55b4089804382d6066c02187570212117c017411383be060c0a6832d2a2e44cca7f94fb2ada0014143971b062e044c945918106ae4b22089cfbf093a024c00381e3022505ce3ab95451326230c4b982e7291a03140cb85690b0e54ea0abc5a50a6e1d6406b8982828f034c17388bf118625bc4c9892902c22c640a3414588fa133408c8427065208eca3b413fa636551209ec13725aa07e209cd151210a097466440ff81e20cbc01140f1865e018407f80f11a4103fe19781391c79018609c832f1c7a04f407f832f027e08345ca851b1c5e38942cc80d702664c2443484170816018209fc32f172a0cbca80882308be04f407f813f196653dc2ae8ef1078219f42e0413faa021d1c22980d31c5e4c244c784171fa504f6198852a81e3197c40180f082730cbc1988dcb01fe0cbc5ca87570272264c4b983ed1c5e16643d28615137504e6494830f19661cec701411b8d7e04f414f41198d5a5cba07fc32f1c7503c61b2957481db1bc468387571a8902ee0b98d4280872b84a8080208077010c01d40118df60042049c49f03d10046008813880f3127c00bc0db0041004622e80bb25c2005c118815701020044a83847f043a005c00581710c624d5405c811d00f229cc3cb80ff00b5005e008950708fe087431893550172024c02580f10632005a05dc0112a0e11fc10e863126aa02e4049804b08ba595c05d80f1059e005a05dc15708fe08742db845d2a0e18c4b2b93550f2e002c076819b032e046c2c59208802302040ab845d035206b41d9813f01764e7c19780108177117423f81ad03d604fcb84863f0c624d54a84804b023202ec00381a905e20ecc0ab81450bfe4de419480118022004a0a2c1a9035a0ecc0ab813f2e1218c49aa82f12a12051410f81a4828b06b409f81a90766055c84785b72246481c0948144827f06b409f41e9a3c2423c0e3915a828b066c0cb858b023504e60ab81ae802f11fc22e81eb02725c2410e8145002e110431b9508827311fc22e86310c7e17d4a8440ed81da041c2db832d0f2e002c9044107a82e04e42c6810683cf035432b85a50499078602c817a83bf016401041dd841e23820e2c4492d15002e00587c88373002c29f41b380165b7a065c00b019506be0058418821f002c08741ab801637e206dc00b01b5069e0058800834b002c6fd41a38016092a0cfc00b182906760058d1a8337002c5e5419780162ee20c9c00b1c81063e0058eea8313002c6e9418380162e720bdc00b186105c60058c6c82df002c5f2416b80162e020b4c00b1811059e0058d7a82c7002c6b64161801636e20afc00b193905760058cba82b7002c5ab41598016323a0aac00b1b45054e0058db6829b002c5b9414780163b7a09cc00b1db9046e0058bc08227002c5a2410980162f32083c00b1d9903be0058d4a81cf002c77940e380163b42070c1150231029e05391e881bb425c066c1c122c5032608c932881874eac3c38e5b113102f633f94392b9a063205bc0c10b9902d60058cee816311cc32c8449278a1b4c0f088e8814b02f4079409980163aea04bc67f2dd9020630b8080812b002c77a4091801636ea043c00b1ab50206a98805c80ef1d7c06b848b2ab901ae0058dfc80c322fc2be405d80162bac010405b801639a202cc00b0161015e0058e84809b4b8419b404780162baa01ec00b02060404714402780163a82011c00b1c6d00860058bce802b3b8c5e385ab1d69004e0058ee08023002c3cb85b71de62f3ca0c8e36801b3a94005c013001a0b443388011007a00840088013008e0034005803d004e194416780dd002a121401182d10ce23a1c2d6868d129223cc19584d90921009e0098047001a002c16780dd002a121401182d10ce22e9c010c46f0d810046013803d0892194c009800d05a219c4008846f00422f544ce8ef6802300f40138013008e003400582cf01ba0054242802305a20cb400886851d122e9c74384a7034a141473c403d8026011c006800b065a0b3c06e8015090a008c3b082d0804f004c023800d00160b3c06e8015090a008c1688671065a00443428cf5199a331414284a7048a2a74346402388c24da40d083f30d663dc4b3e4015804600544048013008e0034005832d0d0a0b44338882b1faa3f5c98a802716d2357c69d85030c49009e0098047001a002c1968685002a20244158fd51fae4c54011865105a2009c28183b5174e27b4634402780260034168804700160cb45d68ea7034e39c2011c0150ca2004c0058047065a00445ac8c7f199a5d7c67140158026011c005832d0d0a009c25380150026011c005832d17aa008c6b04027802a194c009800d05a219c4023800b065a009c6a38b691abe) (q (ReplayFast.packedGroup 6 0x4a48904051828600e4ac284fc8063022c01e400f98e2003c5a4859918bd003e028838b00222ff401880cb25c2305c5a4866108ba54840f580ab1006540441180ad2ad2555c7ee8c7118be027c0db81030322085c8898c250646003a055c0cb25c2305c63980ab181a31c43ab94f708aa00441978bfd018a3094ab088bd11920e0c62f40ab81964b8460b94f700a20314a908149014230d4460875718e102860bb952080a3032c970952118e2317c5a48c1700a231cc4268c25065e303446b82c880a330f423d8c7118be032c5a4859925c2305c22e882304de0144ab48ef1186a0bf48dd409981da02ea038c0712cee511c0da40978e4a00f204ac59d0079024601e842b23ed023e264803c80ff12f45e4400d8022003203ec08f007901e62928109007901de2f986270be100f604c8609007900ee06a88ca8047123c47487fd03ca089c32c8e7711d6222497489270076008a02dc3f10611015e2d283c6807b00f4625807719a6015c74683e900fa3afc03c836b1b3a39445da86590e2a378c120846100fe05240a38e7500b6074c07e85fd0f7a1d1c062964c80ff1964224814d0656387a03eceb7007a312c03b8cd300ae3a341f4807d00fe39445da930f09221594311861f0cae23a447680d31d5e247426f88451bc60744997812502561ef475a85810a921fda03fc07d08920fa45da849111d635644448a9503f23abc069936680fb200c0e28d3f08920fa40a88e5108ca35643a38bb5092223a4475892d111222fc1e68eaf0ee2378c06995a705d2187c31082c3083a4da473a405780ee334c75b803d1896026402b8e5102a2113c1f1807d1a7e061ca3586df1556105443e8ebf11aa1d6c056407d807a312c02b8e5107c601dc669815101320284bad80ef1d7d015e5da807719a600f4625809908b201f469f80a12eb6015c75f817d06860fbc9df8ebd10fa581c16a8de30662367203ecbb500ee334c75b803d1896061c03e8d9d05aa21ec97493b91d6901f603f832f1c3e5a9444a888900fa24dc75f407dac1201f203fc09910463af475f960700fb0cc46f1403d80fa01dc6698057176a0264ac38ebf2a5234fc75e96071bc60cc41968d9d0e7200f470f407d976a3adc04c807719a6015ca948d3f0cf23a3422492ed02063ad203bc057013219841c580771d1a0044a84845d010201fc75f807d10463bc203fc0990cc254240088d3f29ee03141c58eb7176a01f41988de301e23af422a96a50eae5b6cab0407d976a3adc6258d3f030e05246ce80af07d6022416a946b20ea21ec23c941d00fe01f4974908921064ee40ca40779d6e024475f809501320fa44938d3f0cfe120c1b9821d277a119c0d48de3176a01dc75780e9285205d42e580bc81233adc04c846b06e634fc0408091189502560408c4a81235ac419940799d6e3afc04c83e704fe121c03c8d3f00ae54a404883730cc214042338e51040a10249a28de28123015c75f8cd30cb20f9c75b80791a7e07b404c809d2a52312c1b58e51012211c470f9315176a1c546f1409187ce3afc75b80791a7e0264a948c4b0896123447684df01220b545da40918132120c04b4079889611cc78b8679189602046698e81016101be204934480cf19fc0f6865f10065d6c050950110461a840ab854f00f1016e2378e7480b30c1c0034057856a3adc3ee8e74807b0404393811f2241004e0108013065a047c013c03d0016037a009c01304fe0084196802726060684adf86310c7a1e5c0058ddf00ae01bc1ff80ab0a3e14649048567020d015e8488619011a0262013c32d002609fc13a827f00161e5c0d991d080270cc4048400d80ae0084023800d004211fc05a801302ce05c41b58095004e1a04b7683cb02a2113c0a981cd01c621f444488d503f20de406987bd265e01aa013c3cb031e009c0c58066802753c40d7400d816a021c02b81690042004c0d389cb042a4ba447486c5000e0032009c05900b60e640c780130c16026407385ab018505a60108103002503be0be8aaa807b00f40ce810501dd059e02c805a82c703044924161830e062c695415f8eba35520aec6b12ef100a6014946482b7056c1f183e102d1056e0b383eb02f5056638094b482af1a642fb4155893e43820a9c65707c905365598f30828f0fc4265414588c2580c4fb87bd0d69048e8d790cd038245fa089c50d0ae1036e06d8ea681b3118406c410982122b6c37789a8821b463c84781c122b50026004810c82132b6c08484f109c642e2084d0b109d64a4206dc4d11c35024e1f1946a80f319fc1e081db0b69019e1e7861f0719010e32f8854807719e4105402d8f0e39f2011c4732d11003ea3e8440800f001c0878020800f008c01080ff005a024401d804300ce001c03c80db093a200c1f0800f00b5019e02183e103c1010e03c8007065a019c0b880790086186439c40438e4e477a01dc32d000e01e406d805900760f840c4823f07aa064a01dd1b5007601aa016c023004203fc03c8007065a00b4021806a80cf01640d591b4808706fc04881a300b246d401dc23500b500b6011802101fe01e4196802d012202240f981bf07d6421435290e101a601aa016c0ff0046008402c81bf01b601e4003832d012200b40ae823f02bd00b60168a3d03ae50ca016d59500761c4414083770779003e0918702800f0cb423e8005000e) (ReplayFast.packedGroup 6 0x428c0209253113e4bf44a294ad018241fa0c2c2bb0e5e16e437386e50dc609fc0ce81850333066c8684185830a045e08b8506830b42d485e90ab213641bc851804124a606140cc419d8e5e16e4304973a81830c1cb2240b9818202e42b6419ba54603dc9594199a156433c86890b5213601940208946832b07640c9c77b276d061644f92fd03090646036849882ff05fc94c418fa4d203dc9354185a95a0c1ca0d402f805e16ea0bfd2a701ee43020bdd08b01ee47e20b3c7c70b110596397816502ce05c6769815317a5059e0b280e70e5e1ab40b886e502ce1cbc15e8179a10e041c8f541678e5e03b409486e50b0e059429b86e70dc61ab4365817902ce0af484c417981ce05c630484d682cf010413f82bb057a4294082935324a50596397814f828e00520a2c69f009904fe8438125211904ce09491ee82630fa4093d6192029048609080ed020e42d2090d0bd02524a52082c1052556431407b929a823b425c8fb811781ee480a08ad1bb2dfa01048574105820a4a4c08390b2820b04a40ca40f183223bb2075c10921150396224844681c3064c84540d987de11641a196810e724d1c153801e81a347dc90780ed240503268fb9219024a483a061ca730c0a007a026c04d018647bc07691fa8187049407e91ea817f025c3fc40a389be1b7a042c15102cd01de047807680df00c40e7404da3f247b407892048067432407b92ae803b443c0034009815e063a002c009007e2d2400e8bfd000a311c0b8803318e6013460b806f010a30d428083f117d61964b4f92dd0e2a1ef461280bf07120382042c04d182e00140198c73188e0f7424888eb25de0c3c638406f800a311c60683e7009a305c0198c7300122d2400e8bfd019605c432e96b911d62224b048beb0a0208140378c34809b00140198c7300122d24623817101964b845f58e77186a016c60683e72d7223ac477888925de22dcb87930502921ef406c86150466030a019c03f003a2ff40518c25022a02140268005188e2d240048171100603e433f81ed0196032460b8033262a0b3c3b8846902fe30d407583dd060a1a9c12180d08193013401f801d17fa028c6128115000a311c5a48009090605c436e8beb01f2034c16383dd07ce02fc61a8c0d019205e41b340a3800a311c042804d003a2ff4004848302e21b745f584491e6223bc4b98c5f024e31c2042c04d02e2032c2d88c71010a1e5c0ea9208810b00146238b49009a00745fe8009090605c436e8beb007e03e40658115022e021416380c501a6305c167877108d20394a159395060902164018009003a2ff40028c4707860f741f380bf186a30340d88465010901365a48c5f0b3231c2004cc71169200fc00e8bfd009a317c2cc8005188e045c08a80f900122fac39d839104ce0b1a004cb49007e00745fe804d18be16640028c47022e04541838c3d08de03e44f581e50892028c63987fd0b36196427f848f182e27dc06280cf018e23a447588ef0e922224436970f026a05240908009186a0cfc0a781dc801312140f680090289028e0028c47089230f423780a307a21222051c005188e11245a4803f003a2ff40268c5f0b32045c08a8485187a03e40f680cb11d623bc46a886d026603140698c1700660b3c3b8932f08d20cf418287bd046600241e8811c809b30f45a48005188e30940518c71025601345f58449020a23bc4b98c5f024f025c3484105800a103c623404d800a013406540a38c2a05c2042c3430daa09a404294150146541497a403f98e200745fe817114fa30945a48c5f03aa1e5c0829124803b00146238b49003a2fac13d8198803b00fc6398c71041a001400e8c170196049c0fe819a807f00146238c5f0cf600fc5a440bf800a311c1e183dd07ce0f4461a8c0d02ca30f200ecc5f000a311c0c28b48800b2d2462f801d17fa001460b80bf18e100161968004823b0d7461a400598be00145fe867b184a05c4065833118e21e5c5a4811f181a50642d8817a817f05c40078beb08a6166408180d309fe4c244c78c73082e21a49639500803b05c40078beb00ce31cc6388b492aea001462f8599003a04fcaa28993118621b407c832d182e034c09882e705220cbc606401d82e2019c6398c710eae0072002c171019631c45a4800f17d6019c63984570cb211fc33f93bd2aea07b432e8c25033a204c62f81d52d2e04742cc884d25e602fc60b874708b6501c2b68005066208ec46e419d833a05c423f867f277a5d6ca609574833b05c433f81ed019611fc409860f013a4e4a0cdc11f0f2e0754892418f8e72063a0cbd29d255a03dc8634193a40a055c8f6418f831e064a0cad0bb01da43120c9d087211a03c484441918fba3a1a0c7c18f23de03dc8fd418f8212055c8f541898d2617220c1c18b02c2041468a40c3811a030c14c417b811a05346d54177812a025c3d441758bae01e20b9c5b1275d05be22d909c82d7025c5e94169858a58c20acc0c3012e33fa01ec4f90079055e279803c811b023401e41538b3e00f20a6c5930079051e2c8803c825716ac01e412989e200f2092c4ef00790426276803c820f13ac01e40fd89d200f207bc4e7007903c6272803c81db138c01e40df89ea00f2061c72b007902f633d825e80cb01940ac40bb857a1da2030c061000d010e02181de8163169407b40ab837e1c12045d08d240a)))) (q (q (ReplayFast.packedGroup 6 0x2d60bf908a814b0d0c9cb957b2cf901b604f8ce880ab02ac010806d00a9023607080df026501560558021015e01548438179211a0494070807d8096425a036c00500fa00c45bb404f810e07aca4483ab0c9a013c05240558042015402580ab015e01b4065802721161ce4018816b240901b60558021024601b405a816a80db048c02a80210e72012c095808d00da4812095c12300aa008439c804b015648140a38b6f00fa2d0a091c0210e7202ac057908d00aa030c010809d009602ac057816b0b8e176409584c301e600340108f052116048c07e906d0d524222091c5c7010e193450494e880ab015400685d9015600840914173a11a03f48444123800a02bc0918031212d048e39c8005015e05ac0918739015e468c08440558156001401080af0182241c0b985570e723cac018816b1f75004e0098054830703047ea855682e700842da4109821205cc0c181072199042695c92af021243220c1c0fd02e505e6010873881db05e40768129211105fe8ab81c723b905ee97f8f6a821b456c0868021231e070ca2d91e081cf131c057827f057a0a9415882b922d645e48b6916f02f61c1c2eb8049276e0e148be9757229a0d5488591a10aea22cc484819101ce34940c38c2c82f705ec07e812522e105ee8ba80ed22e503ce04381eb07565224a3980f282e74ac406f90bc82d303042e3816882e31c340344169920e1932041c0830ba2037c0914163a912058c180414d8b323b4a0a3c147029a2f4a095c02f03e24cca01dc03b1226246c974889102d101b6095814d1b59001e036800682cf20640034145828a001a0b2c189000d056e0b9800682b30b74003400f801e001a038c071000d019e033800682ab555c00341538782001a0a0c5c3000d04de2838006825b0db40034121837a001a08dc951000d046636e8006822f06340034115aa42001a087d75b000d02b60568006820b55d400340fbab0e001a07cd501000d03dea1c800681cf517400340e38cfa001a061c695000d030634980068157185c003408b8c1e001a043c65b000d021633f800680f3208c003406b8b62001a032c6a1000d012e34f8006808f1984003402f8cba001a014cba313422eb2005c00b0052176c8354029ab2a002a013c06500d62efa005c32b25c2002a010c615000d0036304800680170cb49ba80cb104e02aa003c021000e021c023800b0019001e0238007041a039c18381010f2e06e44a54009812a009c008808529ee548406281492a62003c06080e309fa00a40c380c30396018444080af10da41d409b81410ac60024032402981820214a98800f004e038ca9094f70096025422e801103d601e4198832f0116046c77883f501ee03e4a6889ab077a29cc2ee87e10052098c08c802f241103e63cb82630d3e430a045c4fd036e022c07c818b1a5d03e63f2907f20fa1a7c078812b20f5022e0db832f09fa012cbab80a9057a01d43cb8263011617640a2408ba296060c8d84079aa42025400880af0e720564866869f0bb2022c3548078801302bc39c908d001242242ad80fd211503de095814d1a99038e30480848187040444396a48183185404240b58062001204ac027021e0254a98800e812b18540184085804e043a02cc51b2249009e01395950cda11742ed881c804f009c4118007060e004408f4027904601644118011004d01ae04a817080831ce402093468067048401940178c12005a02ec3e302cd0076239838680272b946f280d319a9002e00e805d06620174008802100260014042806b003a120c19781df00161e5c060915d102639bc696401380ba00740358011090606840099303043218f4197800b0f2e377c4f880c0803b017405a8013003902d60ef805d002e056c05a800700b902d6183800b0f2e03ea035c0b500d6007402e40b580d6077c02e801302b6005ca0680b505fe055205ac05d0022008405a80d501c501ae061806b06620172061c05d07ea1d1c00880b50042120c22980d3018600140d0821901f2041446280f6820b223c42481f92d6a04b2061c05d002202d422987470042034c061888d118603deab08006818702d40428a448183008407385b7282e482205cc7e500fe0002050d3970185026e0508020810b021405a406d8cba532a034c73900821cc2032c12b02a63b4a017c69f104a20b422f802e80830a9c020405f82f647b2020c6e702ca02e48dd82bb0dca1b84371872f0d5a09fc02f927f25324aec936804124a6227c97e806909b64d748a1934100c901a60b280b90dc2017c372872f057a05fa02fd3410dce059405c91bb05761b94371872f0d5a1b2c13f805f09b64d7492c811500d201b4032913f228a224c889406da4c249bc6ea811680cb01948619281200237549604069915a4e2c11e806d25064984940913f234a1cf418680691baa4a12036c3552415017e373816505761b94371872f04fe017c456938b057a041202fc2bb02ca1b94397827f057a01b402f80c080db063c84f405f80da42dc954805f20021c04132819723420e2c0c291aa80db01b44a2885b01360e2c0cb87e70c0641ec07b91a8830b180c3f341178fde49c2019c033253d04168dd8115020a494c060d27724f603dc85340b9874a0a9c39785b90d3e1ab415d872f0b7216d432e86e70dca1b84371827f030a4d7405c8199022e42d485e90ab2136) (q (ReplayFast.packedGroup 6 0x21408f879704c6016200fc01d01c618c427e805102b21d1c01d8eca8023009408187d50b32038c00e80fb00120044015832f008a007c14484a901a65cc405e81871cfd011608180e301f601140368c93198202241ef804e808b1664022859901c603ec31880351bee01446da80d30e8e088a022c0e301f6375c73280d3030e02f2015c01d010a047c3cb8335224a1e1c07f4011803a002401281030faa038c042832d0662047c3cb912500561e1c0088045003e380a022c34f0206038c00e80fb03ce019c0ac84fd006b4ee40c380a3112d00963ea80e3003a03ec0428d550fba34bc00f8d29001231fc0a8844f004a018468940258b3203ec069813d004200c200fc01d08f602ac07180850c8200941c7834308b20fbc00f877b03021c0a00ec0ab009200140718039030e00d40428045003a06dc3f2805f07d2461a02fce7104020442022c005006a021408f8797075a011406d9124808b0fa4022401d800a007402f83e91759017e00e800507d20074024800501c600e40c380350c8218fc31e8ea71d3616641f183eb277239246c988951132225c98a82690daa22fc4368973125e37843ea80b100ee3a4c05e80c502b50076024800501c600e40c3863d00be0cac00e81271d4e378474d8599020602f402780c501ae00c40ad8e92803b01240718039030e19bc5d6801d170d017e0028049006a038c01c805f175a2f4c5bb8333124e14ec0148149044a2f5202fc0e300720124002818700be022402781cf020621ec3798e9a80bf01243378daf04ee364a024c03501c600e40428d3b000a2da41f480450092357c24888ef11da22dc26f805f00de340416a872701120a2c14b406f810a2da400283e9092223b426f959902fa0084037405f810a357c5b4849111da2114477897310da23ac45f8d510b3201143ea80bf0ff21c9c68082690656344c0588d4700d64772024c005010a038c0db87e51a5e062c5db4045810a047c1d6911a806b00d40718085018600840ca8002806b01140618034808b038c04281b7074e0e8402286410c7e0aec049404581860304010977f021100d601080028067120c05c40198fca05ca001c0ab000a00cc0df9459037e012401a80030066006402281bb0121006600c91948093542c0194035800600cc0558035019600bc0aa811301a100d60198003232a03440648075057e525400cd1e90386458a001c0ab006602bc15c8019023617640198049015201ccbab82ad0106006402f91950006175c0778005006a062c043917701fa039a043c1c324fa4a3405b9266810700cc05582b1015d017e13f80ab015d006601985150092465405585d7018202bc15685d902ce048402f800d0196543c0778019021a061c198809880bf02740c1403f8182155a019c0ab007e00cc02f9218806700cc84b8157026d00fe2ec800501ba4652019c033007e1c7c084811b09ad00fe019871f02121c5c01f815701be4a7c96285d7087d00fe38f81090e2e43248698125216a175c3f690d0806700cc866919500d2432438787090e1a1c2c04690a3219e42f408383970ae617a40764033a32a00fc95c80330bb245ec04392af00824b1449a870f011a25a4939403f807e020c019c1710065020e0558005232a1764066403f8252058408480ab0236176404186a9007d021e08d973a809f3144ae94037a91207aca39804e8033040404e80ab009a17642e380e1009202a400c80870266030c0798036810f3ec47dd80fd1f6d00de0558101009a027401c80e1032a01240548019010e048c02a827f0bb2175c2e38d27006e516c0954037aeae02a403980390faa4d0c01b8147000a061c6998c771a9a0fa422480eb012e261a01bd1f92396455c88f90e7241204ec01b80b3061a07da043c0870b8e009c262920f1f6e1abc06195128203027402680c100963f542ab85b4809b0134025809081f702ac00240ef807202b427e40ed90b651540c840b782f6216a049d4cf0811023613f805480cf002405580cb19b6395c04980ab0196369c72b83df0012022466d81510272019c196808d1a8d024e1b58ed4811b02ac06583c319b6369c72b8e250112054408084790392127c0c380171d95017e034870d0239014e02f8171011900b695b92810fe64afa00ac05303da041405b8116802326f43ee80f1005a3852007c01500f23b940768ce32a62004400781150e7635440a48e5f030e0f8c3e384510126073420a825a81db005403c8ee51dc62f1cb038df100c30cc402a401581da338c5e380fb00c6018472f800502a20f8c00a8d5100ce043c0778ee481f7178c3b540619dc605bc07d8df12c0e3b9200ac0150b0e19e45e38055004200c46d58060802b08345e385e3015600840028015006228d40c9908a81db00245e340eb88e63542038cc931b4e03545bb401b810a5d5c054821b003601c2011c4730045038607080ea80bf03b402f4107a56a4b1408390d2827f04fc0a68bbe82e703c4000416b82e604fc0b58ee282e72efc76985991d8905ae2d28bc6827f162c2c68bd281c305cc08380df23f50236070808d027d03ae8fc80eb2409058685a80df254104ce907921901fa480a096c0851e8d048602482cc800f048409680068257000409185e923b647e48fd8393028e037c8448049015201cc1de81611871048e8c4918d01fa462a015c02b19e5) (ReplayFast.packedGroup 6 0x226444b886d1222137c01d803d0396016402b814b03ee428c14e913c80170084008803301f606fc027820d0062002c00c40078022013c895400581f600146798007002200cc027820d001e047c00c400f800a00440228ccd000e01e467a8033009e0cb46518757065e324c03388712a75001e0038029000e022c00280110066013c33d8211113221b40338c93008a3334018806501fd001e03681bf000a00440c3800f000e00cc679400f8022061c02781bf041a4654085912a800f0044027820d000e042c00c40078096462a002c011000e051c002808b001e027a002c011000e00cc04080050022013c33d80151d4d002e14e8024800f0204008804f0cf6001400a8035000e3a9c0058de1006e3a4c0098026806f00440278077009221a402e88bf082e102c03040138022013c00c803501020014008804f0cf608349a580c52e6a01cc0c3809f011600c400940198096447a005c007006a200c00c80071d4e02040028011009e0c5470d800b00ea226443680670656364a01ac081000a001c01a8037004200c2022c011009e19ec00a40378022013c0294035904e02040028011009e19ec43392e900de084404f802982fa0112013c0472ad200aa012c04b2115008e04b9219009600a2009c09d004a005a008c0130022001c6714013802200340098011006a04c474d401587d212ea009cce301020012008c0131dca3b8c008805b1be1004e00980ad01f201e401080711faa16d42a780368027008400881f3002616d400a96b70ab602ac6c7804b00065dfc08e40158156004c008804b002a16d42a6804b005e3f540b44013802207cc009802f004600aa009c0f50026009c873401580be37bc74c800500a200c41f4801521c1017e04b800324325dfca85811c804700340114029812e053c9024023809602ac03d8038802b516c8344011802a02ac065801108e60fa40114011802200547718ec51d3603e41968747005238ba011c05f1d8900560108015004600340a14023802a012c055802300f701ec224968b000901ee2f180ab041a3a6461f814f006228d40ca908a80473b8c00a804b065a083408f83ad0042053c88f40159ff2004677280111d360cc40468dae8023115c011800d1db5003e07d818700de5cdc0084009801e0052003c009000d00c6018800680ef58840034075851e001a039c24f000d01c6007815280df4ee4003406784f2001a032cdab000d01862be800680bf2a1c003405da612001a02dd607000d0166063800680af033c0034053826a001a028c0d3000d013e08180068093035c003404381aa001a01dc12f000d00ce2cc80068057003c032402980ae001a005c1eb00150076007801c803f0cbc2b0401780fa014a008c007012a5c0408a4007800e2efc00f801100f22f5432a8bd30eaa005c5d187c7046e264c48b802916b25d4c0628d99178d00a600f801100f22f5400b8ba3000e02ac1b580ca802f01545e9801f002201e45ea8007177e026c5ac82511326230c1978b950a820f4a008c01f00522f5422f8011002e02e2014cbd3000e2efc0148ba700562d641288991108a02ac06583d70042005c04b807f0ff100ae0038bbf0caa007c08a809b029216845d1402997a6001c00f8bbf00522d64128899312e600845e98007177e1d540bb402988ba004200fc01f1759002e98a800a803f007c5ea802117a6001c5df87551e364bc40bb401f801a2f245e98021012e001c05580cb07d22efc24888ef11da007c4b98845170e05dc3fd84690e8e00a200fc0070156032c5e98bbf061608ac5ac801f16d100a63de954e803f001c5df8bd30eb2032c1f4934b028203140b68b94803b1aa48d1821a800f003c00f8803003a013c0068021179203ec00387d107d202e4241802b16b208740be8bc7011e00ec5d14007803a0034019804f003e007407d800d004201ec08c8029000e02e2014c04300060fa45ac817d092223b426f840d1745001e00e801f0042200c025800700a602ec0a2401f8156001400f8b8725c22d64027801f170e2f540068bc907d2008402a848717a60dac4138bc71746000c02d817d00fe012200fc04f0156007c00283e9092223bc4b98bd30042025c0a387a90eae2f5200fcbd316862f141f48a7121ea2d54475873b25de0c3c5cd401d809e121c00e8b69009e02ac2438005003e00a4b45938f0e760392027c04f00a22eb2003c00f03da130c2e3855f000d0146006805117aa01e422f801080a32f4c05580050042025c0288b590cb201745d180a108b20d0c1f780d91efe0132028cbd30042025c970873b170e282c5d1404f801a02e2024c077126202fa022c08b0005007e00f8bd480770e34206861f095500de4838164806b027c66e402b801e07ac24193bd025a03dc0d480e902c5009600785c70bb200da00fc005175a2da4493801d801a00e200cd2e11d25003e071801d01f602140078ee30186007c5e98d5f0032061c9dc8063112e39ac26f83e3006a073c04a8cf2803f038c776400f81c6003c00e80fb018602e40318ba307c647a41fa805480233bc402a400f81c60074008800f1db5004600e80fb0c7a16640088025020600ac00f93b9030e226444b80bd10da24bc062827900ee5d4c198815b00e1007e071801f00d900ae00e8025020600ac1978054804b00740428025060e03fc0468d00804b))) (q (ReplayFast.packedGroup 4 0x2940ba400b8012000c002802100aa0fd40538031000a002408a8003009602d40a78e6b07c641cc0a88cf28013008401880090006004c00740098042001423f809d001200c400b80038042002c0df80af05720a940088003077a00340c94003801a001400581bf015e0cbc15e81930bba05741df804d2cbe175c001800b002600140df80af065e098c15c82a5002211ec1db843908620af401f802c8027000c0a781471a990046005800d056a000c0af400b800a04140df8021003e02ba003c0070042053c01881bf0046526c0074005804200140a780310016003e01290968017002c0df949a8017008c002c021001616d400680051dc5002e7538007001a07b404e803107d206fc01c801d00160134261801b007e0382005cee3011e422415f91da800f000c6af40058072023c0a380050ae247e2002c1470062422a001c00301f600440028021028e00c401240058042000c07d81bf0022013c1068147053a0062001c00503e60834005800f00d6001c21480031da6010c878400f8022013c009911f001e05aa009c00f041a0044001800503e604fc76984290086439a007c02f0055002e07d8031002206fc027820d212e0a74895400381f606fc0028011009e19ec10680330016008404b80310006008c032817d0e7201a4108827f0e1e) (q (ReplayFast.packedGroup 1 0xc018800d0d52000403e80e080030034018800900060004078814f001d000602080008013001423d80090006002c5c683ef00c6012c010800d01b2) (ReplayFast.packedGroup 0 0x1f600840028007020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35996 : (runProg 6 (evenMask 217) (s35996,get4 s35996 0) p35996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3125 29) 45),Z6444,(R u1 Z3 1)⟩,⟨Z714,Z4146,(R (R Z7459 u16 16) u80 80),Z714⟩,⟨Z1456,Z4939,Z1456,Z1456⟩,⟨(R u108 Z2224 108),(R (R Z5508 u63 63) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3436,(R (R Z6779 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z991,Z4374,Z7708,Z991⟩,⟨(R u93 Z1590 93),Z5073,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R Z5698 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z308,Z3641,(R Z6991 u64 64),Z308⟩,⟨Z1139,(R (R Z4634 u103 103) u120 120),Z1139,Z1139⟩,⟨Z1847,(R (R Z5207 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z5964,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z516,Z3860,(R Z7286 u64 64),Z516⟩,⟨Z1355,(R Z4808 u72 72),Z1355,Z1355⟩,⟨Z1999,Z5357,Z1999,Z1999⟩,⟨Z2790,Z6228,Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3209,Z6538,(R u65 Z28 65)⟩,⟨Z776,Z4203,(R (R (R Z7482 u16 16) u64 64) u80 80),Z776⟩,⟨(R u29 Z1483 29),(R Z4975 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z5551 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z177,Z3489,Z6813,Z177⟩,⟨Z1019,(R Z4454 u120 120),(R Z7758 u64 64),Z1019⟩,⟨(R Z1655 u80 80),Z5100,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),(R Z5743 u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3686,(R (R Z7076 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 Z1181 88),(R (R Z4707 u63 63) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1863,(R (R Z5234 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u60 Z2633 60),Z6012,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z544,(R Z3984 u72 72),Z7318,Z544⟩,⟨Z1389,(R Z4836 u72 72),Z1389,Z1389⟩,⟨Z2044,Z5384,Z2044,Z2044⟩,⟨Z2846,(R (R Z6306 u16 16) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,Z6608,(R u1 Z45 1)⟩,⟨Z920,Z4256,Z7516,Z920⟩,⟨(R u93 Z1499 93),Z5007,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z5593,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3530,Z6858,(R u65 Z233 65)⟩,⟨Z1039,Z4519,Z7813,Z1039⟩,⟨(R u106 Z1749 106),(R (R Z5126 u63 63) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2516 113),(R Z5791 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R Z7127 u64 64),(R u65 Z434 65)⟩,⟨(R u29 Z1273 29),(R Z4742 u72 72),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1945,Z5280,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6070,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,(R Z4044 u72 72),(R (R Z7408 u16 16) u80 80),Z567⟩,⟨Z1412,(R (R Z4878 u72 72) u103 103),Z1412,Z1412⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5418,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2950 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R Z6700 u64 64),(R u1 Z92 1)⟩,⟨Z958,Z4326,Z7580,Z958⟩,⟨(R u93 Z1531 93),Z5042,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z5638,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z281,Z3589,(R (R Z6935 u16 16) u80 80),Z281⟩,⟨Z1114,Z4582,Z1114,Z1114⟩,⟨Z1818,(R Z5170 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z3816,(R (R Z7200 u16 16) u80 80),Z491⟩,⟨Z1335,(R Z4775 u72 72),Z1335,Z1335⟩,⟨Z1968,(R (R Z5312 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2755,Z6152,Z2755,Z2755⟩⟩,⟨⟨(R u108 Z611 108),(R Z4092 u103 103),(R (R Z7439 u16 16) u80 80),(R u108 Z611 108)⟩,⟨(R u60 Z1428 60),Z4912,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2187 106),(R (R Z5463 u63 63) u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6362,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3158,Z6500,(R u1 Z12 1)⟩,⟨(R Z721 u80 80),Z4170,(R (R Z7464 u16 16) u80 80),(R Z721 u80 80)⟩,⟨(R Z1465 u124 124),Z4947,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5523,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩⟩,⟨⟨Z158,Z3452,(R (R Z6784 u16 16) u80 80),Z158⟩,⟨Z998,(R (R Z4417 u63 63) u127 127),Z7718,Z998⟩,⟨(R (R Z1627 u16 16) u24 24),Z5078,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5707 u63 63) u127 127),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z315,Z3649,Z7039,Z315⟩,⟨Z1160,(R Z4644 u103 103),Z1160,Z1160⟩,⟨Z1851,(R Z5214 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z5974,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z521,Z3866,(R (R Z7298 u16 16) u80 80),Z521⟩,⟨Z1359,(R Z4814 u72 72),Z1359,Z1359⟩,⟨Z2032,Z5364,Z2032,Z2032⟩,⟨(R Z2808 u63 63),Z6244,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3313 u124 124) u127 127),Z6552,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4218,(R (R Z7486 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),Z4980,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),(R Z5561 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3496,Z6834,(R Z189 u72 72)⟩,⟨Z1023,(R (R Z4467 u63 63) u127 127),Z7772,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5107 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z5752 u63 63) u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z360,Z3691,(R (R Z7080 u16 16) u80 80),Z360⟩,⟨Z1200,(R (R (R Z4719 u63 63) u120 120) u127 127),Z1200,Z1200⟩,⟨(R u45 Z1873 45),(R (R Z5246 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2647,Z6024,Z2647,Z2647⟩⟩,⟨⟨Z550,(R Z3996 u72 72),Z7354,Z550⟩,⟨Z1393,(R Z4849 u72 72),Z1393,Z1393⟩,⟨Z2048,(R Z5391 u103 103),Z2048,Z2048⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R Z6628 u64 64),(R u65 Z65 65)⟩,⟨Z926,Z4278,Z7522,Z926⟩,⟨(R u29 Z1503 29),(R Z5017 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),(R (R Z5607 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z250,Z3536,(R Z6862 u64 64),Z250⟩,⟨(R u29 Z1051 29),Z4536,(R Z7847 u64 64),(R u29 Z1051 29)⟩,⟨Z1770,Z5143,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z5803 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3764,(R Z7166 u64 64),Z459⟩,⟨(R u93 Z1292 93),(R (R (R Z4750 u63 63) u72 72) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1949,(R Z5286 u103 103),Z1949,Z1949⟩,⟨Z2736,Z6084,Z2736,Z2736⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R Z7414 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1416,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1416,Z1416⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5429,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u60 Z2961 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3393,(R (R Z6716 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z967,(R Z4338 u103 103),Z7589,Z967⟩,⟨(R u93 Z1535 93),(R Z5047 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R (R Z5646 u63 63) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z291,Z3614,(R (R Z6940 u16 16) u80 80),Z291⟩,⟨(R Z1119 u24 24),(R Z4592 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1824,(R (R Z5182 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z5855,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z497,Z3823,Z7206,Z497⟩,⟨Z1342,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1342,Z1342⟩,⟨Z1973,Z5317,Z1973,Z1973⟩,⟨Z2769,(R (R Z6173 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4114,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1432 60),Z4919,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,Z5476,Z2209,Z2209⟩,⟨(R (R Z3050 u124 124) u127 127),Z6384,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3182 u64 64),Z6512,(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z4186 u63 63) u127 127),(R (R Z7474 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R u29 Z1471 29),Z4957,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2275 108),(R Z5528 u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z162,Z3458,(R (R Z6789 u16 16) u80 80),Z162⟩,⟨Z1005,Z4426,Z7735,Z1005⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5084 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5720,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z322,Z3656,Z7057,Z322⟩,⟨(R Z1171 u24 24),(R (R Z4689 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1855 108),Z5220,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2612 113),Z5988,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z3876,(R (R Z7304 u16 16) u80 80),Z531⟩,⟨Z1369,(R (R Z4822 u72 72) u120 120),Z1369,Z1369⟩,⟨Z2036,(R Z5369 u120 120),Z2036,Z2036⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6264,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,Z6572,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4238 u120 120),Z7491,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z4986,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R Z5573 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3503,Z6842,(R Z193 u72 72)⟩,⟨(R u88 Z1027 88),Z4496,(R Z7786 u64 64),(R u88 Z1027 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5113,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5762 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3722,Z7085,(R Z376 u24 24)⟩,⟨(R u88 Z1238 88),(R (R Z4732 u63 63) u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z1905 109),Z5258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6032,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z557,(R (R Z4019 u72 72) u103 103),(R Z7394 u64 64),Z557⟩,⟨Z1400,(R (R Z4864 u72 72) u120 120),Z1400,Z1400⟩,⟨Z2067,Z5403,Z2067,Z2067⟩,⟨Z2916,(R (R Z6314 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,Z6664,(R u65 Z69 65)⟩,⟨Z932,(R Z4300 u120 120),Z7535,Z932⟩,⟨(R u29 Z1507 29),Z5024,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R (R Z5616 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z259,Z3543,(R Z6882 u64 64),Z259⟩,⟨(R u93 Z1076 93),(R (R Z4549 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5155,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z5810 u63 63) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z471,Z3774,(R (R Z7191 u16 16) u80 80),Z471⟩,⟨Z1315,(R Z4757 u72 72),Z1315,Z1315⟩,⟨Z1954,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1954,Z1954⟩,⟨Z2745,(R (R Z6110 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4064,(R (R Z7419 u16 16) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1420 60),(R (R Z4899 u72 72) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5437,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z2991 106),(R (R Z6344 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R (R Z6749 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z980,(R Z4354 u120 120),Z7610,Z980⟩,⟨(R u29 Z1555 29),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z5662 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3618,(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z295 u72 72)⟩,⟨(R u88 Z1125 88),Z4604,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1831,(R Z5188 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2558 113),(R Z5864 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3828,Z7248,(R u106 Z501 106)⟩,⟨Z1346,(R Z4793 u72 72),Z1346,Z1346⟩,⟨Z1981,(R (R Z5326 u63 63) u127 127),Z1981,Z1981⟩,⟨Z2780,Z6184,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4120 u63 63) u127 127),(R (R Z7448 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,Z4926,Z1441,Z1441⟩,⟨(R Z2213 u44 44),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z3061 60),Z6406,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3205,Z6524,(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4194,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1475 29),Z4967,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5540,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩⟩,⟨⟨Z166,Z3464,Z6797,Z166⟩,⟨(R Z1015 u24 24),Z4446,Z7743,(R Z1015 u24 24)⟩,⟨(R u88 Z1641 88),Z5092,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u108 Z2472 108),(R (R Z5728 u103 103) u120 120),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z347 u72 72),Z3677,(R (R Z7069 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u88 Z1177 88),(R Z4696 u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z1859 108),Z5229,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2616 113),Z5998,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z537,Z3881,Z7309,Z537⟩,⟨Z1383,(R Z4828 u72 72),Z1383,Z1383⟩,⟨Z2040,(R Z5378 u120 120),Z2040,Z2040⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6294 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z6592,(R u1 Z41 1)⟩,⟨Z904,(R (R Z4250 u63 63) u127 127),Z7498,Z904⟩,⟨(R u93 Z1495 93),(R Z4994 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R Z5582 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,Z6850,(R u65 Z221 65)⟩,⟨(R u88 Z1032 88),(R (R Z4511 u63 63) u127 127),(R Z7807 u64 64),(R u88 Z1032 88)⟩,⟨(R Z1734 u42 42),Z5121,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2512 113),(R Z5779 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3739,Z7092,Z406⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z4736 u72 72),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1936,Z5266,Z1936,Z1936⟩,⟨(R (R Z2679 u120 120) u124 124),Z6052,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z562,(R Z4031 u72 72),(R (R Z7402 u16 16) u80 80),Z562⟩,⟨Z1408,(R Z4871 u72 72),Z1408,Z1408⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5410,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z6680,Z88⟩,⟨Z941,(R (R Z4312 u63 63) u127 127),Z7559,Z941⟩,⟨(R u93 Z1527 93),(R Z5031 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R Z5626 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z267,Z3569,Z6903,Z267⟩,⟨Z1091,(R Z4560 u103 103),Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5160,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z5824 u103 103) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3800,(R (R Z7196 u16 16) u80 80),(R Z484 u42 42)⟩,⟨Z1327,(R (R (R Z4767 u63 63) u72 72) u127 127),Z1327,Z1327⟩,⟨Z1962,Z5305,Z1962,Z1962⟩,⟨Z2750,Z6136,Z2750,Z2750⟩⟩,⟨⟨(R u108 Z600 108),Z4082,(R (R Z7434 u16 16) u80 80),(R u108 Z600 108)⟩,⟨Z1424,Z4905,Z1424,Z1424⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5449,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u60 Z3003 60),Z6350,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,Z6770,(R u65 Z126 65)⟩,⟨Z985,(R (R Z4366 u63 63) u127 127),(R Z7696 u64 64),Z985⟩,⟨(R u29 Z1567 29),Z5068,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R (R Z5679 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z300,Z3633,Z6950,Z300⟩,⟨(R u88 Z1134 88),(R (R Z4619 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1843 u44 44),Z5197,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2578 49),Z5954,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3832,Z7266,(R u106 Z505 106)⟩,⟨Z1350,(R Z4799 u72 72),Z1350,Z1350⟩,⟨Z1987,Z5341,Z1987,Z1987⟩,⟨(R Z2784 u120 120),Z6210,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4130,(R (R Z7453 u16 16) u80 80),(R Z692 u16 16)⟩,⟨Z1447,(R Z4933 u120 120),Z1447,Z1447⟩,⟨(R u108 Z2220 108),(R Z5499 u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6426,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3141 93) 109),(R Z6446 u64 64),(R u1 Z4 1)⟩,⟨(R Z718 u80 80),Z4154,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z718 u80 80)⟩,⟨(R Z1462 u124 124),Z4941,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2225 108),(R (R Z5520 u63 63) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z141,Z3437,(R (R Z6780 u16 16) u80 80),Z141⟩,⟨Z992,Z4378,Z7709,Z992⟩,⟨(R u93 Z1591 93),Z5074,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5700,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z309,Z3642,Z7011,Z309⟩,⟨Z1140,(R (R Z4635 u103 103) u120 120),Z1140,Z1140⟩,⟨Z1848,Z5208,Z1848,Z1848⟩,⟨(R u49 Z2589 49),Z5968,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z517,Z3861,(R (R Z7293 u16 16) u80 80),Z517⟩,⟨Z1356,(R (R Z4809 u72 72) u120 120),Z1356,Z1356⟩,⟨Z2001,Z5358,Z2001,Z2001⟩,⟨Z2793,(R Z6232 u64 64),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3306,Z6540,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4207,(R (R Z7483 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),Z4977,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5553,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z183,Z3491,(R Z6817 u64 64),Z183⟩,⟨(R u88 Z1020 88),(R Z4455 u120 120),(R Z7767 u64 64),(R u88 Z1020 88)⟩,⟨Z1659,(R (R Z5101 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2490 49),Z5745,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3688,(R (R Z7077 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u88 Z1182 88),(R (R Z4708 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z1864 108),Z5237,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u60 Z2639 60),Z6014,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z545,(R Z3988 u72 72),Z7323,Z545⟩,⟨Z1390,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1390,Z1390⟩,⟨Z2045,Z5385,Z2045,Z2045⟩,⟨Z2852,(R (R Z6307 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3331,Z6612,(R u65 Z62 65)⟩,⟨Z921,Z4260,Z7517,Z921⟩,⟨Z1500,(R Z5008 u120 120),Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R (R Z5597 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3531,Z6859,Z244⟩,⟨Z1042,(R Z4522 u103 103),(R Z7816 u64 64),Z1042⟩,⟨(R u106 Z1756 106),Z5133,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2517 113),(R (R Z5792 u103 103) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7147,(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R (R Z4743 u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,(R Z5281 u120 120),Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6072,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z568,(R (R (R Z4045 u63 63) u72 72) u127 127),(R (R Z7409 u16 16) u80 80),Z568⟩,⟨Z1413,(R (R (R Z4879 u72 72) u103 103) u120 120),Z1413,Z1413⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5419,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2953,(R (R Z6334 u16 16) u80 80),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z6704,(R u1 Z99 1)⟩,⟨Z959,Z4327,Z7583,Z959⟩,⟨(R u93 Z1532 93),(R Z5043 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5639 u120 120),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z282,Z3591,(R (R Z6936 u16 16) u80 80),Z282⟩,⟨(R Z1116 u24 24),(R (R Z4587 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1819,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3818,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u106 Z492 106)⟩,⟨Z1336,(R (R Z4776 u72 72) u103 103),Z1336,Z1336⟩,⟨Z1969,Z5313,Z1969,Z1969⟩,⟨Z2757,Z6160,Z2757,Z2757⟩⟩,⟨⟨(R Z612 u80 80),Z4104,(R (R Z7440 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),(R Z4913 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2189,(R (R Z5472 u63 63) u127 127),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),Z6365,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3179 u64 64),Z6502,(R u1 Z15 1)⟩,⟨Z722,(R Z4174 u120 120),(R (R Z7465 u16 16) u80 80),Z722⟩,⟨(R u29 Z1468 29),(R Z4948 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5524 u103 103),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩⟩,⟨⟨Z159,Z3454,(R (R Z6785 u16 16) u80 80),Z159⟩,⟨Z999,(R (R Z4418 u63 63) u127 127),(R Z7726 u64 64),Z999⟩,⟨(R (R Z1628 u24 24) u64 64),Z5079,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5712,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z317,Z3651,Z7047,Z317⟩,⟨Z1165,(R (R (R Z4646 u63 63) u103 103) u127 127),Z1165,Z1165⟩,⟨(R u108 Z1852 108),Z5216,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2603 113),Z5978,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,Z3868,(R (R Z7299 u16 16) u80 80),Z522⟩,⟨Z1360,(R Z4815 u72 72),Z1360,Z1360⟩,⟨Z2033,(R Z5365 u103 103),Z2033,Z2033⟩,⟨(R Z2809 u63 63),Z6252,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3314 u120 120) u127 127),Z6560,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4219,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),Z4981,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),(R (R Z5562 u103 103) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3498,(R Z6838 u64 64),(R Z190 u72 72)⟩,⟨Z1024,(R (R Z4468 u63 63) u127 127),Z7773,Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5109,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5756,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z366,Z3699,(R (R (R Z7081 u16 16) u64 64) u80 80),Z366⟩,⟨(R u88 Z1228 88),(R (R (R Z4720 u63 63) u120 120) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z1879 45),(R Z5250 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2648 60),(R Z6026 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z551,(R Z4000 u72 72),Z7362,Z551⟩,⟨Z1394,(R (R Z4851 u72 72) u103 103),Z1394,Z1394⟩,⟨Z2049,(R Z5392 u103 103),Z2049,Z2049⟩,⟨(R u49 Z2895 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,Z6656,(R u65 Z66 65)⟩,⟨Z927,Z4280,Z7525,Z927⟩,⟨(R u29 Z1504 29),(R (R Z5020 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),(R Z5609 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z251,Z3538,Z6869,Z251⟩,⟨(R u29 Z1056 29),(R Z4538 u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1783,Z5146,Z1783,Z1783⟩,⟨Z2522,(R (R Z5806 u63 63) u127 127),Z2522,Z2522⟩⟩,⟨⟨Z460,Z3765,(R Z7169 u64 64),Z460⟩,⟨(R u93 Z1293 93),(R Z4752 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1950,(R Z5287 u103 103),Z1950,Z1950⟩,⟨Z2737,Z6092,Z2737,Z2737⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4050,(R (R Z7415 u16 16) u80 80),(R (R Z587 u16 16) u44 44)⟩,⟨(R u60 Z1417 60),(R (R Z4894 u72 72) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5430 u63 63) u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2979,(R (R Z6341 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3394,Z6732,(R u1 Z103 1)⟩,⟨Z970,(R Z4340 u103 103),Z7597,Z970⟩,⟨(R u93 Z1536 93),Z5049,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z292,Z3615,(R (R Z6942 u16 16) u80 80),Z292⟩,⟨(R Z1121 u24 24),Z4600,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1825,(R Z5183 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3825,Z7209,(R u106 Z498 106)⟩,⟨Z1343,(R Z4787 u72 72),Z1343,Z1343⟩,⟨Z1974,Z5321,Z1974,Z1974⟩,⟨Z2770,(R (R Z6174 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4117 u63 63) u127 127),(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1433 60),(R (R Z4920 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2210 u44 44),(R (R Z5480 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3051 u127 127),Z6392,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3183,Z6516,(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z4187 u63 63) u127 127),(R (R Z7475 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u29 Z1472 29),Z4960,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2277 108),Z5530,(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z163,Z3460,(R (R Z6790 u16 16) u80 80),Z163⟩,⟨Z1009,Z4430,Z7738,Z1009⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5087 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2466 108),(R (R Z5724 u63 63) u127 127),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z323,Z3671,Z7060,Z323⟩,⟨(R Z1172 u24 24),(R (R Z4690 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,(R (R Z5221 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z5990,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z533,Z3877,(R (R Z7305 u16 16) u80 80),Z533⟩,⟨Z1370,(R Z4824 u72 72),Z1370,Z1370⟩,⟨Z2037,(R (R Z5372 u63 63) u127 127),Z2037,Z2037⟩,⟨(R (R Z2835 u120 120) u127 127),Z6272,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,Z6580,(R u1 Z38 1)⟩,⟨Z883,(R Z4239 u120 120),Z7492,Z883⟩,⟨(R u93 Z1492 93),Z4989,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R (R Z5576 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,Z6845,(R u1 Z195 1)⟩,⟨(R u88 Z1028 88),(R Z4500 u120 120),(R Z7795 u64 64),(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5114 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z5764 u103 103) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3724,Z7086,(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4733 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 Z1906 109),(R Z5260 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6036,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z559,(R (R Z4020 u72 72) u103 103),(R (R Z7398 u16 16) u80 80),Z559⟩,⟨Z1403,(R Z4866 u72 72),Z1403,Z1403⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5404 u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,Z6668,(R u65 Z70 65)⟩,⟨Z933,Z4306,Z7536,Z933⟩,⟨(R u29 Z1508 29),(R Z5025 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z5619,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z261,Z3563,(R Z6883 u64 64),Z261⟩,⟨(R u93 Z1077 93),(R (R Z4550 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1791,(R (R Z5156 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u49 Z2526 49),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z473,Z3793,(R (R Z7192 u16 16) u80 80),Z473⟩,⟨Z1321,(R Z4758 u72 72),Z1321,Z1321⟩,⟨Z1956,(R Z5299 u120 120),Z1956,Z1956⟩,⟨Z2746,(R (R Z6112 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z593,Z4070,(R (R Z7420 u16 16) u80 80),Z593⟩,⟨Z1421,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z1421,Z1421⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5438,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2994 u124 124),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,Z6753,(R u65 Z117 65)⟩,⟨Z981,(R Z4356 u120 120),(R Z7611 u64 64),Z981⟩,⟨(R u29 Z1556 29),(R (R Z5056 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z5663,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3619,Z6946,(R Z296 u72 72)⟩,⟨Z1128,(R Z4608 u120 120),Z1128,Z1128⟩,⟨Z1834,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1834,Z1834⟩,⟨Z2575,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2575,Z2575⟩⟩,⟨⟨Z502,Z3829,Z7251,Z502⟩,⟨Z1347,(R Z4794 u72 72),Z1347,Z1347⟩,⟨Z1983,Z5328,Z1983,Z1983⟩,⟨(R Z2781 u120 120),Z6192,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z671,Z4122,(R (R Z7450 u16 16) u80 80),Z671⟩,⟨Z1442,(R Z4929 u103 103),Z1442,Z1442⟩,⟨(R Z2214 u44 44),Z5494,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z3067 60),Z6408,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3206,Z6528,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4198,(R (R Z7479 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1476 29),Z4970,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2286 108),(R (R Z5541 u63 63) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z167,Z3465,(R Z6805 u64 64),Z167⟩,⟨(R u88 Z1016 88),Z4447,Z7745,(R u88 Z1016 88)⟩,⟨(R u88 Z1643 88),Z5096,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u108 Z2473 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3679,(R (R Z7071 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1178 88),Z4703,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1860,Z5230,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6000,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z539,Z3938,Z7311,Z539⟩,⟨Z1384,(R (R Z4830 u72 72) u103 103),Z1384,Z1384⟩,⟨Z2041,Z5380,Z2041,Z2041⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6296 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,Z6596,(R u1 Z42 1)⟩,⟨Z906,(R (R Z4251 u63 63) u127 127),Z7499,Z906⟩,⟨(R u93 Z1496 93),Z4997,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3525,Z6853,(R u65 Z226 65)⟩,⟨(R u88 Z1033 88),(R (R Z4512 u63 63) u127 127),Z7809,(R u88 Z1033 88)⟩,⟨Z1735,Z5122,Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R (R Z5782 u63 63) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,Z7093,(R u1 Z408 1)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z4737 u72 72),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1937,(R (R Z5267 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R Z2680 u120 120) u124 124),Z6058,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z563,(R Z4032 u72 72),(R (R Z7403 u16 16) u80 80),Z563⟩,⟨Z1409,(R (R Z4872 u72 72) u120 120),Z1409,Z1409⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5411 u63 63) u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2942,(R (R Z6326 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3363,(R Z6688 u64 64),(R u1 Z89 1)⟩,⟨Z953,Z4313,Z7562,Z953⟩,⟨(R u93 Z1528 93),(R (R Z5032 u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5627 u103 103),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z269,Z3572,Z6907,Z269⟩,⟨Z1095,Z4566,Z1095,Z1095⟩,⟨(R Z1814 u103 103),(R (R Z5164 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z486,Z3810,(R (R Z7197 u16 16) u80 80),Z486⟩,⟨Z1328,(R Z4768 u72 72),Z1328,Z1328⟩,⟨Z1963,(R (R Z5306 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2752,Z6138,Z2752,Z2752⟩⟩,⟨⟨(R u108 Z601 108),Z4084,(R (R Z7435 u16 16) u80 80),(R u108 Z601 108)⟩,⟨Z1425,Z4906,Z1425,Z1425⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5453 u63 63) u127 127),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u60 Z3007 60),Z6352,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z6771,(R u65 Z127 65)⟩,⟨Z986,(R (R Z4367 u63 63) u127 127),Z7697,Z986⟩,⟨(R u93 Z1580 93),(R Z5069 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R Z5682 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z302,Z3635,Z6953,Z302⟩,⟨(R u88 Z1135 88),(R (R Z4620 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1844 u44 44),Z5202,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2579 49),Z5956,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z506,Z3840,(R Z7271 u64 64),Z506⟩,⟨Z1351,(R Z4800 u72 72),Z1351,Z1351⟩,⟨Z1994,Z5347,Z1994,Z1994⟩,⟨Z2785,Z6212,Z2785,Z2785⟩⟩,⟨⟨(R Z693 u16 16),Z4134,(R (R Z7455 u16 16) u80 80),(R Z693 u16 16)⟩,⟨Z1450,Z4935,Z1450,Z1450⟩,⟨(R u108 Z2221 108),Z5501,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6428,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3150 93) 109),(R Z6448 u64 64),(R u1 Z5 1)⟩,⟨(R Z719 u80 80),(R Z4158 u103 103),(R (R Z7462 u16 16) u80 80),(R Z719 u80 80)⟩,⟨(R Z1463 u124 124),Z4943,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2235,Z5521,Z2235,Z2235⟩⟩,⟨⟨Z146,Z3439,(R (R Z6782 u16 16) u80 80),Z146⟩,⟨Z993,Z4386,Z7710,Z993⟩,⟨(R u93 Z1593 93),Z5075,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R Z5701 u63 63) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z310,Z3644,(R Z7026 u64 64),Z310⟩,⟨Z1146,(R (R Z4636 u103 103) u120 120),Z1146,Z1146⟩,⟨(R u108 Z1849 108),Z5211,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2590 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z3863,(R (R Z7294 u16 16) u80 80),Z518⟩,⟨Z1357,(R Z4811 u72 72),Z1357,Z1357⟩,⟨Z2002,(R Z5359 u120 120),Z2002,Z2002⟩,⟨Z2794,(R (R Z6234 u16 16) u80 80),Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3311 u120 120) u124 124) u127 127),Z6546,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4210,(R (R Z7484 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),(R (R Z5558 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z187,Z3493,Z6830,Z187⟩,⟨(R u88 Z1021 88),Z4462,Z7770,(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5103,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z5746 u63 63) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z354,Z3689,(R (R Z7078 u16 16) u80 80),Z354⟩,⟨(R u88 Z1184 88),(R (R (R Z4717 u63 63) u120 120) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1867,(R Z5239 u103 103),Z1867,Z1867⟩,⟨(R u60 Z2645 60),Z6016,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z546,(R Z3991 u72 72),Z7345,Z546⟩,⟨Z1391,(R (R Z4841 u72 72) u103 103),Z1391,Z1391⟩,⟨Z2046,(R Z5386 u120 120),Z2046,Z2046⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,Z6620,(R u65 Z63 65)⟩,⟨Z922,Z4262,Z7520,Z922⟩,⟨(R u29 Z1501 29),Z5010,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z5602,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3533,Z6860,Z247⟩,⟨(R u29 Z1044 29),Z4531,(R Z7817 u64 64),(R u29 Z1044 29)⟩,⟨Z1761,(R (R Z5137 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,Z7148,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R Z4746 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5283,Z1947,Z1947⟩,⟨Z2731,Z6078,Z2731,Z2731⟩⟩,⟨⟨Z573,(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),Z573⟩,⟨Z1414,(R (R Z4881 u72 72) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2122 109),Z5420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2957 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R Z6708 u64 64),(R u1 Z100 1)⟩,⟨Z960,Z4334,Z7586,Z960⟩,⟨(R u93 Z1533 93),Z5045,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5642 u63 63) u127 127),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z283,Z3595,(R (R Z6937 u16 16) u80 80),Z283⟩,⟨(R Z1117 u24 24),(R (R Z4588 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1821,Z5178,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3820,Z7204,(R u106 Z495 106)⟩,⟨Z1337,(R (R Z4780 u72 72) u120 120),Z1337,Z1337⟩,⟨Z1971,Z5314,Z1971,Z1971⟩,⟨Z2759,Z6164,Z2759,Z2759⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4105 u120 120),(R (R Z7441 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1430,Z4916,Z1430,Z1430⟩,⟨Z2203,(R Z5473 u103 103),Z2203,Z2203⟩,⟨(R (R Z3048 u124 124) u127 127),Z6367,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3180 u64 64),Z6504,(R u1 Z18 1)⟩,⟨Z724,Z4182,(R (R Z7466 u16 16) u80 80),Z724⟩,⟨(R u29 Z1469 29),(R (R Z4951 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5526,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩⟩,⟨⟨Z160,Z3455,(R (R Z6787 u16 16) u80 80),Z160⟩,⟨Z1003,(R (R Z4419 u63 63) u127 127),(R Z7731 u64 64),Z1003⟩,⟨(R (R Z1629 u16 16) u64 64),Z5082,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5716 u63 63) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z3652,(R (R Z7053 u16 16) u80 80),Z320⟩,⟨Z1167,(R (R (R Z4647 u63 63) u103 103) u127 127),Z1167,Z1167⟩,⟨(R u108 Z1853 108),Z5217,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2604 113),Z5980,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z524,Z3874,(R (R Z7301 u16 16) u80 80),Z524⟩,⟨Z1365,(R Z4816 u72 72),Z1365,Z1365⟩,⟨Z2034,Z5367,Z2034,Z2034⟩,⟨Z2810,Z6256,Z2810,Z2810⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3315 u120 120) u124 124) u127 127),Z6564,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4222 u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R Z4983 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R Z5564 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z191,Z3500,Z6839,Z191⟩,⟨Z1025,(R Z4482 u103 103),Z7774,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5110,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5757 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3716,Z7082,(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1229 88),(R (R Z4730 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z1880 45),Z5253,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2651,(R Z6028 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z555,(R Z4014 u72 72),(R Z7376 u64 64),Z555⟩,⟨Z1395,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1395,Z1395⟩,⟨Z2050,(R (R Z5393 u103 103) u120 120),Z2050,Z2050⟩,⟨(R u49 Z2907 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,Z6658,(R u65 Z67 65)⟩,⟨Z930,(R Z4283 u103 103),Z7529,Z930⟩,⟨(R u29 Z1505 29),(R Z5021 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z5611,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z255,Z3540,(R Z6873 u64 64),Z255⟩,⟨Z1065,Z4546,Z1065,Z1065⟩,⟨Z1787,(R (R Z5147 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u49 Z2523 49),(R Z5807 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z462,Z3767,Z7182,Z462⟩,⟨Z1304,(R Z4754 u72 72),Z1304,Z1304⟩,⟨Z1951,(R (R Z5288 u103 103) u120 120),Z1951,Z1951⟩,⟨Z2743,Z6096,Z2743,Z2743⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4052,(R (R Z7417 u16 16) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨Z1418,(R Z4896 u72 72),Z1418,Z1418⟩,⟨(R u106 Z2171 106),Z5432,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2989 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R (R Z6733 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z971,Z4350,Z7607,Z971⟩,⟨Z1553,(R (R Z5050 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z293,Z3616,(R (R Z6943 u16 16) u80 80),Z293⟩,⟨(R u88 Z1122 88),Z4602,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1828,Z5185,Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,Z3826,Z7221,Z499⟩,⟨Z1344,(R Z4789 u72 72),Z1344,Z1344⟩,⟨Z1975,Z5322,Z1975,Z1975⟩,⟨Z2777,(R (R Z6176 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4118 u63 63) u127 127),(R (R Z7445 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1434,Z4922,Z1434,Z1434⟩,⟨(R Z2211 u44 44),(R Z5482 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3054 60),(R Z6398 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3195,Z6518,(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4188 u63 63) u127 127),(R (R Z7476 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u29 Z1473 29),Z4961,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5531 u63 63) u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩⟩,⟨⟨Z164,Z3462,(R (R Z6791 u16 16) u80 80),Z164⟩,⟨(R Z1010 u24 24),Z4434,(R Z7740 u64 64),(R Z1010 u24 24)⟩,⟨(R u88 Z1637 88),Z5088,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u108 Z2467 108),(R Z5726 u103 103),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z340,Z3672,Z7062,Z340⟩,⟨(R Z1173 u24 24),(R (R Z4691 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1857,Z5223,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z5992,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z535,Z3878,(R (R (R Z7306 u16 16) u64 64) u80 80),Z535⟩,⟨Z1374,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1374,Z1374⟩,⟨Z2038,Z5373,Z2038,Z2038⟩,⟨(R (R Z2836 u103 103) u120 120),Z6284,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z6584,(R u1 Z39 1)⟩,⟨Z894,(R Z4240 u120 120),Z7495,Z894⟩,⟨(R u93 Z1493 93),(R (R Z4990 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z5577 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,(R Z6847 u64 64),(R u1 Z201 1)⟩,⟨Z1030,(R (R Z4509 u63 63) u127 127),(R Z7796 u64 64),Z1030⟩,⟨Z1712,Z5117,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3733,Z7089,(R (R Z378 u16 16) u24 24)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z4734 u72 72),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R Z1920 u103 103),Z5263,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u120 120),(R (R Z6042 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z560,(R Z4027 u72 72),(R (R Z7400 u16 16) u80 80),Z560⟩,⟨Z1406,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1406,Z1406⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5407 u63 63) u127 127),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,(R Z6672 u64 64),(R u65 Z71 65)⟩,⟨Z934,(R (R Z4309 u63 63) u127 127),Z7537,Z934⟩,⟨(R u29 Z1509 29),(R (R Z5028 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z5620,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z262,Z3564,(R (R Z6886 u16 16) u80 80),Z262⟩,⟨(R u93 Z1082 93),(R (R Z4551 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1811,(R Z5157 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2527 49),(R (R Z5816 u63 63) u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z476,Z3794,(R (R Z7193 u16 16) u80 80),Z476⟩,⟨Z1322,(R (R Z4760 u72 72) u103 103),Z1322,Z1322⟩,⟨Z1957,(R (R Z5302 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2748,Z6126,Z2748,Z2748⟩⟩,⟨⟨(R u108 Z595 108),Z4074,(R (R Z7421 u16 16) u80 80),(R u108 Z595 108)⟩,⟨(R u60 Z1422 60),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5441,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2999,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,(R (R Z6764 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z983,Z4362,Z7618,Z983⟩,⟨(R u29 Z1564 29),Z5062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R (R Z5671 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3620,Z6948,(R Z297 u72 72)⟩,⟨(R u88 Z1132 88),Z4615,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1837,(R (R Z5192 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z5868 u63 63) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3830,Z7259,(R u106 Z503 106)⟩,⟨Z1348,(R (R Z4795 u72 72) u120 120),Z1348,Z1348⟩,⟨Z1984,Z5338,Z1984,Z1984⟩,⟨(R Z2782 u120 120),Z6200,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z688,Z4126,(R (R Z7451 u16 16) u80 80),Z688⟩,⟨Z1444,Z4931,Z1444,Z1444⟩,⟨(R u108 Z2217 108),(R Z5495 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6412,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3207,(R Z6532 u64 64),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4200,(R (R Z7480 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),Z4973,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z5543 u103 103),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩⟩,⟨⟨Z175,Z3467,Z6809,Z175⟩,⟨Z1017,Z4450,Z7746,Z1017⟩,⟨(R u88 Z1647 88),Z5097,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2475,Z5738,Z2475,Z2475⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3680,(R (R Z7073 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1179 88),(R (R Z4705 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z1861 108),(R Z5231 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2626,Z6006,Z2626,Z2626⟩⟩,⟨⟨Z541,(R Z3976 u72 72),Z7314,Z541⟩,⟨Z1385,(R Z4833 u72 72),Z1385,Z1385⟩,⟨Z2042,(R (R Z5381 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2841,(R (R Z6298 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z6600 u64 64),(R u1 Z43 1)⟩,⟨Z907,(R (R Z4252 u63 63) u127 127),Z7512,Z907⟩,⟨(R u93 Z1497 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R (R Z5586 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3527,(R Z6855 u64 64),(R u65 Z227 65)⟩,⟨(R u88 Z1034 88),Z4514,(R Z7811 u64 64),(R u88 Z1034 88)⟩,⟨(R Z1736 u42 42),(R Z5123 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2514 113),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3758,(R Z7106 u64 64),(R u1 Z414 1)⟩,⟨Z1254,(R Z4740 u72 72),Z1254,Z1254⟩,⟨Z1940,Z5271,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6060,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,(R (R Z4036 u72 72) u120 120),(R (R Z7405 u16 16) u80 80),Z564⟩,⟨Z1410,(R Z4874 u72 72),Z1410,Z1410⟩,⟨Z2083,(R (R (R Z5414 u63 63) u120 120) u127 127),Z2083,Z2083⟩,⟨Z2946,(R (R Z6328 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,Z6692,(R u1 Z90 1)⟩,⟨Z954,Z4318,Z7564,Z954⟩,⟨(R u93 Z1529 93),(R Z5034 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R Z5630 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z270,Z3575,(R (R Z6932 u16 16) u80 80),Z270⟩,⟨Z1102,(R Z4574 u120 120),Z1102,Z1102⟩,⟨Z1815,(R Z5166 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z5828 u103 103) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z488,Z3811,(R (R Z7198 u16 16) u80 80),Z488⟩,⟨Z1329,(R Z4770 u72 72),Z1329,Z1329⟩,⟨Z1966,(R Z5308 u120 120),Z1966,Z1966⟩,⟨Z2753,Z6146,Z2753,Z2753⟩⟩,⟨⟨Z605,Z4086,(R (R Z7436 u16 16) u80 80),Z605⟩,⟨(R u60 Z1426 60),Z4907,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2180 106),Z5458,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3009 60),Z6358,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,Z6777,(R u65 Z128 65)⟩,⟨Z988,(R (R Z4368 u63 63) u127 127),(R Z7704 u64 64),Z988⟩,⟨(R u93 Z1581 93),Z5071,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z303,Z3637,Z6955,Z303⟩,⟨(R u88 Z1136 88),(R Z4627 u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1845,Z5203,Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z5958,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z3852,Z7280,Z512⟩,⟨Z1353,(R Z4804 u72 72),Z1353,Z1353⟩,⟨Z1996,(R (R Z5351 u63 63) u127 127),Z1996,Z1996⟩,⟨(R Z2786 u120 120),Z6216,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4138,(R (R Z7456 u16 16) u80 80),(R Z694 u16 16)⟩,⟨Z1451,(R (R Z4936 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u108 Z2222 108),(R (R Z5502 u63 63) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6432,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3151 93) 109),Z6496,(R u1 Z9 1)⟩,⟨(R Z720 u80 80),Z4165,(R (R Z7463 u16 16) u80 80),(R Z720 u80 80)⟩,⟨(R Z1464 u124 124),Z4946,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2241,Z5522,Z2241,Z2241⟩⟩,⟨⟨Z152,Z3451,(R (R Z6783 u16 16) u80 80),Z152⟩,⟨Z997,(R Z4408 u120 120),(R Z7711 u64 64),Z997⟩,⟨Z1606,Z5077,Z1606,Z1606⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z5704 u63 63) u120 120) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z314,Z3645,(R Z7030 u64 64),Z314⟩,⟨Z1148,(R Z4643 u103 103),Z1148,Z1148⟩,⟨Z1850,Z5213,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z3864,(R (R Z7296 u16 16) u80 80),Z519⟩,⟨Z1358,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1358,Z1358⟩,⟨Z2030,(R (R Z5362 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2797,(R (R Z6236 u16 16) u80 80),Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3312 u120 120) u124 124) u127 127),Z6548,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4211,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),Z4979,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z5560 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3495,Z6831,(R Z188 u72 72)⟩,⟨(R u88 Z1022 88),(R (R Z4466 u63 63) u127 127),Z7771,(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5104,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z357,Z3690,(R (R Z7079 u16 16) u80 80),Z357⟩,⟨Z1186,(R (R (R Z4718 u63 63) u120 120) u127 127),Z1186,Z1186⟩,⟨Z1871,Z5242,Z1871,Z1871⟩,⟨(R u60 Z2646 60),Z6020,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z548,(R Z3992 u72 72),Z7351,Z548⟩,⟨Z1392,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1392,Z1392⟩,⟨Z2047,(R (R Z5389 u63 63) u127 127),Z2047,Z2047⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6309 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,Z6624,(R u65 Z64 65)⟩,⟨Z923,Z4274,(R Z7521 u64 64),Z923⟩,⟨(R u29 Z1502 29),(R (R Z5011 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z5606,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z249,Z3534,Z6861,Z249⟩,⟨(R u29 Z1050 29),Z4535,(R Z7836 u64 64),(R u29 Z1050 29)⟩,⟨Z1765,Z5142,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3763,(R Z7151 u64 64),Z455⟩,⟨(R u93 Z1287 93),(R (R Z4747 u72 72) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,(R (R Z5284 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2734,Z6080,Z2734,Z2734⟩⟩,⟨⟨Z579,(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R Z7412 u16 16) u80 80),Z579⟩,⟨Z1415,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1415,Z1415⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5427 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u60 Z2959 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,(R Z6712 u64 64),(R u1 Z101 1)⟩,⟨Z962,Z4336,(R Z7587 u64 64),Z962⟩,⟨(R u93 Z1534 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5643 u120 120),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z290,Z3613,(R (R Z6938 u16 16) u80 80),Z290⟩,⟨(R Z1118 u24 24),(R Z4589 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1822,(R Z5179 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R Z5853 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z496,Z3821,Z7205,Z496⟩,⟨Z1341,(R Z4782 u72 72),Z1341,Z1341⟩,⟨Z1972,Z5315,Z1972,Z1972⟩,⟨Z2768,(R Z6168 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4106 u120 120),(R (R Z7442 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1431 60),(R Z4917 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2204,Z5475,Z2204,Z2204⟩,⟨(R Z3049 u124 124),Z6378,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3181 u64 64),Z6510,(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R (R Z4185 u63 63) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z4952,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2273 108),Z5527,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z161,Z3456,(R (R Z6788 u16 16) u80 80),Z161⟩,⟨Z1004,(R (R Z4420 u63 63) u127 127),Z7733,Z1004⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5083,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5719,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z321,Z3654,Z7054,Z321⟩,⟨(R Z1169 u24 24),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,(R Z5218 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z5986,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z525,Z3875,(R (R Z7302 u16 16) u80 80),Z525⟩,⟨Z1368,(R Z4820 u72 72),Z1368,Z1368⟩,⟨Z2035,Z5368,Z2035,Z2035⟩,⟨(R Z2813 u63 63),Z6260,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3316 u120 120) u124 124),(R Z6568 u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4224 u103 103),Z7490,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z4985,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3501,Z6840,(R Z192 u72 72)⟩,⟨(R u88 Z1026 88),Z4491,(R Z7775 u64 64),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5111 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z5760 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3719,Z7084,(R Z375 u16 16)⟩,⟨(R u88 Z1232 88),(R (R Z4731 u63 63) u127 127),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u45 Z1885 45),(R (R Z5257 u63 63) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2670,Z6030,Z2670,Z2670⟩⟩,⟨⟨Z556,(R Z4015 u72 72),(R Z7387 u64 64),Z556⟩,⟨Z1396,(R (R Z4860 u72 72) u103 103),Z1396,Z1396⟩,⟨Z2053,(R (R (R Z5396 u63 63) u103 103) u127 127),Z2053,Z2053⟩,⟨(R u49 Z2908 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,Z6660,(R u65 Z68 65)⟩,⟨Z931,Z4296,Z7533,Z931⟩,⟨(R u29 Z1506 29),Z5023,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z5613 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z258,Z3542,(R Z6880 u64 64),Z258⟩,⟨(R u93 Z1070 93),Z4547,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,(R Z5153 u120 120),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z5809,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z465,Z3773,(R (R Z7188 u16 16) u80 80),Z465⟩,⟨Z1307,(R Z4755 u72 72),Z1307,Z1307⟩,⟨Z1953,(R Z5290 u103 103),Z1953,Z1953⟩,⟨Z2744,(R Z6100 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4062,(R (R Z7418 u16 16) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨Z1419,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1419,Z1419⟩,⟨(R u106 Z2172 106),(R Z5435 u103 103),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2990,(R (R Z6343 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,(R Z6747 u64 64),(R u65 Z115 65)⟩,⟨Z979,Z4351,Z7609,Z979⟩,⟨(R u29 Z1554 29),(R Z5052 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5658,Z2382,Z2382⟩⟩,⟨⟨(R Z294 u72 72),Z3617,(R (R Z6944 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u88 Z1124 88),Z4603,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1830,(R (R Z5186 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3827,Z7242,(R u106 Z500 106)⟩,⟨Z1345,(R (R Z4791 u72 72) u103 103),Z1345,Z1345⟩,⟨Z1976,(R Z5323 u120 120),Z1976,Z1976⟩,⟨Z2778,Z6180,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4119 u63 63) u127 127),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,Z4923,Z1440,Z1440⟩,⟨(R Z2212 u44 44),(R (R Z5484 u103 103) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3056 60),(R Z6400 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3197,Z6520,(R u65 Z23 65)⟩,⟨Z750,Z4191,(R (R Z7477 u16 16) u80 80),Z750⟩,⟨(R u29 Z1474 29),(R (R Z4965 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5537,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩⟩,⟨⟨Z165,Z3463,(R (R (R Z6792 u16 16) u64 64) u80 80),Z165⟩,⟨(R Z1014 u24 24),Z4436,Z7742,(R Z1014 u24 24)⟩,⟨Z1639,Z5091,Z1639,Z1639⟩,⟨Z2469,(R Z5727 u103 103),Z2469,Z2469⟩⟩,⟨⟨Z343,Z3675,(R (R Z7068 u16 16) u80 80),Z343⟩,⟨(R u88 Z1175 88),(R (R Z4692 u63 63) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1858 108),Z5225,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2615 113),Z5996,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z536,Z3879,Z7307,Z536⟩,⟨Z1380,(R Z4827 u72 72),Z1380,Z1380⟩,⟨Z2039,(R Z5374 u103 103),Z2039,Z2039⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6288,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,Z6588,(R u1 Z40 1)⟩,⟨Z901,Z4247,Z7497,Z901⟩,⟨(R u93 Z1494 93),Z4991,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R (R Z5580 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z218,Z3512,Z6848,Z218⟩,⟨Z1031,(R (R Z4510 u63 63) u127 127),Z7804,Z1031⟩,⟨(R Z1733 u42 42),(R Z5119 u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2511 113),(R (R Z5778 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3735,Z7091,(R (R Z379 u16 16) u24 24)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4735 u72 72),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1924,(R Z5264 u120 120),Z1924,Z1924⟩,⟨(R Z2678 u124 124),(R (R Z6044 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z561,(R Z4030 u72 72),(R (R Z7401 u16 16) u80 80),Z561⟩,⟨Z1407,(R (R Z4868 u72 72) u103 103),Z1407,Z1407⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5408 u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z6676,Z87⟩,⟨Z936,(R (R Z4310 u63 63) u127 127),(R Z7556 u64 64),Z936⟩,⟨(R u29 Z1510 29),(R Z5030 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R (R Z5624 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3566,(R (R Z6902 u16 16) u80 80),Z263⟩,⟨(R u93 Z1083 93),(R (R Z4552 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5159,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R Z5823 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3799,(R (R Z7194 u16 16) u80 80),(R Z483 u42 42)⟩,⟨Z1323,(R Z4763 u72 72),Z1323,Z1323⟩,⟨Z1961,(R Z5303 u120 120),Z1961,Z1961⟩,⟨Z2749,Z6132,Z2749,Z2749⟩⟩,⟨⟨Z599,Z4077,(R (R (R Z7422 u16 16) u64 64) u80 80),Z599⟩,⟨(R u60 Z1423 60),Z4904,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5442 u63 63) u127 127),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u60 Z3002 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3424,Z6766,(R u65 Z125 65)⟩,⟨Z984,Z4363,Z7689,Z984⟩,⟨(R u29 Z1565 29),(R Z5065 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z5675,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3632,Z6949,(R Z299 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z4618 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1839 u44 44),Z5196,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2577 49),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3831,(R Z7264 u64 64),(R u106 Z504 106)⟩,⟨Z1349,(R (R (R Z4798 u63 63) u72 72) u127 127),Z1349,Z1349⟩,⟨Z1986,(R (R Z5339 u63 63) u127 127),Z1986,Z1986⟩,⟨(R Z2783 u120 120),Z6204,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z689,Z4128,(R (R (R Z7452 u16 16) u64 64) u80 80),Z689⟩,⟨Z1445,Z4932,Z1445,Z1445⟩,⟨(R u108 Z2219 108),(R (R Z5498 u63 63) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6416,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3208,Z6536,(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z4202,(R (R Z7481 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1479 29),Z4974,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2297 45),(R (R Z5550 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z176,Z3488,Z6810,Z176⟩,⟨Z1018,Z4452,(R Z7747 u64 64),Z1018⟩,⟨(R u88 Z1650 88),(R Z5098 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u108 Z2478 108),(R (R Z5742 u63 63) u127 127),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3684,(R (R Z7074 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1180 88),(R (R Z4706 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z1862 108),Z5233,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2628,Z6008,Z2628,Z2628⟩⟩,⟨⟨Z543,(R Z3983 u72 72),Z7316,Z543⟩,⟨Z1388,(R (R Z4834 u72 72) u120 120),Z1388,Z1388⟩,⟨Z2043,(R Z5382 u103 103),Z2043,Z2043⟩,⟨Z2843,(R (R Z6300 u16 16) u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,Z6606,(R u1 Z44 1)⟩,⟨Z908,Z4254,Z7513,Z908⟩,⟨(R u93 Z1498 93),(R Z5004 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z5587,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,Z6857,(R u65 Z232 65)⟩,⟨Z1035,Z4518,Z7812,Z1035⟩,⟨(R Z1737 u42 42),Z5125,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2515 113),(R (R Z5788 u63 63) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3759,Z7120,(R u1 Z415 1)⟩,⟨(R u29 Z1255 29),(R Z4741 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R (R Z5276 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6068,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,(R Z4043 u72 72),(R (R Z7406 u16 16) u80 80),Z565⟩,⟨Z1411,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1411,Z1411⟩,⟨(R Z2107 u42 42),(R (R Z5417 u63 63) u127 127),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z2947 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z6696,(R u1 Z91 1)⟩,⟨Z957,Z4322,(R Z7566 u64 64),Z957⟩,⟨(R u93 Z1530 93),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z272,Z3585,(R (R Z6933 u16 16) u80 80),Z272⟩,⟨Z1113,(R Z4576 u120 120),Z1113,Z1113⟩,⟨(R Z1817 u103 103),(R Z5167 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R Z5830 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3813,(R (R Z7199 u16 16) u80 80),(R u106 Z489 106)⟩,⟨Z1330,(R Z4774 u72 72),Z1330,Z1330⟩,⟨Z1967,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1967,Z1967⟩,⟨Z2754,Z6148,Z2754,Z2754⟩⟩,⟨⟨(R u108 Z606 108),Z4088,(R (R Z7438 u16 16) u80 80),(R u108 Z606 108)⟩,⟨Z1427,Z4910,Z1427,Z1427⟩,⟨(R u106 Z2182 106),Z5459,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3025 u63 63),Z6360,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R Z6778 u64 64),(R u65 Z129 65)⟩,⟨Z989,Z4370,Z7707,Z989⟩,⟨(R u93 Z1582 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z305,Z3639,Z6957,Z305⟩,⟨(R u88 Z1137 88),(R Z4628 u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1846 108),(R Z5204 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),Z5960,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z513,Z3854,(R Z7282 u64 64),Z513⟩,⟨Z1354,(R (R Z4805 u72 72) u103 103),Z1354,Z1354⟩,⟨Z1998,(R Z5355 u103 103),Z1998,Z1998⟩,⟨Z2787,Z6224,Z2787,Z2787⟩⟩,⟨⟨(R Z695 u16 16),Z4142,(R (R Z7458 u16 16) u80 80),(R Z695 u16 16)⟩,⟨Z1453,Z4937,Z1453,Z1453⟩,⟨(R u108 Z2223 108),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6440,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35996 ok35996)

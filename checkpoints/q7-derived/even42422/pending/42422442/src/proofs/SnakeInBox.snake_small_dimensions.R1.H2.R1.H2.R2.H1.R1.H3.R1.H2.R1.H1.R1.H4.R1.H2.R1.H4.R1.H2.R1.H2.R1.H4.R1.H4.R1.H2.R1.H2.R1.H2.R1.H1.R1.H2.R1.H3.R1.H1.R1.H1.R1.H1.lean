import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s21363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908816) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 8560117993903508357140) (lf 855771350710796430) (lf 855771350710796430)) (lf 48933166964745) (lf 13282160193960349040712)) (node (node (lf 79791760605869319544422404) (lf 100066832859176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 140749837434936) (lf 128105521160357) (lf 128105521160357)) (lf 14295916691) (lf 1990771)) (node (node (lf 9346855575561) (lf 16510050422) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030849705) (lf 1044943977013116998) (lf 132503030849705) (lf 132503030849705)) (lf 53332287348761) (lf 3293455)) (node (node (lf 87421443301511) (lf 9445777875628221857800) (lf 87421443301511) (lf 87421443301511)) (lf 11511025036863824265240) (lf 1585320401457348696) (lf 3375445))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (node (lf 810742502202318980) (lf 135249997512726) (lf 810742502202318980) (lf 810742502202318980)) (lf 119310502125705) (lf 1941613)) (node (node (lf 1138699) (lf 116559775957036) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 127557845188696) (lf 11745452171) (lf 11745452171)) (lf 117112149942421) (lf 16443547861)) (node (node (lf 12013707411) (lf 82472499068936) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 9445705851019532632132) (lf 64324987412517) (lf 64324987412517)) (lf 123709622395033) (lf 3359007)) (node (node (lf 7896026205551422750854) (lf 7305658327697637818380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564843) (lf 1990885) (lf 3490145))) (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 107763145932836) (lf 100617059360903) (lf 100617059360903)) (lf 1925323) (lf 16175194347)) (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 140753863966836) (lf 130304007577765) (lf 130304007577765)) (lf 1761367) (lf 17248919773)) (node (node (lf 99516339626131) (lf 130851011411976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319140) (lf 9445831962804215513176) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1827027) (lf 3391789)) (node (node (lf 119307280507017) (lf 107761669537806) (lf 119307280507017) (lf 119307280507017)) (lf 12819292319) (lf 15638241477) (lf 3482023))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 13288996934) (lf 57727112224777) (lf 57727112224777)) (lf 1958031) (lf 141303419363565)) (node (node (lf 87420906365067) (lf 117661166649416) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 972874287676063782) (lf 97318524477583) (lf 97318524477583)) (lf 135804250415255) (lf 3195139)) (node (node (lf 7822230220957885309060) (lf 7969822176946659196936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 135802505339063) (lf 14832803997) (lf 3195205)) (node (node (lf 1269907) (lf 11812372500) (lf 1269907) (lf 1269907)) (lf 1468220762355195910) (lf 7986798663) (lf 83572547584016)))) (node (node (node (node (lf 1138821) (lf 116557896908816) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 8707908119275567382548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57729259970569) (lf 132506789404841)) (node (node (lf 110511187370119) (lf 109962437656616) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289417) (lf 129755526299716) (lf 128104984289417) (lf 128104984289417)) (lf 1744981) (lf 16577896691)) (node (node (lf 79724190736521) (lf 1153049058358591592) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080961229026295952) (lf 1062968271127281752) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 48933972287513) (lf 3490065)) (node (node (lf 118207768879239) (lf 9445831918823750402056) (lf 118207768879239) (lf 118207768879239)) (lf 101716973658265) (lf 1585337444088905816) (lf 3359063))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 9445480645749396258838) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13490495625) (lf 16175177963)) (node (node (lf 13624254603) (lf 117659421818926) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 135254426697816) (lf 1417261) (lf 1417261)) (lf 134704738771141) (lf 2023543)) (node (node (lf 14161436819) (lf 7969669054559328321544) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 8707836089169320017990) (lf 64325255864341) (lf 64325255864341)) (lf 1008925627771322520) (lf 3522847)) (node (node (lf 48929945346069) (lf 7305793435686459179020) (lf 48929945346069) (lf 48929945346069)) (lf 104465551409306) (lf 133056612319460) (lf 3195235))) (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583082487942) (lf 135250937036836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1495245658788495372) (lf 16175194287)) (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 9445480653445977653284) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 65426781003799) (lf 17181802716)) (node (node (lf 117108525703317) (lf 8707601867903835865096) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 9445831971600308535400) (lf 1499191) (lf 1499191)) (lf 999920077649821850) (lf 3408183)) (node (node (lf 119309428007061) (lf 129751902421006) (lf 119309428007061) (lf 119309428007061)) (lf 6778691653) (lf 15906676901) (lf 3252619))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 15973351534) (lf 92919941079177) (lf 92919941079177)) (lf 1071978770662473870) (lf 132507192074417)) (node (node (lf 96217938927759) (lf 1153006725885853704) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 9445705834526858215462) (lf 105015105872015) (lf 105015105872015)) (lf 135804116066455) (lf 3293443)) (node (node (lf 47832447000599) (lf 8560172030501967134728) (lf 47832447000599) (lf 47832447000599)) (lf 135801968320663) (lf 6510338079) (lf 3162439)) (node (node (lf 10478164998020038606860) (lf 118757188632596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 14430052551) (lf 16577798375) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (node (lf 10773348923201055662084) (lf 11812388886) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 13490512069) (lf 1049465172316979368)) (node (node (lf 92919001391241) (lf 7822203208151649861676) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560081976655523119240) (lf 140750642741316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 64327403610133) (lf 16577880243)) (node (node (lf 11879456911) (lf 9445363544462503018504) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 7969885253729721565240) (lf 12282405043) (lf 12282405043)) (lf 123709622509781) (lf 3211543)) (node (node (lf 100615985488007) (lf 101164465455116) (lf 100615985488007) (lf 100615985488007)) (lf 101717040758936) (lf 17248821469) (lf 3211609))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109426215) (lf 7969822184643240591382) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 15638143177) (lf 132507057823917)) (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059404) (lf 134155988795496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 121510330671253) (lf 135805995245751)) (node (node (lf 29139004497941) (lf 91268592222216) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 9445777909713082318918) (lf 99517816152213) (lf 99517816152213)) (lf 778315) (lf 3309861)) (node (node (lf 31337759285257) (lf 8707908114877520871436) (lf 31337759285257) (lf 31337759285257)) (lf 1564735) (lf 7047258149) (lf 3211625))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174565) (lf 107763280150566) (lf 31338833174565) (lf 31338833174565)) (lf 1663175) (lf 1974385)) (node (node (lf 774704907479523466) (lf 123159530176596) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 1044931881579905060) (lf 1433647) (lf 1433647)) (lf 103367511432038389123694614) (lf 1720445433782452286)) (node (node (lf 99516339626117) (lf 8707610875103090622472) (lf 99516339626117) (lf 99516339626117)) (lf 65424633159703) (lf 6510321693) (lf 3277113)) (node (node (lf 972878684850667668) (lf 972874286065451022) (lf 972878684850667668) (lf 972878684850667668)) (lf 125908377182341) (lf 1892455) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 117658348077086) (lf 22541129293831) (lf 22541129293831)) (node (lf 128104984289447) (lf 107764488110136) (lf 128104984289447) (lf 128104984289447)) (lf 1974497) (lf 17248952557)) (node (node (lf 10671480971) (lf 11141341222) (lf 10671480971) (lf 10671480971)) (node (lf 8781442908838841073806) (lf 1044936280431722552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076770979996205891734) (lf 3514795)) (node (node (lf 47832447049751) (lf 8560181037701221892104) (lf 47832447049751) (lf 47832447049751)) (lf 9076626847213796245654) (lf 15101321431) (lf 3293511)) (node (node (lf 990878240020267148) (lf 135249863294996) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430036103) (lf 16040911047) (lf 6420241635954756255760)))) (node (node (node (node (lf 1409359877) (lf 6420241640352802766872) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 118757322850326) (lf 95119098552453) (lf 95119098552453)) (lf 14564270279) (lf 16040960235)) (node (node (lf 7379454313395251101828) (lf 116559775957036) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 130855172161606) (lf 3154485291) (lf 3154485291)) (lf 102762974726248130400632852) (lf 13724904574675183108148)) (node (node (lf 11879456905) (lf 6789068426640514777096) (lf 11879456905) (lf 11879456905)) (node (lf 16308953267) (lf 9076770962947600744504) (lf 16308953267) (lf 16308953267)) (lf 123709622509721) (lf 3440925)) (node (node (lf 7895918115861830975622) (lf 127552744914956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 499755) (lf 942183) (lf 3318163))) (node (node (node (lf 11074183301) (lf 6420241642551826022428) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 9445705825730765193238) (lf 100617059377319) (lf 100617059377319)) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 3020038157) (lf 1474612) (lf 3020038157) (lf 3020038157)) (node (lf 130304007577771) (lf 140753327095916) (lf 130304007577771) (lf 130304007577771)) (lf 9003002018649834406036) (lf 135805928128694)) (node (node (lf 83418980840614172431630340) (lf 108860778528776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 9445777919608686968920) (lf 134702591025317) (lf 134702591025317)) (lf 1827037) (lf 3227943)) (node (node (lf 84122774184073) (lf 90169483231246) (lf 84122774184073) (lf 84122774184073)) (lf 4228243487) (lf 7852564517) (lf 3285391))) (node (node (node (lf 10134560903) (lf 94568603549726) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 135251071254566) (lf 57728185999399) (lf 57728185999399)) (lf 1958087) (lf 1657395039200723052)) (node (node (lf 17043571204103) (lf 131955757547606) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524510375) (lf 9445705833427346587684) (lf 97318524510375) (lf 97318524510375)) (lf 122610110881991) (lf 17248952545)) (node (node (lf 7822122132367603810436) (lf 891809492369981448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107957911) (lf 15101305045) (lf 3522875)) (node (node (lf 237595) (lf 82473304375316) (lf 237595) (lf 237595)) (lf 1026937276696404100) (lf 7047274535) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 95668786282536) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222821) (lf 129754720993336) (lf 101716705222821) (lf 101716705222821)) (lf 1728595) (lf 141303419314353)) (node (node (lf 11745222791) (lf 14496784472) (lf 11745222791) (lf 11745222791)) (node (lf 97318524526761) (lf 1044942877501489220) (lf 97318524526761) (lf 97318524526761)) (lf 53332287348821) (lf 3260681)) (node (node (lf 84023517546408279848181766) (lf 8707836055084459556872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 31339772813353) (lf 14967038111) (lf 3440973)) (node (node (lf 1302559) (lf 8560027921910960783380) (lf 1302559) (lf 1302559)) (lf 48933166964805) (lf 15503777959) (lf 95667175669776))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (node (lf 999886538786652302) (lf 9445624759837960749076) (lf 999886538786652302) (lf 999886538786652302)) (lf 57729259986953) (lf 13282160193960349040680)) (node (node (lf 79791760605869320014209030) (lf 1376296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 108864805060676) (lf 128104447385737) (lf 128104447385737)) (lf 16309215443) (lf 7986913395)) (node (node (lf 149534722342924) (lf 17180917787) (lf 149534722342924) (lf 149534722342924)) (node (lf 132503030833321) (lf 1062958375522631750) (lf 132503030833321) (lf 132503030833321)) (lf 48934106505241) (lf 3375377)) (node (node (lf 100615985504407) (lf 8781713103371979554824) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974313) (lf 12987084341976450695256) (lf 3391829))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631073957) (lf 140747555733526) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 128106595147913) (lf 7315742765)) (node (node (lf 1006739467) (lf 100067235512366) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 129756868477016) (lf 15772016811) (lf 15772016811)) (lf 134704470319253) (lf 16443547829)) (node (node (lf 14161191059) (lf 6124994647185017716744) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 8707908145663846449220) (lf 33538930286629) (lf 33538930286629)) (lf 1008925627905638600) (lf 3408159)) (node (node (lf 1253401) (lf 7969741114352389636108) (lf 1253401) (lf 1253401)) (lf 1564827) (lf 1925351) (lf 3514795))) (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 108862657576996) (lf 127005875364007) (lf 127005875364007)) (lf 1663115) (lf 132507192090799)) (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 140753998184566) (lf 130304007577741) (lf 130304007577741)) (lf 65426915254343) (lf 140753864851676)) (node (node (lf 117108525670547) (lf 135249057988616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319124) (lf 9445840970003470270552) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1827019) (lf 3506477)) (node (node (lf 119309428007063) (lf 108861181181966) (lf 119309428007063) (lf 119309428007063)) (lf 12819226783) (lf 15638241445) (lf 3359091))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 14496956504) (lf 57728185999369) (lf 57728185999369)) (lf 16040681671) (lf 16175194349)) (node (node (lf 96216999387275) (lf 117661971955796) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 1044931881714122790) (lf 131403519221927) (lf 131403519221927)) (lf 135804116164807) (lf 3219847)) (node (node (lf 1237015) (lf 8560117987306438590472) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 1810589) (lf 3260741)) (node (node (lf 1269899) (lf 101165002326036) (lf 1269899) (lf 1269899)) (lf 1468229558448218118) (lf 7986798631) (lf 83572547584016)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 9445777882225291624468) (lf 29140078370853) (lf 29140078370853)) (lf 57730333745161) (lf 1080992019110461640)) (node (node (lf 110512261111943) (lf 117659019165736) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 130855037943876) (lf 128105521160329) (lf 128105521160329)) (lf 46734814781461) (lf 16443662547)) (node (node (lf 97316511015053) (lf 76974940848136) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080961228892078224) (lf 1071975470382039128) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 53332287234073) (lf 3522833)) (node (node (lf 118209782161559) (lf 9445840926023005159432) (lf 118209782161559) (lf 118209782161559)) (lf 833265998702641304) (lf 15101321433) (lf 3424599))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 828759098526203926) (lf 1368103) (lf 1368103)) (lf 128107668906181) (lf 132507057873069)) (node (node (lf 11476787339) (lf 1425454) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 140751984918616) (lf 59926403964965) (lf 59926403964965)) (lf 119311307415701) (lf 7986896983)) (node (node (lf 7748434236364146507923) (lf 8707538817509052563464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 9076770970644182138950) (lf 64325524299813) (lf 64325524299813)) (lf 778333) (lf 3178789)) (node (node (lf 31337759301641) (lf 7969876222341210996748) (lf 31337759301641) (lf 31337759301641)) (lf 4094074925) (lf 7315726437) (lf 3309923))) (node (node (node (lf 1543626759) (lf 1277980) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981128999046) (lf 140748495257636) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1495254454881517580) (lf 16040943791)) (node (node (lf 95118293049477) (lf 131953610063926) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 828759099465728036) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 65426780905495) (lf 16376496348)) (node (node (lf 99516071190661) (lf 9445471630853560107016) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 9445840978799563292776) (lf 31339772698647) (lf 31339772698647)) (lf 1810525) (lf 3424567)) (node (node (lf 119309428007049) (lf 130851414065166) (lf 119309428007049) (lf 119309428007049)) (lf 5704818693) (lf 16443547845) (lf 3277175))) (node (node (node (lf 7305658333200028598407) (lf 1294366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 16376004724) (lf 128104447402149) (lf 128104447402149)) (lf 1843401) (lf 17248952559)) (node (node (lf 10671497359) (lf 10403037198) (lf 10671497359) (lf 10671497359)) (node (lf 131403384938639) (lf 8707908129171172032550) (lf 131403384938639) (lf 131403384938639)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 47830836371475) (lf 8707745983091911983112) (lf 47830836371475) (lf 47830836371475)) (lf 7010591510958326464662) (lf 778327) (lf 3211591)) (node (node (lf 85837127663780156267462668) (lf 127553281785876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 13490512007) (lf 15638257863) (lf 86871082516496)))) (node (node (node (node (lf 80273610948740) (lf 92369177608216) (lf 80273610948740) (lf 80273610948740)) (node (lf 10773348927599102173188) (lf 101165136543766) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 119310502125765) (lf 1080992019110232232)) (node (node (lf 110512261243017) (lf 98967589650476) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 118760544075846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 64327135043605) (lf 16309182643)) (node (node (lf 97316510998665) (lf 8707502788712033533960) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 8560181064089500958776) (lf 12148170899) (lf 12148170899)) (lf 119311441764553) (lf 3277079)) (node (node (lf 118208171532423) (lf 107761535320076) (lf 118208171532423) (lf 118208171532423)) (lf 101716906541208) (lf 17248821465) (lf 3277145))) (node (node (node (lf 10000375941) (lf 7822131141761518780444) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 8560117995003019984918) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 14564270217) (lf 16175177901)) (node (node (lf 24740957888523) (lf 100067638165556) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532865973856010252) (lf 135255500439656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 134704470204565) (lf 135805189939383)) (node (node (lf 46731190542357) (lf 11812274184) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 9445840960107865620550) (lf 134702322573477) (lf 134702322573477)) (lf 680011) (lf 3326245)) (node (node (lf 48929945329673) (lf 9445777877827245113356) (lf 48929945329673) (lf 48929945329673)) (lf 4228309039) (lf 7315693637) (lf 3309929))) (node (node (node (lf 4764917767) (lf 7379454321087469649950) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 108862791794726) (lf 22542605918217) (lf 22542605918217)) (lf 1958091) (lf 62129856946281)) (node (node (lf 774704907479523460) (lf 131955623329876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34637770711055) (lf 7969876235535350530084) (lf 34637770711055) (lf 34637770711055)) (lf 119311441748167) (lf 1720439936224313406)) (node (node (lf 117108525670533) (lf 9445480638052814864392) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730989123407855638) (lf 761941) (lf 3359035)) (node (node (lf 7969822186296669536392) (lf 8707836058382994440206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 125358554284229) (lf 7449944167) (lf 3416479))) (node (node (node (lf 40133315338247) (lf 131951999451166) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168335497) (lf 108863999754296) (lf 101716168335497) (lf 101716168335497)) (lf 1843345) (lf 141303419347121)) (node (node (lf 11745222795) (lf 1441947) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 1107986675215024184) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9076798002144061472918) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 8707754990291166740488) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9076653869361651826838) (lf 1843423) (lf 3342663)) (node (node (lf 120956816408724) (lf 140747421515796) (lf 120956816408724) (lf 120956816408724)) (lf 15503777927) (lf 16040911015) (lf 94567664025616)))) (node (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 127553416003606) (lf 99517145063557) (lf 99517145063557)) (lf 15638012103) (lf 15906726091)) (node (node (lf 7379454317793297612932) (lf 117659287601196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745468587) (lf 134153707094086) (lf 11745468587) (lf 11745468587)) (lf 119311307530437) (lf 13724904574675183108148)) (node (node (lf 792713258540826760) (lf 7969660047360073564168) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089971177462849682) (lf 7969885260326791331908) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 119311441666201) (lf 3473693)) (node (node (lf 7896026205551489900690) (lf 129751768203276) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 516139) (lf 1594336947366314084) (lf 3375457))) (node (node (node (lf 13221666949) (lf 7379472334386467536924) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 91270471270436) (lf 96218610196615) (lf 96218610196615)) (lf 1663051) (lf 7584211051)) (node (node (lf 24740957888517) (lf 7896107282434980642868) (lf 24740957888517) (lf 24740957888517)) (node (lf 95119232770189) (lf 135255903092846) (lf 95119232770189) (lf 95119232770189)) (lf 9002984002601856041108) (lf 1112522164304265398)) (node (node (lf 86321931657363) (lf 118756383326216) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 8781713147352444665944) (lf 134702591025301) (lf 134702591025301)) (lf 1810643) (lf 3309863)) (node (node (lf 101715094462613) (lf 91268994875406) (lf 101715094462613) (lf 101715094462613)) (lf 516143) (lf 6778560549) (lf 3375473))) (node (node (node (lf 11208302727) (lf 95668115193886) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 140748629475366) (lf 57727112241161) (lf 57727112241161)) (lf 1630351) (lf 1657395039200723048)) (node (node (lf 25840603766799) (lf 1753174) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 8707908128071660404772) (lf 97318524510351) (lf 97318524510351)) (lf 122610110881943) (lf 17248944352)) (node (node (lf 7822230220957885309074) (lf 972874285662797832) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 135802102669491) (lf 1843421) (lf 3350935)) (node (node (lf 253979) (lf 6789077440436839301140) (lf 253979) (lf 253979)) (lf 125358554259588) (lf 7986864231) (lf 3441023))) (node (node (node (lf 79790579942186610048679940) (lf 98967321215016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 130854232637496) (lf 97318121808009) (lf 97318121808009)) (lf 5839167571) (lf 16175145137)) (node (node (lf 11745353871) (lf 15570526312) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 1071964475265761348) (lf 97318524526737) (lf 97318524526737)) (lf 48934106603593) (lf 3293449)) (node (node (lf 87421443301523) (lf 9076770936559321677832) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 1826975) (lf 3457357)) (node (node (lf 10551960982613777399830) (lf 7231952420594004721684) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57729259987013) (lf 9076870068535266164902) (lf 95667175669776))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1179664) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 999903581552459926) (lf 8707836061681529323540) (lf 999903581552459926) (lf 999903581552459926)) (lf 57730333745221) (lf 108807456308923179341512744)) (node (node (lf 79791760605869320014209028) (lf 7896107275837910876200) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716705222793) (lf 118760409858116) (lf 101716705222793) (lf 101716705222793)) (lf 14430134419) (lf 7852679219)) (node (node (lf 149534722342920) (lf 17181139072) (lf 149534722342920) (lf 149534722342920)) (node (lf 8855234388183685070992) (lf 1107994371796418630) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53332287332425) (lf 3408145)) (node (node (lf 118208171548823) (lf 9003074032256896827400) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974297) (lf 1585337444088922204) (lf 3424597))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284316102788) (lf 792724803948953622) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14564270277) (lf 7584194605)) (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 130856380121176) (lf 15771984011) (lf 15771984011)) (lf 121510599237829) (lf 16443416757)) (node (node (lf 12013723795) (lf 6789077433839769534472) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 9445777908613570691140) (lf 31339638464533) (lf 31339638464533)) (lf 1008925627905638552) (lf 3473695)) (node (node (lf 13745439023113) (lf 891809492638416908) (lf 13745439023113) (lf 13745439023113)) (lf 1466539) (lf 1990887) (lf 3539297))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (node (lf 819750800968704134) (lf 118758262374436) (lf 819750800968704134) (lf 819750800968704134)) (lf 7315480645) (lf 16175194343)) (node (node (lf 86321394720901) (lf 1490998) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 792724804888477732) (lf 130303739076749) (lf 130303739076749)) (lf 48934106488855) (lf 17181868268)) (node (node (lf 86321931657349) (lf 140746616209416) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098977826827436180) (lf 8781713156148537688168) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1728715) (lf 3277107)) (node (node (lf 101715094446217) (lf 118756785979406) (lf 101715094446217) (lf 101715094446217)) (lf 105015575691422) (lf 16443613413) (lf 3539315))) (node (node (node (lf 11208417415) (lf 116558836432926) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 15570698344) (lf 97318121824421) (lf 97318121824421)) (lf 13624729743) (lf 141303419363561)) (node (node (lf 9731956875) (lf 131955757547606) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155279) (lf 1107982276497424422) (lf 105015240155279) (lf 105015240155279)) (lf 118211661586583) (lf 3227907)) (node (node (lf 30238650343447) (lf 7305793433487435923464) (lf 30238650343447) (lf 30238650343447)) (lf 135802102669479) (lf 6510338135) (lf 3293509)) (node (node (lf 10478164980977407000588) (lf 107762072190996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12027736550504451858438) (lf 6912794663) (lf 7379400270195359711248)))) (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (node (lf 10773132750418941878276) (lf 90170020102166) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12101532535098123534404) (lf 1080992019110461608)) (node (node (lf 92919001325701) (lf 95669054717996) (lf 92919001325701) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 134153572876356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 64327403610181) (lf 16443662515)) (node (node (lf 97316511015049) (lf 7231754255613330292744) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 1108004267401068632) (lf 3691421747) (lf 3691421747)) (lf 12691792317210438565912) (lf 3277077)) (node (node (lf 100615985488019) (lf 81373255860236) (lf 100615985488019) (lf 100615985488019)) (lf 101717040857256) (lf 17248821471) (lf 3490135))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 1107982275423682582) (lf 30239724216359) (lf 30239724216359)) (lf 119310502109321) (lf 15906726061)) (node (node (lf 13624270987) (lf 116559910174766) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 129757942218856) (lf 59926403915789) (lf 59926403915789)) (lf 134704738771093) (lf 7986667575)) (node (node (lf 1220629) (lf 9445408580458776805384) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9445705852119044259910) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 3195173)) (node (node (lf 48929945346057) (lf 8707836057283482812428) (lf 48929945346057) (lf 48929945346057)) (lf 4094074909) (lf 7852597349) (lf 3342691))) (node (node (node (lf 2617368583) (lf 116558702215196) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652230) (lf 11812519974) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1495254456089526284) (lf 16040911023)) (node (node (lf 702640716170477700) (lf 1638472) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062944631225090188) (lf 891809494249029668) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215151174) (lf 8658018415)) (node (node (lf 117108257235077) (lf 792724803009429512) (lf 117108257235077) (lf 117108257235077)) (lf 65424767508519) (lf 6510321749) (lf 3178809)) (node (node (lf 828746454143238280) (lf 135249460641806) (lf 828746454143238280) (lf 828746454143238280)) (lf 11953940565910847266820) (lf 16443547813) (lf 3449251))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 16510222454) (lf 101716705222823) (lf 101716705222823)) (lf 1974473) (lf 16175177961)) (node (node (lf 11745239183) (lf 10403086356) (lf 11745239183) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 9445777892120896274470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8191327264458147414166) (lf 3449251)) (node (node (lf 47832446984211) (lf 9445615746041636225032) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651925158) (lf 6376054815) (lf 3227975)) (node (node (lf 121506572181645) (lf 129752305074196) (lf 121506572181645) (lf 121506572181645)) (lf 127008023060679) (lf 15638257831) (lf 7379454313390888255504)))) (node (node (node (node (lf 1089541) (lf 7379454317788934766616) (lf 1089541) (lf 1089541)) (node (lf 10773348927599370608644) (lf 107762206408726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 128106595147973) (lf 1080992018976014504)) (node (node (lf 6198790635083801870468) (lf 98967589650476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 127556637229126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 102762974726248130400632900) (lf 1108019665060905138)) (node (node (lf 9731940489) (lf 5534689829625983565832) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 9076689898154307928120) (lf 16308936883) (lf 16308936883)) (lf 119311441764505) (lf 3375389)) (node (node (lf 118209782210711) (lf 108861046964236) (lf 118209782210711) (lf 118209782210711)) (lf 516157) (lf 1153045214564942040) (lf 3359067))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764806) (lf 9076626829067826954262) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 15638012041) (lf 15906676909)) (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 140753058660456) (lf 97318390292645) (lf 97318390292645)) (lf 9003002018649834406084) (lf 135805928259798)) (node (node (lf 46732801155093) (lf 101164197019656) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 8707908156658962727000) (lf 134702322573461) (lf 134702322573461)) (lf 614427) (lf 3162407)) (node (node (lf 48932092846101) (lf 81373390077966) (lf 48932092846101) (lf 48932092846101)) (lf 4228309023) (lf 7315693605) (lf 3342697))) (node (node (node (lf 4765048839) (lf 92369580261406) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 118758396592166) (lf 57727112241189) (lf 57727112241189)) (lf 1663119) (lf 70926084202605)) (node (node (lf 1171471) (lf 1736788) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 9445624768634053771300) (lf 61027123585063) (lf 61027123585063)) (lf 135804250415315) (lf 2105473)) (node (node (lf 117110136348821) (lf 828759097586679816) (lf 117110136348821) (lf 117110136348821)) (lf 93696104730988573316399126) (lf 6241820701) (lf 3391803)) (node (node (lf 972878684850667656) (lf 9445705821332718682126) (lf 972878684850667656) (lf 972878684850667656)) (lf 116561655931012) (lf 7986815079) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 6641602578033813061672) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 118759604551736) (lf 128105521160359) (lf 128105521160359)) (lf 1974417) (lf 16175177905)) (node (node (lf 96217938911367) (lf 12349300792) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 891820490170613828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9076798001593970114710) (lf 3178761)) (node (node (lf 84023517546408279848181778) (lf 9445624753240890982408) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (lf 9076653868811560468630) (lf 15101321375) (lf 3457353)) (node (node (lf 120956816408716) (lf 7231862348601457147924) (lf 120956816408716) (lf 120956816408716)) (lf 1035945575462789254) (lf 16577781959) (lf 7379472327789397770256)))) (node (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 129752439291926) (lf 125906229469349) (lf 125906229469349)) (lf 13490512009) (lf 15906726059)) (node (node (lf 7379454317793767399558) (lf 1409068) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234443) (lf 135253218738246) (lf 11611234443) (lf 11611234443)) (lf 119311307530389) (lf 16443662549)) (node (node (lf 1543675923) (lf 8707529810309797806088) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8560181070686570725444) (lf 1482805) (lf 1482805)) (lf 123709622493385) (lf 3490077)) (node (node (lf 7896026202252887867526) (lf 135249326424076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11584834534455200006170) (lf 1892581) (lf 3408225))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 11812503588) (lf 127005338443943) (lf 127005338443943)) (lf 876619) (lf 7584210991)) (node (node (lf 3020136461) (lf 131953475846196) (lf 3020136461) (lf 3020136461)) (node (lf 130303739125901) (lf 140753461313646) (lf 130303739125901) (lf 130303739125901)) (lf 9003002017000365523092) (lf 135805122822326)) (node (node (lf 99516071190675) (lf 127552476479496) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 9003074076237361938520) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3326247)) (node (node (lf 119307280507029) (lf 11812323342) (lf 119307280507029) (lf 119307280507029)) (lf 516127) (lf 15906709733) (lf 3408241))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 12349472824) (lf 31338833158153) (lf 31338833158153)) (lf 1958111) (lf 1657395039200706664)) (node (node (lf 25840603750411) (lf 1835104) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221931) (lf 9445777891021384646692) (lf 131403519221931) (lf 131403519221931)) (lf 135804250415303) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 1044931879700856840) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015777091751) (lf 15101304989) (lf 3547567)) (node (node (lf 1286299) (lf 7969669061156398088212) (lf 1286299) (lf 1286299)) (lf 1630279) (lf 7449927751) (lf 3473791))) (node (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 134152767569976) (lf 128104984289445) (lf 128104984289445)) (lf 14430150867) (lf 17248952497)) (node (node (lf 6420178585566483398790) (lf 15838961772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030849709) (lf 1107993272284790852) (lf 132503030849709) (lf 132503030849709)) (lf 48934106603545) (lf 3326217)) (node (node (lf 100615582834835) (lf 9445705818034183798792) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 1843297) (lf 3490125)) (node (node (lf 10551960982613777399822) (lf 7305739396888977145876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 40136939708425) (lf 1908841) (lf 98965710602256))))) (node (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 9445705824631253565460) (lf 999903581552459918) (lf 999903581552459918)) (lf 48933166948361) (lf 13282128667113555558440)) (node (node (lf 92919001325703) (lf 8855337967672552390696) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521225897) (lf 127556503011396) (lf 128105521225897) (lf 128105521225897)) (lf 1089988771796639890) (lf 13651122103080490516530)) (node (node (lf 149534722326536) (lf 1153040262265569368) (lf 149534722326536) (lf 149534722326536)) (node (lf 1080961229026328720) (lf 1044953872617767000) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332287332377) (lf 3457297)) (node (node (lf 100615582834823) (lf 9445795890026731372552) (lf 100615582834823) (lf 100615582834823)) (lf 101717107875993) (lf 1585337444088922200) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1245208) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682362613892) (lf 7305658333195195957270) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 15638012101) (lf 13429734148749317144620)) (node (node (lf 11476770955) (lf 116559910174766) (lf 11476770955) (lf 11476770955)) (node (lf 1053937981860438154) (lf 134154915053656) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 121510599237781) (lf 1103514964915290292)) (node (node (lf 14161207443) (lf 7305586267904576503816) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8560262136579375169606) (lf 64325255864357) (lf 64325255864357)) (lf 977398781112287384) (lf 3490079)) (node (node (lf 31337759301653) (lf 972874285931233292) (lf 31337759301653) (lf 31337759301653)) (lf 1466523) (lf 1990891) (lf 3162467))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 127554355527716) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7315431437) (lf 132507192058031)) (node (node (lf 95117487743109) (lf 109963377180726) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 8707610890496253411364) (lf 792728653582860428) (lf 792728653582860428)) (lf 65426915254295) (lf 17181868252)) (node (node (lf 99516339658901) (lf 792723703497785352) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296204436) (lf 9003074085033454960744) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1728667) (lf 3359031)) (node (node (lf 119307280490633) (lf 127552879132686) (lf 119307280490633) (lf 119307280490633)) (lf 5704851525) (lf 15906676933) (lf 3277173))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 15839133804) (lf 101716168335525) (lf 101716168335525)) (lf 14966907023) (lf 16175194345)) (node (node (lf 87420906365063) (lf 10402988040) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 8707836071577133973542) (lf 131404458762415) (lf 131404458762415)) (lf 135804653068487) (lf 3260675)) (node (node (lf 47830836387863) (lf 7969876220142187741192) (lf 47830836387863) (lf 47830836387863)) (lf 135801968418967) (lf 794719) (lf 3342661)) (node (node (lf 10478164998020038606868) (lf 108861583835156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1468229559387742214) (lf 16040927463) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370633253) (lf 91269531746326) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 12101460469257547055112) (lf 8855486620552901755048)) (node (node (lf 110511187370117) (lf 7379481350381815316524) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 135253084520516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933972254741) (lf 16577880275)) (node (node (lf 9731956873) (lf 8707493781512778776584) (lf 9731956873) (lf 9731956873)) (node (lf 11289920813158069854226) (lf 1108013063494090856) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 12691760790363645214744) (lf 3162391)) (node (node (lf 118208171532435) (lf 11812306956) (lf 118208171532435) (lf 118208171532435)) (lf 101717040857240) (lf 15101305049) (lf 3178841))) (node (node (node (lf 11074084997) (lf 6346391615862070296604) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012546469894) (lf 7305739397988488773654) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 128106595131529) (lf 16175177957)) (node (node (lf 7453250302387237781643) (lf 117659421818926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532857727317475340) (lf 130857453863016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 134705007206597) (lf 13798700558169410289718)) (node (node (lf 46731190509587) (lf 90169080578056) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 8707908146763358076998) (lf 101716973740197) (lf 101716973740197)) (lf 778323) (lf 3260709)) (node (node (lf 48932092846103) (lf 9445705820233207054348) (lf 48932092846103) (lf 48932092846103)) (lf 4094009373) (lf 7047258181) (lf 3178857))) (node (node (node (lf 4764852231) (lf 8855401011470265925660) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 101166210285606) (lf 1384489) (lf 1384489)) (lf 1495254456089477132) (lf 1080995317913796782)) (node (node (lf 774698310208405636) (lf 117661971955796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 972874287541846052) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038939215151126) (lf 1720445434319323198)) (node (node (lf 117110136316053) (lf 7305658325498614562824) (lf 117110136316053) (lf 117110136316053)) (lf 65424767508503) (lf 794717) (lf 3211577)) (node (node (lf 972861642219094152) (lf 140747018862606) (lf 972861642219094152) (lf 972861642219094152)) (lf 117111478853765) (lf 15369543845) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 116558836432926) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121824393) (lf 17181311104) (lf 97318121824393) (lf 97318121824393)) (lf 1646737) (lf 132507057856689)) (node (node (lf 96217938911371) (lf 10403102742) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 972878686393663544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061571222) (lf 3482023)) (node (node (lf 47830836371463) (lf 7969885227341442498568) (lf 47830836371463) (lf 47830836371463)) (lf 9076653869361651925142) (lf 778271) (lf 3260743)) (node (node (lf 86321998758028) (lf 134150351650836) (lf 86321998758028) (lf 86321998758028)) (lf 15503909063) (lf 16577847527) (lf 92368640737296)))) (node (node (node (node (lf 872488965) (lf 92369177608216) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 108861718052886) (lf 99517413531813) (lf 99517413531813)) (lf 110514274869385) (lf 7449976939)) (node (node (lf 7379382255801213173892) (lf 100067101294636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 129755660517446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 102762089264516544363790356) (lf 2007157)) (node (node (lf 11879456909) (lf 81372987424776) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8560262128882793775160) (lf 12282388627) (lf 12282388627)) (lf 123709622509769) (lf 3391773)) (node (node (lf 6715326495144419672198) (lf 118756651761676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 499763) (lf 843877) (lf 3391835))) (node (node (node (lf 13221601413) (lf 6346436651858344083484) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 9445624760937472376854) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 128107668906121) (lf 1080994218402152620)) (node (node (lf 1946296333) (lf 131953475846196) (lf 1946296333) (lf 1946296333)) (node (lf 97318390292621) (lf 135255768875116) (lf 97318390292621) (lf 97318390292621)) (lf 8117540287063797563540) (lf 135805928259766)) (node (node (lf 46732801187861) (lf 107761266884616) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 9076843038133824847960) (lf 101716973625493) (lf 101716973625493)) (lf 12765570287955020955674) (lf 3211559)) (node (node (lf 48932092846089) (lf 82472901722126) (lf 48932092846089) (lf 48932092846089)) (lf 516151) (lf 7852564549) (lf 3195245))) (node (node (node (lf 9597689991) (lf 94568603549726) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 127554489745446) (lf 31338833174537) (lf 31338833174537)) (lf 1827015) (lf 70926084202601)) (node (node (lf 17043571204107) (lf 123159664394326) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 8707836070477622345764) (lf 61026049777679) (lf 61026049777679)) (lf 119311441748119) (lf 8657969249)) (node (node (lf 6641530511650192507012) (lf 882802293115224072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107957927) (lf 761885) (lf 3506491)) (node (node (lf 972878684850651272) (lf 8707908115977032499214) (lf 972878684850651272) (lf 972878684850651272)) (lf 125357748953220) (lf 7047274567) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 7379481348182792060968) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 127555697705016) (lf 128104447402121) (lf 128104447402121)) (lf 131956429357200) (lf 17248952553)) (node (node (lf 10671480967) (lf 13154607172) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 972885283463430212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1777753) (lf 3211529)) (node (node (lf 84023517546404981246148614) (lf 8560262102494514708488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1515577) (lf 1827031) (lf 3391821)) (node (node (lf 990878240020267148) (lf 7969732111551181389844) (lf 990878240020267148) (lf 990878240020267148)) (lf 1646665) (lf 16577781927) (lf 94567664025616)))) (node (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 134150485868566) (lf 99517413499013) (lf 99517413499013)) (lf 128107668906183) (lf 1071986469458493610)) (node (node (lf 7379454317793767399556) (lf 7896107278036934131756) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772000427) (lf 140750776959046) (lf 15772000427) (lf 15772000427)) (lf 134704470319301) (lf 16443662517)) (node (node (lf 10134659219) (lf 9445399573259522048008) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 8560262135479863541828) (lf 31339638579237) (lf 31339638579237)) (lf 123709622493337) (lf 3522845)) (node (node (lf 7896026205551489900678) (lf 7231871351402665394188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1564851) (lf 1925349) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 6715398554930970476572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 101166076067876) (lf 127005875314855) (lf 127005875314855)) (lf 614411) (lf 7449927727)) (node (node (lf 86321394720907) (lf 116560447045686) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390243469) (lf 135256305746036) (lf 97318390243469) (lf 97318390243469)) (lf 9003002018649834291348) (lf 17248985325)) (node (node (lf 117108257235091) (lf 129751499767816) (lf 117108257235091) (lf 117108257235091)) (node (lf 828761849185206420) (lf 9445804941206451241048) (lf 828761849185206420) (lf 828761849185206420)) (lf 1810587) (lf 3375405)) (node (node (lf 101715094462601) (lf 101164599672846) (lf 101715094462601) (lf 101715094462601)) (lf 12819292335) (lf 16443580645) (lf 3457393))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 13154779204) (lf 57728185999397) (lf 57728185999397)) (lf 1826959) (lf 132507192107241)) (node (node (lf 9961448974183116652550) (lf 1966192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 828759099599945766) (lf 105015240155303) (lf 105015240155303)) (lf 119311441649815) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 7231952413996934955016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015777091735) (lf 1810645) (lf 3178821)) (node (node (lf 1302683) (lf 9445408587055846572052) (lf 1302683) (lf 1302683)) (lf 1468229559387750471) (lf 7449927719) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 135252279214136) (lf 101716168319113) (lf 101716168319113)) (lf 16309199059) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 16509747227) (lf 1187857) (lf 1187857)) (node (lf 97318524493969) (lf 972886382975057990) (lf 97318524493969) (lf 97318524493969)) (lf 53332287348809) (lf 3244303)) (node (node (lf 118207768879251) (lf 8707908112678497615880) (lf 118207768879251) (lf 118207768879251)) (lf 31339638497305) (lf 12987084341976450695256) (lf 3539277)) (node (node (lf 105014031999119) (lf 7969822183543728963604) (lf 105014031999119) (lf 105014031999119)) (lf 57730333745223) (lf 62129453998121) (lf 100065222246416))))))
set_option maxRecDepth 524288 in
private def p21363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ce3ad877317ad30260e5828501391cd63d9860686530d2c1948735181130c600385cb09520f6215bc2b7075130be5c2876a985b1e6439d44db89b6135c2a44c2b8c0e2e5c3d74c298b6e12341e644f38ede0f82278c4f10a8213ca613c515184b11f42774c23891e0f32610c52907d2149260fc5cb09522f0260ecc070edd306e5fc80490f66306604086fb8f321bea60bc1c100b2026a60ac5f506e701741fa437186e20e7c1b94c138056042435e47c98b7e184239cc7390dff1f2437f4c118b4a303e26f83f4981b002c00381969817001c0cc4c098bb2014411a4c078f721c4a602c1db0ace0ef4367872703f5300e2bb83e909d52e0e0348b82980305242b084b897ff109c2e0860a833f067c4f181b314e9067e0d881b713d1066e0cf800f0335207e1bf8379103d2ff65fe89e914ea069c50c4bfd97fa278c0d789d897fb06d40d48a1297f710cc2ca4bf98bae181a5fbc5cf0451128625085488c9f18643274bf581e2004a5f9c36106b60ea25f8c3bf06d52fbe08f819897db16742cf864e8f6b1d6c3da46df8dbe1eba5f5c021055a08425f4c11f02b92f9e05280fc97cb15dc2a446bd814a033a35cc6b90b4a1af25f0c14317c12f8e2fb824c8eb30e743ae87588f9b0d4c3a5c7db0f9a1d2a5f0c5610b112f7e16482cf053a0332103c3c3040d2f7605280cc97b70a740094bc580922f125ecc6f50dbf1b7c3b483e297af17941f14bd580aa0f925e9c5b9042a1a6e34d872f0f8f1ee43e34bd186220ea25e7c5f30b512f365ae86f49797049c26b84868e5b1cb45e4c7d10ded2f1e5ae87ae978b0f8c03f8bc38ed21f3c37a47858f9a1e125e0c42d00620f625d8c5e70c192eae002872b0f9e1b725cbc7cf0ed12d9651e8a6504aa293254cc059012d272e345854893930c942d8802504251d362d784050c0d1cd61c087350f9e1d324e1c29b015603f24ddc6a50d8d034e08f815881a3034400480d28a5b0f045b2444f83b60ed40b281fa88971a8434e85a8840b077c102427f889614b422741618d8e1b2434485c50b51056e0ad800b02c1027e01785cd067209fc113409d813e001c04e49b980b202724dac03b07a91b8e242845b09d91b8600286e30dc123ae05480ce918f1614399c6d10ceb2d4c3cd40738b820f4a038c36304ea092a037c045008e012402180ff00e601c403789c3142e298452982e10e6617442fb85f3153a2a6433a83090cfa1b3454f47938b62084233ac041176a2a540008265148616c433a473380822ed454a800104920934132836914862a742d885d50ceb181c3d886e30e5a084415482ad152e19d4183406f808a010c037845b136d01be037804308b611644e5406f80e201bc0398047008601045d5873313761e4c5da845b138d1e4e2fc82e1138e106c13888c717611cce5d5807100de01cc02380430f2626ec02085f91712116c39983f5031620a23c9cbab11d601c40378073008e010c4dd82e10bf2010439983f50f26231e5cb824a8f2708e44634733883210444e289c10e661e4c4dc8447136a09944e48bbf80722ef616085c904492eee256852497730dbc277831108fa057a5dbc41b0c2512be24f84af0a912ed62f6827104912ece18c83a89763106c5d7c5eb07e91d3e5cf874e975b2d3405c883c9753047c0ce4b97831620523a8c7b90ea123ae0228047008601041a48b9711d626dc5078a1105c22e225cbc34900e201cc02380490086010400089c314c2294c170824d048a16742d185d10bda099454a8a430b62181c3d886e30e5a084415482ad17522a5a475c047008623ac4ddc45b137523ae0208349171217e412580ff008e01240218bad172e10441fa857709ca2e2c228845b060223ac2a4855b08ed2eb61a480410bf2092c5c4807100e6010c5d582e305c209c413289cb138e1ccc4dc4bab8092010c5c54ba98cea18da5d3cba30c0d2e96228845709ca15225d1cb9f0f612e862e7803d07ad2d8e33d8b62973f1f443964b9d860211da5cdc0390b920b0419e8228972304841d447338ba616bc000860701721ed410886eb8dd61cca057c1e3015d1e4e247879285b30b7c16c83a88f2700042d785d30c0e2dfc1e647298f721e4a379c7290b0a1bcc3d2472197221c825ccc63905e52e5e4e08a5f05c229425cac11f032d07d62ae81f4972703ec1794b918fae1e6a5c7c1530286004a5c6c13f029a004a0f9c56103e52e2e4de845b14c1081e2bd81df01f6081a5c4c5f904992e1e0ee81f48e1b1ee43864b858fa21d825c1c5f904951e263eb87888f1b1c243ce47418fa61d023c5c7a30f191bb6376878a970307745c047658eca1e6439847918a1e1d843e887909703158c0fa4b7f8ec21f443d84b7d8f7619625bdc29b05dd1f562f4860a8c2b167435b46138c26167430a47bf8bde1ada3ddc7d50fae1eea377c6ef0f7d2de61ba8b77874a0bda5bac29b05952dce0c581ce8e2f095452447098fa61c5a378c6f10e112dc610b82c696df11ec2674b6d86222dae14d83a896d3051c2c44b67870e07525b2c1df030608125b1c28706112d862e583d896bf1cac5aec7cf0e691e9e36f87a70b352d6e08f801296b3077c1034b5788fa12e25aac7d70e411c9e3ef87a30e4d2d4e3eb87d496a3040c5a7c7170fa61c125a6c0bd016e1fda0f9c1dd029207ca2c4c1dd03e5161e2c4852b0b0d) (ReplayFast.packedGroup 6 0x9aa233c03b192109ae1358cdc882b170420a446588ca119a68fc2810b86347619b82269a330c9c68c4d1b8b7e182a5e6c5df002e04045e64d198b72084a68bc67b084e183a68ac67b0c25344e188836e9a230fdc309474f8e9e0e02662ccc50271343e08f82049a1b177c1194d0b995a1bd2684c0690f452f3616b807f179a08ca683c1170cf60c2a682c4310c25340e05182d701bd34063d1859d044e089419782b505b20ea41ae8244882b10541eb4cff8bf2092267ec2b507512d8e1728b6299f7005c0808cf980860b6c5e1807c99ef016c04d4cf583822a62679c027064a084a61ac051186933c62e68226998f331c3d84cef86220efc1b74ced8a7213ba675c14f16ad33a60bf812a99cf01640df809a99cb0a0c017805b19b9338e2e1822497cb11f45f24ce1805216ec61183250ece1bac1094cdf995a1caa332c5e70cc91d962dd82110eca0f3266ec5ed0b86336e1258249044e1d5c1124cd98b9e089a66bc0310852026266ac5cf0449334e15f822499a306a4667cb7f098a1da2370c11d0146007c3704ccd80b206fc04a46e18dc22dfa665c02f04412e9e4e485b1174d332602d826f0129331e5cf8212998b1c343974cc3806210bc04c4cc1895a057265fc5b10c0d32ae2ec8caa991f00a41e682130912323a65ec5d904b608ca62fc39d0e920d4a253c57d0db50bae17585f304991276253849c96ff014c62f42bd857a18745bf46e78b061b9c3ce4cbb86220cfa65cc5f7049132de25983da96ff029c153460196fe180232fc5e70b7a197c3064cb58cd22ec2659c55b0d8532c639d8236995f0d640ce4c6b80a231aa656cb9717ad30ae2eb83e30b5e30aa655c5af0c0d32a62db83cc8dcb1b9406f4ca7806232962e083d699470f041004acb862604aa332c6650c151f2e13b805b01311bfe3e58aca8dcb1bfc3724ca184de016c3e24a438aea080a506ca43148a13145064c9189662d8233cc6790c2531f602e8bae96f30efc5bc4375874a0dd262cc57b0405315602c81988be317c41fa4c2d985a2f5a625c5c707ad311e08f81989837110c00947d7817e004a3e9c57516b11f3e2ae81f68f972b4412c8ac48f8b0b8c2f982488f871c340024199833206741e087c18af62d623dcc5f907e91eae0d48c468f4709b463e47a18806306a3ccc3ff18b11e5e2f38c548f2b015462541e783b2079a0fec1db03f907a60ec81e883d707640f541e583b207920fdc1db03f51d762028c908e3f1d7438f470b8eba1c2a3bec7a30f411d6e3d1877c8dfb1d6c37e46e98f321ba23b8c7990ee11c063cc87008ef71f043bd47758f821dd2383c7c10e0d1b9e3e986e6873b1f4c1ce47778fa61dda3a2c7d70e8914de3eb85368e8f1f5c3a3430f8f720c3a3aac7b90f951b763e786dc8d0f1f1434347458f861a1a2cdc7ab0b3514de3ca85368dcf1e5c29b439d8eaa0e72187c745061d001637380048dcb1b9400246dd8dba0012374c6e9000907c60ee81f085b7013c16d4c1180ce304261cc05518712fae2da8bea97af01545eb49c984be27220fac1dd03e904ae0f0812a83df07740f741f783ba07da101c1df040508260ef82088403077c1004c578bea315a038c06500e12ed60308bb4971301a45c44c9f88fa13aa4dcc26f021a26e264ec17b0025321e2028c86993715840ae4c5d84e6317264cc5d9190a08d264bc05b04de0b841244c958ca6180263bc40518ed324e0868c089923009c63b44218842137460a4b6d8b8e0d823abc3bf16d91c7638e839d0f461d5a647c31d02b91cf63ad873c98d709646354c8d8a7613aa645c357075132262f786b4982f00c42168c168dbf175c36f4c87804e1d345bf8c76865309641944c85978e181a370c6e10ed5320e2a284f499030d9463fc5f7048d31f6125824906ae0b6263dc49518f31e743c1c7d30f0531de2d78c2298eb09b462e47b5808e181c3da8c6298e7272c2a48127090d31c60918548894312c42504c6f85ae08ca636c5ad0c0d31ae2ec8c34815718740554bd98bae2f62634c10100fd319e032836917c531962eb83e298c700640d9808098c303cc0094c5f898a0f9262ec3631705316e054854898b316b45fc47b58f6a1bf2621c761010130de0e28c3689cf139c62147ad8e7a166c3ad87ac883f019c20f449d893a1522233c4670a91315e03384e907e9315614487d0918f159c46347d18cd2183a3dbc7d10f6d314e16b88a498a3071c61bc02d01351d4e2e084ab186d1c4e3eb875307391be638987b90df1313e34486b4989b1db416d4c4b869630e23c7c1c7005a025a3b4c7690f9e1e3c2874c3380aa30cc61c44bf8372026a25dc4bb0a7612fa619cc330e791db606f86ff0ed907c62b081f0989315142a184ea810b17b413b842f0109311e013848f023a0f340bb875f0e1f1f3c3874c35869608d21b0c03707ad0d6e0248c3501010ade1ad8361056d311634886b6981f04740bb441f8bd6107c6074bb585c22ed2621c4e30a9113ce38987b909e50b6e2ee83e281570b6c15c80ab054d310634683a8987f105430747a986be0ea2308c7d10f52166a042c5c10c21020e30c86368003020c0008084987b00741e64ba983762ea25e4c7090e451d865e487609877007461445e38bc60d4411a4c37807630da61cc5e5046901c62f68070986f10ac1ec4c2d8ee230b41194c358dfa)) (q (ReplayFast.packedGroup 6 0x35862b08d609a57019c69542098af6082219ac3351c9132de2e58cb699ab00f466a4e778ac61b1a653c42f194d1ee603487b897ef00f45fb4e75877a2d545a9856f0d9e07ec354816309dd39ce2a785849bcb155c6f24e718aea147c2ca4e6f97422db41634e6d970e378c067415382a607da367c3bd0d9d39ae11c8bf09abf15ac6af4e538aae394a104c3c301f60822734c5f509c60fd2733c79b0b05328e2b285510b0506560ca8ca29ccb07f439281049cc715b40b381fa9cc315ec0758b589cbf160c72ec6750d9d396e27c8b6e944f0efc5134e5983060f041b54e57874a085c1644e55807612846c84e53816e07a2728c05b04de0262727c02f04f62ef21f2c01d0b5e1e842eb85af17f200743d887af170a2e5c1e684fd07c9393600d85b10f41392e248832d02713926090868c8c0316bc3008c3a9c8f10747084e45970a2e7c6474cb7807632da64ac5ab1929390e2118ca69c8300a42dd83cc9c7f059c0b488609c7b0cb41094dfb8b8e37ea71dc34b193130b602a8c2c9c7300a42dd82109c6f109c6254c1999e606c460c8730985b17946164cf38b7633ca71ac72b0e1e05da719c411189538c62088ba09c5f0fdc5d04e2d8b4618da715c2c301a138a6339830a9c4f062c0e84e2583720252711c76118c534a62e68d28998b16e41968cc49c43170c33d827d0c1d387e39689c89c3b172c6fd4e1b96be084270cc0350591385e1fe83e29c2b19ec1438d049c2712a43534e11822a00ac04c4e0f83c2078c03480129c1b094c03f4e0b80ca38261b182449c0f15bc0fe4cff80d233fa5a6cb4d0fcd1fd60d684c51aa51f962e3803108520f5a05ec7e5017a1fd2702c389051909d62f682750c19380e3368e018b7a18dc2d1860a9bff13041f24dfd8b8e020a6fdc42509520f4a1f2c04907c92f3e30c8bce9bf310941eb4df5809209746fa4df784ae37d60db80809be707840f180129be3194c3014ded9bda2faa41dc0b7107537be02281a500f537b639886fb00012ffe2f38bfe873315a41cc4deb89820d240228c0f834a303a6f4c5ed0491379e26e836e9377157c4dd4cdb8bf201a466d4de5817a07a2403c505100d378e5c080331b6137860c781930025377e27884f508fa14a26eec47d0a2612da6edc2a105e518be31786290b51376634f86a30b5101d603a81069baf0f042bc8195040937562d2859d0d4d374e2a886629ba30f040c182009b9f15e40c282029b9b15e40c282049b970f040c882009b931e342c14dc78aa2198c6e2c78d0b09370e2c381030f4b1c2c3d24dc180f2041a6dfc5450a8613ba1ccc1fd05671c842c142af85660e641574db7860236da6d3c5151b4d36f65a98b55077a1b440fe86391b7703542344c838aee320c2344db988fa15dc1f48513180613b4602c6a902c63012331c3af016a07a2041c663010536de11c82f09b6b11ec27e84989b67158c3644db18ac61622563c94915b6096c5634daf8ac62da26d6c23b05190bd62bb83f108d10bc617a83a105e136ae0a481f09b5308e41b84da7829212da6d2c55d16d104ae242812a9b4700b404c4da180c209121b6cc570f720db2368c3bd0ade1b426cfc443015d34fe2e28d3f0c6d367634784869b370d8c0328b94973303545cc4d5b8ab2356a6ccc5cd0b921b2a6cbc299056135b631788eb1ad1039622180e48c6309045f8462b8c6218ac2d440c796fa19642988d6d0f79030606380c09b2b085c19f4d938c7a1b42060c0c10025039607280ae9b23171c1ec4d8f8ab61b1a3a5c74b0d9d36362ae81f50b1200cc061813b002536162ad8d849b17172c1eb4d898be6091a6c3c48102551e1e1298ae28e3f1c7c3c34d858db235ba6c1c55d1ab136065c0856305861b226bec2171afa35fe35f82c89afb085c1a04d7b88fa13b2064c0c9170135e62b885190b2935de0a783429aeb18f45be4d738a320fc40c484f09ae315cc2ca4d6f8c661b225becb7d0da135b63bb844c9ad715d42964d6993961a9a472c6ad11c9359e09881e69acb0d146b1c3a5059135860aa85889abf1ab43674d5d861a1c4a6adc5711ab507ae1d58553017a04dc0f54d5b8a2216523c5c78b0fbd35660648b869aaf12e425a8d558076312a513c23905d9253e05c80db03fa249e08187258e0e1c92491ca27124e01540298922924f289c4a78051124d289e02280470092289a6a9c047080217940408bc307c92fbe0dc8bee98fb108c63e4c3f8b8230fa6a8cd19064e1d3a660c11f037a00cc6604d4f8066057c0ee81ed0a912d6e02f8b5a9a9b17941194d4b97a21a9a6a4c12106350bae03082ea80df15e41024001810201bc00046678cce183a6a3c01d036e30a66218c289a8b170c3064c778032318c3b08c769953124c6544d438bb2181a3a6c5d90e99350601987d702bd34fe2d386a6984700642038c229a4f173c6934bff8cce2ffa68fc0391a3d323e2dd8c8e8d1b1a3418d4cdb8b9e00f466d4d3d84921d5c1254d3b8072173419e82269a7300dc1ea4d37803206c43d04d358b9e00f41ed4d33854e0ea2698c01d010134be09184869a5b169c2cf86a698d3005c0218c689a57137c20987b89a5309e419c82269a4f00f41ec4d2588a2136626c84d30a91331666282128e6b1bec39a4cbd85ae32f2691c4ab13693486252849b08aa117c2a44cdd8b82109c1b04c91807a) (q (ReplayFast.packedGroup 6 0x235428288cc8a0f209c28388d49f0702e46e14f818ad215944384f7f8de607f27bec4f911a93dee22a85489ef33dd427f4f778a8a11a227fc82d09fe20a27bac5010a0e238a266c56509993dce28088da97332d4c5aa829b05f60efc5cc4d598ac235627b8c0eb1b9d3dbe007800702bd3db61e08e609ed7157c22586c69ed3090c32682f09ecf0c347a44f658ac605826d3c5611b4d306600e8c189ec715845c34ee180ae3b8404b41979ec6065a764c2191d910d9e065814503dd04961b38124937b263c499810113793d8e008800f01f90496092869106351eb66d8813b0f5a37427b0c2451d1a01940e64f3582fa3cd23e6c1710f993d7e0c4805703a9054e2b080cb02a53d7605b8b4f1ca5399606d8e649eb715e46124f59841628f27abc5a70c6d3d5606a8f249ea715dc73a47ad9bc603ba118c7ad04613d4616183069bb72e046f18e6d0d7a376a7a7c4830a913d362b08be49e973c8c762494797ea251c00940fb84720c0407d4f4985320eac1ce4f4788661e3a792c5771e493d166d88de302b93d0e2e586a68caf195c532435386f60d4a6aec3b31ab905e617c8239077e2dea0bac41d012d000e0bc800302e93d0601580cc9e7f05a43e64f3b96aa2d4c70386d101aa3cea79ec0d1131d3cee31c82f68d131a2435b4f398db629ba79bc6891baa1ada5bcc23916f13cd618b8e6a8f9b0edc35687cd1abd3cce18b83a89e63170c1134c27831615dc6134f2f875a155409b81e697330ef45cc4f2d805a055a73fc3b51cfd336601e8cd89e57002c007809499e30b2c164803519e13c067808a769e5300d4019833e9e4f0a847364f2588d20fa423b461b8c3611a20acc00702b13c8e0068007019d3ace10d8eb29e4315bc1de81fa9e3f1a942af86ca9def00ac7284e07877a381a606cc0d15312e565ca858881f703ec77b4f1d8c7203541784f1b8542367a78cc2410c62017c1784f1788822f9278ac23d05e13c4e325864d0b51064678482f0831b06440c680129dff03446cf49319262019417649319dfe0bca497c93d126209544974f1188fa12f425c851316d93c3e24285489d8315ec7604f0d8d5213d2740c7770f0611242998494851f0c44740424d851e0a5c02d824c832f017c0cb4f0b8af614b2784c5f70d6d3c1e06d81029e0b097c5714dbb8eee1c1c2268103087636ea063c3bb0c7a031a5a7cb4f020d2b462b18db106761b2a4a3c18118b11e1e4a38ad10f0e2572562c0d50205251e4a3825b04c22b12781c56317020b0c3654f0184aa293a77fc64d04960bb20c3c1870c610cce1d2833305913a2674482c90a7e0ce43654947928e09544a64ecf843e3b3a77ec6a30c6a1b1276bc5e91dae1ada77dc0b703c9150e2a18ef9818602ba77bc64905e13bd65fa8c588c3f18ac30f85a89de706a448f415182a2032c0f74ef1805a07ba777cb531abd3bb652689bd05ae29a2775c5390a7a11a260dcc1b08d13ba602c819697cf270c5f382ca9dcf0e941634ec58056025a4a9cec512a53b963ec8d5e9dc7015c04c8ee1801203f276fc4350c253b76606805901293b6e24385489d5b15b41de8d5f02e23ab2393c3b90e4d3b665518aa50ca62a8276bc5a10c193b5619883a89da3060c7688e589da7097c51d4ed186de17dc1248061040126de0308065136d3b3e01582c69d9b017c4e14e9580b6092a393c63d1d2a1c9c3684b9385362e4a765c3c316d52e4e1e18b929d93032c1634b6f89fa2dba743c5611d0d36262b7844e990332046c48b89048a36840328c829d8f31fc5c4824500ca13c2762c94b04aa2602761c29b0c660bf4365833905912e4e3248b929d832fd45ac4ebf8db62a0275ec5770f713aee0a783469d731aa431c86d29cfb39f419f4eb7842e0c0c1674eb5870a389a151c2a30c3d3ace0a5833e9d63015c02f81ce9d5f0f1c13f4ead8e4e07ea5ccc6d11732381a104c18504113a562b78e94993b060464e4eab80ae0262754c17b1b0d2fd607b8bf49d4f075c0e880590131300628a847d18013a961dc81fc98c303e463040f583c20c4c5b540ef81ea03ba751c21f02960d1a750c21f17b93a7e5f380070d793a7603282489d3705040a8801281df03bc0094343874a0a841a18341007204f40094695862a1a5230fc4410c3d3a6601a8ce29d2f085c1484e9581b607f2749c5a10b3a1aea748ce7d068933f61978cfc9d1f00dc1ed4e8d80b60912745c30714dd3a26164832f07513a1e0aa81f69d0b11fc25a4e83861229ba740c3c10751395e18182171cae0cfa669c03519a539fe0b8856d03f539f61d282cc8c8b0b3c166829b0611190632086450b5139ee10b82969cf30a6c1644075817201d2321c6430c8e16a24a7c3b9129d35d61dd8d749a03099c68043e587f60f92725c0251c95180620586009bef011c6fb4df5880237d26f6c0211bd931de2028c769a1317e46844c4d809e31325e6c04d179930ae1fd8c2a9cb7172c1e94d938776364a724c5651cb532562e98c949c7b16e471e4e178092385a6d3c47d1b4d37be00c8dee9acf0eb46b34001802e00023a6c2590e99345e2e08d16997b011c65e476580521d92657c125195d0ca60d383289bcb0ebc6f246cf8ade1b3a6afc3b71abd391e02e8e469c57045c7154d4d80aa353261fc5eb187d30ee2038c3a9953009c6544d9b8376366a5f7c05917dd) (ReplayFast.packedGroup 6 0x3a525c5c5dd0f4d2d962b486d70b0a19d43674b578ae235ea585cf6f1b450a5e2b382968493016c1244159801e0562577c78d0b012b8e2a685651b6a31e42c04ae18ab214445ab4ad19ace2f247314acf861a3cfa535c311070a35da4e8c3bb1ac925de2ab8efa90f30984726483b803637d240bc3871e691fe60898ef68f6f04fc75447338ab239c2370c0251c7909d62df82748c9703cc78d42a38c960a8a29ec56f1b790db602786e08687019c1b643158ace1ccc2c142bb93a23e2c57041c9875e07a201fc475007d04166af885e817b04f441d403f8cfa19ac01f853d0afa11b43388f1f0a5100fe05e803f0afa36bc1c283890a7a072433b84f7020a1b5423686710b0e3c7c3cd879d0a462d4c3848ad10686320415d8a4d0fdd0aee1e28e89053a32044de82bb019a2d9418a885507de17ec35486ce86870bc47618b831dd502f633b853d020a1b5405e8e7b1b5e13dc2c380d10f3a26f43848a6a817b00fc2be8daf0cee14f427b81050daa11b433885871e3e1e742918fa90a9e1c241a180bd0ff21edc0c581cd067a1b2c7758cff09ba0dc23dbc4f70f6e25343f78855159e036c43c47b7971225da05ec0d114ca24cc52f898f137a02f21a1c2a30f6e0c441df818b06de1acc78c82f31bb20d0a3dbc2f1054636bc5c18eeb1cbe17dc64181bd102e1edc568c0d1137a29ae3f38de50fed25de7b08c7f037a320a4b7c0db1d4921de1e283a8902f15dc41d8816905b15dc27648178312306a2a0c5411eed1fa603383f48ca33dd42c2461f9e462e1a2edc67d14c514f653584418cfa11b47d1403f8cd600fa14fc82d07a9086e2d4829f0c3d00fe082803f0afa11b410d862710ed086e01f862708da04142bd803f0c6614f47d4844108d2110c33e86771cf62e4c2ed821b0ca22b8c16744ff8c0213fa328c21f0ca114f601f8633020a15ec22084690a7a19f4365833905920e845ac44ff92ce25bc4bb4441807e18cc23681050af619f433b8207102e2d641d082c9042e34d43f443418b3a0fd201fca6b0ce219f401f42979cba1612147c39f0681086e0a381d6807f13fc01f8677052a19ac236857b020a15f41038817043611a429485230a7a11040c28e5f0bee320a10dc29704360a542bd881708d2110c328828f18b1205e5c481950f71194629e84430d96327419e81d2817b102405e44ff8cee11b401f81050afa21dc7d48f8509fd176e27f8817105625340ca8ec689ff2c1c577895b15ee098c2048888807f19f43358ad1020a15ec068857d040e00fc1c4838316b231641d08d9f08da19dc43b828f0522319c5c4846914c615142758f78851f086c6f084fe807f2b4410381050ca211b433b857d10ee03442bd85db19fe11a429e844108861b2c6ec86a306760ce414783d3007e0e441228c9d001e3bd243bc5291b9e148a2edc5db0d460f4c3f4cf8510ed176e3f4857b0d9614f42348b5918b20e7c62b81bb068a33542ed887785e22c2c4ad8af7160e2744570840905ae096c43b428f9ed20a9c1474b278022002c0674b1f85923a841654b1b8ac61b2a082c66b020920de030883695c7033410f8d631e5104160828a6b8ce23c7a526c93314ca096c526428f83be0a3a313c6331e3d0f8e74d8588820b19f408243958ace1612082c1050c661b543138daf07c629ac57184f7072929ae079829b14d62dd2571cbe71f3e017c5718bde87c715f43138daf020a18cc23680f107c6148c6e683a1059629ae164803501990f8e082863307c51ede10f8ea306660cfa300c601163e0ff45934627820a15f4319846d0a520f8e15480d50ca224cc5348a631716299c02485dd08020f8c30b86770ed629943db85ab0c4d25be1fd896e8c03100c2048b1a8bb724cc5348a6d14d6299452f85db0c01041633e846d1f4e041433b83891f52093c06a8b8b14ca24cc52f88e1809230aa41dc48511c11be637c8172820b3e9c23686510cfa19c433b80d50daa36bc08280d1131e299c4998a6914ca2e2c30b85ab0816174c02483e3017a1dac3db80b90c4d041606a80d1131e24cc5328b8b020a100c05e48379b4232e468941058b0e1e7c38388371b8604147c1807910753ea65d083d3136a172c1a34fa78cfa15f42368fa58a523e8e7c28a6289ff13fc5314edb9702378c35e4355876e0d523a5c6ad11b50d563a58354905b00f44164e5f9bb21b2a6b2c5671cbd0c5610f8e89053e37646b2431386260c5476d482f816e20ba7d0c21b007d33a642b8de5106123861898ce88ff30b3c1648bdf074a3ca23f4ca6314ca24cc526825b102d0e562c3879d0e121e6c5aa80d50fd215a40fe83950772210472987f889ff13fc280850b11c13c067808a3e9f3f002400380fc906f370c05b80b9106d3e763ce87091f3722747cccde510953e5e3848de49f2b171c1e94e8f8b8e3a3a7c9c05d005e02627bac72103f50ace2b482b303f53a460178eaa8fd31fa441880b71b852b8e0e7833703a925560a5813d17e9205e40b850b111120b601b803b1d2120ae7ba882d09f220aa4a6c95515be2b8c131894c92ab3e4c4ae825912a93e4e12d825715e13df67be88da9f230fd42d284869f1f061428d84ec9f1b11f45f2845109d9201e40388089f170b5c5854f8988da3e12567cacf07313e1e43884f910dd381610b8e04959f0ee41da88a2934f269c1568ace9f0b)))) (q (q (ReplayFast.packedGroup 6 0x68c0e28a21199e123c4f8409f8bae093c12a8259149229fc0178e4f013e333455b8abf1442123466781a913e2111c19b899d057e332a3a6c74d0bae368464387af13e22e5c7128b7f14411d362d7828504f609bc53f8a4914b238ec670874d144237c64f88df10f613fae02f806315193fa60d981ad13e23f745104fe789361522621c01d188530a600e84071851351e2038d469f9b002c003819c8fa300bc67b47398bce170c13e87d08d7b0b5c35e87391a993eee17d8fba8e3f0efc18b831901821c7a7ddc3bf05360bb41208fbb018207847994fbb877e0a6c4798bb30e3d3eae4ff81a512c134de1318d369c77014471d49658a2a2592765c1df1d9525a620089689a07098c6814acf86f62b3a4a7c569129d3c7636b8faa9c4b00b47124c9f8a22327a63cc57918f13ace2ac8fba886f10dc7e64c3784e630da645c2891915085619682149c77096471d429f9f2a0a7a10dc64104350c4e1d383129b8302e46e04e1b87123aca572c31702fa2fc256fc5b91c351c5e38b8a588ce7158c3394a67875a394a493cb7501b7036c4934a3d837e072c277428f8d7e0a3a09bc47b026d28ee533899b147a263a516ce071e3a1b42503c97d147206945034a25945a28ec5128a2a94770d445728ade945b2bcc5728a2c8e3b1c740f5492f947624bc52b8253148d3f9635683529cf30bf473c474f864a27240da874e94cf299c51ec2ad14790d4e186835299d7023410c828c92cb1a94675477b92d2259238cc00d000e0332318c3110c6107962ab813303ca0f1c38d87190ef61e14299c4490a66125a7f1c1670a020aca463c639118d3f5e0758c589e370f0c07482008aab0f0c2aa4d9f8aca3f5a63cc485031e13ba5bac56912dd23461f4882c893313e423d858118f2126238fc29b1e360bec1768b7511a20b1a079c29b018603cc6cf45558aea1f4c5ad8204826f155409b871e9fc30d8c7464e1b8036094c0238e1b04692b961a7834b15c92896516834d14493f7e047808900253f76052803316b53f6e2ad85750b1207d46f187d3040a02945ad41618bde1b2430c81608ec3069472240298b7639143b080289fb3010c00b807a9faf15342c14c9f8ae2327a7bac5691eea1602336c5bd0cd917ce2f982e306ba091a663c0371d1e0f6c642c5cb0d951cd62ec80470b62097400d8c85046a1cd4040837b198e350a39ac5b10e6932162ec85b104ba321237cc045034a047437c8e449fab043c75545998b5a16646364fd3807209aa66dc26519b53a6613d8e989c47388c6114c5180b609bc6284fd180620f52722c01b008a02026f8c11f037200b47224ba38ba62e8c6f84875855a21d27e7c2f905f602627e6c05b04ee31427e5c26f19ed319e0238c669f93102c4444e0985c238227e3c11318113f1633b86129f870a1471e4fc1822a3b127dfc02d00b206e404b4fbd8b3a1ad27ddc47d0a2212d20f2c13303c93d0e47983a898170fbc6414bcf874a0cfa3ebc20b055d031606287d691af284c49a81a513c520ae7478f430d9513f641584fc91a317245e748258016302a1acc1d706b2073a27ec8d111ae13f44124fb989962a4a689c3c103060e146894fb781d237427dac7850ef13ece4dd86270db53c6e14d82fb05e5364e2b38f1b1b253ec601f86da9833097460c4faf81aa3bb27d6c4cb14c132e636b8cb89f57159c6c94cb9877632e27d3ca5915760b5c4e6416582ca1942782c7a50b012bc61de8e6295db254c129826115d91bfe37f8af104a23c12578cadf04aa2bc27cfce77095a36c27cbc2370ee53e3e099897693bb06c44ee4f8b95de3cba7c1c77b0f3d3de67cb879c8e431c842c04e6587723992339ce770ce61b2a7bbc6330d891c7e797871f09313dbe4f789e89cf318cc73c4f698d4a157c25e4f6194e624d42018a769e7f0ff449e4f358af23e3a794c55f096d3c6e33a857e96072a3450c4acd8ae213b24d2cb03159a0ab44d245398a72162222ec45d0a913c662e98df0963b2a841fd8a848c031804200840b080e2c724b4c3f907fe25a24b8c40512e119462b483b50ca13bee2b985489def16442a44d9586223652763c2fd16e9322e21a8d1486bb0d746454e2d8b3a38b261bc05b186d01ee080807a9d87011476146058b621812761c01b035609740404c4d814604046264ea98aea1652752c6a514d52d860188b60951b2a3450b84c715392a3626284c3144127be54689e5091a27ba546c491091e2a32751c4b71b1612e25d5c11d175530760b98c1d07cd3a862ff88728f2f10bc2e08796805300a41e64e2580b2389274cc41d02323e4a744c1af199d39ee3d78b971c2f175c70b4e71809200640d880809cbb04646e14e4d839638f268ec0391a3938f608c809c9c1b1d7c39ecb971c2d199e2f386668cdb19b430742378e7a08da6f3cb831bce1ee2681c045035634c236fc6df0f311af602381011a05042e08586bc9887310c61e4df58b561e82698c4091a6137c62d58df09bb31f9455b4dc380b600bc13480989b7b163c26c4db58b962b826d0c5af07f62fe26bbc5c304fa0b041114a3b925e098412d8a3a9ac71ee466ac45117c932e631e88c6842b00942dc8214897f016401684be99032e7c68c4699874e0e8c1b545998b321a6263fc057012d306e13e8c1a98cf006c7064c1b857e3a625f3c4c117ab17945ea4b938692) (ReplayFast.packedGroup 6 0x1bec395870f04be0db42098a6d120234ac3dc8a210982011408e8def02ee03fc1a484511b7a2e0c5ce8b88807b007c53f836d14da01ec55989f11202175c2ec85d3153a296455d841319b634ac3dc8ca105c6292451084c112862e244e48045034a04741a48e34803f29b403d8ab3003e175c6488a9c803f0db4536807b156627c4480801f14b209b426c894300820064524803d0b9e336c6808cd3044a2a740308065133a0ad420189cd144217cc08081a5082901061b6801f14b20d84212804086c301ec559836d14da09b426c894304c227c41b08711173e1b8470e8abe808329b400f8a5904da0db426c89430ec21f1455d807b15660984020899d16da2adc30b86530b6227c401286050f622e7c30886e104261a0455f831d0b96384a3b0c07b156609844f8836d00d2019454e8a2108061d8437b8425173e30c466144d9806210b40e58cf6808329b400f8a5904da0db44f88041157e307c4a184d917561d846348a21139a26dc70444d994da01ec55989f106c21364388404194da007c52c826d06da01ec55989f10dc21cac387804106c21e844a1436187ee09b42018a9d18ea2e0c3dc8deb144101064f886e1173e1ec403d8cbf1565007e03d8ab313e2007c5248255102a01044a18361006e26745ec8abf0dc21cac39886fb18d227346568cce97b338741b64bab8dee13665cf84d886c3007c524807b1566095440a804112860db41b08abf0b9612a421283d886c3011c03d8ab304aa27c41b686e10e5610941b08fe0808327c4012836d14da00c42168c1f050a324c0e58c1701363f1c55f89cd144201044ce86e101462eaa40ac01f14920db453687b512860a143d047b587ee01ec55982550456011c2018a9d06c200dc22c899d09b21cac5ae87b5046513661b689f10dc22fac55f8dfb156d0d861b68a6d120238cc55b881505520ab44ce8361022e167469c8f2311d6129426c83f4902b01ec559825513e2009411587930e562d7411984590f6b116c7d3401f9c5e007a3d0c3f71c99007e1b6807b1566007c12d8943085a2e8200fca6d007a173c13c82251202089c67e8cd3133a34a455f836d00f62acc4f8801f128610b4726401f8b5a011c00f860719321ebc3d9834916ba1bec119808100fe31a416881a3034a03fc4e68a2103fe065a1b6ca6d00f62acc4f8890115520db44a1840b0f422a745ec8a7f19222054524803d1a52336c55f8a590b5a096c3da481580f62acc53687a1153a2f6453f8c9115520db44a1840b13e216c413088150f6a296240ac07b15660db44a1826114da1e8454e8bd914fe27c455481b3081631d413681cf08222052648c5d90ba6296455d8069187f09b43e24bd98f422a7403d8ab315520db44a1840b14da27c41318bd914921cd45d3874f14b2174c1a48abb05c62e225ecc7a11c622a723d0c9f115520db44a1807b1566102c02487a114fe098c5d1cbd91ce11e8603d8ab30bae27c4554836d128606cc205801914da24045d18a49007a34a455f85ad09221e84668825b144229640328d00974706cc43c436d95520db45248c91153a01ec55985d7174616c453689f1187e338453f8ce70ee21ecc303825514b2328455d8c951bb1339e03d8ab30bae00c45bf8a210852339a670c25f174d30fe1278285187d3246554836d149227c403d8ab314da00c45d1841700ba046422c80991576093c14285d3187f2e9c53f4ba3806229b403d8ab313e20fdc1ff8a9d00ba1f9408c8459156e026455d824f050a29fc5d189c886db2aa4536807b15660db41ff8c3e86db2aa4536836d187f3a6454e436d80f62acc2eb85cf14da09ec669899d006227c421481191faa02644e6805906da28825b1cbd714b1199e2548d268b2f2aec1adc459153901ee03d8a6c841b2e84524407b86b627c403d820c882b33e455d407b8856273466e8e15133a29fc00f8c8b1286338420a824f04fa09c403d441599ba267433d85c11a2e199c61f85ed15762a7452c82570d7908361068ca712850836554835b13e200640d98415049e0a1c13e827114fe01ee524832514b227340218cdd133a01ec37b86f5173e2d74106821317d60aa42cb8ab7046637f47d34415939a170433d8cdd084e199c61f899d15762a742008cfa86b727c41ad800700be015c03180611442250c54e8a59034a00647f68a4914da09f46718f3119222aa47f5840116c62f0c5ea435b86b6292420a8aa9192310ac5d0441592020d6c5248415153a324452c803d13e234844a1801903661004536827d19c63cc46858b63808e24046fb807d14fe03fc5b18cfc882b00f420a4d21807a0a0c2178fd486b727c41ad8a59176a29b21adcccf14da04344a1802512023fbc1ad84011552109c690807286b7094c1ad4fef836206cc53f8e1515513fb6536810d1286094c00d85c1000e017c0318a21153a1fd4554842b0ea630c41ec89f1157e12240d28cc5823a33127f0ccad153933860db81b115521d4c4f84cc38dc22afa086c057021a0a246614ccf88b62a72666c4591575332e22d82f09993137c5544c8784c6250a170c4330852027e554824f07ee2a3c20e8a9d0bae046404f8a5919422aec1708a7f04be29247278ab7192a1ec43d78b85172e1d745bf89f11c4a2882170cca11576175c643802d13e21d743af8b9716fe0b6c51089cd05c23f82643ccc9199a)) (q (ReplayFast.packedGroup 6 0xf45248021003e250c00b89f100e2026c70a827514421d8c5548abf023a1c34725403d94da00f400f8943176a306c4e68101133900f6010801f12860004547801713e2009c2f68a6d176a19ec4e68043007a1bdc5c28b9f008229fc0428d451491021612e8cf2807b19ec688807c8043007c4a1801713e206c40d28a7f00e2288200fcc8b14d9005e00b85ed00022a3c0508943004210c420d8aa9153a2a3402480711d3a29fc00f8d47157e16fc042860c8043008455480851a090086050894300022a3c00b84c10f722a741fe85ed0cda2adc4808a8d00e2019474e8a7f1fa600f400f81b7149227346f680208143005c2608437086a31f455484bf1519005e00b80a1128610d461b40a180022a3c0388a2101361d8c39480851a0a09d45548abf080e06b4246850e81370104042c67b14d901060008a8f1a0a09d45548c3b157d005e00b804080f7388453640419a2a29b201ec5ed0cda2adc53f8001151e240400f803d153a01a475e87b9170611647e98451077e2aec5248041080e2aa420f8de70f92134c24e8cef074a0c5c55f8d4f064e26741668874808329b43368ab70cf6221c32a8679158500f62f68001151e00741fe8a6d05c619ec7108abb0c1e292416d85bf0ed6320455f4017802e106c54e401f920209745248a6d0072338c79882df06622daa00bc017128601241fb8a7f00022a3c2188aa907c21dac3b98b850dfa30ec41d8abf1a76292200bc05b005a37a41688017097e047c71283f70846004c07f80e3153a02844e6804f0eda0f8200bc05b1bd217b474a83bf19de0dbc21a802d00b617b474a831700260e946f4890119ca292421b8aa900022a3c3e5809b01c61c7c00b8a9d18fa309c6a080e4802f0f741fc84f1110a22ec105889e8003005c4a180011566007c0428a58803f007c0008ab30ea62aa400b8943085e00f454e822b00aa179402084bf14422a34536810d0f2e3e9c71e81c507ce29fc3b9834b046d01060008ab3002e250c1448a6c8003005c4a18429000100f600b89431c86105c0008ab2802f007c00b8ab30b8200ec21383d6802f007c00083f700f6296401e8a9d0bae32dc55f84251552005c524826110f21e640db81ad0f5e29fc5108b9700ca0d8c6ff8ba8802f007c0008425155201ec52c803d153a175c1fb85cf002e010469a806514fe12247448a2080f7011c12d800107ee007c212841115522a7465b86df157d005e00b8a6c8083099c68e4017803e00ec480801704c6098453f8d011491005e01e8a9d0002010455d8c3f14fe005c2128aa8808300f454e85d700020fdc00f803b12020104554801714fe09b46808a4900f626740898a21035a2dfc5e18e448227007c01d811f1b360d8c12282d101de31344e6407b80822aa400083f7003e32dc55f879910f21ebc7f48b9705b62732020c4250001005e00f81b710f229242e7826519a62efc4ce8ab7002e37d201ec411000100867ee899c8003007c01d8467157e16b401e80410002250c5d08a49003634645cf87b10042364455b8f19157601ec5fc835a80f7100c1ad402197422924020801f08ce2afc01e80011286006c68c8b9f0f621cbc3e38327091212ac2cc840b15510006000801f0076016c0108a490b9e349c1348227029e026a010c2b515520004020803d003e119c55f890100f612c40108b9f0f621e646b18a9c8043007c2338abf1a320084089407b803e000401e803b1b222adc03d8beb022726743fc8a6c80f7007c01d8d91156e0ad45548467157e00f45cf87b10f323c642cb4001803e348c52c801f08ce2afc020803d00762aa4000840b07fe250c54e805d0fca116455b8abb1e321ec43d78b9f16ba31ac510807b097d000602085fd003e119c52c85d9157e00f42d6803b18da38ec44487b10f6628845cf86fb0002250c02c807b8372025c536827b022629244ce80211a3100061bb801f11122aa403681b705260a5400088291a4e26740a782bf17ed010600f8a7f00f62924020827914d901ee53f820d14b201ec1368a6c841b29fc106807b007a007c2338abf0b5a23fc2ec8a6d050a250c00d8047056a2aa46a18c990f621ebc3d98b9f16ba1bec3c9821304660204190832b07660a640d68c5e841b01ec00f8a6d050a250c205820c80f701ec4a1803d056a3f2455442b59a46007a106cd23155101ee00f81c51c7a29b201ec01f049e00f453f80411492098412a8943186e2962020c5cf1a3900f6127801f0076098c12f82591286292452c87d10b9e349c0a78226803f01ec5598a6d06da007c53f82b5007a093c131825f04b2250c5248a590062307c3e885cf1a4e0894113805b1f9e29ac746403d807a2a7415a80411442083400f8a7f14da01ec55989f106c22afc69b83291286296401881191ca10d8615a803d153a007c53f836d00f62acc4f88c1f0952250c69384031ce2387c52442b5807a2a7400f8a7f06da01ec55989f107ee10b44a1826300922e8a020c041041b0db403d8ab30b6216b45248667157d010600f8a7f00f62acc4f8803d153a0db45368d37128600c4020403d86da104c106836d0826007c53f8a6d00f62acc4f8802504be00f44a18031183e2afc0208a210652069c52c8d510bf209bc5c94041823233d201ec03d003e29fc03d8ab3008229643da87348083007c53f89f1036201ec55989c90e62) (q (ReplayFast.packedGroup 6 0x10cc08c841d15521d3454e4021807a2adc010805b128500860108a59049e005c559890104c609845368a7f00be292202dc01d002e2acc000805b14d9008600b8ab304b609544a18021149100f6536801d0002005c559803d14b2096c038403d803a000400b8ab3007a292413080719286016e219809e807b007402d8001151e240401e8d01006a01c202dc017156629fc1708c86807b093c00b8ab300022a3c480800d000e016c4a1826314fe00f415f8071888e267201ec221044a0cbc2ce859f05b2091c153835c803b000454780171566240400e8943007a093c131825b04c229b453f8a591492017c55b8447133a00d415f81171e46340202fc5c905822ef41118009000e0cbc3d182d90b460a9c1ae8244807b017c00e89430f5e2d7403f8a9d00f629b4480803d08b61164684807080ff0004547801d1286005c4708ab280fb238454e407b94fe0004547801d1286005c559805f0f5e1ecc73d8b5d153a1bec6818a2108b2116c4e680431a6201c40db8cc90f71017e0008a8f002e2acc2d78bf9008f181c54e8041802e2acc2e98ccc807b011c0228a5918ea288200ec01d0082222200ec041002e2acc01e8a9d0bae007452c8001151e09a41398a4914fe017c6d08ba71be1017e5108053002e2acc0008c2b151d010600b8ab3049e0104524825f14da29fc02f8e4d1551017e00e8a59002e2acc0208a4904be29fc61b89f114da328455d803d153a175c0008a8f0eba1d7c5cb8b7f05b628844e681bf1371010600e8a591cba29b201eca6d003a29643dc84c10bf23af402d8001151e005c55985af04de1fe464b8b8319fe27341a4864b00462aa401e89f10eba1d9c3758041005e29244e48a7f18ba288402587aa8083016c7e5801303160c5c095403d805a12fc009812309dd008e3fc826f19fe192c16f82d117060d242fc8c97139a1ee4260805b002e2acc62884df13e2288408e804b004629fc6f381a7062e05dc0098711005e2e7c4e48a4880471fe44ce80a300022a3c0118c0901fe1b9200fc1191811007600e8a49003e2adc010ce4f14d9007e00e8a49005e00045478a6d04f6046404c8447133a0afc791401d803a2a7400b8ab304aa007c3d78b5d0456116422d89cd009a01c200fc017156600046558a8e803b000454780171566095400e87710f66368200ec017156601546324017802e007c4a1401780022a3c0108a7f002e101c0204017804229fc00b8a5900022a3c01e805f003a27c403d8a490b860a0465a8a6c80f7011c2dd82531c45007602f803d004229fc00b8a591a3e292453682870cd201ec00e865f156d01ee14385bf19690076536825300022a3c2dd84f7008e00744808abf091a30ec61487650ebe1d9c0d181ad05520ab45ae86fd0dd628844ce8c670426047c01980ff063a055c0ae830503da0b4417382dd096a08bc1d4847f0692352202fc03d004229fc00b8a59008e0004547805f156e29b403d807d1a3e16fc5248abf04a6123461d8c290eca1d7c0d682ad16ba28844ce8fdd00e101f655d805f156e185c0008a8f0b66005c52c85df007a008453f8047003a23fc03d8d1f1492094c03e8abf091a30ec61487650ebe1d9c0d68b5d0f4e1bac11982350d0a084c16a8f490e920d4a03ec01714b2008453f807b1a3e2924129828700be2adc0008a8f0b66011c03e85a50cf6183203ec33b050e1a9c2448c4303460e4a03dc01714b200f40008a8f00be2adc2d989f118461d7c5cb80471c46094c5248c1b133a00740d987670dfa01f408080a11399017e01e802114fe005c52c804700022a3c00e805f049e094c5248a6d1a3e19bc6bb82c113e20ce40d98abf19521d9c37e807d01fe0c2a02fc03d004229fc00b8a59008e0004547805f1492347c4f88e230b6e2afc19c8d7714d9017e00b8a591576177c01e802114fe011c0008a8f003a24042dd8a6d1c460a1c33789f100f626745e689cd08b602ac0888a9d0fea28840dd805f0552337c108405f80be0c1416882e504660ea439d8caf0ee22f9a03dc2c31a0d01065548e1514d900f65548a6d0042385453f4021802e29640238001151e007412b803d00421cec37d87711bee020455481ab1442107c04d403d807a29240008a8f07ee0ff454e85eb00f500860108a9d002e296412b8047008211640384041999e008601e8a49002e296412b804700022a3c00e87951a9a30e451082d1069201043b986fd1bee0084040807f155227c40d180ff0072047c0428bf5032d021601e8a49002e296412b804700e210c439c8a6c8083005c5b1403d802e296412b804700022a3c00e85bb007a010437b86f5170a2e7c5cb8e390426346418f8323010a028622d809b97ae2a72042cabf0b7e0aa40008a8f1c822e5c5ae801714b216ec47f89cd00e2020c55b82ab0c46116454e85e51a9a2f543d382d308f61d64343407194b22aec7d38d0c8083005c52c804700022a3c01e8c1913e2095c00e8df71d862aa4510841f153a005c52c8a6d00022a3c2dd867b0862337c1098d19063a2afc68d84ad1ba900f600b8a5914da095c0238001151e00741fb83fd080e2a7455485eb083e116c33d8a211a360d2c55f8d190e562d7411784591f4d005e00b827114d900861fe8e70802f0004547801713e2007c4a1803d149229b45da867b139a010c0108a7f1a223062010ca6d0cf6) (ReplayFast.packedGroup 6 0x37542a7857d0aaa0d2436d815b13e6009c55c80ef0d021aba013c5ab120613dc1fb84251522009c1e6848b088a159c37344b189820f7c1f085e100a612c22cccb85173e32a410a8a911a6a292a2cbc57d0db6141c5554555871e05dc75f41979ec200c40cb41f780260ce40a281f68a870e3c0bb8a748a730b5c52a450f8ad23dfa1e8c4ed08ee12141e844d98a3610ba269c62d097f34b458d417782ee231225ec86b0ad216143cd8b5516ea22aa25cc8ab0b0e1e6c5aa8b7510d512c600084e1144512362468da6895714ec676448d9b163002224c47d1059111e35986b10b51032e06180ca886f2fd42428465105910be2be84768847161c3d28106883f3d6c11285f51ed5032e0658de0882f0a6c17c8ec8882b057400980c303dd104e0778b1a87d7150441643e787120be410b80871b5905fe0c4817e87673e141f483da8673030c19c41518c663b1a0a0c3e702820ef42be83eb1ac20544283854f1aca0c5415983990d5218e40b180d5190630841f883e90766025c7d843eb8a9e0ef42be83eb08fa15845f081530b12038c6dc857707e2104427b8d6505661aa40b18dde882315dc4168c0509d50fae1de857d0a0e0ad40898d65062a0acc1cc879b0d5218e40b180d50aee320c6108e7487cf05041b383bd0a9e36c45c0813b0186004c0c483f107b613dc6b2831507321aa431c80d519050f6e2bb882d0a8a14f43cd839487670ef45558f8507d220b44638540856b14ec2428b870b12032c0ae417580ba05d20a0c86b056a0ecc0a08dd70af207742be85631e8a12140c7820308ca13d479b8e77163618cc36d42b597c2054c5fa82b487670ecc435417f82fe004a1e8cfdf08710f3e5ed83a885c73a043ce42b582a60ad20a0c14102a23bd45fa81931bc22f6c17143b386ce08d66e6839f1b9e06140788947046a04aa1d2cdcd073e06143db8ef486ef15a43798b74868f2f3c6bf8346866b0cd46a48b1b06df16847ab436d801e001c0ae41218022048469943638b12378c2bd8d0f1d810d8635f84ba86bb0a8c72f435b87863f6a1a9c6e90e75082e3398e7716361984105426b84d60bc21a0cf8304fd0cee18883851d9637440c183c1106e396219cc0cb00250cc610388a885bf36c40a282df17010cbe5dd8aaa840302e431282b081eb019407a40ef8c6a18b42d4405b87860a6c1b3805b040203bc64e854316b1016e0bd813b00b50cae1d681e8865300c40eb43238aba0d9c6c68589001a08d2190c6e90b3509762ae825c83cb02dc28481e4863f01dc083430585160272173ca9105cb164c54242e388863be207ac0f50eae0672170cdb11fba2e02110c62b04410b7e061823485bb149455542db9ef239ca117c22f0b510b561e98f950b961b12155c47d1ea508be2418694815b08bc00480ad05690a9e1558e5b054e07ba169c5bf0b7a2c6a166c3f1105908be2b081931bc22e3c11742bf814a073c758802b00250ad62bc847d0ac207741018b8718b63782155c03b08ce364458d42818af209ea0aac47d0ac20a043528f1f02aa3a1c5b684bc854f3a3c58d429583de158c7888b1a8503158c23e86a502aa144c25c427b8ac603ac1018b871bc602fc6f04141890a063c0a08aca84f336c45c080bf1bc608d2100c3c301de0802073c0e71b9507c65c781f084eb158c66381ef007632dc1ed85c7163509c627d849684db11247da849684cf3e5470e86c2804715c401142659bc2290a131c3d71d6509760fa80c30b12032c2aa42578ab61b642ca422b869208aa129c6b90001091e1ea83d3000e0d02122c3d31f2a172c361423780ba025a11ac13b128d08ce2ae81f51fba1622117c3cf1bb908ae35c86ad0001089e29d882c844b15e46bd42238b76101c621422185360c5c1648ec7006a004a06dc0b701b625ba108c113041b1e34533420b8ac6376a0f6c65b0f761b420cbca7114ee0fec5394177904e0dec45c41198ab61b2a08bc2f9144d044e2a78394821b131c2618a2e81cb2ba41a88a3881c7004c0ab815d01863d8a055c39f16ed015602a8f9717ad02865178a35098628c204fc6190c35026e08a802b00ae2f746c68fc0810b0cb434d821280a301442f1407f98821b1a03ec491004a331203dc72d0dc101c624e852680bf2b1c02f8aeb04a625fa02fc26104aa2542023cc9b03dd010e48882ad130d010657689531592096c56e403d82c63c32011c47d0a2213ba010c4a107a237ca00ec11d00961b7200bc04b01461b92000c001151e005c559801d07ee0fec2048405153a250c554802114da008c74c87168043005c5598001151e0074204894307f62a740108a491d3229b2010c02114fe00741fb8001151e005c55983fb153a01042028aa90812250c01e81c1038e28844f889c90e562d7461a8a59004629b201ec02114fe00741fb8001151e005c55983fb153a0104204894300ba10145548a6d0046046452c878f012e27c400589c90e562d7461a8a2109be116c0cc4021802e2acc0008a8f003a10244a1840515520fdc0e58fc314d9007601e8943004200045478017156616bc00e86f50df62e5c3d98e17008d007601e89430042007400b8ab300022a3c02f841908b60fa41f58aa9139a010c63b8d3113e2068c0d68c471441017e0008a8f007a250c010801700fa2aca02dc539040900f65368021003a005c5598001151e))))) (q (q (q (ReplayFast.packedGroup 6 0x2332056c1df104e153c2bb8e770ac636cc2e286210c52122c46683e9015a16043ce82290eee1904226843b139502b60ef84f70a0e129c056841e8917142c18f82378a9e1c1438387770f3e1134298858084531e746dd879e8327000c01c804f1d15063e26b8236807f3a6c0f74039807e15f423686da806b08a401c803503dd00fe25e80030afa10bc0c7848b007e3034770819301a219ac3388f1f0a520fac5c483f11dda025c0178a3b1119064e2b18de3170e3c8c04b418f885e12f42bb818f091600fc0c980f7012e00bc0168205073e0d14352857d1f49135e0158ef0832f15dc2538d68832715dc101418f885e12f42be818f03262fd40cb803f1f7e00c426b84931f45135e26b8f690a51065e0c7819317ea10bc0bb838f08b619dc0cb88cc8327064c21784bd0aee000c245803f013a025c7df802f005607bc5ac839f068a0cfc35f86a50d461a7c1398a3b0c823bb4447881911221fc40f288388917122c25ec0030cfa0c1a110c29b044112e6017802d179e3b3a25bc0ef0d823d3a208cba11cde0b221f6c2d30c1501fe6d9856300fd0c6620884f084ab295412a8a4484870fb4306422582fe089203fc07f01dd08861208f430632090c11044a78abe2f92249c47d1e510fb61f685e909e111062d08614886f0d2c452441189061ada14ec47d07660d1c04b40af853a02ba1d9c031005a12da1a3c05900ba35ea12cc217068d0946780825104b23b4a128ca4704a2295a0cfc19f122e24d40da893a87233dbc553849315090da658e8a92867707845c8430397122f8c27842e38e323b1215ac5690e422dd2135c4530a91056e23e82b4819b004c19c80ae8007201400186d502b626ec0668d6f1eee11b47c2854b0d2e18cc6d988cd07c223541e3856705c616020adc0cd00061b546b7855f0c6636cc23688b910962354466856702b5089628d88d0832b2b140ca420f88da3e142c0415b8aa214147c540cd8006013e36b88de8007033400189bb009e20120a0c64304d5013e02780cd0006050421b815a80ab015455a415b82b6013c2368f850971056e02780cd000607e4260857d08da3e1455585290346373c0c2895508c2116c51189f3157a2a7c08e80530bba3072027c8050006056c0a08207019a24143ab84c10a9e10bc1ca83f707d21e6c3ce8a9f16aa1c24027876b0ee62e7c37e83030a3610cc2188425041e13644a28ab515220e441128f2086070e543cd8b55155621ac79081630765056e40280cd000610bc1fb83e9153e056c1b48aaa82b70334217854f000615f4283815b0979033606684a70006189c2538003060618cc01f854f088213dc28d81cb0382071c72b833b08223b8c3358c830d52274445544418882129a181c1410006129c236830289b7157c4b244d990ca20c47c78810896318e47aa4437920a1924319826b85fa0a6c76382c9163e19fc38c821f04d503360018141094e054473c8217043e2f7406680a90aee00fc3248e4708d10cee1f8833a882337346e7839f1d220cfa1b4c4b10ed62e7c741820f863a0aa412782171496083c71c85b1152210ac55a4303807e0274319821706063adc0158bde853f0f4c2e5829e867702647c9802b1cf908fe2f584f0844b340c540415b8a360fa40ef81851e6a056c29d8311032a0cec70d8436843715442a6884480ab0fec54f4003800611b42bb800306d2157c31986cb0d421a74320821b07de35bc112858700aa19dc33e879b07be2d5423e85150952122c35984f50bf6058c11f8f21013a009c431422580aa0da423e800309ee21ac319855f0d961a8434e821b07de104202ac369000601541b4800308fa15dc27b86330abe1b2c6b786a10d3a086c1f784eb044a1acc33e818509170e3c0bb8a5c80ab077c23e85770c66157c6b785490cfa115402a8515030a3e3202ac1950aee150c02a820287c302dc42543df8bb62aaa1b4c00306d211b42454369800611b40a08f850b0e1e7438482cb9172299c425405583be15dc26d844308aa37845ac83a11c320b2a001c4c10006122423e84a700aa068c28a842f07ee0fa4468818b15562a7c3b4804e85d700c4625405588fa15f42aa842f0a260fa454f83f70692300c468836914b6179402a8c3305a2093c741404f87c22f5c1ef804f14b617744e782eb1579122e403858710121e7438481410fce3cbc3fe4445890603ba013c027088a0fec79f4445952a102449c402795062a1c20189368007009c26c800287b7078478743d1806200ec0e741738d4e1a2c2754003804e068c260854f085e0fdc1f484a702e60d240c58a9f14460f6c001805309e505ce253842f07d2009c0a084c1088a23442428aab153e0f441c6817282b7234424185470a760fa427883f703f23c243df86b70a8217a421b80f1011e056a222c54f02c60614435865111890f461fb81a3049e024c4a2804907c21dcc37e808118c600540af89f282e707540e8808f02bd056e4918015034615dc26083d11a6a00ec020815b088a0f843b78773180e1bf40b98081023a247a222ca0315aa1be44ba415b947228dc5148d531259009e21783e907ee05040ad857d0982165c36d855513e62a7c1a484b10ede301c21989450092303c511857d085e165c36d814105520fdc0ad89f307d22a7c258876b0b322b043b78755170a130427080010bc2009c2188ab4804f) (ReplayFast.packedGroup 6 0x2cd412d8ae682af001c0ab42ff87de111209fc317027e361a155c5150555090e5e48f2083270ef45aa8b531c0e3c8406a81631b6e3ae40c941ed85a62ec20c9c3bf06e900d62b18d99006903866ea8c4e81230384048813d0399030617d829b0181052e36d831e823717fc0f640e98486184a05ec0bd0295030678d8fb7078603a40bd818107c6030408d414b85f60a6c0c9411b81220bfc08d413d827a052c009431f9b6634fc73b419387ce064a187c6ad1041087e10f8012800b0c3c00242dd8742104211bc65714d1031e6ba852b018d064627684f109061efc0c841958c6a16fc365418d8c9a17e4665416985360efc79940ed93c2123c53140c589fe18043bd40bf822e105c6304085867207d203ac5b901090046008804f01d900fe4dd88a080230654076803905ba05a444e88db1ee61b546d986211cee158c0ee854f0ace02fc40280b90b0208dc3cd879d0e8e1d043bb844d087615ec2a489cb00ea26ec2438011001e2c9c01f4075817222e41d58513118a01d46cb88aa817f2e046f1822b017e23140c68f1b018905a601c854f10d63dcc0b488da85bb00e40ca854f0ace236c2808aef1f3509ee5e48f9a832b00e407688db0daa35bc2af8f770d2e18cc6d9884b11aa04cc28d416982ce0ef47ba41658072236a07dc2a106b903b601c88db0a0215f407680fb0db626ec16e40fb81da05a401c88db0a02153c2be86db02261e7438484e102ca1c242a7827b065e0652076c0ed02d2159c18f4075913a01d407d8882863f153c44e80b9063d0b2e19d815c82d300e446d81130f362d4c6af82cb118a00e42a78169093903b6076880482d30f040b4432f8a9e12f425f42cb859600e407688db0a0215f436d8aab085e14941fb8489086210642128433156a2a7c54889451c2e16bc6178c3c859700e407688db0a9e159c280857d0b061e7438488050596189c29283de82d3158c1b141659cee0cbc6d840f59abe1ffa076c0ed08ea153c01c856701ea05940b483310a0215fc3cd8b531e3a357c22543318662159c2a7857d1e3a18f43ee87df0dde1df420f857f1136356427e4169919623646af86ad159e05a43ed88b70dda35845b788d282cb159c2a781650a0209ec2bf885f1dde1e6a0b2c86702ca230207ac0391eda153c24e40ed81ea03b423a85010aca153c2c1879b16a6357c7b688c31e3a112e10388a281eb03b40ef84750a9e00e42b388d9108e0b6c2c28cb911361e7445482fb0e120f0c0748f1b0536359c17680f5116903b601c8f8108ea153c227850104f6112c434858305b632e43cd885710b62d4c0768d5f1f76217a227cf810a9e112c46c886705b639cc65c889b0f3622a45aa8b99089e230229ec74b118912fe103884087c703a44988f1a8243378c5f48db0818b2e0405f8db10ac607741e080e7018a2e3c1f181210c5212fa24ec8db04f621aa225c847106209ee1de8fe282ab304c14840398072081c413886b02aa013c13d849d089512c618086471e291276001889d017215a42a7831f863e141a225c27b1009055608984b10f3e1bbc383879d0eee055413d854f0afa14f424e827b0006112c42c453d82aa112c43944b1889609ec3f5449d8172189422681030cb210ec258444b8f36055413d853d085d05562a7839510d609ec0aa859a86bb0efc5e841558f362d545a986cf0d521b4431c8f2102c6158c0018edb007215f424e81550896302c1ae449d80062e045938db11bc612740ae444b8896308401e459b8a9e0e5413d879d0e12000c7cd427b850209ea2b0c33b01c509ee43585691ce609ec2b4879b16aa113c462437584720dd4513427b88ea158401c857d077e07740768fbb04f5158623a804f0b36167c2b081128b3f166c285cf9d0a15166e23a803905f615f479c45618f3a1c24674437f91060dfc45c450b8ad239ca24ec57703ba11f42b0849d09de2e9427541978876065a18fc50b1e0a0c7a2ccc3bb1ecd165e05c80b71079161e31c844d08763c9224ec1dd0aee15842c48e6d088612722aac0b9105d14f61f4803c8a73271429c8aa4889715dc01e8e7507de120c31742958aaa110c2af81dd1e2e0fbc1f8844b052900f65a98b550aee14f479086cf0a8a00f2066cbdb0199026e04d8c128933159424c455583ba3d322a5c4f91b3d08ae260822a8a270edc28945438006236a08bc29b022d14a62bb8f8c8933153424c451b8a022b8a289c1691fc9136612f874e879715442c043c98c661b2a01cc8ab079600e441386d5009e13642b18d6f113a253c1e444d98a9e013c2b484d90a26160226cc79d0e1213647cd43cb879622aa14acb8f05290f2e2a7803906ee122c1e4c47510090c861e583c9064100e601c886a832b20c46b3885c807300e41408194815b0a6405644d980060a0623a804e832b22ac0ca80399bae00e213dc5630db636cc73b85c50c6e169c30e8f171a9500e601c8804832b15e413d884b0af209ec0ca84d909e60a04289c50b0a0f11b446642819f3a161a0cac4d91036153c2b385850f3a1e7c38487071bca203c14087e1007202e40ca44d980061364425847509e7154424544e19bca359c44944d98192000a25eccb91091122e65c88de883f189432c419381822dc2056c3af03b20c3438e4039800600e40c9889d0172159c41388ab129e21ac0568f9b0e3611b43838229863e)) (q (ReplayFast.packedGroup 6 0x37444624169850220120b2cb510655051617e8b7a826f327410140c9826e2352060c183017b159c00c816508ea03242a888df0b0a1e6c3ce870901822d945cc88c516a6032400c82fb16aa28b45cc874b007a0aac5c188d5017a0512060c019018221aa0b2c4750192154424588aa827b121411240c980320324425412f870a04f2094c4c10a79040e02788dc81b307840b440d7825204ba008c1a3002101fe0ee807e80eb10941334025804a01d2025cea110d900de63080aa8053269c584401d96a604144384019913a05942b4854f0b0a1e7c383879b000a079c1068019003a035c0a4804b03de00a446d8da7006e36e424640d78912068c2a78569100a22e446f80b90b0a18943ce879f04161d0438387d7055e040c08380d9044500762a780190912083402581a3000a21ac40288b90ad2160c3cd879f0e0e007446f80290556236a014cb5510d615a4402854f06ee22ac73f846d118a23346e088830602064a00ec54f0ad2160c3cf86ef0f3a1d041d580b90c4a08043eb820b055e1974211839b081200a4159401983ce00647c2800508da09e200cc1eb0a9e083402585670b061e7c3ba87070f3a1ddc3cd8b5510d6201446a80b9077a0c547908e0701ae00f41ee83e9119a09b41088dc11d5e10342078019003a1ebc78c41eb841a079c002803503d611b400281e704f315f40a541eb84ea236c2be8523100a22e446a88cd04da02e40f58321065a2b4a136c8d504370f1c466421191aa07ac466420d88de23340f381f31b622e0409680b103d62352105c3411ce507f611c80ab1cd507ee0c58b6683d7153c1e3850503d61e742bf85310a5e09b20f5c7770f0614ca0f4c51516e505f62a78376827f05f409f41e78a1605920e4c18905990596025886a828b3cbc45c413982be078463840ad975a2d32025c0ad0096236c28a847d030a0b340028dcf01e22e346eb81cf03a20e94046838c8097012c0f980ac809705140258139000a225410887f6828f08342c24145907a012e02585651b8e3c2c26080b304a5012e02581390fed012e02581390fce05140ec81391abe1f642cc82070ff5051678587fe827304e47b688c482733dc446d83b71abe1f6409c81d9040e014c18683ad073a22ac14c889c827302b40f9884a823b0f0c0ef8db10ac61eb409d8e6d05420ea4346820b066903760058145057e07ba056c0ad01ba3b6c6e78b810ac639b40548db10276378c0ef80050afa15ec77a8c730636052c3388e7681bb09e4056c11d040e014c10880dd015a202208ec84d01bb153442585670096371479740bb870e36a2056c0dd040e02b47b88053119e076405d40dd908a02b62a680ad040e15347b88f6d01ba214205dc2071eda229c45f80bb1dc902b6002811d0272081c7308f711eda0ec444d88a9015a230209cc053041222d208ec56509f2012c7b68fd702c60d7444b8dc903d503762b284f91cce13045a98d5f107e11d41ef40bb9132166445f40b38d5a210a025c20700a50016002818303e602ec18e804b028e159402980b305b620d2059c31d016602ee18e804b000a051c0c181f303063a94462827b1cfd001600284190305001618e804b00a621ac18e804b028e13047be811d069222741d7831d009622ac14c83b90aa2051c1cc8ca3056603743ce816b0e12072405d8d650d56001208ec31d0096051c2608053072a227418e804b028e3de465140b38096014c42c404b872e060c0b28ea5030605940f9884b063a060c2b48165034615442c2889d075e15442b484890f361e745aa870903d2079c05d80b3043607f40fd804b023a1f0c09c421b876a23120b2c1831b5e22741dd83cb040e0eec0b2821b1bc90f2e10388348777212c2b482da800b15a42c1879b03b60acc1cc8713009600121cbc20710d50e567c384f91d5a232209ec311030e04f407dc1e301f50c862a6854b08f631ea107c20f0795031627f80c50c0225a44b8431b8ac631cc58d4319863213b2160c9dd1251086e384879d0729051e46d82c1028e22ac23a8003113a253c40241658aa215344194147809e236c46f814702ca00e426d821b08de3e1210dc8ab0072136c10d8d9282cb05946d78011104505966d78038828f014c455816511b6000c183814709b60c6c402821b06ed0c6e00187eb01a215544c7414780a622ac0b288db0582051c00181ef01623a7c2b480030afa249c2a785850f3a1e7c3bb86ef10061fcc3128587083d0b06435805380a622aa107c78d1ba5053e00086ad116504be349831a80a7014c45c40919376053c1c482c104b1014e0c1805301223dc41fb40538306014c279841880a7201420c855103b2159c1dd820f0006150c218842f0daa3ddc313869711aa3df423d83cb09321e6c3ce812f16a61e2429b87090f061b4c72484cd087e10f472984950c7e014c1cb8745064110c63548d130a7910be2a88296841f159c20c8551085e1b5444e89bb1ba61c243ce820e885f10642b38dc711390b063528f1f05823aea20ccdaf10950fde35c83e78a7a00021f1c6ad0ffd060e008882681cf22bc11588a481230f041888dd1070a060c76880e701210f7e78e88cb1abe213a1bac0110fc50d8e2658a9e86bb1ab46af878b1c910d562b781710d5a0d5219cc00b000e0682198caa3127e06cc4f6432f93d227640d68916863f00ec1eb425b92f2) (q (ReplayFast.packedGroup 6 0x41a02dc093083a0c2c0c8403d800a2e042ae80391e463b6c6d88053038a06e401a88db0ae2378c058851904ae165436a803d02321884235809910d6237c2b783bd018e2df4455863903f9014e06080051702157401c803511b600f408c85710a32095c3108db103e607746f188eb0a92120c4158479016204b42ca86d5119a237c46a826d1d5e154c3bc87770f0a1ef424b865d081624da01ec00503e62e042ae803511b607742b880391bc623ac2a484831056146412b85950d7e030446f889d04da18945444039800a36341b3800f0072318401c805b0536001401a88db0ae2157428c85950daa07d40588d8d031216240ee8d8508d635cc1f883eb023a1acc358863904822fcc08b83ed082601ac69d806d00a600f446f8883023621aa01ec10704a21c0c01e885280a7014c05a880d02361fba029c2510fd900e601a88db000a36340c4855d0b1207cc0fa851903ba134c16f8d73059a120c01c804f1e6e0af408c4039806a236c28c8d8d031215740f98d8503ea331c166854507e235cc0ee844705a62fb417a806100ae3d7c15b8a5f149a2984532893307ca298a01acdaf018200d4002855d098207740f98db117023b6c736813b1e4602a42b985491f22121c2a085a10d16020c08c4035800a00e40f98035098202f402940c188d6001205ec573077e15740ee829b1b1a2ecc1d4800f048203e4243826b015500d603f80350daa001401c83bf0aba07740f98e771b6617143538bb305363c9a05ac35b0fd501fe09484c104a500d60028471006a001401c82d1025223141ad81f3061a15ac6af886b11aa1f341aa87db02e211ec1bc86ed09a2133c27d8c2c806b07cc01c80051b622e04096813b016a227401a807f06163d6444140b59ad621ac46a847b0ada076c1df855d0982077414d8bb3090e154c05a878108d609b413888cc816b14dc21d8efa80ff00e440b83bf0aba13040ee8f271cda2ecc05484871df5014e35c814e8073001401c8da5117100e600280391b6204ec18e8053170207cc2ae8575098207741918edb1cda290c054854906360dbc24340538aba15d40ee81f31702378c36c8d851cee35b46d94039803200140f98b81007236cc18e8f511cee09d46ea864f11be22ac31e8afb08d609b2027cd4910ed00e636a886b100a237c39388aa803311c4002c8dd0007014c10380050006060c00c80bc800b060c05e804f1d5a2314001c0030306013c002805301b203ea001c003117100460948252800702d40a08011104e00e40798002803b08ac4304019809e041433a81128007014c02780190a9e158c07f800303ba01fc73c83c902a2173406180c1003901fe02780190a9e03fc001807f003b02f42b28053009e006402d8585003a1e6a079c0390a9e03cc02780bd1d5a2312079c04f0032014c07980f480ff01fc02940f5817a013c75680ff0032000c07a88cb0a7a2d9207ac053009e00641de850f01aa0a6c1df80bd0aca16143cd8f3b0482076c14b8b551e42132429b843b0ac603640fb80090199030614d83bf1766190c06040f381e61924060c2fd077e08840a2407f809e006414d857d077e03042ce86db00fd03060798563053607741df80d917660ea40fb8f13048203e40554039809e030401c818303ba013c2be8019017a03d43cd81031f661ff2081c04f0a96200207ac05316a603d43ab87fc8073013c060803903e61f8a01cc04f018200e4081831d009e20242a5879b16a61f8c02986490ac6013c00c80f50c660f2414d82fd02f233c207ac04f01e9040e02780c1063a15f436d81030a86052a081ce77063a375402788090a961e6c5a9810300a6013c14d807f077e03d205ec04f003202f42a14053802205940a380ff02aa0504029416582ca013c060837482cb013c05e8804828f05540a3882682ab02d40aa886a807300e4405415582aa201207ec1e301f90556455804f02f904be1c482f904b103ee1c280fb025e0c4465d8187043d051e02782df0031050601c88db0aca153c027884b028e201201cc04f0072000c00c410380321f8a05ac0c1009f013c0cb86d502aa02d40818165028222720b2cf770c663b2c17e833282831b540aa89bb0206060c05a819304123df205ac0b500a6040e435857d02061b540aa89bb02d20a042a78165113a000c7bb86331ade3bf47be869f1b6614fc15a8141115505960b2819782aa36bc0c141658daa05540c989bb1f11055605a88b8823b15dc1f5864d063102d62be80b5020503262f68370816b060c14086d5016a227400180c90a8502d61408805016a0c7436a82a90172059418088f303b2158c73b8db3006a04742e2862102aa3e242b3854f063a16043ce846d0eee07840cb844c83c3153c7c085810f3a1ddc136827e82ab36cc31483011b563dac258823d0c1205520ecc281100a02d40b2830101720aa479e4193850220144258567041d0596140880501721b5444181931b6618843eb87430de205920c9c281100a220c4258dd30e361c1c0b2cdc10a0d02d614080b50a86000c36a80c99eee18cc6b786971b66157c7be80c9109503766e78235030a037205ac8ab113a0eac0b486d5053202d46d980110c42153c05c894f05621cfc3a1875b089a14d46ae882710d63c2c46240b5830605a444e884b016a0a641d585510cc61c545aa8b7503b2059406a8d5d10d6) (ReplayFast.packedGroup 6 0x53c50f40ff818203fc0b581e1006200140df81cb038a3f441eb81f70b42236c7ea8061191215020f0c031000a0174239809882d703040e5816f03ce391c0b5416f80320304309416b81fe030400281bf039611cc0f38c150002236c0fe845b02d6131c0db8a1482d7017404c8015182a00043dc8a19138a29540f0899702d605bc051835300a1079e0ff8a951542065c54340ff841603fc0d181c50396130400c80c10c26001410082050ae2079c2ad8081041a07fc1f78f9308a21524241820f0b2e26344cb80a51325083e0778644841b03fc0408aa1150e26640cb8597152a0fbc7c984510c8a11142a4420b838a001406081cb04020064309849308e6203410489eb15422a1c2478800841307643f7420591da23dc47d80a511f10806018814a83ff07fc0d481b7150507fe549819f150907f655084c7143507de2ac8ea283eb2c3c58681a9160907ce57c8b01032e2c1a0f5caf703522bd20f3c005007a071408a87ce83cb07140df80050aea08145218033005e002c1cf81df03ca0d1434f80cb0d4a121c7bd41e5800a35ac1c6410f821e290a05ac0b5143507863dc8f9304a9076e20388cc83b317fc46641d3881223320dbc405119901e603c88cc836b140c46641b189f623320d7c403119906ae20088cc83530ffc46641a587fa23320cfc3fb1199065e1fc88cc82d3102c46641658856059206ec57101b905862af816880df10d40b0404d809a01ba0c9c0ff007906260658e5e830f363c002411d823a204a0c2c5c1063d055e00781568307014c184417d8a122332030c06116050596413851f00e504962b8812480ef01dc466410594662c5c0d689628207040c0b2810482f3048c0938117839e045a076c0ed14bd040e0818fab035206b448c41698d3a3a120b2c1a7035e06ac48d413382662352089cc4b02260f5a057c545090a02bc009416185163f12095c05d08a204ac1fa4055919a0154548415587c6202a062c0c51199045e08b882682a30df4458414f898a2a6a0a5c3d71b6a0f520a3c04d16ba01ba0a2ce3f061d03de145861281e3239446540eb8b423ef2065c55b000902c60a0826280df177c6374027800a01bc0a280eb1dd611c423585410af211a41e080330196312422080b1119a209c07883b30282009c352803b071e067a078c3d306d2142446a40cb800a051400480eb1dd611cc62c80cb08d600cc413851101ed032e0fa80cb1cd903ae002846b028e052c00280eb006623342c7851101e1052e0a3800500de11ac0ff80eb006615e46bd882d0a762334078c58901e2209a0a3c00500de11ac0ff8145078200b401d814709e211c446680b10189051e0028145005a11ac07580330af2077c22a858f0a9213544668593100a209c03b894500021b344a04145828a00142bc8469088609920a2c57917ea00142ad845507b50506759803b15c101be002846b08e601bc019882703be1f4c22a8233025603da09ec3d31f2a3212095c55917c901260248a72824b32342ca40f7919a03c6402884b03ca235206ec511193e04946bd40338066031e28c8004814b123c0634033841206140028d6b1b9e03dc18180f11b9a0e7c06e813d1ee200cc0e7812b014a2fd47ef808d118a201444183e111562334116899f13460fe422d89a0806708240c280051ad6373c07b830301e2037409e8f71034613044aa8b8d028211ac0ea838d049e05145fa8015006620141f0826d133e26ac4868d5308b626a20a2cdcf030a15e437141419b9e06142bc802d0dc62fd209ec18507a206146e780f117ea121409e882d07de375c63c8c4518f21edc22083d8827726d41ea803103a504d61c18d94823b207c40e410d821a2c5208dca1d127e06944f64117865e045c0d281b31431045e49d81a91241044e2e581188223222c1158880817708e41df8f210176381a085c47d090a057205dc0d502c602ec1b58161015504264f189351e563cb207ec1df01f9041646b892103622762081c103058206dc0da89148207249451881b313b503ee01581ee81f329e449f81b113d903d610e822e81e711442a440bd892202f410a40c7880a1e443ae40bd8e5e1ca400140b59542131454a400380061432058c4410fa9011e003800f008e2e1a054c945034a27ca052c0a502123d02040c7191c2100f62ae8b69007900860068443004101ae2b680da809324d451f801b049e23d4527828d052617940248a71015226fc0408bc50cf6109c66e840100d6264453a8f950d7a126c2528a7b08a61172054c8f50cf6109c088806b08aa117c7ca8e5508ee15642a4849b0107067c0eb88268103040466e89908093093c05489bf0bca1cf41fe85bb0092006c37a872b0ebe319c0408e3904260f3405c82a9026a264404189e281530ff42dd8049003602a41e680b10dea1cac633808118d238e410980ff034626441548135164e278c0198c8e81630ff465640a98bca3832041c033021501ae51f8a790b6a33744c88beb0e5601ac53e85c10c162ffc2f48a7b0002185c3418b8a80d733744c8893500d6100470e8a7480d7337c5f54061951a3ee4000405b8d7e12d2029c00308e6237201ec03511b6378c11a80051b62014c0dc806d03e62e042ae803511b607742b880391bc623ac2a484830162146412b8edb1cda029c01e804f00b6201446f889d04da189413f877f0e16)))) (q (q (ReplayFast.packedGroup 6 0x2546c180390726097403280a100c60774125811d0b4a352416c80051b0600e407140a1800a360c01c8db106da02540318241023a0e2c034806504ba028428e80d880cb00142ae8589000a018c6c18039019a001c034806506da042c2888acc819b00140428005012a018c6c1803903ba002c00784850286047c066821f0495033600285710bee17e427a4095800a018c11d82f90472105c6c18039053609740ee8177071e03a404a854507520ba4066848501c50256002825d05f2018c11c823d047615740818689012a164c3634095800a018c11c825d05f208ec08186b90ae2360c01c855d012a2e542764095800a018c11c86b9012a360c01c838f02ee105c27480051b0600e40ba81fe820700146c18039071e05dc2ae8b95000a15740ee80e30ae213bc69284f481d300146c1803900c608ec20b829b073e15846d840e381c6236a06eca0701ba3bcc49640dd836606b44ef40bf88b2332a04ac0051b0600e4413408b94ea284c2628a7280c700140318d830072097405f80e9012a022c774811f1b61025600284d71b0600e4288851701ba025a045c00504ba03a404a82f90ae2135c6c180390116063c63f81908117001426b808b02060a545ab4103800a360c01c841507d204ea04ac00509ae360c01c809d1dba025428b805d02b62b32074c00509ae360c01c838f02ee097446d80e305f20274795809500ba028428e8f4481c71ae4579819b028a28aa05fc0e3017e030406cc0051b0600e429385931f3d02fe00280e301b2360c01c85710a22134c2c980bf02b604847b284f481c7001406c8d830072018c1c78177104e09742ae80a101c603a40ca841705f20a340818105193e17a435b868902c238dc08c4105800a15c46c1803917d21f3c1628b1b1e6e05ca081c0050ae204ec0818d7b02b9028646d819b0d720282074c0051b0a360c01c855d01c6065476b80e9193e0482071c00503ca11ac06140d9800a11ac06c40dd801e3d1206cc0051b0600e4031838f02ee209c6c2855d03ba030c06c83ed08b615cc22c826705e20be406e80710b110376082810f00ee25840db895e81b300146c18039071e05dc41380bf07e6001422d8d83007215740ee858903fe2e9462340c3800a09d40a98112817f00142c980051b1e3e7c6ea406380c6036405f40639b6200141df829b0186361403181ed05c20bda031c0050186360c7128039072603642ae80dd02a62e1c03180e31e06019c66084b303c903760028d8300720482061cde3000a07746c180391b62087c1c9882706fe018c78184ad03fe11ac04e4063800a15745c380c303ba0a6c1df8bb31b0600e417782ed16b60dc41b58317043e038c03180dd191107c6132860a83c3086c0f081f315e907a6108893b1526069454241e1843607cc0ed895883172ebc0038ca480130024003802b03e104fe17c8f148277121456640c5800a14640c580c5027e11f46138b570ab20b3422884e703c6004c5c683b303d103160f080c5000a07ec0468387031611c4064813b0ab609fa09dc0050316146406283870276079a13fc45109ce383c34c41e1800a014c01e80c503f6023428c83871c4e021c2bb818b03c213c46df83710956116c72883db0272004c5dc8311074235f477f40c5800a1464029818b018a0e1475a8fa903aa11c46d180c907e218c40c181ea818b001428c8053031603140ea8e271616368c2ae80390c3d0316002851900a615dc0c580ff039e26d423880c9018a116422d827f0616060c14d83bf05ee0d941ab84ef0a8e0ea213fc519136a09fa064c613070e099406442ab82d2076c592421d843a25f2064c2970192182a14cc38701fd0a5e13287d4850323ec0b488f884ff298c49981db14bd009e230845b004d09ee51b84c71665055635c8155000109e650b8a1b033e285201ccda5007109c6132866484d7128c6974267974a1fa2132c0050b7a16fc08c4263842224ec17381a51525084610881db03562a0a12cc34d0001095e0e0882519e9095622c8b3e8437086c57f407188a2349403842538b26079a01fc03f112908d61c281cc8353031462581a8821b305408641fb8a3207ea119cf950d7e355a0d4c233046a06a40d78978846b25cc0b48b28846725fc59a81ab165d08be49f8a89034a2a5a116c9451522069454f422b9c5a1b22102c2051115089649d81a91271085649e8215127504ce099884a8447265c4c981b7133108865398a71033e29da10fc29b077e1d5c1654029805206ac4d2421b92b6069457b41f38356065c4ab41eb83e607ac0cf81b715fd05460be821a823b04740a8887f06f621ea0a8c81f02a108764c081b712d9086e10d8966842b06dc49b421392fa26040d48974842324e40cb8936806b00d446d4201840224dc49e819f1271083e210810c841b086c4c9420b871203fa0afced502bd08260f3803b0651081635688808403080454381a5152908060d781d3150504363dc8370814302840868b1109962c62086c4c5021907fe49a8a75035a284a0fec55d006a35e446d41e58872079a087c209101903fe00c804b800a06fc060804b1486043c0f28eaa8097030476f80ff000a06fc0e581c5009623ec4f58aa103fe080443880b503fa305400042018ab214a20ffc04b10de12442478ab116c22a1a025c04b10a907862558d7882d727bc1c8414f954e) (q (ReplayFast.packedGroup 6 0x1afc25d809b02922e0407ac1151e95026e700805301d2029a013c0270902027c07486d504e238042a086bf0976001402b809b005a2f6a013c09f01d21b54108827100a638040f885a50a8203d4243802704763b34002809b99160a0c04d82c681eb002c0938179024631fc07b81d0810b07c407480850a8202bc0f3405b81c603a402d40af81c603a41194085810a07c404f80af06e61ee414840af819a23cc22884b6810b23cc04f80cd17420b1410c80f508a2087c04282f5015d02160f880e906e6021207acba103e203a40f5409f80a603fc18580ff0c2603d4074809f03ca116c1618613042a088c052815f0202043a07fc61301ea03a404f8085810a2be458381db12b9027e04f80ff01ea03a45d08f950b8e063c47981a90c6e18740c041a99896001c5b68d55022e020c30984110536270c705892f137a1fba0c7c6131c520ae40c0828111cd060662580071aaa045c04181810342136c1c6418186b21ea204fc2070306038c07f820701ea06040748d55022e063c0418e0b16da3e545d080cd0a5a00cc0ef8613013e115410f84af08fe06a471686bb0f0e08140fa41a99dce0d141c6409f8b8e027c3e082dd0c6d063e0ef845b04ce1f04716818305b906060198207019a077c30980e903ca116c22887b918b2087c0bd818103063e4435f84bb0376253444140ff81ea03a4413818f01fe06a40298077021d03fe0c780ff01ea038c0748d551896002c003811703be052c0ccc45b174a06620d4c6130429063e41380f50c2603a40bf40ff904e03d430980e901fe05fe49e8aa10366057c6aa89ea81ff209c07a861301d203340a58053021e114403b88e7042a087c7ca8d551896127c0c78825022d03d602982eb01d2027407f817f1f7e0164753800b01ea06a427283611f2106a630982eb042103d60bf80e905d6184c0f3809d01fe03341ee84510026087c0ef83a707460d0c07a417f813a03fc175861301d207446d1805d03cd022610885bd0faa022403240fd91e60be407e417d82d2074c0f6415f9542076c54341418c4207940d48f950282236c0a58aa109862a520a5c22502d206bc5494139955e2a940b4894082570514089829c824b05f40da88e281af19ec06b861281eb016419c809881af035c14481e881af19ec2ce8613050e0a2418f81d6817f04740898102811f040c04182871f89000e0098003012602340a583d5196e06e40e440138006004c0478093018e079c049845904de0a1406280c700a600f407a81b908b6029c17c80a501ae04940db8a7714ae2abc05f8a1a824b295450c8539086e29d206bca1514e2294454580bf8696314a052c9c1138a06dc4e34013811e000c06380a508b2049400980d709d2116c0e88273017e3bb407688ac81af05140638053002600f40498087018a023407a820b04e628f406b8547090a00cc05f83c5079e029a07ac0c7011a07440bf81e301962e92009c033011a05140958545024a14ec0638053007a04e408184e3090a151c00940a781a202b41114013818e014c01e808d010e004c0dc81c50126116406283ef08b603d405f82a105e609a414780a681eb09341e2833d01ea0a940af412b810e02340a284510256004c06583da825706e4063814509de11440f180cb09cd04960498087018e051423e8f2903722e3461281e30bea04aa052c08f0006024c06381e6811f006400182650126182c2f58a830006024c132860b0bd60a5c0ca80c7047606e413b828b0512031457f800113ce294c539834d091e2322044c0c70faa13c2001c003047e031c02c805d0112031411e81e6800708fc07f80c70346092c047802d03a2000c05289fd13f627fc13181b714010296260812514e2029453a4125824a13a41298b12824b29dc1318fc50249000e06380ff049600b40e8808f018a00bc11f84c1034608245c184e904c609d413f825903ee0944679872f0e522a84247800283ef0c94052825f13921cbc3a88a5503ee000212cc27f150e2a1426c825914a109fe4f589e9036e279213ac27513ea27e40db89f684eb290452380a51489098e2f5825d803207c2104c08f0412094e00c8612841303fc04780c70411092e02980c1013108fe0a280c700a608fc1a38cd6847f031c029803101fe08fc21489b4847f10a4753423d89e217a40a28318814f09bc6e18303014e192a0e4c18f032211f40638145039223445c68021016108ee0f88297047d07de1a68380814f034405382c883430ce40d083d502f207da002c2630009087e77b800482330464002421b99660012108c253000907f60fe800483ef07dc002403d807a00120b2c165000904ae0958004824b04940024141828200120a5c14b000902c6058800483ff35e40024193832600120fdc35b000907ce173800483db0b94002409b81360012011c0230009066e7548004832b327c00241919d6600120c7cae1000905de6de800482e71ccc00241619ab600120adcd710009054e5fd8004828b15c400241438b16001209dc5110009048628f8004823f145c002411d8ae60012089c5590009042e2908004820b15d400241038b2a0012074c5930009038e2c8800481b3163c00240cd8b1a0012050c55d000902160428af703a6256a042c169036e255a032c06111b5018e1bf8826807300142ae8589000a028414d8039077e0cec0424039800a) (ReplayFast.packedGroup 6 0x76063800303fe0f74113401181260fdc1c3810d07ee006404980c900220e1c0e881e70fca119c10d401191b600747858010803b072c46d8093003a083c60a8082803b024c06780d9038e048400c801d0d7203ac5e08069060e04d407086c6803b072c46d806d000200a413783710039033e46d8019052e322c033401d81ce055400e856f1cc9007600e8870819b3f440f340c38032035c0f840b18836098a053c0c1014d02be0a5893d154206ac54a40a7822604840ad80051e3d02966d8802d1f7e31fc62c408f820a31fc04b8203001e3152046c0e9128901ce09d812a80d3297c532819f14c1019e014800080bf264c4ca819f1331014635c85ef0d6a1a441b5404d8baa180c5e38050806b286c50a81d3124100a67d68a10804b014c144809c80170d8c5114007804a24fc0038a97035e2ab2003c025045e04740038025127e00d466e80531742061403981ef0226023c01482cf0b2e1fda003c00703460592003c7530b8223f46fc800b000e0594039811b01f201a409d819d104a0d7c22a87c0806b33744cd4025804a098c01a893e802b0364033808d0136068c00a403583a62ab2012c035004a23f4029845108b6029403d804d094e05dc69c89b500e62cd44d88a0913ae2d1c08084911011013647e807b1742116c22c87b9048e062c02f80a10099029600c802500de2c8a026cadb13ae2d145758b47141201345af86e0806b009447e896b12fe17041e983d70226001c66a8bae804b23f401a896b004a261403dce5b023a1144257402580f625e42fe88fd004a2adc22b8c5712562e844a48451013e1ee4123805f0942236c48e81b500f9027e2288c57094e26d408b40258d0617f447e8ba11292027c24481131ac6017c012891d0143047422884a0813f2e844a4807b12f2014c2fe88fd1a720f544da83d3121e001c48e859d09220cb40128019049e076402f880d117a34f40f7859680f701ec26f8d230236025203dc5fd0f72254447e8ba11a46091c4a4805f123a044c254849b023a11944c2854912261b84231872b028e260a01ac8fd151201ec01a82470226126c04dc11d01e500d601a84df1a46046a03dca89006a23f403d8451094e26d4198407b91fa0474228824709420cc201ac1690bfa0254029807b0f72096c573845b08b2274c4138ba1167600d456b8cbd0e6e1cec5cf801b0df61e4c7ec82a901a226b203dc169012a23f40a28ba115ae098403d811308fa03ca03dcba115ae34e44d6845b136a274c72d8a051fb201ec59e4095904e024609080c7048d023606c8143182211442a4882702422f2a044c42d1fa10216578886a80df17ac0f840698226050c7f3404f809e27aa02dc5e703e1013e4f3819f13c9011e10a810f03a605a4542402f843a0aac59c81d31641009e55a894503a62a42009ca9f0026067c0d7896c802726040d28b24801b032c364400581d2009c00c8005004e079c00c8053002600f4013809f08b61164017800d001e001c033805d00d20fcc08b804f1ac2026c04a80471ea20212027c0a1170e057406782c31d2d00be0098053007a209c013802f01ee05fa017cfc11701004e027845b0025005609381988027013c0298451019a00540098827004e00bc10f805b03da01bc55081d3127501be027801900a611440668027005e087c22c809f01c60054009882702ea0174171800b005a066473482231f222ff460580ad050a021202dc12505fe029a017c8f711f206dc47d4015809e004c413801900a6009c04f824f08b6116404d82a9014a016c089854708fa358c46d81b503da29545528aa103a6013410a873702ea2e7c00a802f0f262912027c02703cd004e01381e70026009c07f4013804e006422c845108b60f7404f80e3019a004c046808707ea1ee460a8df30b4a38b409f85490d7e01bc25d8091090206e40e28bdb04060dc4027406f810e0f7400983f5027e1ee47c8812702460744052816b050a3ebc456402780a60bac338809f1896001c6aa811700de171c7ca86bf0162009c1038825070e0682013cba11aaa312c1758f950912044c3388089013e1afc2e380b1046602bc23f8117004e03bc3f48307160e256c0d78afe804f2e846aa8c4b05d63e5424486710112027c35f85c7016202bc71682a9004e1ee42fb814112f62cdc0d78b2a815f38040f885ed0552009a044cf9500de171c35f80b111b606d404f8827070e0042041c129000101be6aa82eb0105009e2e88015022e01bc0d18a551f9a0d24013406f8106209c1c386b900022a9c52289e90d060cb45e9402792762a9c56f8a44800b01bc029800508aa07c435f85eb1c02027c07180e9019a009c25a821f11e603f406b8159011101be002845503e217ac70080cd03ba030c013821e800b07c435f80e90bd6014c2f68e0104e216f43ea809f01c6033436a8469027e150462480af096a236c03780050b123c0c0308fbf03c100162348c4901a6018400280ed904a2a62069c827024a31643e083c11f9a034c04482bb01cd0226144808e80df07c407480d7011201bc0f0408981d207c406b8e01019a09c42348443013e04fc01380e30d7e12d42de87d509d617b436a8ceb026e3bb40448005115a2fbc07640ff81fe043e0af821481ff03a407bc17d0429026e07180e91c0238b435f8191013607941fa8053001a39b4053409b81d2))) (q (ReplayFast.packedGroup 6 0x3646924015819604f2007c015001d00ee005819a8063014c01e402f819602ea016c9bb1e3e0304002402980a61b540608077015a0344014883d005a122401f8131004100b67ca820d114100a62cb82290e0a1c247cc401b8016149a00bc6d502b5004e0898ba50329003e0298304800f006c00381a3001e3f0c537400f8346003c0298013000e005c016817500a9005e00b8a22801f014c0038a23001e006c0d1809d0516005a00dc0070006209a007c007001e009453740179502069c4f94013800e00c400980bf07a9004e00387e5183e086a003c0070016006c003800b104e00640098ab500de08b2009c007002e03640a1800b09ee17f4014801311d201c2014c1d303e5006e6918827002f02a45114007944600a4017803b000e25f459c801716862ce40d78b2d120e01ec5d0811d08b2116c5a08ad9167e27542d6868304c2006c0258c250956091200dc5d514462ba4072804d05ae18ec118401792fa06bc596890700a6116c2fa809f13aa209c5d087b907ea116456c8ae9167e006c2ec82d7002d001e01d80291446001c020821302d206ac5984041808a00bc04f804300f62e843dc80a1008201440b4894b131201f448f405196922b7403e8a0a808b23a40b489088087027c1234007807600a40178a23008a131c46d8145184a34d47ca8d39000e396c02284c7005e26d40214045931605a45a54043808a05a44c4894b123e010c05e404596922b744d98a0b055a02f201dc029005e288c06e8467007601140d682131c66086a022c02f0032014c4be8b39035e01dc596880d1c66001c3298254805300a400c804500ae236c02882971685015e00c823a808b00a400c8a23098a08ec46d40298032098c11d88db052e00a200bc04503fa236c38c89af0202028c06f80170e0205b465840518996130c51c404f99ea3efc07d403780a603b446d8061052e00760f3820100a6002c0348037014a00740474049917204c4425403780a63024110800b0a4e095c01b8279104e03a40058053034e013c4dd81571e8d00de0748f9e806b3e6c121886a8057014c04e4015837e000a008cca70016298c21a84c118fa00640088af509860a5c57e4011886a130463e819714c1003e0dc80028017014c074800f0016032c085802b024201d410080510029003e06388db001606f46d880cb038600ac08581210032184c0f882970bda03a436481431f2a08ac3638dd5042e381419f8cbb1c560be41898fa10886201464e800101ce02cc035886a8017042c0058019052e0004063810b0016006403781f10bda0a5c064861300560042005c10b005600d401b80510016031c02980d90242006404d800f0002012401380f08093042c01a802b006e0124028c8e711f6074c47b404981b203a40638121006a1b2436385c508a2050c01589cb013609ac11a86a6806f042c048403581d200ac0858201006a01244a240358216048401a400b818e236c074802b021604847858c590d72116c000800b006a0802015c1c10055003e734800f1b39009e0018019004e093c01b810b03b2184c49e8079100900de013824f000607540e78037066e347c66c80c1008d00de00181d5004e093c01b8051105a13c4347816f125e0d947844051804e093c001801900a22edc4974051804e00dc1278b830182031201bc003004e236c01b892f0096283405a8261124224e4262893a809703043dc4037804e093c0b740278006006401381cf018200dc4da804700de07a201bc0c10006073c08e8019006d009e00181a30242042c013803501d225140b2809500932ad40d78a9e806b1b5416a4027818e236c0858003003203a406c80270c2603240f8829700de17b4000801180ae0a1c13e88c500220122013c003040200d422c87b9004e000c4358883046e05c44628387039a0a4c3638b9b0d9100de089814d02b60014003803703d2052c6bd8ca5016a236a01bc0c1023a114422c806f008e04e4250865311f5000e0608002804302dc5a7897680230d3c1a68a0e800700441ee80030f7230541f3829906e1004600c8011052e00ac010401180560044010c4f100c90046008802b04220f441ea8ba107ae112446d8a0d0056112446d80b50b96053c053811d1d260a640e8808b00420c9c12f8b8d010e21f2015c0e900230304008402984f62cb2008c05303fa04740148067009604840448011003b00ac40283e100bd0046029811d0022007402581cb00da1ae401b82390482026201bc6b9077e2fc45728051006d01b6029811d0052007402581210112072c03388db000201a472883710251019e00e8011023a1ee41b9805d0be2116c0c680ab1d32012c2ce85a50242071c0e58187067e1a9a025c0cb020500a600e8c7d019d0046029806702260064008801d11b60364014845900c201b406080cc80530044014806701b2006402581d10182368c771805d1dd5019e033815a80db10d42f482650c1d019e00c801103060074090810b0c26019c21080eb1782042c03440678032004408581c70242012c03383710492370c2d2859d19761a9c0c340678032004408586130306012c00e8e8d02221bfc7c9805780ce236a014c0190022060c025801d020a3c2c62c8e8d0052054c3098e910d72289437f88808053316402b80111e160064025801d11b603640e88da3083a1ae403040118022) (q (ReplayFast.packedGroup 5 0x460058827000603d45c08028801f001c479803d0012001408f8f9500d100260028007023e002c413802500061b54009825d0032099470185a5030e1a9c0088015001e12e4004802d18150056003811f0016209c01289328023000c36a8d8119160b0c00e890a800f032c00b8002800b000c36a816100061b5400a89bb11b6030408980030daa0014435803b03f6209c0128020800b22e41de8011006200e4413889d004a398c0038725000900461de80030daa212c2ab83ad00222b440118715104e009c5aa88831cfe00bc462401591b600cc00186d502e600c4435856d10960054455403380061b540608113104e00940ad89bb1f3e00864258049004100a6014803e8043008401f40198032016a016c05318fd009e03c803e804b01dc01f40239eba00fa00ec3e1007d005606d803e8027006414b401194ce00fa004c05319e9001e05c803e800b041c01f400381960024425803f0022209c00187091f1e299c46a802d1171000e01f805300060024008882710d602dc3ec87050e463c1c45580851b123c843688e070d9e236c46281630c72035435480c1000e0014605802316f201dc15181890266018c1c981088023047400c803f00a6030400581030012000c00980b710d6237c0138163006a1c9c79088ab0e461c245338977117204b4053829f025e09b402380811325000e001803311b63c2c03f4003800603044138009109600fc03b8557016e041c38287091ace22e478f80051375000e01f8009002603040018033104e01dc01f81330041000e029803f0036000c4138077024a298c49d8fd105c6009405b82228007006c46d800308a2005400e80c300220782001c11d0036077c2a48037090e05ec0018178806f047400d8103000a077c4e581188027212c004c0c1007e014c0c988270086004c0228009012e01642c48007000a014c01f81930086002404b8059000e03a4029811d003200fc0c980430012025c02e80a511b606d40ee803700820614250887308a63b62022c03f0326209c021801311b606d403b893b007e064c41380770119004e0298019007e064c0ee813b094e01cc0098451052e02ba021c053003200fc0c9804301820a9c022804b09ae05d404b805909e20a5c0f3404b81820114153804783d202c4023404580a6010c06082a703ba03a401e8007009e08b2021c045018200fc0298193104e236c00d8077036a0104021886e808b00fc029801911b6064c060801b0362209c1538077008a054426b8175006d0116029803f0326209c03b8043814a24ea020c03f00a601dc0fc8167127603b450c403f80a62012017c387005d004e0098022807b) (ReplayFast.packedGroup 2 0x1820014000801b000d000600080030daa0032000c007023e00147ca8009001e004c00882c31702000400e805e8003003c003811f001600147ca8009002600ac137801f09be137401e88ef06e2000447883511189004e08f800b104e0094473803d0401))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21363 : (runProg 6 (evenMask 217) (s21363,get4 s21363 0) p21363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h60 h80 h94 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4541 u32 32) u60 60) u96 96) u124 124)
  have u81 := (R (R (R (R Z4542 u32 32) u60 60) u96 96) u124 124)
  have u33 := (R (R (R (R Z4543 u32 32) u60 60) u96 96) u124 124)
  have u97 := (R (R (R (R Z4544 u32 32) u60 60) u96 96) u124 124)
  have u38 := (R (R (R (R (R Z5722 u32 32) u60 60) u96 96) u102 102) u124 124)
  have u63 := (R (R (R (R (R Z5751 u32 32) u60 60) u96 96) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4852 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z7242,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1827,(R Z2649 u60 60)⟩,⟨⟨Z165,(R (R Z5360 u60 60) u124 124),Z165,Z165⟩,⟨Z1030,(R (R Z7443 u16 16) u80 80),Z1030,Z1030⟩,(R u109 Z2116 109),Z2893⟩,⟨⟨Z354,(R (R Z6342 u16 16) u80 80),Z354,Z354⟩,⟨Z1234,(R Z7654 u24 24),Z1234,Z1234⟩,Z2249,Z3388⟩,⟨⟨Z543,Z6873,Z543,Z543⟩,(R Z1437 u60 60),(R (R Z2457 u16 16) u40 40),Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4999 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u81 81),(R (R Z7305 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1853,Z2734⟩,⟨⟨Z194,(R (R Z5491 u60 60) u124 124),Z194,Z194⟩,⟨(R u93 Z1082 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2171,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z6764 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z7753,Z1316,Z1316⟩,Z2286,Z3460⟩,⟨⟨Z564,Z6962,Z564,Z564⟩,(R u93 Z1490 93),(R u113 Z2508 113),Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z5104 u32 32) u96 96),Z88,Z88⟩,⟨Z979,(R (R Z7401 u16 16) u80 80),Z979,Z979⟩,(R u109 (R u103 Z1911 103) 109),(R u103 Z2816 103)⟩,⟨⟨Z276,(R (R Z5657 u32 32) u96 96),Z276,Z276⟩,⟨Z1134,(R (R Z7487 u16 16) u80 80),Z1134,Z1134⟩,Z2189,(R u126 Z3198 126)⟩,⟨⟨Z491,(R (R Z6789 u16 16) u80 80),Z491,Z491⟩,⟨(R Z1355 u94 94),Z7831,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2318 109),Z3528⟩,⟨⟨Z600,(R (R Z7072 u16 16) u80 80),Z600,Z600⟩,(R u93 Z1591 93),(R u113 Z2551 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5255 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1005,Z1005⟩,(R u104 (R u103 Z2013 103) 104),Z2868⟩,⟨⟨Z328,(R (R Z5776 u60 60) u124 124),Z328,Z328⟩,⟨Z1180,(R Z7571 u24 24),Z1180,Z1180⟩,Z2225,Z3319⟩,⟨⟨Z511,Z6832,Z511,Z511⟩,Z1393,(R u109 Z2362 109),Z3633⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1787 u33 33) u39 39),(R u49 Z2589 49),(R (R Z4740 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4886 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,Z7278,Z776,Z776⟩,Z1834,Z2661⟩,⟨⟨Z176,(R (R Z5379 u60 60) u124 124),Z176,Z176⟩,⟨Z1034,(R (R Z7448 u16 16) u80 80),Z1034,Z1034⟩,Z2136,(R u113 Z2921 113)⟩,⟨⟨Z380,Z6670,Z380,Z380⟩,⟨(R Z1252 u96 96),(R Z7668 u24 24),(R Z1252 u96 96),(R Z1252 u96 96)⟩,Z2257,Z3397⟩,⟨⟨Z547,Z6882,Z547,Z547⟩,Z1453,(R (R Z2461 u16 16) u40 40),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5018 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u81 81),Z7331,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u104 Z1857 104),(R u126 Z2762 126)⟩,⟨⟨(R u65 Z227 65),(R (R Z5536 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R (R Z7472 u16 16) u80 80),Z1095,Z1095⟩,Z2176,Z2999⟩,⟨⟨(R u65 Z452 65),Z6772,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,Z7777,Z1323,Z1323⟩,(R Z2294 u124 124),Z3467⟩,⟨⟨Z569,Z6992,Z569,Z569⟩,(R (R (R u93 Z1499 93) u94 94) u125 125),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5144 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z985 u81 81),(R (R Z7409 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,(R (R u38 Z1946 38) u40 40),(R u103 Z2823 103)⟩,⟨⟨Z287,(R (R Z5690 u60 60) u124 124),Z287,Z287⟩,⟨(R Z1143 u94 94),Z7500,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2205,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z498,Z6801,Z498,Z498⟩,⟨Z1360,Z7841,Z1360,Z1360⟩,(R (R u109 Z2328 109) u125 125),Z3574⟩,⟨⟨Z607,(R (R Z7077 u16 16) u80 80),Z607,Z607⟩,(R u38 Z1729 38),(R u113 Z2555 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5264 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1018,Z1018⟩,(R u103 Z2029 103),Z2873⟩,⟨⟨Z334,Z6026,Z334,Z334⟩,⟨Z1191,Z7617,Z1191,Z1191⟩,Z2235,Z3325⟩,⟨⟨Z522,Z6842,Z522,Z522⟩,Z1406,(R u45 Z2386 45),Z3642⟩,⟨⟨(R Z695 u16 16),(R (R Z7195 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u103 Z1796 103),(R u113 Z2603 113),(R (R Z4773 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4926 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u17 17),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u104 Z1845 104),(R Z2678 u124 124)⟩,⟨⟨Z184,Z5424,Z184,Z184⟩,⟨Z1038,(R (R Z7452 u16 16) u80 80),Z1038,Z1038⟩,Z2152,(R u113 Z2934 113)⟩,⟨⟨(R u104 Z389 104),Z6730,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u93 Z1281 93),Z7698,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2269,Z3424⟩,⟨⟨Z555,(R (R Z6935 u16 16) u80 80),Z555,Z555⟩,(R (R Z1464 u96 96) u124 124),(R u104 Z2475 104),Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5062 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u17 17),Z7346,(R Z958 u17 17),(R Z958 u17 17)⟩,(R u104 Z1861 104),Z2773⟩,⟨⟨Z247,(R (R Z5587 u32 32) u96 96),Z247,Z247⟩,⟨(R Z1119 u24 24),(R (R Z7476 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2180,Z3041⟩,⟨⟨Z471,(R (R Z6780 u16 16) u80 80),Z471,Z471⟩,⟨Z1341,Z7786,Z1341,Z1341⟩,(R u45 Z2303 45),Z3495⟩,⟨⟨Z579,Z7022,Z579,Z579⟩,Z1553,(R u49 Z2526 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5180 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z991,(R (R Z7413 u16 16) u80 80),Z991,Z991⟩,(R u104 (R u103 Z2004 103) 104),Z2840⟩,⟨⟨(R Z297 u102 102),(R (R Z5733 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1148,(R Z7506 u24 24),Z1148,Z1148⟩,Z2215,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z502,Z6813,Z502,Z502⟩,Z1380,(R u45 Z2333 45),Z3585⟩,⟨⟨(R Z614 u80 80),(R Z7111 u24 24),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1758,Z2575,Z3868⟩⟩,⟨⟨⟨Z147,(R (R Z5300 u60 60) u124 124),Z147,Z147⟩,⟨Z1022,(R (R Z7434 u16 16) u80 80),Z1022,Z1022⟩,(R u104 (R u103 Z2064 103) 104),(R u104 Z2880 104)⟩,⟨⟨(R u103 Z341 103),(R (R Z6298 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1197,(R Z7637 u24 24),Z1197,Z1197⟩,Z2239,Z3337⟩,⟨⟨Z531,Z6850,Z531,Z531⟩,Z1410,(R u109 Z2409 109),Z3649⟩,⟨⟨(R Z719 u80 80),(R (R Z7200 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u103 Z1809 103),(R u113 Z2613 113),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,(R (R Z7300 u16 16) u80 80),Z921,Z921⟩,(R u104 Z1849 104),(R u113 Z2708 113)⟩,⟨⟨Z190,(R (R Z5457 u32 32) u96 96),Z190,Z190⟩,⟨(R u29 Z1044 29),(R (R Z7457 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2159,(R Z2970 u60 60)⟩,⟨⟨(R u104 Z398 104),Z6753,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u93 Z1293 93),Z7716,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2275,Z3454⟩,⟨⟨Z560,(R (R Z6940 u16 16) u80 80),Z560,Z560⟩,(R u29 Z1470 29),(R u49 Z2496 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z7382,Z967,Z967⟩,Z1868,Z2787⟩,⟨⟨(R u38 Z263 38),(R (R (R (R Z5605 u32 32) u60 60) u96 96) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1125,(R (R Z7482 u16 16) u80 80),Z1125,Z1125⟩,Z2185,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z483,(R (R Z6784 u16 16) u80 80),Z483,Z483⟩,⟨Z1348,Z7822,Z1348,Z1348⟩,(R u109 Z2313 109),Z3501⟩,⟨⟨Z593,(R (R Z7068 u16 16) u80 80),Z593,Z593⟩,(R u29 Z1567 29),(R u49 Z2531 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5219 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,(R (R Z7421 u16 16) u80 80),Z998,Z998⟩,(R u104 (R u103 Z2009 103) 104),(R (R Z2864 u24 24) u40 40)⟩,⟨⟨Z305,(R (R Z5739 u32 32) u96 96),Z305,Z305⟩,⟨Z1175,Z7551,Z1175,Z1175⟩,Z2220,(R u126 Z3304 126)⟩,⟨⟨Z507,(R Z6820 u24 24),Z507,Z507⟩,Z1389,(R u109 Z2356 109),Z3596⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1762 u97 97),(R u49 Z2579 49),Z3882⟩⟩,⟨⟨⟨Z160,(R (R Z5337 u60 60) u124 124),Z160,Z160⟩,⟨Z1026,(R (R Z7439 u16 16) u80 80),Z1026,Z1026⟩,Z2083,Z2884⟩,⟨⟨(R u103 Z345 103),(R (R Z6322 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1228,(R Z7646 u24 24),Z1228,Z1228⟩,Z2243,Z3355⟩,⟨⟨Z537,Z6864,Z537,Z537⟩,Z1415,(R u109 Z2421 109),Z3674⟩,⟨⟨Z724,Z7209,Z724,Z724⟩,Z1820,(R u113 Z2617 113),(R (R Z4815 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4855 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),Z7264,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1828,(R Z2650 u60 60)⟩,⟨⟨Z166,(R (R (R (R Z5370 u32 32) u60 60) u96 96) u124 124),Z166,Z166⟩,⟨Z1031,(R (R Z7444 u16 16) u80 80),Z1031,Z1031⟩,(R u109 Z2121 109),(R u49 Z2895 49)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z6345 u16 16) u80 80),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1240,(R Z7655 u24 24),Z1240,Z1240⟩,Z2251,Z3392⟩,⟨⟨Z544,Z6874,Z544,Z544⟩,Z1441,(R Z2458 u16 16),Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5006 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u81 81),(R (R Z7306 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1854,(R u38 Z2744 38)⟩,⟨⟨(R u1 Z195 1),(R (R Z5521 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R Z7469 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2172,(R u126 Z2990 126)⟩,⟨⟨(R u65 Z441 65),Z6766,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,Z7754,Z1318,Z1318⟩,(R Z2289 u124 124),Z3462⟩,⟨⟨Z565,Z6964,Z565,Z565⟩,(R u93 Z1491 93),(R u113 Z2511 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5135 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R (R Z7402 u16 16) u80 80),Z980,Z980⟩,(R u109 (R u103 Z1912 103) 109),Z2817⟩,⟨⟨Z281,(R (R Z5659 u32 32) u96 96),Z281,Z281⟩,⟨Z1137,(R (R Z7488 u16 16) u80 80),Z1137,Z1137⟩,Z2197,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z492,(R (R Z6791 u16 16) u80 80),Z492,Z492⟩,⟨(R Z1356 u94 94),Z7832,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2319 109),Z3533⟩,⟨⟨Z601,(R (R Z7073 u16 16) u80 80),Z601,Z601⟩,(R u93 Z1593 93),(R u113 Z2552 113),Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5258 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1009,Z1009⟩,(R u103 Z2015 103),(R u104 Z2869 104)⟩,⟨⟨Z329,(R (R Z5840 u60 60) u124 124),Z329,Z329⟩,⟨Z1181,(R Z7572 u24 24),Z1181,Z1181⟩,Z2229,Z3320⟩,⟨⟨Z512,Z6833,Z512,Z512⟩,Z1394,(R u126 (R u109 Z2365 109) 126),Z3637⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1788 u33 33) u39 39),(R u49 Z2590 49),(R (R Z4748 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4891 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z7282,Z894,Z894⟩,Z1838,(R Z2675 u124 124)⟩,⟨⟨Z177,(R (R Z5405 u60 60) u124 124),Z177,Z177⟩,⟨Z1035,(R (R Z7449 u16 16) u80 80),Z1035,Z1035⟩,Z2145,(R u113 Z2927 113)⟩,⟨⟨Z382,(R (R Z6716 u16 16) u80 80),Z382,Z382⟩,⟨(R Z1253 u96 96),(R Z7669 u24 24),(R Z1253 u96 96),(R Z1253 u96 96)⟩,Z2260,Z3399⟩,⟨⟨Z548,Z6883,Z548,Z548⟩,(R Z1460 u96 96),(R u104 Z2466 104),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5039 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z7332 u24 24),Z936,Z936⟩,Z1858,Z2764⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5539 u32 32) u60 60) u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R (R Z7473 u16 16) u80 80),Z1102,Z1102⟩,Z2177,(R u63 Z3011 63)⟩,⟨⟨Z455,Z6774,Z455,Z455⟩,⟨Z1325,Z7780,Z1325,Z1325⟩,(R u45 Z2297 45),Z3488⟩,⟨⟨Z573,Z6994,Z573,Z573⟩,(R u29 Z1505 29),(R u49 Z2523 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5145 u32 32) u60 60) u96 96) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u81 81),(R (R Z7410 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R u38 Z1947 38) u40 40),(R u103 Z2829 103)⟩,⟨⟨Z290,(R (R Z5702 u60 60) u124 124),Z290,Z290⟩,⟨(R Z1145 u94 94),(R Z7501 u24 24),(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2209,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z499,Z6805,Z499,Z499⟩,⟨Z1368,Z7842,Z1368,Z1368⟩,Z2329,Z3575⟩,⟨⟨Z611,(R (R Z7078 u16 16) u80 80),Z611,Z611⟩,(R u38 Z1730 38),(R u113 Z2556 113),Z3855⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5265 u32 32) u60 60) u96 96) u124 124),Z139,Z139⟩,⟨Z1019,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1019,Z1019⟩,(R u104 (R u103 Z2061 103) 104),(R u104 Z2874 104)⟩,⟨⟨(R u103 Z335 103),(R (R Z6110 u16 16) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1193,Z7618,Z1193,Z1193⟩,Z2236,Z3328⟩,⟨⟨Z525,Z6843,Z525,Z525⟩,Z1407,(R u63 (R u45 Z2394 45) 63),Z3644⟩,⟨⟨Z696,(R (R Z7196 u16 16) u80 80),Z696,Z696⟩,(R u103 Z1798 103),(R u113 Z2604 113),(R (R Z4781 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4941 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z907 u17 17),(R (R Z7296 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1846,(R Z2679 u124 124)⟩,⟨⟨Z187,(R (R Z5432 u32 32) u96 96),Z187,Z187⟩,⟨Z1039,(R (R Z7454 u16 16) u80 80),Z1039,Z1039⟩,Z2156,(R u113 Z2939 113)⟩,⟨⟨Z391,Z6743,Z391,Z391⟩,⟨(R u93 Z1286 93),Z7699,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2270,Z3427⟩,⟨⟨Z556,(R (R Z6936 u16 16) u80 80),Z556,Z556⟩,(R (R Z1465 u96 96) u124 124),(R u104 Z2478 104),Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u17 17),Z7347,(R Z959 u17 17),(R Z959 u17 17)⟩,(R u104 Z1862 104),(R u126 Z2775 126)⟩,⟨⟨Z255,(R (R Z5595 u60 60) u124 124),Z255,Z255⟩,⟨(R Z1121 u24 24),(R (R Z7477 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2182,Z3045⟩,⟨⟨Z472,(R (R (R Z6781 u16 16) u24 24) u80 80),Z472,Z472⟩,⟨Z1342,Z7796,Z1342,Z1342⟩,(R u45 Z2306 45),Z3496⟩,⟨⟨Z580,Z7026,Z580,Z580⟩,(R u29 Z1564 29),(R u49 Z2528 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5198,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,(R (R Z7414 u16 16) u80 80),Z992,Z992⟩,(R u104 (R u103 Z2006 103) 104),Z2841⟩,⟨⟨(R Z299 u102 102),(R (R Z5734 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1165,Z7524,Z1165,Z1165⟩,Z2217,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z503,Z6817,Z503,Z503⟩,Z1383,(R u45 (R u38 Z2334 38) 45),Z3589⟩,⟨⟨Z615,Z7153,Z615,Z615⟩,(R (R Z1759 u97 97) u102 102),(R u49 Z2576 49),Z3875⟩⟩,⟨⟨⟨Z148,(R (R Z5307 u60 60) u124 124),Z148,Z148⟩,⟨Z1023,(R (R Z7435 u16 16) u80 80),Z1023,Z1023⟩,(R u104 (R u103 Z2065 103) 104),Z2881⟩,⟨⟨(R u103 Z342 103),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1198,(R Z7641 u24 24),Z1198,Z1198⟩,Z2240,Z3339⟩,⟨⟨Z534,Z6851,Z534,Z534⟩,Z1411,(R u109 (R u103 Z2410 103) 109),Z3651⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z7201 u16 16) u80 80),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u103 Z1810 103),(R u113 Z2614 113),(R (R Z4802 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4955 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,(R (R Z7301 u16 16) u80 80),Z923,Z923⟩,(R u104 Z1850 104),(R u113 Z2713 113)⟩,⟨⟨Z191,(R (R Z5458 u32 32) u96 96),Z191,Z191⟩,⟨(R u93 Z1070 93),(R (R Z7458 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2164,(R Z2971 u62 62)⟩,⟨⟨(R Z400 u80 80),Z6757,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1304 u81 81),Z7734,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2277,Z3455⟩,⟨⟨Z561,(R (R Z6941 u16 16) u80 80),Z561,Z561⟩,(R u29 Z1474 29),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,(R (R Z7398 u16 16) u80 80),Z968,Z968⟩,Z1871,(R u63 Z2789 63)⟩,⟨⟨Z264,Z5611,Z264,Z264⟩,⟨Z1127,(R (R Z7484 u16 16) u80 80),Z1127,Z1127⟩,Z2186,(R Z3049 u124 124)⟩,⟨⟨Z486,(R (R Z6786 u16 16) u80 80),Z486,Z486⟩,⟨Z1349,Z7823,Z1349,Z1349⟩,(R u109 Z2314 109),Z3505⟩,⟨⟨Z594,(R (R Z7069 u16 16) u80 80),Z594,Z594⟩,(R u63 (R u29 Z1568 29) 63),(R u49 Z2532 49),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5224 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R (R Z7422 u16 16) u80 80),Z999,Z999⟩,(R u104 (R u103 Z2010 103) 104),(R (R Z2865 u24 24) u40 40)⟩,⟨⟨Z308,(R (R (R (R Z5740 u32 32) u60 60) u96 96) u124 124),Z308,Z308⟩,⟨Z1177,Z7552,Z1177,Z1177⟩,Z2222,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z508,(R Z6822 u24 24),Z508,Z508⟩,Z1390,(R u126 (R u109 Z2358 109) 126),Z3613⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7177,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1763 u97 97) u102 102),(R u49 Z2586 49),Z3883⟩⟩,⟨⟨⟨Z162,(R (R Z5341 u32 32) u96 96),Z162,Z162⟩,⟨Z1027,(R (R Z7440 u16 16) u80 80),Z1027,Z1027⟩,(R u45 Z2084 45),(R u104 Z2885 104)⟩,⟨⟨(R u103 Z346 103),(R (R Z6326 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,(R Z7648 u24 24),Z1230,Z1230⟩,Z2244,Z3357⟩,⟨⟨Z539,Z6867,Z539,Z539⟩,Z1416,(R u109 (R u103 Z2423 103) 109),Z3675⟩,⟨⟨(R Z747 u16 16),Z7238,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1821,Z2626,(R (R Z4823 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z4856 u32 32) u60 60) u96 96) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z773 u80 80),Z7273,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1832,Z2651⟩,⟨⟨Z167,Z5376,Z167,Z167⟩,⟨Z1032,(R (R Z7446 u16 16) u80 80),Z1032,Z1032⟩,(R u109 Z2122 109),(R u49 Z2902 49)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z6346 u16 16) u80 80),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1250,(R Z7658 u24 24),Z1250,Z1250⟩,Z2253,Z3393⟩,⟨⟨Z545,Z6875,Z545,Z545⟩,Z1442,(R (R Z2459 u16 16) u40 40),Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5007 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u81 81),(R Z7320 u24 24),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u104 Z1855 104),(R u38 Z2750 38)⟩,⟨⟨(R u65 Z221 65),(R (R Z5529 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2173,(R u126 Z2991 126)⟩,⟨⟨(R u65 Z446 65),Z6768,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z7758,Z1321,Z1321⟩,(R Z2291 u124 124),Z3464⟩,⟨⟨Z567,(R Z6973 u24 24),Z567,Z567⟩,(R u93 Z1493 93),(R u113 Z2512 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5141 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u81 81),(R (R Z7404 u16 16) u80 80),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u38 Z1930 38),(R u103 Z2819 103)⟩,⟨⟨Z284,(R (R (R (R Z5660 u32 32) u60 60) u96 96) u124 124),Z284,Z284⟩,⟨Z1140,(R Z7489 u24 24),Z1140,Z1140⟩,Z2198,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z496,(R (R Z6792 u16 16) u80 80),Z496,Z496⟩,⟨(R Z1358 u94 94),Z7833,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2322 109),Z3559⟩,⟨⟨Z605,(R (R Z7075 u16 16) u80 80),Z605,Z605⟩,(R (R Z1604 u96 96) u127 127),(R u113 Z2553 113),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5261 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1016,Z1016⟩,(R u103 Z2016 103),Z2871⟩,⟨⟨(R u103 Z330 103),(R (R Z5857 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1182,(R Z7576 u24 24),Z1182,Z1182⟩,Z2230,Z3321⟩,⟨⟨Z518,Z6839,Z518,Z518⟩,Z1395,(R u45 Z2383 45),Z3639⟩,⟨⟨(R Z693 u16 16),(R (R Z7192 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1789 u33 33),(R u49 Z2591 49),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4898 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u17 17),(R (R Z7293 u16 16) u80 80),(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z1839 u40 40),(R Z2676 u124 124)⟩,⟨⟨Z181,(R (R Z5420 u32 32) u96 96),Z181,Z181⟩,⟨Z1036,(R (R Z7450 u16 16) u80 80),Z1036,Z1036⟩,Z2150,(R u113 Z2928 113)⟩,⟨⟨Z385,Z6721,Z385,Z385⟩,⟨(R u29 Z1255 29),(R Z7671 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2265 u60 60),Z3417⟩,⟨⟨Z550,(R (R Z6902 u16 16) u80 80),Z550,Z550⟩,(R (R Z1461 u96 96) u124 124),(R u104 Z2469 104),Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5044 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R Z7341 u24 24),Z941,Z941⟩,Z1859,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z5569 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z7474 u16 16) u80 80),Z1114,Z1114⟩,Z2178,(R u63 Z3018 63)⟩,⟨⟨Z459,Z6778,Z459,Z459⟩,⟨Z1327,Z7781,Z1327,Z1327⟩,(R u45 Z2299 45),Z3489⟩,⟨⟨Z574,Z7017,Z574,Z574⟩,(R u29 Z1506 29),(R u49 Z2524 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5175 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u81 81),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R u38 Z1948 38) u40 40),(R u103 Z2832 103)⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5714 u32 32) u60 60) u96 96) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1146 u94 94),(R Z7503 u24 24),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2210,(R u63 Z3216 63)⟩,⟨⟨Z500,(R Z6806 u24 24),Z500,Z500⟩,Z1369,(R u45 Z2330 45),Z3581⟩,⟨⟨(R Z612 u80 80),(R (R Z7080 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1736 u33 33),(R u113 Z2557 113),Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z5274 u60 60) u124 124),Z141,Z141⟩,⟨Z1020,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1020,Z1020⟩,(R u104 (R u103 Z2062 103) 104),(R u104 Z2878 104)⟩,⟨⟨(R u103 Z336 103),(R (R Z6174 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1195,Z7622,Z1195,Z1195⟩,Z2237,Z3333⟩,⟨⟨Z528,Z6847,Z528,Z528⟩,Z1408,(R u45 Z2395 45),Z3645⟩,⟨⟨Z715,(R (R Z7197 u16 16) u80 80),Z715,Z715⟩,Z1799,(R u113 Z2605 113),Z4789⟩⟩⟩,⟨⟨⟨⟨Z35,Z4942,Z35,Z35⟩,⟨(R Z908 u17 17),(R (R Z7297 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1847,(R Z2680 u124 124)⟩,⟨⟨Z188,(R (R Z5440 u60 60) u124 124),Z188,Z188⟩,⟨Z1040,(R (R Z7455 u16 16) u80 80),Z1040,Z1040⟩,Z2157,(R Z2942 u125 125)⟩,⟨⟨(R u104 Z392 104),Z6748,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1287 93),Z7703,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2272,Z3451⟩,⟨⟨Z557,(R (R Z6937 u16 16) u80 80),Z557,Z557⟩,(R u29 Z1468 29),(R Z2484 u80 80),Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5070 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u17 17),Z7351,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u104 Z1863 104),(R u126 Z2778 126)⟩,⟨⟨Z261,(R (R Z5602 u32 32) u96 96),Z261,Z261⟩,⟨Z1122,(R (R Z7478 u16 16) u80 80),Z1122,Z1122⟩,Z2183,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z475,(R (R Z6782 u16 16) u80 80),Z475,Z475⟩,⟨Z1343,Z7818,Z1343,Z1343⟩,(R u45 Z2310 45),Z3498⟩,⟨⟨Z581,(R (R Z7038 u16 16) u80 80),Z581,Z581⟩,(R u29 Z1565 29),(R u49 Z2529 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5205 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R (R Z7416 u16 16) u80 80),Z993,Z993⟩,(R u104 (R u103 Z2007 103) 104),Z2842⟩,⟨⟨Z300,(R (R (R (R Z5735 u32 32) u60 60) u96 96) u124 124),Z300,Z300⟩,⟨Z1166,Z7538,Z1166,Z1166⟩,Z2218,Z3264⟩,⟨⟨Z504,(R Z6818 u24 24),Z504,Z504⟩,Z1386,(R u45 Z2336 45),Z3591⟩,⟨⟨(R Z616 u80 80),Z7157,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1760 u97 97) u102 102),(R u49 Z2577 49),Z3880⟩⟩,⟨⟨⟨Z158,Z5314,Z158,Z158⟩,⟨Z1024,(R (R Z7437 u16 16) u80 80),Z1024,Z1024⟩,(R u104 (R u103 Z2066 103) 104),(R u104 Z2882 104)⟩,⟨⟨Z343,(R (R Z6306 u16 16) u80 80),Z343,Z343⟩,⟨Z1199,(R Z7643 u24 24),Z1199,Z1199⟩,Z2241,Z3351⟩,⟨⟨Z535,Z6855,Z535,Z535⟩,Z1412,(R u109 Z2412 109),Z3656⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z7205,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R Z1815 u97 97),(R u113 Z2615 113),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4980 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z7302 u16 16) u80 80),Z924,Z924⟩,(R u104 Z1851 104),(R u113 Z2714 113)⟩,⟨⟨Z192,(R (R (R (R Z5461 u32 32) u60 60) u96 96) u124 124),Z192,Z192⟩,⟨(R u93 Z1076 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2166,(R u126 Z2978 126)⟩,⟨⟨(R u1 Z408 1),Z6759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z7735,Z1307,Z1307⟩,Z2279,Z3456⟩,⟨⟨Z562,(R (R Z6944 u16 16) u80 80),Z562,Z562⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2506 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5099 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R (R Z7399 u16 16) u24 24) u80 80),Z969,Z969⟩,(R u45 (R u38 Z1879 38) 45),(R u63 Z2796 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z5647 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1131,(R (R Z7485 u16 16) u80 80),Z1131,Z1131⟩,Z2187,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z488,(R (R Z6787 u16 16) u80 80),Z488,Z488⟩,⟨Z1353,Z7824,Z1353,Z1353⟩,(R u109 Z2315 109),Z3506⟩,⟨⟨Z595,(R (R (R Z7070 u16 16) u24 24) u80 80),Z595,Z595⟩,(R u63 (R u29 Z1569 29) 63),(R u113 Z2549 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5236 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1003,Z1003⟩,(R u104 (R u103 Z2011 103) 104),(R (R Z2866 u24 24) u40 40)⟩,⟨⟨Z314,(R (R (R (R Z5744 u32 32) u60 60) u96 96) u124 124),Z314,Z314⟩,⟨Z1178,Z7556,Z1178,Z1178⟩,Z2223,Z3317⟩,⟨⟨Z509,(R Z6823 u24 24),Z509,Z509⟩,Z1391,(R u109 Z2359 109),Z3620⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7181,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1765,(R u49 Z2587 49),Z3884⟩⟩,⟨⟨⟨Z163,(R (R Z5349 u60 60) u124 124),Z163,Z163⟩,⟨Z1028,(R (R Z7441 u16 16) u80 80),Z1028,Z1028⟩,(R u109 Z2110 109),(R u104 Z2886 104)⟩,⟨⟨Z347,(R (R Z6330 u16 16) u80 80),Z347,Z347⟩,⟨Z1231,(R Z7650 u24 24),Z1231,Z1231⟩,Z2246,Z3359⟩,⟨⟨Z541,Z6868,Z541,Z541⟩,Z1421,Z2435,Z3677⟩,⟨⟨(R Z748 u16 16),Z7239,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1822,Z2628,(R (R Z4835 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4865 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z7277,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1833,(R Z2652 u60 60)⟩,⟨⟨Z175,Z5378,Z175,Z175⟩,⟨Z1033,(R (R Z7447 u16 16) u80 80),Z1033,Z1033⟩,(R Z2133 u97 97),(R Z2916 u61 61)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z6650,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1251 u96 96),(R Z7667 u24 24),(R Z1251 u96 96),(R Z1251 u96 96)⟩,Z2255,Z3395⟩,⟨⟨Z546,Z6877,Z546,Z546⟩,Z1447,(R (R Z2460 u16 16) u40 40),Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5009 u32 32) u60 60) u96 96) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z933 u81 81),Z7323,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u104 Z1856 104),(R Z2756 u62 62)⟩,⟨⟨(R u65 Z226 65),(R (R Z5535 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1091 u81 81),(R (R Z7471 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2175,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z447 65),Z6770,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z7776,Z1322,Z1322⟩,(R Z2292 u124 124),Z3465⟩,⟨⟨Z568,(R Z6975 u24 24),Z568,Z568⟩,(R u93 Z1494 93),(R u113 Z2515 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5142 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u81 81),(R (R Z7405 u16 16) u80 80),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u38 Z1943 38),Z2820⟩,⟨⟨Z285,(R (R Z5669 u60 60) u124 124),Z285,Z285⟩,⟨(R Z1142 u94 94),Z7496,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2199,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨Z497,(R Z6794 u24 24),Z497,Z497⟩,⟨(R Z1359 u94 94),Z7834,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2324 109),Z3572⟩,⟨⟨Z606,(R (R Z7076 u16 16) u80 80),Z606,Z606⟩,(R u38 Z1723 38),(R u113 Z2554 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5262 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1017,Z1017⟩,(R u103 Z2021 103),(R u104 Z2872 104)⟩,⟨⟨Z331,(R (R Z5970 u16 16) u80 80),Z331,Z331⟩,⟨Z1183,Z7613,Z1183,Z1183⟩,Z2232,Z3323⟩,⟨⟨Z519,Z6841,Z519,Z519⟩,Z1402,(R u63 (R u45 Z2385 45) 63),Z3641⟩,⟨⟨(R Z694 u16 16),(R (R Z7193 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1791 u33 33) u39 39),(R u113 Z2602 113),(R (R Z4765 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4910 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u17 17),(R (R Z7294 u16 16) u80 80),(R Z905 u17 17),(R Z905 u17 17)⟩,(R Z1840 u40 40),Z2677⟩,⟨⟨Z182,Z5421,Z182,Z182⟩,⟨Z1037,(R (R Z7451 u16 16) u80 80),Z1037,Z1037⟩,Z2151,(R u113 Z2933 113)⟩,⟨⟨(R u104 Z386 104),Z6726,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1278 u17 17),(R Z7676 u24 24),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R Z2266 u60 60),Z3422⟩,⟨⟨Z551,(R (R (R Z6934 u16 16) u24 24) u80 80),Z551,Z551⟩,(R (R Z1462 u96 96) u124 124),(R u104 Z2472 104),Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5058,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u17 17),Z7344,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1860,(R u126 Z2771 126)⟩,⟨⟨Z244,(R (R Z5574 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1118 u24 24),(R (R Z7475 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2179,(R Z3023 u60 60)⟩,⟨⟨Z466,(R (R Z6779 u16 16) u80 80),Z466,Z466⟩,⟨Z1335,Z7782,Z1335,Z1335⟩,(R u45 Z2302 45),Z3493⟩,⟨⟨Z575,Z7021,Z575,Z575⟩,(R u29 Z1508 29),(R u49 Z2525 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5179,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R (R Z7412 u16 16) u80 80),Z989,Z989⟩,(R (R u38 Z1950 38) u40 40),(R Z2835 u127 127)⟩,⟨⟨(R Z296 u102 102),(R (R Z5732 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1147 u94 94),(R Z7505 u24 24),(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2212,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z501,Z6809,Z501,Z501⟩,Z1370,(R u45 (R u38 Z2331 38) 45),Z3582⟩,⟨⟨(R Z613 u80 80),(R (R Z7081 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1753,(R u113 Z2558 113),Z3866⟩⟩,⟨⟨⟨Z146,(R (R Z5295 u60 60) u124 124),Z146,Z146⟩,⟨Z1021,(R (R (R Z7433 u16 16) u24 24) u80 80),Z1021,Z1021⟩,(R u104 (R u103 Z2063 103) 104),Z2879⟩,⟨⟨Z340,(R (R Z6234 u16 16) u80 80),Z340,Z340⟩,⟨Z1196,(R Z7636 u24 24),Z1196,Z1196⟩,Z2238,Z3335⟩,⟨⟨Z530,Z6849,Z530,Z530⟩,Z1409,(R u63 (R u45 Z2398 45) 63),Z3647⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R Z7199 u16 16) u80 80),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u103 Z1808 103),(R u113 Z2612 113),(R (R Z4796 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4949 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,(R (R Z7298 u16 16) u80 80),Z920,Z920⟩,Z1848,(R u49 Z2682 49)⟩,⟨⟨Z189,(R (R Z5443 u32 32) u96 96),Z189,Z189⟩,⟨Z1041,(R (R Z7456 u16 16) u80 80),Z1041,Z1041⟩,Z2158,Z2946⟩,⟨⟨(R u104 Z395 104),(R (R Z6749 u16 16) u80 80),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u93 Z1292 93),Z7712,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2273,Z3452⟩,⟨⟨Z559,(R (R Z6939 u16 16) u80 80),Z559,Z559⟩,(R u29 Z1469 29),(R u49 Z2490 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5073,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z962 u17 17),Z7369,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1864,(R Z2783 u102 102)⟩,⟨⟨(R u38 Z262 38),(R (R Z5604 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1124,(R (R Z7481 u16 16) u80 80),Z1124,Z1124⟩,Z2184,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z478,(R (R Z6783 u16 16) u80 80),Z478,Z478⟩,⟨Z1347,Z7821,Z1347,Z1347⟩,(R (R u45 Z2312 45) u61 61),Z3500⟩,⟨⟨Z585,(R (R Z7053 u16 16) u80 80),Z585,Z585⟩,(R u63 (R u29 Z1566 29) 63),(R u49 Z2530 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5211 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,(R (R Z7417 u16 16) u80 80),Z997,Z997⟩,(R u104 (R u103 Z2008 103) 104),Z2845⟩,⟨⟨Z302,(R (R Z5738 u32 32) u96 96),Z302,Z302⟩,⟨Z1167,Z7547,Z1167,Z1167⟩,Z2219,(R u63 Z3272 63)⟩,⟨⟨Z506,(R Z6819 u24 24),Z506,Z506⟩,Z1388,(R u45 (R u38 Z2338 38) 45),Z3595⟩,⟨⟨(R Z617 u80 80),Z7158,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1761 u97 97) u102 102),(R u49 Z2578 49),Z3881⟩⟩,⟨⟨⟨Z159,Z5330,Z159,Z159⟩,⟨Z1025,(R (R Z7438 u16 16) u80 80),Z1025,Z1025⟩,(R u104 (R Z2082 u102 102) 104),(R u104 Z2883 104)⟩,⟨⟨(R u103 Z344 103),(R (R Z6310 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,(R Z7645 u24 24),Z1200,Z1200⟩,Z2242,Z3352⟩,⟨⟨Z536,Z6863,Z536,Z536⟩,Z1413,(R u109 (R u103 Z2419 103) 109),Z3672⟩,⟨⟨(R Z722 u94 94),Z7208,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1818,(R u113 Z2616 113),(R (R Z4810 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4991 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R Z7304 u16 16) u80 80),Z926,Z926⟩,Z1852,(R Z2731 u125 125)⟩,⟨⟨Z193,Z5467,Z193,Z193⟩,⟨(R u93 Z1077 93),(R (R Z7460 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2170,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z434 65),Z6763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z7748,Z1309,Z1309⟩,Z2281,Z3458⟩,⟨⟨Z563,Z6961,Z563,Z563⟩,(R u93 Z1489 93),(R u113 Z2507 113),Z3761⟩⟩,⟨⟨⟨Z87,Z5103,Z87,Z87⟩,⟨Z971,(R (R Z7400 u16 16) u80 80),Z971,Z971⟩,(R u45 (R u38 Z1880 38) 45),(R u63 Z2805 63)⟩,⟨⟨Z275,(R (R Z5656 u32 32) u96 96),Z275,Z275⟩,⟨Z1133,(R (R Z7486 u16 16) u80 80),Z1133,Z1133⟩,Z2188,(R u126 Z3195 126)⟩,⟨⟨Z489,(R (R Z6788 u16 16) u80 80),Z489,Z489⟩,⟨(R Z1354 u94 94),Z7829,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2317 109),Z3527⟩,⟨⟨Z599,(R (R Z7071 u16 16) u80 80),Z599,Z599⟩,(R u93 Z1590 93),(R u113 Z2550 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5247 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1004,Z1004⟩,(R u104 (R u103 Z2012 103) 104),Z2867⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z5747 u32 32) u60 60) u96 96) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1179,(R Z7567 u24 24),Z1179,Z1179⟩,Z2224,Z3318⟩,⟨⟨Z510,Z6829,Z510,Z510⟩,Z1392,(R u126 (R u109 Z2361 109) 126),Z3632⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7187,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1786 u33 33) u39 39),(R u49 Z2588 49),Z3885⟩⟩,⟨⟨⟨Z164,(R (R Z5352 u32 32) u96 96),Z164,Z164⟩,⟨Z1029,(R (R Z7442 u16 16) u80 80),Z1029,Z1029⟩,(R u109 Z2115 109),Z2888⟩,⟨⟨Z353,(R (R Z6341 u16 16) u80 80),Z353,Z353⟩,⟨Z1233,(R Z7653 u24 24),Z1233,Z1233⟩,Z2247,Z3385⟩,⟨⟨Z542,Z6869,Z542,Z542⟩,Z1427,(R Z2456 u40 40),Z3679⟩,⟨⟨Z767,Z7241,Z767,Z767⟩,Z1826,Z2647,(R (R Z4846 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21363 ok21363)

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
private def s40308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952557) (lf 8707836055084459556872) (lf 57349)) (node (lf 48932092846103) (lf 131952334995523) (lf 9076689898154307928120) (lf 48932092846103)) (node (lf 1098977826827436180) (lf 7379481339386699038744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103366625961301253300994070) (lf 109963242962996) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 13356032135) (lf 70927023743073) (lf 9445408587055846572052) (lf 13356032135)) (node (lf 29140078370853) (lf 900812295390167080) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558540946620442) (lf 6641611578635998052380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 8855446079352376918102) (lf 1826971) (lf 1826971))) (node (node (lf 774704907278172292) (lf 3326245) (lf 11812519974) (lf 774704907278172292)) (node (lf 97318121808009) (lf 13087260748) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736550504384708614) (lf 7896026205547059920926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 11007123492) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 3359063) (lf 6789149506826970382372) (lf 117108257235091)) (node (lf 105015240155279) (lf 7379472327789397770256) (lf 105015240155279) (lf 105015240155279)) (node (lf 1958111) (lf 8264952087519248678956) (lf 1958111) (lf 1958111)) (node (lf 1080992019110232232) (lf 76974940848136) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 1204363) (lf 16577880243) (lf 91268860657676) (lf 1204363)) (node (lf 119309428007061) (lf 783709901133471768) (lf 8707908146763358076998) (lf 119309428007061)) (node (lf 101717107957927) (lf 819738703521300504) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1080962875072053300) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 92918464454791) (lf 3449251) (lf 8560027921910960783380) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 13087637548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516143) (lf 8264961085922410414108) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 828747552714588168) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938927759) (lf 3457327) (lf 16376004724) (lf 96217938927759)) (node (lf 3154485291) (lf 15033720928) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 117658348077086) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 16509788278) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 3440993) (lf 828759099599945766) (lf 7822230220957885309074)) (node (lf 97318390276241) (lf 98965710602256) (lf 97318390276241) (lf 97318390276241)) (node (lf 16175079569) (lf 7896161321232462676012) (lf 16175079569) (lf 16175079569)) (node (lf 13429734148749316948012) (lf 7969669054559328321544) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 972874285931233292) (lf 4630814725)) (node (lf 10478020865789331144716) (lf 89620667269148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653868811560468630) (lf 123155503644696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 963870384271835190) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 7379454317793767399556) (lf 3440913) (lf 107762206408726) (lf 7379454317793767399556)) (node (lf 127005875314855) (lf 954862082686738484) (lf 127005875314855) (lf 127005875314855)) (node (lf 175930450886716) (lf 954848891365916700) (lf 175930450886716) (lf 175930450886716)) (node (lf 70925010313305) (lf 972862741059141644) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 149534722326536) (lf 3408193) (lf 130855037943876) (lf 149534722326536)) (node (lf 11068532857727317475340) (lf 6715299469142098378768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564270277) (lf 8264952085320225423400) (lf 14564270277) (lf 14564270277)) (node (lf 7986798663) (lf 972868789379727398) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517438318590189256710) (lf 3178861) (lf 1062950678941237304) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 123154966773776) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 7822239238048180518958) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584177088541573222) (lf 792723703497785352) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 4764803079) (lf 1040507) (lf 108861181181966) (lf 4764803079)) (node (lf 105014031999119) (lf 783715955963707422) (lf 105014031999119) (lf 105014031999119)) (node (lf 101716973658265) (lf 7379454319987958022172) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905540248) (lf 14227767372) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 42333143965709) (lf 3391773) (lf 7969822184643240591382) (lf 42333143965709)) (node (lf 31338833158153) (lf 13423108168) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 6420241643651337650206) (lf 46734412128261) (lf 46734412128261)) (node (lf 876647) (lf 747682760227078164) (lf 876647) (lf 876647))) (node (node (lf 12013723795) (lf 3342663) (lf 140751984918616) (lf 12013723795)) (node (lf 1062944631225090188) (lf 6715326490739862650896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 117659019165736) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 972885282054144068) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985488007) (lf 3309941) (lf 1044953872617767000) (lf 100615985488007)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 954858786970566702) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577380161132323242088) (lf 1153018270757945352) (lf 13577380161132323242088) (lf 13577380161132323242088))))) (node (node (node (node (lf 548871) (lf 141303419314353) (lf 9445777875628221857800) (lf 548871)) (node (lf 48932092846089) (lf 79169937760272) (lf 9445705844422462865464) (lf 48932092846089)) (node (lf 31339772698647) (lf 783709906502271000) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1080962874132234292) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 22541129293831) (lf 17248952545) (lf 107762072190996) (lf 22541129293831)) (node (lf 88255274414894044227608610) (lf 1008898686447255592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1466539) (lf 8264925057125391384604) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 1080981566769725526) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 25839664226315) (lf 3260711) (lf 118758396592166) (lf 25839664226315)) (node (lf 128104447385737) (lf 1008922871206674499) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 900806791993557022) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 12349300792) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657349) (lf 3178841) (lf 828759099465728036) (lf 86321931657349)) (node (lf 7010555477762724118670) (lf 94567664025616) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624729743) (lf 7822239236948668891180) (lf 13624729743) (lf 13624729743)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1597587) (lf 64328208916533) (lf 108861046964236) (lf 1597587)) (node (lf 972878684850667668) (lf 10939990040) (lf 9076843038133824847960) (lf 972878684850667668)) (node (lf 105015777091735) (lf 900803496814116888) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 109963377180726) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 84122371432581) (lf 3178761) (lf 7305739396888977145876) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 95668450983982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7822320292945868685340) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 1044920334828765192) (lf 8523620447) (lf 8523620447))) (node (node (lf 10671480971) (lf 3408183) (lf 108863999754296) (lf 10671480971)) (node (lf 15772000427) (lf 16107462768) (lf 15772000427) (lf 15772000427)) (node (lf 12101532526851584983048) (lf 131951999451166) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906676901) (lf 747687708499165220) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 3539297) (lf 1107982276497424422) (lf 1237015)) (node (lf 797232803100295312) (lf 100065222246416) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150867) (lf 8855401020266358947884) (lf 14430150867) (lf 14430150867)) (node (lf 15906726061) (lf 91268592222216) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 13221568645) (lf 69826975162423) (lf 1098975075497836556) (lf 13221568645)) (node (lf 85837127663780156267462668) (lf 963856087935901724) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339772813337) (lf 6420178592157042720796) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764553) (lf 12214845494) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9597722763) (lf 3178773) (lf 129752439291926) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 12080144436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 963856090620674076) (lf 565315) (lf 565315)) (node (lf 1585337444088922204) (lf 698139315632504846) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 97316511015049) (lf 3522881) (lf 118760544075846) (lf 97316511015049)) (node (lf 97318390292621) (lf 684626316653428752) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 8264961092519480180776) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1107976778201088038) (lf 16577798375) (lf 16577798375))) (node (node (lf 87421443301523) (lf 3211631) (lf 891820490170613828) (lf 87421443301523)) (node (lf 16308953267) (lf 6198808653873847435288) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 819750798149206062) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192090799) (lf 9445471630853560107016) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 2617434119) (lf 17248919773) (lf 130851414065166) (lf 2617434119)) (node (lf 999903581552459918) (lf 86866519416862) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717040758936) (lf 92369446043676) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007709) (lf 117656200593484) (lf 1007709) (lf 1007709))) (node (node (lf 42334217805837) (lf 3522845) (lf 9445705825730765193238) (lf 42334217805837)) (node (lf 10920724715757726105608) (lf 109964250038344) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 97926681115943859833552900) (lf 774706005782396958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 972862741596012564) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3375437) (lf 135255500439656) (lf 1220629)) (node (lf 34637770711055) (lf 6346436645261274316816) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 131952670539816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282160193960348811304) (lf 1107993270875504708) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 6715326495144419672198) (lf 3309943) (lf 1153040263674855512) (lf 6715326495144419672198)) (node (lf 101716973740197) (lf 86871619387416) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 8855446057362144362542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 8560117987306438590472) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1138821) (lf 1990771) (lf 9445831918823750402056) (lf 1138821)) (node (lf 84122774184073) (lf 9664225296) (lf 8560262135479863541828) (lf 84122774184073)) (node (lf 65424633258023) (lf 7896017195049270280216) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 8265105214304626065460) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 40134926016521) (lf 3195139) (lf 129752305074196) (lf 40134926016521)) (node (lf 99517413531813) (lf 783720904101576748) (lf 99517413531813) (lf 99517413531813)) (node (lf 499765) (lf 810733699934355484) (lf 499765) (lf 499765)) (node (lf 6510321693) (lf 16107159664) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603750411) (lf 3375405) (lf 140748629475366) (lf 25840603750411)) (node (lf 128105521160329) (lf 14228676692) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 963857187447865374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 14496784472) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235077) (lf 3359067) (lf 1153018272636993572) (lf 117108257235077)) (node (lf 8781505959783715618958) (lf 783705505100316688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843401) (lf 900814488574951468) (lf 1843401) (lf 1843401)) (node (lf 1941613) (lf 6789068426640514777096) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1409359877) (lf 13724904574675183108148) (lf 130851279847436) (lf 1409359877)) (node (lf 1269787) (lf 107212585287704) (lf 9445804941206451241048) (lf 1269787)) (node (lf 135802102669463) (lf 1080947480969445400) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 12214435894) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 92919001391241) (lf 3326217) (lf 8707836061681529323540) (lf 92919001391241)) (node (lf 88859811120685952419553314) (lf 11677319203) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341855) (lf 954848888547278876) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1153006725885853704) (lf 8523603999) (lf 8523603999))) (node (node (lf 11745222791) (lf 3277113) (lf 130854232637496) (lf 11745222791)) (node (lf 8633859947400709554314) (lf 131954482593904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 7379472340983537303592) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 972867689868099620) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 3309923) (lf 8707836071577133973542) (lf 47830836387863)) (node (lf 1080961229026295952) (lf 109960827043856) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 123156845821996) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 108860778528776) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 11074183301) (lf 13798700558169410289718) (lf 9445777877827245113356) (lf 11074183301)) (node (lf 120956816408724) (lf 10940022812) (lf 120956816408724) (lf 120956816408724)) (node (lf 3825639465) (lf 711654508132024348) (lf 3825639465) (lf 3825639465)) (node (lf 119311441666201) (lf 8855392028460266979400) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 13624270987) (lf 3211543) (lf 140747555733526) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 12214255651) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 131951865233436) (lf 1614019) (lf 1614019)) (node (lf 17248821471) (lf 828747553117241358) (lf 17248821471) (lf 17248821471))) (node (node (lf 9731940489) (lf 3260741) (lf 134153707094086) (lf 9731940489)) (node (lf 130303739125901) (lf 6420169578360718196752) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 8265042157312772997160) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 135251742343195) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985504407) (lf 3342703) (lf 1071964475265761348) (lf 100615985504407)) (node (lf 31339638579221) (lf 702645109854011416) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 954858784151928878) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10134560903) (lf 17181802716) (lf 972874286065451022) (lf 10134560903)) (node (lf 319523) (lf 1080953531370700830) (lf 319523) (lf 319523)) (node (lf 499755) (lf 6715389547731715719196) (lf 499755) (lf 499755)) (node (lf 680011) (lf 1032268) (lf 680011) (lf 680011))) (node (node (lf 86321394720901) (lf 3473695) (lf 107763145932836) (lf 86321394720901)) (node (lf 128104447402149) (lf 123151745384515) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 8264925058224903012382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 1107970730417373204) (lf 1876131) (lf 1876131))) (node (node (lf 46731190542357) (lf 3490125) (lf 140753327095916) (lf 46731190542357)) (node (lf 11142328850567594852390) (lf 756683907336044560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939107644646129676) (lf 7379481350381815316524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608430249) (lf 1071975468972752984) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 1153049059767877736) (lf 7896026205551489900678)) (node (lf 134702322573461) (lf 92369177608216) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 11677974574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 8560172030501967134728) (lf 16175194345) (lf 16175194345))))) (node (node (node (node (lf 1138823) (lf 16577896691) (lf 792714907673067532) (lf 1138823)) (node (lf 119307280507017) (lf 107212048416784) (lf 8560262136579375169606) (lf 119307280507017)) (node (lf 93696104730989123407855654) (lf 819738700165857304) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 8855446060660679245876) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 79791760605869319544422404) (lf 3293443) (lf 140747421515796) (lf 79791760605869319544422404)) (node (lf 125906229469349) (lf 963864884028997667) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074909) (lf 810733703289798684) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 698140414741495816) (lf 15101305045) (lf 15101305045))) (node (node (lf 96216999387275) (lf 3506477) (lf 14496956504) (lf 96216999387275)) (node (lf 8560118005452542083208) (lf 14362894422) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 8265096195010743402526) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 15972917358) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136348821) (lf 3539291) (lf 8707836070477622345764) (lf 117110136348821)) (node (lf 132503030849709) (lf 783705508455759888) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843345) (lf 963864884029259820) (lf 1843345) (lf 1843345)) (node (lf 62129722466349) (lf 82472499068936) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 2483134469) (lf 16443547861) (lf 7231871351402665394188) (lf 2483134469)) (node (lf 1302683) (lf 756694358065217564) (lf 9003074085033454960744) (lf 1302683)) (node (lf 9076653869361651925158) (lf 116558433779736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 954863185017077814) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7379382255801213173892) (lf 3293455) (lf 90170020102166) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 95668451393582) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015575691422) (lf 85770363306012) (lf 105015575691422) (lf 105015575691422)) (node (lf 1827031) (lf 738675560435449868) (lf 1827031) (lf 1827031))) (node (node (lf 9346855575561) (lf 3506491) (lf 108864805060676) (lf 9346855575561)) (node (lf 59927477723173) (lf 5756068777307456864272) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 7379481348182792060968) (lf 13490512009) (lf 13490512009)) (node (lf 7047274535) (lf 1153011674963247140) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832446984211) (lf 3228009) (lf 882806693846089784) (lf 47832446984211)) (node (lf 3557187603) (lf 79173293539344) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 810743595539005486) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856929839) (lf 130851011411976) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 1105927) (lf 135805928259766) (lf 91268994875406) (lf 1105927)) (node (lf 34636696838159) (lf 85770363232284) (lf 34636696838159) (lf 34636696838159)) (node (lf 11511025036863824265240) (lf 8855148809891132719132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622395033) (lf 131954818023496) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 24740957888523) (lf 3424537) (lf 828759098526203926) (lf 24740957888523)) (node (lf 57727112241189) (lf 100066497904694) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 7379454321087469649950) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1098963530759962638) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1543675923) (lf 3211591) (lf 129756868477016) (lf 1543675923)) (node (lf 130303739076749) (lf 7822122127965194256400) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 1008898681950797864) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 1071957876786708536) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782161559) (lf 3482023) (lf 1044943977013116998) (lf 118209782161559)) (node (lf 31339638464533) (lf 8855139800492854706200) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 95665967956014) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946281) (lf 882802293115224072) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11208351879) (lf 115457138711704186634616894) (lf 8707908115977032499214) (lf 11208351879)) (node (lf 1368227) (lf 89620801896478) (lf 1368227) (lf 1368227)) (node (lf 516139) (lf 7895981168451274506268) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 123159530176596) (lf 1810635) (lf 1810635))) (node (node (lf 6346382602072256233604) (lf 3195173) (lf 129753378816036) (lf 6346382602072256233604)) (node (lf 101716168335497) (lf 622659) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504451858498) (lf 7896017198347805163550) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 972862741730230294) (lf 1892515) (lf 1892515))) (node (node (lf 46732801122309) (lf 3424597) (lf 135256305746036) (lf 46732801122309)) (node (lf 131403519221931) (lf 92368640737296) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663119) (lf 8264925065921484406828) (lf 1663119) (lf 1663119)) (node (lf 1080992019110461640) (lf 1108013062084804712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 31337759301653) (lf 3441023) (lf 8560172056890246201400) (lf 31337759301653)) (node (lf 134702322458773) (lf 7895981166252251250712) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 100067638165556) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194289) (lf 8560181037701221892104) (lf 16175194289) (lf 16175194289)))))) (node (node (node (node (node (lf 155653) (lf 141303419347121) (lf 9076770936559321677832) (lf 155653)) (node (lf 31337759285257) (lf 1597475) (lf 9445624779629170049080) (lf 31337759285257)) (node (lf 1098979476296204436) (lf 783709903146827800) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038389123694614) (lf 954862082686812212) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7305658333200028598407) (lf 8658083953) (lf 91269397528596) (lf 7305658333200028598407)) (node (lf 29140078338053) (lf 900812289283219496) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564851) (lf 6715398554930970476572) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 123159664394326) (lf 1728715) (lf 1728715))) (node (node (lf 774704907479523460) (lf 3162407) (lf 101166210285606) (lf 774704907479523460)) (node (lf 128104984289445) (lf 963886874261880867) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430052551) (lf 8264961087021922041886) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 11141341222) (lf 1990819) (lf 1990819))) (node (node (lf 99516339626131) (lf 3424599) (lf 8560036937906308562980) (lf 99516339626131)) (node (lf 131404458762415) (lf 774698305845559312) (lf 131404458762415) (lf 131404458762415)) (node (lf 1826959) (lf 8855247897879028072492) (lf 1826959) (lf 1826959)) (node (lf 1080992018976014504) (lf 792710509358055432) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 1335435) (lf 16309182643) (lf 11812306956) (lf 1335435)) (node (lf 119309428007049) (lf 878300893584719896) (lf 9445777909713082318918) (lf 119309428007049)) (node (lf 101717107957911) (lf 7822320290746845429784) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 12080627764) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 92919001325703) (lf 3482023) (lf 828759098391986196) (lf 92919001325703)) (node (lf 8412526040113757855906) (lf 94568939765804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516127) (lf 100066027552796) (lf 516127) (lf 516127)) (node (lf 1810589) (lf 882790748243132424) (lf 1810589) (lf 1810589))) (node (node (lf 10671497359) (lf 3391797) (lf 16510222454) (lf 10671497359)) (node (lf 7181017131) (lf 15033172035) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 963857190132301854) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 17180917787) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 3473761) (lf 882802295128490022) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 810727106220032016) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429357200) (lf 8265096202707324796972) (lf 131956429357200) (lf 131956429357200)) (node (lf 13429734148748914294828) (lf 8707538817509052563464) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 9463472261) (lf 69826975260759) (lf 1044931879969292300) (lf 9463472261)) (node (lf 10478164980977407000588) (lf 107212853313564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1515577) (lf 131951596797976) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 123157516910646) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1138699) (lf 3457297) (lf 108861718052886) (lf 1138699)) (node (lf 100617059360903) (lf 1008905283517022260) (lf 100617059360903) (lf 100617059360903)) (node (lf 175930450886712) (lf 8265105201110486532124) (lf 175930450886712) (lf 175930450886712)) (node (lf 12987084341976450695256) (lf 1044920335097200652) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 79724190736521) (lf 3440961) (lf 134153572876356) (lf 79724190736521)) (node (lf 11068532865973856059404) (lf 7379382255796850196496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 8855247895680004816936) (lf 15638012101) (lf 15638012101)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546408279848181778) (lf 3195245) (lf 1098979475960266808) (lf 84023517546408279848181778)) (node (lf 12148170899) (lf 131951059927056) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 7896026214343152943150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143666995246) (lf 6789140484234552836104) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1543626759) (lf 1007731) (lf 118756785979406) (lf 1543626759)) (node (lf 855771350710796430) (lf 810737553727979550) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 833265998702641304) (lf 756690504405811228) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627771322520) (lf 116556688949324) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 42334217707533) (lf 3440925) (lf 8560117995003019984918) (lf 42334217707533)) (node (lf 57728185999397) (lf 13422362691) (lf 57728185999397) (lf 57728185999397)) (node (lf 55530505150469) (lf 774706002426953758) (lf 55530505150469) (lf 55530505150469)) (node (lf 942183) (lf 96767426330644) (lf 942183) (lf 942183))) (node (node (lf 14161207443) (lf 3424585) (lf 129757942218856) (lf 14161207443)) (node (lf 1062946280693858444) (lf 711647911062257680) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710789) (lf 963862687690440744) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 1044942876092203076) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 118208171532423) (lf 3228023) (lf 1062968271127281752) (lf 118208171532423)) (node (lf 93089501971846011145191444) (lf 6420178589958019465240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 8265105211006091182126) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657395039200723052) (lf 7231952413996934955016) (lf 1657395039200723052) (lf 1657395039200723052))))) (node (node (node (node (lf 155659) (lf 16175145137) (lf 8781713103371979554824) (lf 155659)) (node (lf 10330573028832560988180) (lf 1080953530431176720) (lf 7969885260326791331908) (lf 10330573028832560988180)) (node (lf 65424767508519) (lf 6715425574329711493144) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 12080218164) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 40133315338247) (lf 17248944352) (lf 108861583835156) (lf 40133315338247)) (node (lf 88255274378863047984037892) (lf 1080956280485314600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 95667980976156) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 14362329174) (lf 1810525) (lf 1810525))) (node (node (lf 17043571204103) (lf 3309863) (lf 127554489745446) (lf 17043571204103)) (node (lf 101716705222793) (lf 1080980466318344259) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503909063) (lf 109961766567966) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 13154607172) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339658901) (lf 3211609) (lf 891809494249029668) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 774698309201002512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681615) (lf 7896026213243641315372) (lf 16040681615) (lf 16040681615)) (node (lf 15906726091) (lf 8707502788712033533960) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 7158066364012550996100) (lf 1675403390463279188) (lf 118756651761676) (lf 7158066364012550996100)) (node (lf 7969822186296669536392) (lf 10201096216) (lf 9445777919608686968920) (lf 7969822186296669536392)) (node (lf 135802505339063) (lf 954846689524023320) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 900819989488533558) (lf 1777753) (lf 1777753))) (node (node (lf 92918464454789) (lf 3211529) (lf 7969822183543728963604) (lf 92918464454789)) (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 8855337961075482624028) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 1071941932593037320) (lf 6510338079) (lf 6510338079))) (node (node (lf 11745222795) (lf 3424567) (lf 118759604551736) (lf 11745222795)) (node (lf 11745452171) (lf 16107044931) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098123517960) (lf 1080950780444147742) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547845) (lf 828752501791981604) (lf 16443547845) (lf 16443547845))) (node (node (lf 17044108140563) (lf 3162467) (lf 1153018272771211302) (lf 17044108140563)) (node (lf 1080961229026328744) (lf 819734305474789392) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16309199059) (lf 117659287601196) (lf 16309199059) (lf 16309199059)) (node (lf 16175177957) (lf 11812274184) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 10000375941) (lf 69826975031351) (lf 8707836057283482812428) (lf 10000375941)) (node (lf 121506572181645) (lf 1008895937198424092) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825655849) (lf 6641539521041959993372) (lf 3825655849) (lf 3825655849)) (node (lf 119311441764505) (lf 954873077803089992) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476770955) (lf 3277077) (lf 130851950936086) (lf 11476770955)) (node (lf 8486322024707362447522) (lf 13087703092) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 8855446047466539712540) (lf 581699) (lf 581699)) (node (lf 1585337444088922200) (lf 10403037198) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 9731956873) (lf 3547567) (lf 127556637229126) (lf 9731956873)) (node (lf 130304007577771) (lf 5829873768000938803216) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 100066832859176) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 1153012774474874918) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834835) (lf 3244399) (lf 972885283463430212) (lf 100615582834835)) (node (lf 8929043885775664726162) (lf 6346382606463792283672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 8265042160611307880494) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194343) (lf 792724803009429512) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4764917767) (lf 140753864851676) (lf 135249460641806) (lf 4764917767)) (node (lf 8191210140077751713934) (lf 107212987531294) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101716906541208) (lf 756690507761254428) (lf 101716906541208) (lf 101716906541208)) (node (lf 778315) (lf 15033172044) (lf 778315) (lf 778315))) (node (node (lf 86321394720907) (lf 3359007) (lf 91270471270436) (lf 86321394720907)) (node (lf 97318121824421) (lf 116553870311491) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377182341) (lf 783713201681711134) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 1044920335634071572) (lf 1925349) (lf 1925349))) (node (node (lf 46731190509587) (lf 3391821) (lf 140753058660456) (lf 46731190509587)) (node (lf 61027123585063) (lf 6420223621556246741008) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249052438445024641036) (lf 1080956278002286632) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960214593576) (lf 972886381565771846) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 1062977067220303976) (lf 7895918115861830975622)) (node (lf 134702591025331) (lf 711652312464211992) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 123156980039726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 9445561702846107680776) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 1204357) (lf 7986913395) (lf 9445840926023005159432) (lf 1204357)) (node (lf 101715094462613) (lf 13087408144) (lf 9445705851019532632132) (lf 101715094462613)) (node (lf 65424633258007) (lf 8855247886883911794712) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 8855401024664405458996) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 130851816718356) (lf 79790579942186610048679940)) (node (lf 95119098552453) (lf 810742501865848876) (lf 95119098552453) (lf 95119098552453)) (node (lf 499757) (lf 7896017197248293535772) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 698134917183275016) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961448974183116652550) (lf 3391789) (lf 12349472824) (lf 9961448974183116652550)) (node (lf 6789194545579406164104) (lf 116561319805012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 10603823134) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 15570526312) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 3391835) (lf 8560118002699601379364) (lf 117110136316053)) (node (lf 8781505959233624260750) (lf 7822203192758487072784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974473) (lf 7896107278036934131756) (lf 1974473) (lf 1974473)) (node (lf 62129722712141) (lf 7969660047360073564168) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 2483101701) (lf 1675403389523623988) (lf 134149814779916) (lf 2483101701)) (node (lf 237595) (lf 734173611149213724) (lf 9445831962804215513176) (lf 237595)) (node (lf 135801968418967) (lf 10201169944) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 100064014467126) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110511187435657) (lf 3162383) (lf 9445705824631253565460) (lf 110511187435657)) (node (lf 88859811084653856798556166) (lf 11678277678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 963856087936237596) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745353871) (lf 3359035) (lf 134152767569976) (lf 11745353871)) (node (lf 1417261) (lf 1335422) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 774711499985092648) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1044925283906158628) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3342691) (lf 9445705834526858215462) (lf 47832447000599)) (node (lf 1080961228892078224) (lf 954842291477512208) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16309182611) (lf 1008900882987483180) (lf 16309182611) (lf 16309182611)) (node (lf 1080994218402152620) (lf 118756383326216) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 13221666949) (lf 135805995245751) (lf 81373390077966) (lf 13221666949)) (node (lf 120956816408716) (lf 10469531676) (lf 120956816408716) (lf 120956816408716)) (node (lf 3825639449) (lf 7822131141761518780444) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493385) (lf 116561655005256) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13624500363) (lf 3277079) (lf 792724803948953622) (lf 13624500363)) (node (lf 1384489) (lf 12215148598) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1080949680932519964) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 882790748645785614) (lf 15101305049) (lf 15101305049))) (node (node (lf 11879456909) (lf 3293509) (lf 135253218738246) (lf 11879456909)) (node (lf 97318390243469) (lf 6641530507245635469328) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 8855337967672552390696) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 882806692436803640) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171548823) (lf 3375473) (lf 1107993272284790852) (lf 118208171548823)) (node (lf 29140480991253) (lf 7822122132363240767512) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 963865983540887598) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208302727) (lf 16376496348) (lf 1044931880103510030) (lf 11208302727)) (node (lf 352291) (lf 10940039198) (lf 352291) (lf 352291)) (node (lf 499739) (lf 7379472334386467536924) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 117661971955796) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743109) (lf 3490079) (lf 108862657576996) (lf 95117487743109)) (node (lf 101716705222823) (lf 123158389325900) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 95668115193886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 10403102742) (lf 1925351) (lf 1925351))) (node (node (lf 46732801155093) (lf 3539277) (lf 134156391448686) (lf 46732801155093)) (node (lf 11142328850567594852366) (lf 7822176171160722800656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285601103884) (lf 783720898263105580) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132506789388457) (lf 1098997066737025112) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 1153052358302761070) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 756688308737998872) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 7896026217641687826484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074417) (lf 8707745983091911983112) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1204359) (lf 16443662547) (lf 82472767504396) (lf 1204359)) (node (lf 119309428007063) (lf 734172511369134104) (lf 8707836089169320017990) (lf 119309428007063)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 123157382692916) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 7231862348601457147924) (lf 79791760605869320014209030)) (node (lf 99517413499013) (lf 1008900885470511148) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 819740899189112860) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 10402988040) (lf 1843421) (lf 1843421))) (node (node (lf 9731956875) (lf 3522861) (lf 15570698344) (lf 9731956875)) (node (lf 8560118009301034123400) (lf 117656200593443) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745223) (lf 116558836432926) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 16375832692) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283269) (lf 3318163) (lf 9445705833427346587684) (lf 117110136283269)) (node (lf 97318524493969) (lf 7822230214356251344912) (lf 97318524493969) (lf 97318524493969)) (node (lf 1974417) (lf 1008900880974053420) (lf 1974417) (lf 1974417)) (node (lf 59930162339885) (lf 6124994647185017716744) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 4630618117) (lf 16443547829) (lf 828759097855115276) (lf 4630618117)) (node (lf 1269907) (lf 774708756574732316) (lf 9445831971600308535400) (lf 1269907)) (node (lf 9076653869361651925142) (lf 954846692342661144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 8265105215404137693238) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7379454313395251101828) (lf 3326223) (lf 91269531746326) (lf 7379454313395251101828)) (node (lf 96218610196615) (lf 95665967882286) (lf 96218610196615) (lf 96218610196615)) (node (lf 175926021685304) (lf 7896161312436369653788) (lf 175926021685304) (lf 175926021685304)) (node (lf 14967038111) (lf 96767426265100) (lf 14967038111) (lf 14967038111))) (node (node (lf 1224988445433233416) (lf 3522875) (lf 118760409858116) (lf 1224988445433233416)) (node (lf 59926403915789) (lf 6198790635077291409424) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 8264925063722461151272) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 828753601303609382) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836371463) (lf 3260777) (lf 891813893100847160) (lf 47830836371463)) (node (lf 3691405331) (lf 116557896908816) (lf 3691405331) (lf 3691405331)) (node (lf 64327403610181) (lf 8264952088618760306734) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 135249057988616) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1006706695) (lf 135805928128694) (lf 11812323342) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 107212853723164) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974313) (lf 86871887822876) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638600) (lf 13422805064) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 42333143932939) (lf 3490073) (lf 1107982275423682582) (lf 42333143932939)) (node (lf 31338833174537) (lf 100064014393398) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 8264898036627138740254) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3227975) (lf 130856380121176) (lf 10134659219)) (node (lf 792728653582860428) (lf 8264843985735028801552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167996939) (lf 11274911784) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 891820483057057819) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488019) (lf 3539313) (lf 1062958375522631750) (lf 100615985488019)) (node (lf 64325255864357) (lf 85772107743256) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 7896161322331974303790) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084202605) (lf 891809492369981448) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 13355835527) (lf 115457138711704186097745982) (lf 82473304375316) (lf 13355835527)) (node (lf 1400995) (lf 107212987940894) (lf 1400995) (lf 1400995)) (node (lf 516123) (lf 8264916049926136627228) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 1008922873220038740) (lf 1810587) (lf 1810587))) (node (node (lf 702640716170477700) (lf 3227941) (lf 130852890460196) (lf 702640716170477700)) (node (lf 128105521160359) (lf 1597516) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027664485213765386246) (lf 8264952079822667284510) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 1044920335768289302) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3473749) (lf 140753863966836) (lf 83418980840614172431630340)) (node (lf 105015240155303) (lf 756683910691487760) (lf 105015240155303) (lf 105015240155303)) (node (lf 1827015) (lf 95669054717996) (lf 1827015) (lf 1827015)) (node (lf 1080992019110461608) (lf 1153049058358591592) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 48929945346069) (lf 3473791) (lf 9445615772429915291704) (lf 48929945346069)) (node (lf 828761849185206420) (lf 8855211858086892765208) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65426915254295) (lf 819754096684089396) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419347177) (lf 8707754990291166740488) (lf 141303419347177) (lf 141303419347177)))))) (node (node (node (node (node (lf 155655) (lf 16175177905) (lf 9445705818034183798792) (lf 155655)) (node (lf 48929945329673) (lf 878288798419763216) (lf 8560262128882793775160) (lf 48929945329673)) (node (lf 1499191) (lf 8264925054926368129048) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 963869282075770932) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1122313) (lf 8658083937) (lf 11812372500) (lf 1122313)) (node (lf 55528894341157) (lf 900827139132686376) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564843) (lf 783712102170083356) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1008923972731666518) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3211559) (lf 107763280150566) (lf 1171471)) (node (lf 101716168319113) (lf 963886874261880899) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 100066161770526) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1441947) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525670547) (lf 3490135) (lf 8707610890496253411364) (lf 117108525670547)) (node (lf 105015105872015) (lf 7822194185559232315408) (lf 105015105872015) (lf 105015105872015)) (node (lf 1958031) (lf 98967589650476) (lf 1958031) (lf 1958031)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597579) (lf 1108019665060905138) (lf 101164465455116) (lf 1597579)) (node (lf 828746454143238280) (lf 89620398833688) (lf 9445840960107865620550) (lf 828746454143238280)) (node (lf 135802102669491) (lf 8265042148516679974936) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 8265042165009354391606) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 110511187370119) (lf 3514795) (lf 1153018271563251732) (lf 110511187370119)) (node (lf 8412490009117514285188) (lf 94566456254508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1040447) (lf 819740902544556060) (lf 1040447) (lf 1040447)) (node (lf 1826911) (lf 891797947497889800) (lf 1826911) (lf 1826911))) (node (node (lf 11745239183) (lf 3424565) (lf 17181311104) (lf 11745239183)) (node (lf 11745468587) (lf 15033983072) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 123155906297886) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 17181139072) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 972874287676063782) (lf 7822230220957683957892)) (node (lf 132503030833297) (lf 8264961079325340647440) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 116559775957036) (lf 1728595) (lf 1728595)) (node (lf 16175177963) (lf 9445408580458776805384) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 10000343173) (lf 69826975260727) (lf 1062946278478807052) (lf 10000343173)) (node (lf 10478164998020038606868) (lf 954852741669879836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 10201579544) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 1008906380545622070) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 1006739467) (lf 3490065) (lf 118757322850326) (lf 1006739467)) (node (lf 127005875364007) (lf 1080962874132160564) (lf 127005875364007) (lf 127005875364007)) (node (lf 175930450870328) (lf 8855401011470265925660) (lf 175930450870328) (lf 175930450870328)) (node (lf 1585320401457348696) (lf 1098963530625744908) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97316511015053) (lf 3473729) (lf 135253084520516) (lf 97316511015053)) (node (lf 11068532865973856010252) (lf 7822104113566684741648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 98967321215016) (lf 13490495625) (lf 13490495625)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546404981246148614) (lf 3244397) (lf 1107986675215024184) (lf 84023517546404981246148614)) (node (lf 16308936883) (lf 9664708624) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 8264961095818015064110) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584176538450182190) (lf 8560027915313891016712) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 2617368583) (lf 17248985325) (lf 127552879132686) (lf 2617368583)) (node (lf 999886538786652302) (lf 900827138461597726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717040857256) (lf 7822176177757792567324) (lf 101717040857256) (lf 101717040857256)) (node (lf 778333) (lf 1080981565829988428) (lf 778333) (lf 778333))) (node (node (lf 24740957888517) (lf 3473693) (lf 9076626829067826954262) (lf 24740957888517)) (node (lf 57727112224777) (lf 13423370312) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 8264916051025648255006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 828747553519894548) (lf 942187) (lf 942187))) (node (node (lf 14161436819) (lf 3457353) (lf 130857453863016) (lf 14161436819)) (node (lf 1433647) (lf 86871082516496) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 123156577386536) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 1071964473856475204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782210711) (lf 3252619) (lf 1071975470382039128) (lf 118209782210711)) (node (lf 93091568025198314593337380) (lf 711652309108768792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657395039200723048) (lf 7305739390291907379208) (lf 1657395039200723048) (lf 1657395039200723048))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952497) (lf 9003074032256896827400) (lf 77978150488493595035746308)) (node (lf 10330573028832560988168) (lf 9663963152) (lf 8560181070686570725444) (lf 10330573028832560988168)) (node (lf 65424767508503) (lf 7379508360984463310872) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 98964502839348) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 22541666230281) (lf 3162371) (lf 118757188632596) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 11275624488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1400987) (lf 783712105525526556) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 131956428636256) (lf 6510321749) (lf 6510321749))) (node (node (lf 25839664226311) (lf 3326247) (lf 130853024677926) (lf 25839664226311)) (node (lf 128105521225897) (lf 14228414548) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430036103) (lf 900806795349000222) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 13154345028) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525703317) (lf 3277145) (lf 972874287541846052) (lf 117108525703317)) (node (lf 8781442908838841073806) (lf 6715398548333900709904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 100067101294636) (lf 14966907023) (lf 14966907023)) (node (lf 15906726059) (lf 5534689829625983565832) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1089541) (lf 1675403390463148084) (lf 127552744914956) (lf 1089541)) (node (lf 972878684850667656) (lf 13087473688) (lf 8781713147352444665944) (lf 972878684850667656)) (node (lf 101717107859607) (lf 963853888912982040) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 954863182198439990) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 92919001325701) (lf 3260681) (lf 8560117993903508357140) (lf 92919001325701)) (node (lf 30239724216359) (lf 1008913530592428078) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 109961632350236) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 1098963530357309448) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938911367) (lf 3178809) (lf 127555697705016) (lf 96217938911367)) (node (lf 15772016811) (lf 16107724912) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 10604232734) (lf 13490512069) (lf 13490512069)) (node (lf 16443547813) (lf 882795697320525860) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044108140551) (lf 3195235) (lf 7969822193439333613606) (lf 17044108140551)) (node (lf 8855234388183685070992) (lf 900799095412162576) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 963864886713696300) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 101164197019656) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 11074117765) (lf 13798732086116386390102) (lf 9445705820233207054348) (lf 11074117765)) (node (lf 86321998758028) (lf 1008892084880957468) (lf 86321998758028) (lf 86321998758028)) (node (lf 3825655833) (lf 6715326497336932417564) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509769) (lf 13422395464) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13624254603) (lf 3293461) (lf 134150485868566) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 954863182198366262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 123155772080156) (lf 614467) (lf 614467)) (node (lf 1585337444088905816) (lf 738675560569667598) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 11879456911) (lf 3178821) (lf 129755660517446) (lf 11879456911)) (node (lf 95119232770189) (lf 6198808649475800924176) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 900812289551695912) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 108863463579718) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879251) (lf 3285391) (lf 1044942877501489220) (lf 118207768879251)) (node (lf 1482805) (lf 6420169582758764707864) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 109962840309806) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192058031) (lf 6789149491433807593480) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4765048839) (lf 17181868268) (lf 140747018862606) (lf 4765048839)) (node (lf 1335331) (lf 954849988058832926) (lf 1335331) (lf 1335331)) (node (lf 516157) (lf 6420241642551826022428) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 123153758814284) (lf 1007711) (lf 1007711))) (node (node (lf 95117487743115) (lf 3408159) (lf 11812503588) (lf 95117487743115)) (node (lf 101716168335525) (lf 116561319460940) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276696404162) (lf 7822203200455068467230) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990885) (lf 1071941933398343700) (lf 1990885) (lf 1990885))) (node (node (lf 46732801122323) (lf 3440973) (lf 130857722298476) (lf 46732801122323)) (node (lf 61026049777679) (lf 6715371526736136437776) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 11275321384) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404873) (lf 1044943975603830854) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026205551489900690) (lf 3187075) (lf 1071984266475061352) (lf 7896026205551489900690)) (node (lf 99517816152213) (lf 7379454317788934766616) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 1008901982499110958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194349) (lf 7305793433487435923464) (lf 16175194349) (lf 16175194349))))) (node (node (node (node (lf 1335429) (lf 7852679219) (lf 78074720927756) (lf 1335429)) (node (lf 119307280507029) (lf 89619862372368) (lf 8707908145663846449220) (lf 119307280507029)) (node (lf 65424633159703) (lf 98966247473176) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 117659824472116) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 134150351650836) (lf 79791760533807327459983364)) (node (lf 125905692598437) (lf 94568939356204) (lf 125905692598437) (lf 125905692598437)) (node (lf 499741) (lf 8264952078723155656732) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 698136016694919176) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961448981879698046982) (lf 3440941) (lf 13154779204) (lf 9961448981879698046982)) (node (lf 8560118009301034123428) (lf 14362001443) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166964805) (lf 86869874933790) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 15838961772) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626117) (lf 3473755) (lf 7969885242734605287460) (lf 99516339626117)) (node (lf 97318524526761) (lf 8855220860888101011472) (lf 97318524526761) (lf 97318524526761)) (node (lf 1646737) (lf 109962706092076) (lf 1646737) (lf 1646737)) (node (lf 59930564993069) (lf 8707529810309797806088) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 4630585349) (lf 16443662549) (lf 135249326424076) (lf 4630585349)) (node (lf 253979) (lf 711654507528044572) (lf 9445840970003470270552) (lf 253979)) (node (lf 135801968320663) (lf 83571340050456) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 7896161326730020814902) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110512261243017) (lf 3211535) (lf 8707908119275567382548) (lf 110512261243017)) (node (lf 88859811120682653817520134) (lf 11677491246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 1008892084881031196) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 9395462156) (lf 1843423) (lf 1843423))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 135252279214136) (lf 6420178585566483398790)) (node (lf 24741897609229) (lf 1032259) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 7895981175048344272936) (lf 14564270279) (lf 14564270279)) (node (lf 7986815079) (lf 1071946881670430756) (lf 7986815079) (lf 7986815079))) (node (node (lf 30238650327059) (lf 3178857) (lf 8707908129171172032550) (lf 30238650327059)) (node (lf 1466419) (lf 1008885487811264528) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 131952938975276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221798021) (lf 135805189939383) (lf 82472901722126) (lf 13221798021)) (node (lf 990878240020267148) (lf 13087506460) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339638497305) (lf 7895918118056491204636) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622493337) (lf 117661166649416) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3326231) (lf 7305658333195195957270) (lf 7453250302387237781643)) (node (lf 31338833174565) (lf 12214362166) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 10470015004) (lf 1663171) (lf 1663171)) (node (lf 17248821469) (lf 972862741193359374) (lf 17248821469) (lf 17248821469))) (node (node (lf 11879456905) (lf 3342661) (lf 140750776959046) (lf 11879456905)) (node (lf 130304007577765) (lf 7379400270195359711248) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 109962437656616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 972878684984377400) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834823) (lf 3408241) (lf 1153029268558577732) (lf 100615582834823)) (node (lf 64324987412517) (lf 7895909108658213191704) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 1008901980485681198) (lf 134704470319253) (lf 134704470319253)) (node (lf 1080995317913796782) (lf 9445480638052814864392) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 13355786375) (lf 70927023792239) (lf 8707836058382994440206) (lf 13355786375)) (node (lf 417827) (lf 10603749406) (lf 417827) (lf 417827)) (node (lf 1007677) (lf 774704902915325980) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 963886876946251860) (lf 1827037) (lf 1827037))) (node (node (lf 95118293082253) (lf 3522847) (lf 118758262374436) (lf 95118293082253)) (node (lf 97318121824393) (lf 131952334995532) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276495052932) (lf 783713205037154334) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 738675561106538518) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509573) (lf 3375445) (lf 135255903092846) (lf 46731190509573)) (node (lf 97318524510375) (lf 8264898028930557345808) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663175) (lf 7822203208151649861676) (lf 1663175) (lf 1663175)) (node (lf 128108474212521) (lf 1153040262265569368) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 3383707) (lf 1153056756349272182) (lf 1253401)) (node (lf 134702591025317) (lf 6420241640352802766872) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8264961099116549947444) (lf 1761367) (lf 1761367)) (node (lf 17248952559) (lf 9445615746041636225032) (lf 17248952559) (lf 17248952559))))) (node (node (node (node (lf 1335431) (lf 16443662515) (lf 7231799293808627335180) (lf 1335431)) (node (lf 101715094446217) (lf 878288798956634136) (lf 9076770970644182138950) (lf 101715094446217)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1008905281033994292) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79791760605869320014209028) (lf 3326211) (lf 7305649324896429572116) (lf 79791760605869320014209028)) (node (lf 125906229502117) (lf 1008913530458210348) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 7822239228152575868956) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 738675560167014408) (lf 15101304989) (lf 15101304989))) (node (node (lf 87420906365063) (lf 3359023) (lf 15839133804) (lf 87420906365063)) (node (lf 8560118009301034107016) (lf 117660831432790) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166964745) (lf 954849990877544478) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 16509747227) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 8707908128071660404772) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 8264952072126085890064) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101141137) (lf 11543347244) (lf 15101141137) (lf 15101141137)) (node (lf 13429734148749317144652) (lf 6789077433839769534472) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 2483200005) (lf 16443416757) (lf 882802293383659532) (lf 2483200005)) (node (lf 1269899) (lf 783715955829489692) (lf 9445840978799563292776) (lf 1269899)) (node (lf 9076626847213796245654) (lf 117657945423896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 8855401025763917086774) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7379454317793297612932) (lf 3375377) (lf 11812388886) (lf 7379454317793297612932)) (node (lf 127005338443943) (lf 98966985867316) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441222253663977528) (lf 8265096193911231774748) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 1826975) (lf 828747552983023628) (lf 1826975) (lf 1826975))) (node (node (lf 149534722342924) (lf 3350935) (lf 127556503011396) (lf 149534722342924)) (node (lf 11068316684945203691532) (lf 6420151563962208682000) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125705) (lf 95668786282536) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 882796796832153638) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 3309929) (lf 972878686393663544) (lf 47832447049751)) (node (lf 7717969971) (lf 954842294296150032) (lf 7717969971) (lf 7717969971)) (node (lf 48933972254741) (lf 98967723868206) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 140746616209416) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1543577607) (lf 1112522164304265398) (lf 101164599672846) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 756694358199435294) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107974297) (lf 711654511487467548) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905638552) (lf 963886874261880908) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 42332338626565) (lf 3522841) (lf 1153018271697469462) (lf 42332338626565)) (node (lf 57728185999399) (lf 1080973874818842696) (lf 57728185999399) (lf 57728185999399)) (node (lf 55530505183301) (lf 92369580261406) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 10403086356) (lf 876645) (lf 876645))) (node (node (lf 12013707411) (lf 3260743) (lf 134154915053656) (lf 12013707411)) (node (lf 1062946280693907620) (lf 85771570872336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12175328511995280900106) (lf 8265096200508301541416) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 3539315) (lf 1107994371796418630) (lf 118208171532435)) (node (lf 64325255864341) (lf 702645113209454616) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 8265096203806836424750) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084202601) (lf 972874285662797832) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11208417415) (lf 115457101795695841518534718) (lf 6789077440436839301140) (lf 11208417415)) (node (lf 1466531) (lf 774711505823563816) (lf 1466531) (lf 1466531)) (node (lf 1007679) (lf 94568469331996) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 131955623329876) (lf 1827027) (lf 1827027))) (node (node (lf 774698310208405636) (lf 3260709) (lf 135250937036836) (lf 774698310208405636)) (node (lf 128104447402121) (lf 10939777100) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736542807803314182) (lf 98966650126366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 1098963531296833558) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 3490133) (lf 140753998184566) (lf 86321931657363)) (node (lf 97318524477583) (lf 6420241635954756255760) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958087) (lf 783720901618548780) (lf 1958087) (lf 1958087)) (node (lf 8855486620552901755048) (lf 1099009161364930670) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 31337759301641) (lf 3506559) (lf 7969885253729721565240) (lf 31337759301641)) (node (lf 1098979476296319140) (lf 94568200896536) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426781003799) (lf 7822320306140008218676) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175177961) (lf 9445624753240890982408) (lf 16175177961) (lf 16175177961)))))) (node (node (node (node (node (lf 286727) (lf 17248952553) (lf 8707908112678497615880) (lf 286727)) (node (lf 48932092846101) (lf 783705503086960656) (lf 9076770962947600744504) (lf 48932092846101)) (node (lf 31339772796967) (lf 95667712540696) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 1008905279020564532) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 13745036271623) (lf 8657969249) (lf 101165002326036) (lf 13745036271623)) (node (lf 88253503491431971867082756) (lf 92369916100648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564827) (lf 7895990175650529263644) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 131955757547606) (lf 1663131) (lf 1663131))) (node (node (lf 17043571204107) (lf 3227943) (lf 108862791794726) (lf 17043571204107)) (node (lf 128105521160357) (lf 1008922875703066708) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 819742002056183838) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1441915) (lf 1876069) (lf 1876069))) (node (node (lf 117110136283283) (lf 3539287) (lf 9445480653445977653284) (lf 117110136283283)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 810742499382820908) (lf 16040681671) (lf 16040681671)) (node (lf 7449960523) (lf 9445363544462503018504) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 1335443) (lf 2007157) (lf 107761535320076) (lf 1335443)) (node (lf 972861642219094152) (lf 83567984533528) (lf 8707908156658962727000) (lf 972861642219094152)) (node (lf 105015777091751) (lf 109961363914776) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 8855337975369133785142) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110512261111943) (lf 3547567) (lf 7231952420594004721684) (lf 110512261111943)) (node (lf 8412526037914533249156) (lf 810743601377476654) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 900805692481929244) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 972862740790706184) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938911371) (lf 3359031) (lf 107764488110136) (lf 96217938911371)) (node (lf 11611234443) (lf 123153758814275) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1008893186406088734) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 17180917883) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 1044931881714122790) (lf 7822230220957885309060)) (node (lf 132503030800529) (lf 8855256889685120040976) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167571) (lf 954857687458938924) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873069) (lf 90169080578056) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 11074084997) (lf 69826975162455) (lf 1071953477733564428) (lf 11074084997)) (node (lf 10478164998020038606860) (lf 954870333855924252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813353) (lf 6346391615862070296604) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 131953610063926) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 5033287691) (lf 3522833) (lf 127553416003606) (lf 5033287691)) (node (lf 127005875298439) (lf 12080930868) (lf 127005875298439) (lf 127005875298439)) (node (lf 1597507) (lf 117658213859356) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695256) (lf 1107970729880502284) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9731956877) (lf 3506497) (lf 140750642741316) (lf 9731956877)) (node (lf 97318390292645) (lf 83572547584016) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 810740300359565352) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1098969578946330662) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546408279848181766) (lf 3162479) (lf 1153022671488811064) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 5829873772398985314328) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 100067235512366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194347) (lf 8707601867903835865096) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4764852231) (lf 17248985309) (lf 129751902421006) (lf 4764852231)) (node (lf 999903581552459926) (lf 89620801486878) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717040857240) (lf 8264898035527627112476) (lf 101717040857240) (lf 101717040857240)) (node (lf 761931) (lf 14362001484) (lf 761931) (lf 761931))) (node (node (lf 42333143932933) (lf 3490077) (lf 9445624760937472376854) (lf 42333143932933)) (node (lf 57728185999369) (lf 109959619084355) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 94568603549726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 882790749048438804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7748434236364146507923) (lf 3195211) (lf 134155988795496) (lf 7748434236364146507923)) (node (lf 25841409253391) (lf 711647914417700880) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1008898683964227624) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 1098986071620747332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782145159) (lf 3277175) (lf 1108004267401068632) (lf 118209782145159)) (node (lf 93091568025198314593337364) (lf 7895918115857467949080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 963865986225324078) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657395039200706664) (lf 7969822176946659196936) (lf 1657395039200706664) (lf 1657395039200706664))))) (node (node (node (node (lf 1106053) (lf 9445818464107210014896) (lf 9445795890026731372552) (lf 1106053)) (node (lf 10330573028832560971784) (lf 10939924496) (lf 9445624786226239815748) (lf 10330573028832560971784)) (node (lf 30239992635415) (lf 810731500911099928) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 116560312827956) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 40133852274697) (lf 3187075) (lf 127553281785876) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 92369916510248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 104465551409306) (lf 7379508363183486566428) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321741) (lf 15033417824) (lf 6510321741) (lf 6510321741))) (node (node (lf 25840603766799) (lf 3457321) (lf 135251071254566) (lf 25840603766799)) (node (lf 128104984289417) (lf 14227767363) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503777927) (lf 954849988058906654) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 13288824902) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 3342681) (lf 1044931881579905060) (lf 99516071190661)) (node (lf 8781505959783715651726) (lf 7379481334988652527632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 819749698637578284) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1071986469458493610) (lf 81372987424776) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 872488965) (lf 13724904574675183108148) (lf 129751768203276) (lf 872488965)) (node (lf 972878684850651272) (lf 83571339976728) (lf 9003074076237361938520) (lf 972878684850651272)) (node (lf 135802102669479) (lf 1008889885857775640) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1008906378532192310) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110511187370117) (lf 3293449) (lf 9445624759837960749076) (lf 110511187370117)) (node (lf 88858040197222780681601030) (lf 1080959579020197934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 900805695837372444) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1107970729612066824) (lf 6376054815) (lf 6376054815))) (node (node (lf 10671480967) (lf 3211577) (lf 129754720993336) (lf 10671480967)) (node (lf 15771984011) (lf 131952335110256) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125765) (lf 6641602578033813061672) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 891802896575283236) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 3228003) (lf 8560118003799113007142) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 7822320286348798918672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16309215443) (lf 8855446056262632734764) (lf 16309215443) (lf 16309215443)) (node (lf 16175177901) (lf 107761266884616) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 13221601413) (lf 13798732086116386390070) (lf 8707908114877520871436) (lf 13221601413)) (node (lf 990878240020267148) (lf 1080953531236483100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339772715033) (lf 7379409283991684235292) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509721) (lf 109959619117128) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11476787339) (lf 3162391) (lf 135249997512726) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 1008906383028650038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 1008892086894460956) (lf 680003) (lf 680003)) (node (lf 15101321433) (lf 96767426281486) (lf 15101321433) (lf 15101321433))) (node (node (lf 97316510998665) (lf 3195205) (lf 130855172161606) (lf 97316510998665)) (node (lf 130303739125925) (lf 6346382602065745772560) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270217) (lf 7896107275837910876200) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 118759068229720) (lf 16577847527) (lf 16577847527))) (node (node (lf 87421443301511) (lf 3309935) (lf 1062957276011003972) (lf 87421443301511)) (node (lf 31339638579237) (lf 7379400274593406222360) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 900815591442022446) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 7305658325498614562824) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 9597689991) (lf 17181868252) (lf 882802293517877262) (lf 9597689991)) (node (lf 303139) (lf 963857187447529502) (lf 303139) (lf 303139)) (node (lf 499763) (lf 6641602571436743295004) (lf 499763) (lf 499763)) (node (lf 778267) (lf 16107044940) (lf 778267) (lf 778267))) (node (node (lf 95118293049483) (lf 3440927) (lf 101166076067876) (lf 95118293049483)) (node (lf 92919941079177) (lf 123156241842252) (lf 92919941079177) (lf 92919941079177)) (node (lf 954873085387358340) (lf 7895990176750040891422) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876163) (lf 1098963531162615828) (lf 1876163) (lf 1876163))) (node (node (lf 29139004497941) (lf 3457357) (lf 135255768875116) (lf 29139004497941)) (node (lf 11142112669538808283150) (lf 7379454313390888255504) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153036) (lf 6715398563727063498796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789404841) (lf 1044953871208480856) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 1108013063494090856) (lf 7896026202252887867526)) (node (lf 134702322573477) (lf 8264898033328603856920) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 131953073193006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 7969876220142187741192) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 1597573) (lf 111830139851395719213236274) (lf 81373255860236) (lf 1597573)) (node (lf 101715094462601) (lf 79173293465616) (lf 9445777908613570691140) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 810731504266543128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 963869284760207412) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 79791760605864921497911300) (lf 3260675) (lf 135249863294996) (lf 79791760605864921497911300)) (node (lf 99517145063557) (lf 954857689941966892) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 698139315229851656) (lf 6241755165) (lf 6241755165))) (node (node (lf 87420906365067) (lf 3457325) (lf 13288996934) (lf 87420906365067)) (node (lf 8560081976655523119240) (lf 14362001475) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 7896161313535881281566) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 15972810779) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108525670533) (lf 3490139) (lf 9445624768634053771300) (lf 117108525670533)) (node (lf 97318524526737) (lf 95667175669776) (lf 97318524526737) (lf 97318524526737)) (node (lf 1974497) (lf 954857684640301100) (lf 1974497) (lf 1974497)) (node (lf 62129722662989) (lf 9445399573259522048008) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 1409392645) (lf 16443662517) (lf 140746884644876) (lf 1409392645)) (node (lf 1286299) (lf 878288799225069596) (lf 8781713156148537688168) (lf 1286299)) (node (lf 7010591510958326464662) (lf 7896161310237346398232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 116560447045686) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 6198790635083801870468) (lf 3244303) (lf 9445777882225291624468) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 13087653934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 10469605404) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 10403020812) (lf 15101321375) (lf 15101321375))) (node (node (lf 1187857) (lf 3473723) (lf 140749837434936) (lf 1187857)) (node (lf 59926403964965) (lf 1597566) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012103) (lf 94569274638376) (lf 15638012103) (lf 15638012103)) (node (lf 7047274567) (lf 1107975678689460260) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836371475) (lf 3211625) (lf 9445777892120896274470) (lf 47830836371475)) (node (lf 3691421747) (lf 9664299024) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 11543756844) (lf 1744981) (lf 1744981)) (node (lf 69826572574827) (lf 129751499767816) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 7231862348606289805445) (lf 135805928259798) (lf 90169483231246) (lf 7231862348606289805445)) (node (lf 1302559) (lf 89620667678748) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 119311307448473) (lf 123158724870216) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1155085) (lf 3408153) (lf 9445480645749396258838) (lf 1155085)) (node (lf 22542605918217) (lf 13087719478) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 6715371534432717832222) (lf 1728707) (lf 1728707)) (node (lf 17248821465) (lf 1044920335231418382) (lf 17248821465) (lf 17248821465))) (node (node (lf 792713258540826760) (lf 3162439) (lf 127557845188696) (lf 792713258540826760)) (node (lf 130304007577741) (lf 702640711807500304) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 900812292907139112) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1044936279022436408) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879239) (lf 3457393) (lf 972886382975057990) (lf 118207768879239)) (node (lf 33538930286629) (lf 8264843990133075312664) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237829) (lf 11677564974) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 828759097586679816) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10134610055) (lf 115457138711704186634747966) (lf 9445705821332718682126) (lf 10134610055)) (node (lf 1351843) (lf 13087522846) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 7822194192156302082076) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 8855446078252865290324) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049477) (lf 3178789) (lf 127554355527716) (lf 95118293049477)) (node (lf 128104984289447) (lf 1335372) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 882790749182656534) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 3391829) (lf 140753461313646) (lf 46732801187861)) (node (lf 97318524510351) (lf 8855193839290336739344) (lf 97318524510351) (lf 97318524510351)) (node (lf 1958091) (lf 7895990184446622285868) (lf 1958091) (lf 1958091)) (node (lf 132506789159081) (lf 1071984265065775208) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13745439023113) (lf 3408255) (lf 7305793459875714990136) (lf 13745439023113)) (node (lf 134702591025301) (lf 6641602569237720039448) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 8855256909476329340980) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363505) (lf 7969885227341442498568) (lf 141303419363505) (lf 141303419363505))))) (node (node (node (node (lf 1597575) (lf 16577880275) (lf 90169349013516) (lf 1597575)) (node (lf 119307280490633) (lf 774708756306296856) (lf 9445705852119044259910) (lf 119307280490633)) (node (lf 93696104730989123407757334) (lf 100065759117336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 131953475846196) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 84122371432583) (lf 3350935) (lf 7969732111551181389844) (lf 84122371432583)) (node (lf 125905692565637) (lf 11544059948) (lf 125905692565637) (lf 125905692565637)) (node (lf 516151) (lf 7896026204447548293148) (lf 516151) (lf 516151)) (node (lf 1810645) (lf 747682759421771784) (lf 1810645) (lf 1810645))) (node (node (lf 96216999387271) (lf 3408175) (lf 15973351534) (lf 96216999387271)) (node (lf 1400875) (lf 15033172003) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 8855401012569777553438) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 16510050422) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 9445777891021384646692) (lf 7822122132367603810436)) (node (lf 132503030849681) (lf 8855247882485865283600) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174882961) (lf 94566456328236) (lf 16174882961) (lf 16174882961)) (node (lf 13429734148749317144620) (lf 7305586267904576503816) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 4630683653) (lf 1103514964915290292) (lf 891809492638416908) (lf 4630683653)) (node (lf 1286173) (lf 819740898585133084) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 963853891597418520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 117659958689846) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379454317793767399558) (lf 3408145) (lf 101165136543766) (lf 7379454317793767399558)) (node (lf 100616656707719) (lf 98961147322420) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441222253663977528) (lf 116558702215196) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 1843297) (lf 882790748511567884) (lf 1843297) (lf 1843297))) (node (node (lf 149534722342920) (lf 3375425) (lf 129755526299716) (lf 149534722342920)) (node (lf 11068532865973856059428) (lf 6641512492847125954576) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 783718702595293224) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 891803996086911014) (lf 7449927719) (lf 7449927719))) (node (node (lf 84022336846697872777953286) (lf 3342697) (lf 1044936280431722552) (lf 84022336846697872777953286)) (node (lf 7717937171) (lf 117657408552976) (lf 7717937171) (lf 7717937171)) (node (lf 64327403610133) (lf 810743598894448686) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 6125057697579801018376) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 2617319431) (lf 135805122822326) (lf 107761669537806) (lf 2617319431)) (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107875993) (lf 6346436651858344083484) (lf 101717107875993) (lf 101717107875993)) (node (lf 977398781112287384) (lf 1008922871206674508) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 24740957921293) (lf 3375389) (lf 7305739397988488773654) (lf 24740957921293)) (node (lf 57727112241161) (lf 13422362659) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042086981) (lf 756691607272882206) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 738675560972320788) (lf 942181) (lf 942181))) (node (node (lf 14161191059) (lf 3293511) (lf 135254426697816) (lf 14161191059)) (node (lf 1062946280693907596) (lf 702640715162943504) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1925323) (lf 116559507521576) (lf 1925323) (lf 1925323)) (node (lf 62129453998121) (lf 972885277557686299) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118209782145171) (lf 3277173) (lf 1153030368070205510) (lf 118209782145171)) (node (lf 64325524299813) (lf 6198817661073102192664) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307415701) (lf 116559910174766) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084186217) (lf 1044931879700856840) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13355901063) (lf 2105473) (lf 7969669061156398088212) (lf 13355901063)) (node (lf 1351717) (lf 783718705078321192) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 774704906270769180) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 14228111444) (lf 1827019) (lf 1827019))) (node (node (lf 774704907479523466) (lf 3309861) (lf 140748495257636) (lf 774704907479523466)) (node (lf 101716705222821) (lf 8456339523) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821732469624815622) (lf 810734802801426462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1107970730551590934) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 3539285) (lf 792724804888477732) (lf 99516071190675)) (node (lf 131403519221927) (lf 6641602564839673528336) (lf 131403519221927) (lf 131403519221927)) (node (lf 1630351) (lf 7896017206044386557996) (lf 1630351) (lf 1630351)) (node (lf 1049465172316979368) (lf 1108016360619688046) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48929945346057) (lf 3539327) (lf 8560181064089500958776) (lf 48929945346057)) (node (lf 1098979476296319124) (lf 774702707247513624) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426780905495) (lf 7896107282434980642868) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 8560262102494514708488) (lf 132507057856689) (lf 132507057856689)))))))
set_option maxRecDepth 524288 in
private def p40308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184996534988160ad29a3c8a9111f223c4ab84fca68b007438253438e8a13f626584fca6830e0c3ea533f899601b427f533d8e320a3c99dc83111fa277e4e689dea6730f04247533784f21d4c3825335a4d222a2999c1630c1216d247cc8f9266327bc455532fa4d226d2996c4cb09fa025c995c95713da22a24bcc9eb12f14ca62688549009213ca993c7470ef54c9600688f713da2232991c4a109794c8624a84be89cb132427244f9899613e298fc9ed12ad4c76876911b05b2440298dc26f05154c6603880b8a62f206c344531587b21c3c01e828ca6271c342908766a623116448189ed12594c3e19280cf02694c3641e886ea617056c0cf410383a61aec13540ff81fe00440815271896a49c2984c6670d8d4c1e11a84a9035e0972982c839106a1c1297ec6a725e31b24333c4c10ae726944d3894684cf08e4133456d8ada199c2b941a790de21c440c87250e0906860d08013034d030613b80470e5a0fd418282a6817f030400780bea5df01c405f52cb80a613ba962c5b1112715fc3104891801a224c448529b819a03f2830c6c910f6416692a899c91b327ac46c408b8e4213b2044c279085a0bec1674087931a22b2003c05d00be018402d81370116022404390612186445c883837d20b21cc43ab875322a6453c00383b1101a164c8aa88751aad2406387828a800f0164966914b000e000417590f30e1e240282cc059259a452c13c800700020b3416882eb086a43cc8a9870f0e6a24063b389b7112623e414583330676453440283ae810f017402d80870afe4152043c08700b615fc2be9068810f0224043808b00be016c02c92ef1202416494d92cd0afe419294dc2790eb20df4832853705ee4b2c97e4901a5de0224043808b00be016c94d905909a601643ac92af0afe240428881d9184d4a6e97792c50112021c045805f00b641641be875904f2134c02c89010a224a6c965d2f1059d4a6e15c8e28920309e429a852d20c6417c480929b2596415c2b3905305d6419c02883550e520a92466c5e10cb9226e44d88cca60710ec31183c10b520692980c5370f01178e2e885e30d114b3613c874d05ee0b32004c00900024b3297fc3c9091d4bf626985370e96144297dc3c108714be696c892ea5ef27b44da52f5a48a32dc0718c7ca5e7056c0f752f183b22fb2498c9cd12614ba643a8e48a58b017402f805b00b2101497492c520aa42ec85e837d255d4ba620280890116017c030805b00b2001c0009061222e441c1be827905a20b2437486f30e621d34175914b21e61c3c3b389b7112623e4145833306764ba48a652c580be016c96290598afe4162962c059080a4abc13c8759059e134c09b805f00c2016c97892c50a5a144435c8617256215d42bf839d1d961a2434d85a2a5e3101402c82790eb20b3c95780890116016c977837f06fa0bdc175906920ca240482b52ef80c2016c95852ed89a213d2975c4d104ee015401552e9900a1eca973d2df0ecd271e4f689c6a5cb226c4f052e38aea4b862bd86170d114b7e96c89b6a5bb1cbc02a84f0a5b7266c4a9526f901649ba96cc9ef11f14b5e2fa8642a5ab0e742d152d384ee0144394835507f20aa2968c5bd18454b3e0ae848e92031ccc386800700024a6c3b380e3137e0a2c44fc89f1201035611e80d4a59716f4965437586f60dd424752cb80120004386873325954b3638692cb8ece4a64273498d939a2632964c29300554ade2bf857d071d229e47a86c9114e26a2475d2b711d54b1e3da838ea58b417c88a837d22094b0e3ab82cea58309e416852bf82c207a295ec15b03d1094e34e8252a5770c941ca838ea57304cc1c752b793ea267295ac197030a00aa959c181032200aa128c6a104a14ac682d857f222d09a635e8239026609a2957c2790eb20b4294dc73325354ab611b8252a5572544465c9cd119527164f289c4a55327bc4a752a78eb20b3a4c0c9f513014a96470899e930b27c44894983934e2612450c8a113054a7611b929ca547254c4cd88fea543190c4a789ef13154a7e49289eb11c54a763518252a5370024000870d09ca1d9c94cc94f13de26da94bc9d30fc54a56192838a93e71d243bc47838dd221623c0c7810dd21e0a4ebc74f10b1274e4f989f513a5228e45189d6a5271104948c48907254a3e13d827d091d4a36192835ea5170764113528985b243f293bc49f24ed4a1e4a088e193e22382462c947027a229645288c4a50b119c889528385220d6a940c941124727c4491527f89aa135c344527d878249ee192848ea4f3062c2625277876e106a93ac45f045949ce0c9822ea4e308e40e88266a4df0c341d8526d8e5613ca935c8f724d327b44815251a4a2130a933c10f20b549964ff84bd1293229c4a449ab911e26ac373492193b2248248ec9f51239498e0ad802aa4c308e4134525f8b5217b292ec2970631496e11a84a30982097c92cc93f24af27d447548f393fa269c479525593ea27ca929c4c124a327cc4fa893ea49f1284926c4950466130406f8947048e239e45288e6a49708cc06f8247249304f4923c8e113e222fa922d2451b3a03845c4524581be03a45db52438df61bac35184c504a221cc0c5883e84a308dc0c68250898b08dc12844c3898a11b4261524184661a4424a82448d9b08d435584a304b91b2e36686650d9548fe226849f0985) (ReplayFast.packedGroup 6 0x8e413144f189a213c2276c4d109d94b0e03e92c2a84f1d54a13408980fa0222067c27b019d4b3603c92cca55f020495752dd89a24b72a3bc489090a10e2a3ac5a90c3d4bbe17a814925dd51ce0e4802aa8b71484a2d54718d42068aa37c2f9254d0ad639c827128ae0ad2a36c07304f20bd41be82cca8d71f643b053b78a424edaa34c6dd0ec5519e0a4939aa5ef00fc9db453d8a7a134c307843e92071cdc48192f726f15196393898aa8c70ec41d9927d896649f2a30c3cd0345243649e890ca7f70b749fd49578cee187a481c2710996240c4ab82b509fe10142fa81eea8bf1084247545d8e9e215a9d5c0490a924eaa447c737111d516e01f931325324eda1eec2dd07b9516616e864528af4cbc3b352c384f210d496153c1a7821d92a2ac89112b1514e3418628a8a31ae4311544f86ca044aa26c279085e1d5c16542cf84f20b3c166842106e94f8e13c93e2a897170ca24c99f12ef27c44bb53b789921c349db544785e64a9a4dfc05f0ece26fca1a5445a50e12eaa18c4cb2861510e98b868902c616d2a20c15f0d11174e2f285d2a87f09c41b682b289cf1324273543d8e161d9aa1dc27105694fee138873927f5033e3c680cea78f09c44f4836d278d4d1e39b9346a87304e404b535b80fa09e421a935aa86f1cdc27e52a784f24a9aa1ac031040a0262a19c12b005550c62fc84fea54f10b4953542f819a1a22a16c70b26f14f8e3ab93e2937f26fc458542ba6620262a0dc15903f607129f9c21d2835186e30d93f2a8532434373893d136514ee03f853a8b9f173c344458d8b1a1a22a13c4d300fe18742885425861e5082005c00b022541863549060a84718e461c54218fe61df24e1c9ef1385279638b85c1105d22ce4f688b2939727944e5541f86da371aa0ec21f2837011405e53d5921a24f44e849338e42177c9ea48d393ea24cc24048ad91a62734456541982b207ec2de803f02f5505e10285bf0c85505640c8856a827501c4f45411812a22c449e896109f7132c27d540f88124f5aa06c21f2817011405c498992ae27b44c48642a7a301b49e893d6a81309e495345f3842202f22f7c5ef0cee17ca9e8d3d11219263e4a9882e91ab05642de81c50c86235449e898e89e713442795407822622dc4ad424f8d42093aa02c71f28071d243bd53498d0619fc30f494f929e27bc0369348a8031d3417e93e78a964f9a9ffc03f0b7a056427381c5129a233e4f688cea7fb10c40f753fb88120ad29e9c6830c3d262e268804f09e11d0e03093d30131191613887428857253c2de89ef13161912212c42508560d229fcc82110b14fde43a87c0a74305640e2453b8e96134c29d93a0a59b0df496653f58dee1be401553f38c2a1a22313c8d3139a189a4f4c73d09f9033e1bb834b019e0cc2426c5f712be27a442653f180c24f3a9f7c81d091d4fb63ff877aa7d714c43be53e98852123a4d6c9ef135a1b9a4f4c99b13d14b9613c82ce92a74b944a953e78e421dfa9f2d33101294d264ac93428e871d0c9a4409d8f121eca04dc09b000202729f1c42f059d4f86264803509cd4bce10992f2a7ab13449ea53df91c223b29eec32d091d4cc6998894ea7b700d49df53d984e21d0c20a82b4a7ab014c9ea53d784e21d1415a40898e9a02229eac54709e54f1e4af93c705654f4e45893d1927a25849a153cf89961d042fb84fea737088c18580bea62326f43b343dd88120f74988939aa79b003c00f872b0bba13ca9e5c73908124e6c99793c486930d2424753c9a55225629e3c99b12154f1638487668c1b18343048688a7871d9c9e0d31f13694efe26487170b76139a313c4cb12ba13ea312c6250cfa189a9dec64b277716a431153b990321cac38253b78b7a139a9dac6630a0619729d9c72b0bba4ca2936c4d124d94ec69bc8061275f26f49d6c099115f266c45753ab843201c405e443f8eaa01d4288443d887a120c21f53a98086050c42f53a78e3e1dfa98ac26f26294e6e138939aa74b241c45bc9e5116d4e8e38086f527431844288539f8026003c0f4539d801e07aa9cdc73900d20ad29ccc9cd11a54e5e1888553017d4e5614b819b08054e4e11a88610d5212c443c88f304b94e4635c85030c3d4a9e04092a6a71f063435085eca71b150c3908778a717010c05b801901f907c60f89087040a44aa0f8c203041242320f6c1f1003607b29c4c45127014e1e9c3938921ee0b84896538985ca0b9c87753879f6a3eb41718fa6a70b09dc02682a0a707128c3559308a703115c60a537fa6fe423489581f921894dfe9bf9087040241ea9bfc20703f642fa9bec15b03394dee2a786d8922f276448b491b9296246a9bcc7370ecd4dde39782a8a6eb10d421883148ba7174c34453738f121f529b8c12900554dbe2158425091d0b4625a84b705a14db62598436a6d7056c0f553698dd21bac3ea535f81c632d24dfc93d137d244e9af8912911f223c4da428b84de00e419d828aa6cf056c0d1536583320ffa9b1c0c902694d8635c868890bf032407e485b90b61bd442f535f93e227da9aac18526a94d7613c935b8eae0b429acc9ff127712044a5893aa6af106c4fc892b93d624aa27ac4d10e5613d435085e709894d5635084c4a6a70d741b1832701f509a625b8268a6a3216442b84350c414d3e06480faa69b08f411b80faa69709ec193802aa65b)) (q (ReplayFast.packedGroup 6 0x518638d9460aacf003c153556585e20a9aab1c81d079553ae397805529d55586166927d25c9557e028872d07f20a9aaaec04f09dd556e018820313d55566397805525d9555e198848eaaab00d404c555382be16d2aa8c6fb0dd620faa96c37d2a5950e6017805b2871553e308852f2495553617f83f5054d552e02a84f2aa9315d4305c60b0c0a1a22a67d4cf05194c464579310aa8f0db4a6355458bbe4b2aaa1c5d70b9615e42c18688aa831c842a1898aa9db01542c6548380a6520a4c8c56f12de26422c6c2f129d914c639085308b1316242c6553f860e1c8ca9ec3f3054d54de1ed9536aa771c7c3bc55398e36139299ac73f005e04e499a55378e320a32a9ac80b0a861df2a99c80b0f0154c63a5877caa5f0f0421d552d829a0eb2a95c5130f014be697c8458a99f533c0bd552982b6099aa93c73f05655496a4e88a8aa470204167533586da025c99a82b2aa43054c40583b2aa3f15343c0551d818a0db4089551b859e1ba415382a507d20d1c1ba848f084e0b22298c53109e154663ac82ccaa2f0d1c247526f870249baa8ac02f0272544e02d89e926560252a88c0730179543e10c9318aa1b00fc1ec828caa1717d4280550980d21024a1d55078e5a0a9aa69d4d3136d54161e084b30875540e33a8622aa031ba415254ff8326497aa7ec1cd02cd53ee0388217017953e6184804700e653b2a7bc72305494d862d49360a9eb010438d94f307b2255444f828ca9e716f427354f1a93a23daa46c747291953be0238362a5471c6c98d92a309cd53b63a6872329d74b9416682a724fa0a92a74c72f054d4d669ac8876a9cf202c3be54e58092151405d54e38e5e0a92a55c70d295553861a982a4a9bf07eca6ed4310bf22622a2ac159018a00dca2a54db80e2085c05b545589965154a1854d9808e0a82973d3150e1e4b9a9a8c03f099205649a89418a9af01cc17a80b6a9ab1ae430f54d3a5b20a32a68c0750a7e02eaa67c8cb11f95336024854b0175532e2f081a2a9931c3c3b3549b8e72526aa30c04109ce0a342db9460a98f1ce416f82b2a98b225c494841aa9871afc44554c180be0b7ca1a54bf977e2f04a5ec62d17750e1e1c387532581176e25a843a8b9f176c2e7543180d650c2a5dc813277e21444cb895086a30d44a56c78d295924d648b8934a9731b1c49b899ea96f0f041fd54b58eae0b32a59c32d0e094f269e489e8a963179c97654af88a22e82a56c0cb066152ae4a59299a5321d823f4c7470e3a1fa43bd53d5a7aa0adaa54c7f3264d529e34d886aa94b242c15b54a391c24902a50c42303dd4fee03493faa93f0fdc2f4442b8856252aa4ed31f26854f0e39b84fd0e1a4f0aa4dc70d0ecd526638682b4830f061c0b354978e2e139a44ac8950225525602494938e4213c2a48c4b504c5523e1e18166a91b1fbc3bc548b85fa01cc05d54898e9250529dcd3b92311225645b88948ed70bd403993b08ed31dac36d8768a90f1adc1325485a1e643d42fc90b8a907179c936548190121e02a3fc07513e951f67978688a52712cc949547b8d7a0992a3cc07126791d463a88510a8b31c9c278544382b64cf2a16c8250e0950962b0802a87571fdc1d5540f81d600aa9ffc6b724c14f2e34e8254a78f1fbc3c053b9a31e0b748bf53b186fe1d4c16653519196003299ec1eb03de4bde25a92778d7a4982925c7590a2127d63a5851093e307ec9ff49efa4fe510a46ac1fb11a927b63ab9350859f0bcc16749eb8a3e4ec24f3c26f2679277624d924a93b31ce4a2c49cd8e7a4f1a4d9c2dd279526c628d942c935f1d1ca1249a789a24ee24d2c06d281d266e3fb9340920309bc48042458466091212fc23504bd0a261378288851f09bc147428784de0a1a146c26f0519091e1198246849308cc124424184660902121c233048513a626484e89333111493b425d846a097212dc23504b50ade13882b6855f09c415744ff899613fa159c27105650ac613882b090ef218443b487d90c221f243cc86110f11406265850090f7218443d494b8a424bda47ac94b11e923a64a588e891bb252c46e48c79296231a49cc9a7127125f64d389a492e3269c4be493d934e25c246dc9a711b5227649e889c917724f445d48b1927a22c244cc99b1131257e4cd895e9173266c45c496f93b225ba4b2c9d912c9243e4ec890e91872764461496393d6258a492c9eb124924de4f88936912f27c444b496b93e225aa4b3c9f512cd249e4fa8926932f27344f3455d93de1572446c9ed1119205e4ee88168dcf26cc373499593621b9a4c9c9af0dcd19ce4cc8672932326543394967932219ca49cc9970ce524de4c986728abb259c2ae44819272120249ac9370901225e49a8480801b225c0064895912a0032446c88d0019226644c800c913b2274006424f846e093a4f4c06713d14e8e03f93a2a72f088c9cb53d780da4f5a21fc4d3087d4fc628e93f085a309e4168537784ee4dda145c71505154cce26b9332a68701b49a141038472040a98ac2e326294b2e26892ca811713440454253846e094a0b3c23b02cd0cc613d8330859b09e416642cb84f20b2a126c2370499095611b8254855309dc15442a784ee0a9a151c27705450a9613b82a4859309e416444ef89a213ba288c4d30a210f2e13e83ca8b6b135c2da42a184ee0a82132c23904c909ae11c826a84c7) (q (ReplayFast.packedGroup 6 0x3cfc79e8ee1186f17e42de81fb186d4cc69989434aa9b1cb4aa654cf8e320f84a6756ed8e46202c181877cadd723e498a56e98e565a82b73d26b26355b962468237047a03ec07f96e3809a0d72b70c51909f95b7e02580f8adbb202c186951eadb7177441f56d982a2010c05d56d7847608f413c808100555b563a5877a98c70b5c04b4b4d98c62d32b69c07d1a6710b41644c639a66037c63156d18d62097ab67cf0305be3c4ab66cbc12d9722145e256c9a4b212fab63c5250a4e3d82a8cc0812a315b164a084baad87245c4a256c1a48a2d72b5fc71d0ef95ace0ff85f92b0d3dae3fe877a9ebb3d74b5985170a423daa7aecf5d1ec6146c7b056b3ad663db2b5ec6ef0de200aab5dc72700921514278568fad1e3c2ab59c5151edd2eb63fd877a970308ec11e84d1009200aa5b4cbad16aa03a45c04b4d969a2dc40748b689d7308ec11e8eb925d65acab5cc46106255ade3a6877aad6b3d947768f59292e59e47be4eed9e6a3d64a9f8eecad6700bc01a8ebead5b1d34b56567b8b7a59eab58cf0b0a323c3ab57d49727b63ba2b56c2fb0ef55aae3fe96a98e3a1ecc37987789d7300cc0178eb8ac670144b1956a78bea5a7ab52c2d30ef55a8e393809cad4315042ee84ecad3f018427f569d8f124cdaa4fc23b046e19ec342819f293e0672b4dc29b06b55a6639396978a8213c2b49c06105c25a4ab4ac2db2d27082404c53f5847608f49fa568d8fb21d8a6c8d68d051531ce63980e11b215a4602e81f701255a3e78785171e255a3647f88af000d4e363a3938cad175a2c02a80491d395a2e75180471e59273e4af89cead131aac23856878bea101402e93a183ee4e82b42c74d05995a0e307843aad03134c2c7567f894612fab3ed2d9136e1d8a986c69f261959ee2fb8989279d53ae3ac808129d559e61fa82a2acef03a412356758c722ec25c7cb930c722e3a4a1c92b128559ce13d82790711034635080d10d1159c634895a4acdf4a740259636acdb07740f1802aacd71aa443082330d2224dab19c3f92c6559a6195838eaccf1eac3d28704accb20dc41d8704acc702340a05661896a1aec0f28266acbf1bd4374883eacbb1a44b20565b896a074413156598d76074c13256578d76074c1335655896a078413156538d22590495286c6aca31a44b20964fa54a1b22b26c6cb027a231e46389a8ac971a0c33f862288e3097c1a2c8eb0d8d0d061a28471068158fe1ce963eac93192cb125647a4aa495c258961104be1ed4082858ea8a71ae4a29858eac8b16a435c85030c924e443109643908206a49c956418936037c123409d8fda0272b1fc2b9071958f615f843cac77169c31885c6ac731a8c43856378d461312b1ac4932bf546167e3919d05be4612b19c72d055158c63519278ac5f0aec18943918d7214342c7438d872212141c6562d831a093ab15c5b5103e10f2b14c2b90879589e70084451c5158960c685eaac47075c11656218d3a49e2b0fc757059558760be961b8b62059ab0cc0450175585e03c82c8ac2b509c9258438ac271eecb08c4b10d6221eab07c56101a958360c5824cac171ca4152556d8e4a55b43d95609903e16d2b03c42d00fa4af2963c105258d24464698911067d58162378416ab371a64acd560388fe0f92b00c2b9071557fe396872910e557f627b858eabf70c841a155f9929225caafbc7ab253656a2af9c985124657caafac1690b8957ce1a1847f07cd046e2b0811aabe30b0c9b655ef913226523d3c7ad0f4e1c12af6c4a510f157ae2289322ab5b4a5c3f1866b2b5a2752af1c0f32bc557a622884bcabcf0a441fd55e58f7621eaaf1c0ed0055046e08d80d4abc30e841488312abbf0f041ff55dd8e4e13caaedc841035210f2aecc2bf086d575e34d886eabab1a7412984c5009603bc0be802a91df24ac47755c98d365722ae9c72b09e157463a982caab9f495443d55cd878e572e2d6816692ff0b5c8d348e991d225faae4c8892b5d565634e9594ab8f4a74351835710e1571614895c12b8721941ae55c185220ff2adfc5a90c4156f607a929c88330ab420c55bb8d66193c36c55b983260ffaadbc079005556d63dd9296ab67193c28681d70c4956c635a86d8ab5f1ebc4385297a52e21eaad6c96b0add56ae35b9270ab3b12dcace55a9a62e20faad3c84b1d0d56960b78244ab471004ad0c48906b9260e0cc84c490fb260c43e45cd8b9a1a22acfc84b10f1566e359959aab2f565c2b5559d82424ffaacdc6470db15666090838eab2f25bc4724983930627f2acac0f52559235e47088d6ab2717b42f4959180a65162ac7c1a9108210eaac6c2b90711562e071810f2b13097c86ac13d1f9f230c4784f9f8966517c1c94f9ba1aa3e7c036806b1f353e7e86a8fcf00d23e7a86ac05d00be018486a558780be14743a28099265613fa9b5c21126d5561602382a4a8ff14fca3f53eb8e424faaac1d53707b64be2a65c15b042a012ca6555818096069411b824b0d11498e03b9262aaff1d14159557da67220faabdc15d07950e1e03c838681371aec13340078132001c04d55798fe21df2abbc035041255d6a1593beaae71c8c3bd53b7806250d499893b6a92f1704a4b55718e721d9a989c739262555be02581a5251e503aab6c6fb107d55ae018852329e555a602682a4aa971cbcaa5538d8fe24e32a9fc0512a7d) (ReplayFast.packedGroup 6 0x10c411886870cf61a1446a87310e96187c4888f2b109a263e16b947d1e6e254e2fb88751d1521367a38f491e7e204c43a884d27e1244616987ff0f02164444548d58ffe1c74b5248c99e820b5c798482b85a61c741aa87ff105622ce37987b290571c749f644318ffe1c74169940284630b4c3f481eb010e1c7475c82d31e8a3cb47b88f7f05ae0b6c79e835504623d64776802d05463d94b3c83cd0a463df44a996b483d70b4c38e87ff2d6d021e3ff871d05a65adc46a80871d323a7c75c8ea70ffe1c741698681090e122c34294030c46110475784150bf638fa043c8d505a6021c0f58e9d04b3014479e41eb9d721ffc38e82d304761a0434282392806084c12c949f001e07acb6a861e810f1ffc043825985a6150c3c0423180aa3cf2043c8d51d2e3ae475387ff0cf61a142f58ea30b7a021c46a8ea70e3a0b4c340868528063abc3bd87e90e963aac752861f10ca17dc75888751ce9021e04388d51d723a9c74b85bd007e1ffc38e82d31d5a1c5c9df895113be500c75788131055021e46a8eb91d4e0b4c28985151d763a92005cf151d722354169823b04723a84005827f0e523cf41aa80512cf2003c01682a3079a021cb67968b1d523a9c74b8ead0e1a1484a7985bd12a2232c4c689df2832279474c88131d5e10c40f481f303ea4b5a043cf1500161ca4169835505460f3475096791d723cf402a80510bde00b4007804d04fe235434086851dca22cc9f18623119209640438ed71daa3b2476c8ed32d8e08c49ed42599df63bdc76d8ef91dfe3bf4386956b0b7a204c4c7408780b6021c7b78f611d823ba47b996c7027207dc9f296ae810f021c2fd8f791ed23bc4386956b04634aaca0c4087846208dc11c808704e609d454c8a4914de2c6c24d825910c22442043cb031de2021c7634b0380b617bc11c8b031dd63bbc7738eb32d8e1cd49ed85bb2976132406289551a2e06d444e4b03810e3b0c7628ebf2d8e4f6c4a9c81312a5021e0ff805b027203149a88f631ece5b1ca0b80870129232634086850c4600b4b458ea71d2e3a4c74c8e951d5e1324a0c85bd02b2031403185fb11922c0c446400b801654c2459c0791da1002e46a8f1b1d7a002c00780791d9a22cc09b8139186e3b0a459c2d31d723a8446a8f1b1dca3bd475e8f6f001602047b685f90a3a3ccc01981ff00ba5042005c2d31d723a8446a8f1b1dca3bd475e8f3300663dbc0ff805d0d021a149f18f790c463b7c00588a9012a144c28e924b1ed9002e2fd81ff00ba0b4c98f88b3119e4fc47b6951928120d941be84051d9a002c0e24edf91aa3c6c75e8237026e3b7c76681391d863c061ab80fe9dcb08ec3408685047201f4961842d254e187c0f94ed1829a3b7a75ec2e51e013a8646a8ebd1d423d34b054ea19d423d3c7544ebd91aa3ce475c82d31e7a0d54028804d001e00b402a93b1100a54b474d88d51e720b4c7688f2900b63af47b78f571d863d8c2918209018a04e404a951311523db4459944f2a313af602d96c705ce3b9475e8f531eaa08144a5813927c93ce67ae8ea91d3e0b747504f299eb20b9c7bb4ed19dae0b9c7684e9d9e523a7474f82d51d413cd640183b2986f08dc11e8c369e5b3d1416b8f349e573ce416b8f4a9e373d0c7b58ea89d733cec2ca8f2d2a623cec0a9880505a63cac3948f3d06aa0144a8f82d305460f3411e823b25d63ae47858f131dba0b7c17385251e063c249f196791e3e3c6c409949712a7254c4f24f2baa6259eca9882d31e553cb6a9882d3001e3cf47964f2badba3caa766ced705ca3b3277acefb05ca3bd2a98c8d51d353cee46a8e9b100a0b4c79d835507653d767ae95309e770b4c796d67b2dba1534795cf2d1e533cac17082db1e513cae79d82d71e5559ee78082e51e25582e7ab82e51e553d361738f4c9e87582c7a182d71e65582e16f82e51e5154c67ab82df1e753dae74f82d91d393d7617382db1e853d3e17182e71d393d3675482e11e653cbe0ec82289e5b1ffc3a696be9dbf08f411c837d02693b3e10880b6986f0d5c07c4b818e520d6415248d59d9e23541698f091e260b8c7808f2f1e09235616986810d0a30dc0fa821d0446085c7968edf04f24f8c5c086231e9a23549258f5d1de63c3c7888edd1e163c7c035967a91ab09e45c082170446087411d823d0a2602bc9fa802b25ca134c2028ef31e1e3b740358f0b1e2217e446a4f4d8e3a1d347b54edf9dbe3b3e16985511d9e3c12796c2d300de01cc03a8f2d1dbf0b4c7828edf1e5e3c02796c6810d0e3cb261bcc371e093cb63f4858e986f0b4c7978c37047608e4779807103d607a4218842d1e023b7c3ff8f2c9e5f011c79e4f2d8f021a04342853f0aa6187a771c7ff0e3a1eca767c7ff0f013aee3ff871d2a6130de76782d3017e3aec02280490a9e14e434086850352188433d85eb1e1e30dc7884ee1847608f4b5e4edf9e060b647894ebb9d763b3e0aa8f04986f3b7461b8f0a9d775aec0d482d30d0219ec34280bf016e144c2a785510a72016403780730c42527c2f58ee11dbe1ca479e82a506b23aec7b18eeb1eda30dc7b74ebb84e21ce47678ebb1e9e3d34a2a8ee29dbf1a1433d85eb0d0206a43108edf1e5a3cbc61b8f3105b23dba797cf6d05b23cba796cf2d05b23d8a76fceeb05b23b7a79ec3552c153b86342867b0bd61a040d486211e82)))) (q (q (ReplayFast.packedGroup 6 0x3aca73bcdaf1dee39dab8ec69f2e194eb643984030f224eb2b8dc0e124915c664a088e12e115c5e1d89112ae2b12141b057138472074476184b5091e10ec3ab832914de0b32760c3a305221ebc9a98ec12e23063c1fd570f89763be424a8c7aae1b125465e8eb31dee366ab85c4951d655c266668eb31cd534ee69d810f19b55c1e0378077044d5c16195848eae07075c2848624ae03136c2b64ebf8906122475f56ff9e365bf6479825cab1f3c6cac7825cadf709f4ad256f987325bbab7bc44b159d5bd61629294a58f584496396d0ade704141c756f183a63bc2b77cf0524f95b86194848eadaf24f42b655398d6254e2b6ad59f027d51ce0e79472ad9f01bc05d56c78392572a9b8c12f26e15afe92c825cad7b08bc114807101754e3e32585a9271d5ade1d18ec0ad6b12b412f5433826250cab57c23b078649ea093c12d024d5a9614d818f0805526608784ad29315a861569102ad2b245c47256939aca112c721569185364d3ab45d363001e217ab40c36110060d6ab3ec07d059959ee3188e78acf3060c0ca802aacef390c2268c40acc74a1c260564983a23bc2b12d259098158362018f4d0bdd582e156844b23411236244848d2965581e24483fc824f049c01556038de21bbc244832b07fe0ff4028817f0055579626a9680904b0f1441255b780a20a9254eca9b153a1c1246dc8db128d56d62af878eab4b0f0c01541eb83d61002acfc8a5128d52ce94794b3091d340e251849f1a05563602694f6aa9f1284aa7441d83520aac20e558ba55a1314025885eaaff4a1c261556585220c5aaa7c49f1b89551e1e2848eaa73043c12f4cbd997a3acc72f55359bd6043c69255318dda1ba442e552da7861002a91c48f251e0ca4382551bad924c1aa86d259097553ce1f49516a9c7013c97654e180e60b22a63c3af2249530614d8362a9770d741f4848ea963066412a4f2b8d423caaa50c5ab0bd1527e146926b2875195e32b9624a9331abc12f54978946097aa4ac8e11d6551f63da87e2a8d70ec4892544f872a4492a0cc4b5091d505e1d182911d820feaa09c4a1093e37b493e8e44a8230134a7053f1837a4fb6357825ca7d70a441d18ec108014f961cc9112a7b7115c26153c389120d829dbc36306c20c941d853ad84fe0d023e5c3a322311f1e3e387cb0e09176e1e085daa6ef0a4418e536b864a0d729a8c0e32cc51f263e487cd0e094d16256958aa66b0bb4a8d506190c24182989c8831d8d107e28b841e9d5300f47544ea38a4e3a8a4a9c52312a5034611b80d0a5d7017cb4a52d78a3a5a4a6c8c0391b214b4629093b6a5871d64a9152ab80ce504a953c065266910ae290842a9d27148474952a38a2e4f0a925c72b09d93f3e25795e49d331ccc74c4b818e322e027bfc0612dc13df62d496489ef300c4b484f7789325692003c02f000d3dce16e93129ee3149ca604f6f8e4254d27b6c05f2a8d3dae02092a290c70584a50481790c6205a2aec4cd0ab90f760fc83dc9ed3126c79d4f1b8d623c6a77dc4ab1df53a8603a8ea09e03054c7804f67808254e27b2c06d2afd3d8e3a593ea9ec3148c9ed4f5d807e525a7acc2132c0d3d5e038936a93071a844c14f558e4655927a9c07f2a9d3bc635e8ef09d4f0fc47534e9d8e563a727a7c4d32dad3d3602a94e29e971a8c4374f498a9652527a3c08124953d1602a93769e8712c492b92550d623c6c12e88410352188a7a0c68f0d913cfeb01833c9e771a5cb3b4f398d2e5114b3b4f378d6e195436c4f338d2e12fc94396769e634b74a32835a9e5b4ab4b3780fc9e57131495680c925693ca60cb82549e3712c443c4eff832620f41ff4efd85724db277dc6ad2b3d3be624984ba9def1a54b204ef58d62495c92a825d081a21e2759c6971d653bc625b813304d53bbe3aa86150a213bb644286a90d8d3afe1e18ebe9dd703d4b064ee9933a1b1a773c1af0d993b9635386910d8d3b7e0f294909db712141d0835c9db3112c2614ed784be3f3c09f4ed58d5e06c412e4ed38c6a1b2a768c6bd02464982766c6c71d97416443c4ec989665632763c4a52b693b162b986c89d87074425a84369d831224148835c9d7f0e2c1c780c92b6d3af6ad083fc9d77014c2e995dc9d6703841234481893e0c8425d8481080e0dba757c07305ea02ea756c04706023cf220fc0350e1a27ac39b870d26f200d44db89b525524c7c27386312d3d107620f847708390b4616882669d5700cc38789ea9d5316fc1f0817a9d4f0574ab14ea580be531a751c70d25324f6a750c5392db13a7e95492d928c13a7602994b09d331c24a354e978a7e525274ac0410e36139a749c2dd2931345e038815b042207ba61bc1b1036634125d6ceb702723b2a5c0c3e105192d4e39396a0963759f41464b0388120ad2542cf0b1e2214547874a81847608f45428a810055273603689cc9533010438d931a94df007c9a24a498a8651624f2c9110406263e9d688fe92a7081496849118e36543246ac8d5167e05c45a948d582ee05cc59c48c991ee233c0e2484d82e60a32415d2df12011a1e2969458886314b496e400b80163c12118c51325b907ae0268b80810f1c745d6400b9e2a0b4c34386810cf61a1475c800b0e3a1ffc04381eb086208c441588c9109a1dec3a5861f10ca3cac4c78f4912a63cfa426ceb9010e07ac41588c90d02) (q (ReplayFast.packedGroup 6 0xec400083bd089e53844968facaf731a5424a97b582e20912baacd65026e5eac1d88001077a120c3d797b50d4658dcae3887307f220249c390ef225a5d54bdbc2d922055ed600083bd2f651e6e43f879aaf671274b8f57b19cda333abd7c7d325ca0e22bd6c1d52be15eae889800107790fbe24483ef06b95ea61b183f904a95e9e1fc835904a91dc618a83130ee202e2a5dd4bb06ba19ec1fa8872af4b58e443683f526a53f867f091ab05ae46427e0cfc105b23f2abd1c29b2ea15e8673c817119995e7e247834707f55e7641d87b110d95e6e35884b1078210e4bc596ff908206a4b7f5799821e37aabb0c7492ec22162bcbc0e1048519fe33f979581de0352bc9c7cf07195e469b8947a925b164c496578f8f4e5e36ada8704adfb12c435896fd2c2123ce25888f2af170f0421b5789a4ae39dabc3c1fb1f2d5e161a7848eaf07099c03b9260af03065407b824caeff0114126577da202416c1b6911eaef74dc413157798cea19e42c75425a84a163abbbc07103d14d66987936306bd101e2039358a57f12241ad4fd585ce446a60ec0430171263e60e8fd4889f390c09b844f1a4a440c1568c05011a06bc7d690bf00e24afc4c7577580de02ecbb9c01102695dc62a88780ae9f42fc82e8077257e5d3abb7d39f00e202dabb6c5b50d115dae35784b11df606f4b7e5769895a5762bb3d76705c20b6c87557679f520b547d35765aeca0b7416d8fb4aecb442c1738fa8aec745648ad87d922ad5d86376877aaebf0fb42475359894e102c1b39358889f113c620575d865256d24c7c071131e02dabadc3c12eaf0744bab8ec2aeb30b8c875575788761d5c166807904c55d56a6b898f8536263aba9c29b032a0fea82ac07900fa4152ba8c04306b55d3e784905d091e5d2e03b930e91e70c941c49295020a1ed447996d0ae870e3c1c487532e6301cc9725727a3ca47843ec91e2ae270c7418a807326b95c360b48400abb31eeca9c88f391e65842a58c1e12bb151363568fcea7cb0e64086c32502194f7e25b927aa75b02fc7d5410d896e043295cc0f706b549160d48266a073395c31e8e78a03b1a84a584e778d624c1a6d1d44d2ba24abc164961718f701f4a294c25ac3e4abc164807d0c4930767e482d920112c7e24f844d097d263e02283fa925f24bc22b844d1a9124be60e844b17dd24b604680911849247e0468fac8f431224200479ba226203489b43bd9882115c6b24001ac6200021ddc39305d60e3a084c3250f5e0e6443983f506b900063d0934d1d1e129400084432e325c3a000c7a11d1e1294000974d269a07d41e684c1128225144c2896b1b4639dc46188a3196a31ec3cc80e30fce04f40a0856d06821c3c02d80330a4a0b944c740018f424d34000810910fe0eecb848ccd11ca245c25983c1026e03fc5928b211b6249141de879106860c7c75b848e877b12cc1e0930d10da21c441b883b0cf655f4a59973106560b140bf818f005607549b643bb999a3a3c3d08001094a368c4a0970f026e03fcb499245037f0e74811410d8f9e4ae2084ce8f0f424d3425284c11282368c666400390823c6a000c7a1269a3a3c25281f5079a04dc9d6887f261a03fc9ef82d3199a5c346d1810911ca23b44a08405122e5c3c22c892f125a4b6446783c1080a4c3425281f5079a04dc6f58e6b1b6239e49229539064258d4692833d0f221e6c11c81d1096a21b414697311d3a000400184e1037e4072084c13701fe4c349a684a52e1a368c46f88e511ce23b448f8941122e5c3c119930d094a218409b8b1f164637ac7358db11cf2390c92295390642120419e96351a4a234c0828109021a09fc38a87910f2a0ed41dd83bd080e0ff41fd887106e21af474e86790f6a1efc2c786e7255e22742709038a7bf33343d0813701fe0ea49229022a75b1e849ef8e8e9b4723849a68da327594f7e9a684a52e8d4d3624a849318f53b069b892608f431e842218e8f0f471294b8f47a19d1e1e84ba687a3032612940b493de8f431e8c0c781370f5e1e84192839927ca0d7494682912d264d3493e47a1826e3b0474787a32e260f043d787a10472074476184b5087609e424787570652558400f80792cca09acb92c67510e54f7eb9284c1128223849ef5713826e3b040b484a52d265d0c66684952d6f511412053df999a39e434a82448f475adc3d197272df2222a3d1d6b707820fec14883ff107620dc74797130f4312946668deb1cd6349424a93df2a711b763d186dd0f415d164459136ad6f3a3cba2829107f65adcba5974d91063a32ba5c4a52e93333424a9747ae321302b5bc7af2d6d5d1674784a52d265c7e6668e6b092a5c7aba1cccd01c239aaba0d40907195cfe0e98228ae7b1ae47a3573b8326100a9e1d3c307f55ce614883a306c55cde22e8f2eae6b0c8406f84950982493c4a0868b130a21cc3c88342931f263c14657338982124c6d8573187f6123c13f831f06795cbe19695b4ae5b1614930572b9df25ca6b619634ae4f49f433d88711e0a1e441ab83950017002c75b8c6701c23562b92c49519995c8eb318eb2a7bf4f7c759572190ce49fcb32571da4fe069aa09c29707f54eb6470971d092a3acc4c2970d1b3620f406f93ac9b4705a40c9824504821a5406f8da29cef26144708daf199639dc06f971d107a064c9d64e6d892a39b4a09971fa88a) (ReplayFast.packedGroup 6 0x3e4025941296375ebc1c7413b801604dc09d844316360f0422d83a91e0a5cac3519637253a0fdc06b94acae5704dc005813b1636116c1d48e6d2e6552b64398791295a123c24e8deb2e5636c27d3cfb51f520b647d357298cf215847964b1b8276002c09b972905a65f1c1d782f3061a0c2c17f97cd253a1f5c00583cd10f240848168f811636407abe6d7c7026e002c1d7813b101a24b407f57c780165f1c94e9732af8f04ecbe3888b001604dc07f86a32c6e5f2e1fb97c9900221cabe3c00b027604dc496979f81fe5cce43c9022925b24b47a5487990f236c258dc7390e1e00cc58d5729af3e04ea9afd729155921e606f935e8ee316a42f885ed0c92519209dc87902761a8c11b800b2c6e4a74b3781830ee20f0425a9661251e123ca5680cb10e60cc441b86fd0de600ac42b81e108751dc609d96310ee2222cb3b879a9d8316c43444c05832a504a555c6bd24fe3b0243cc87900161dc45558d24955b124c2604aab9fa221fc747953924ae24fcb994879826e04ec94e800b0d461dc443f823715562ab46bc8ded19e212c4358800109261304602893f2c6e260cb37925724aa060c6ee96d11daa097443c9611020a378c0d488410f6a514c281850d1b9602e4015808f0c7a03343058fb2af8b038c3cc8693089d4d9641e9364ac77209c0b4963a95e72bbc579802aaf875f04ab483faab1f1ac4258925724aa563abe0c3fb0e5a0ffa3b8ce8f001604dc3b883af2e9a44923b8c00102763d2cb1c800b046e1dc4b1b929d07e252b424784b52cee201488957bf908218a23b8c13b00023d2c41b96390d46002c11b81372c6e4a74b378f2d2c660fc4a56801900460094247966709721dc41d49755877a444a3b8c137058220143b857358b26198aa58c4b5296150661e09418aa6b082c0b49636a5ef19442d148e78c7a136c2e186710ad10dbe18a831d00e64b0209dcccd027637ac473887f2eaa037c190836f07825ed4b9a4cbd894a1302473cdeb02764c3443687912eaa126c06f8321197a1efeb4a834289030794bc541e980ee07a21b7c49b07fa0ffc13f81692eca090209dcccd107a0f346f5975500020dbc06f849b046639e477b813b1d1d0dbe6f58105094254d497b849b2cee3ce4735413b895e218419088df11ca2384473891d1186245c4a0837306de04ec1a1833d0f7e017c16b871500660a3447b9269090250eabdec4af0f760dcabddd0d52da15ed625384af1c895ece35e9270997b126c77b8cbcaf631d5c42c5765ad2a0cf2baac00b1b6156b617191a69fa312b42578d269f9b333c06f8db29f7f3f347df82e31fa14fae67280df18ad39b609b800b01fd0faebb28fad22060b7c896400b80160fac44588fb138b571c89248fbae9a3a3a005c00b05221ebc1d183eb2c721f5c1698333079a44748768715051223ec4e2879f0f0a1fd488f492d87ee58da1f5cccd27d61ebcbd595ad27d6002c1ca8f05064a0a441ad87af07d6000449688e112825d5422184c32e9a39b2baac2912b82100c1e19754ab5b4fac3d795ad2f57222c98655ad892a0fac000800b125a23844a097ab2b820f04ad657558096067a9f5c13700160fac9f5888b10d94fae14883a327d6336cb9c43eb999a5d5400583951e0a49f441e8001092a24b4b3b88e112825ec41f5927b093a12eabd8c39522255eae22d95acaeab002cbaa844308b6553cb8f57a5a50e12fabaacccd107a209c000800b0522125449688e511c623844618979128256b41e083fb02d231047358e790d2e0384b1d813d1d065984a9a55adacee553c25d4cdb80964d4a370c325072a0d72227c4af0f7656b2005c137089e1b84baa8cdb0f221ebc1ab83b1001649f4bcfc00108d15d56b1b83f70db945fe923814099b7113c221800122fe336a46bc8d7041d5d3e34a97b4a2ff113c000883d088645fc438867b0f465ec28bfc87f098625044708ccd125b1254496869519793f069b1800f269d1b8622786e10f5e3f04b1b83f711163d2a7e0c6e10f5e222c22786e10f5e3c1422191252e9a5ec2370c44f0dc234ee351963707ee21ca370c001089e110c3708cdb90da21cc43f868b0d3e130c4a088e1125a3332370c44f000211a4202911d06660f3409b83f7106e20ec1fa908506ba43b41b1803d04f60ca438a828f11ee23ec47f9269263e271496d86e10fae336c44597a499b720f400b8043009e59947d591150e6255ac88c86630cba144c2fa85072d3e445a370d11d21da1c541ae832906c60ccc3cf86e10f0a4d4c88f801700864cdc7d5910105ae017ca1d4bef839e51ea4bfcbef231e25fc7ef4c2f820a04f25f7cfc105be0b948bf444faf56113c00083bd1e1249f45f78357253a390c24f971e97df5eac2278001077a3c241cc8bef24f6336c1348c2e99b758dc1f886dc985f113c00083bd1e1249f4681971e97df222cb1c97b2925b125465e82451d6605c461746dd8d464a741ab8872889f5eac19983cd026e0ec43eb87af2eaa00042278239125a0f0424783492f3e0d1c1fe83bd225e1b74812492d826e5eac1d88001125e553c40687af2c725c7a227c0012eaa04dcbd583b10f5e1f5c19983cd077a3c24897844f0782123c1a4979f068e40941fe86dda1de00e438a828f11f6271436e85671d3a449a227c13700025d541de844f1a922fbc69d8cdb035e5d3a227c1372f56))) (q (ReplayFast.packedGroup 6 0x602c22188fb30860ae467d981d03a249c4b3083c9087a19d412888572cbe21ba67dc0011d1a602cc028d81092633eac02c00130161244c028d24b08704dca6355d99a4a57646f55807b00e386aaf9c8fb038e2714af943e789220f9aaf9c0011c36124447d84c31282071cb1c87911e96209c94e963701ae05a4af98db0b0830414bfd583f91064492c1ec6b91e8560ee24884931b0150a6b378126856309c4a1482b0b0730d5c1d7583789221302c1ad29d2cde3cb442f9668b06716bc34458319fba3f7c28d8fdab05f1a849b0582dafea30725f7d37117de00aac15c4a909623912c14c321092e225ac13c54f28196096ae383aeaff71ae4bfd5823802200840d15821ac6e59bc0d157bb820a5eeab7fc4b3057212c43588efd2dfe10e2c0fc4452a19607615c845f1d85606e14a8362b0331cac41f58178fba446ab8fc295062939b624c8e6d29595c66011801d0269106e224841aa77b012c0ce41c7838e3a3a1e8c8230b620f2a178c1a92779071e6b281c707a20004b8f82f1302e602c70d84a509225c6425f581791e63492c05d80b1c855f7e25897deb02b0f2421c48f3872a0ae425988f285e321fc09b839511f61ebc94686e105264d3c3e7880f05e20e32ba4c395057212cc94a57478a7202e2b91c7331d452f5e5eb8e42ae3f09a40e357098042004c07d52c7a4ae49549634fd1872a0c940998ec8838f3a3c6668deb038e00047e8971f1c3654e447688e109325c22b8fcd25038f071caa780011c86386c222971e838f37acba3887f09425d220e1c4952e4500160e3800503855d1e6f583d1199a000470d84a109325d1c24c84b511f639acb84971f0f5e0384472980710e2230c0e88675185e09aac09c7af06b93f361db84451f99604694394acb01f114cbd28f76b01b09dc13c8314ae5b12d43dd91770d7a5cb2736c1771cd95e7e02180fa895706cc2554879878e10ea1e8cdb11aca21e4bcf83d0b017111470d579f91160e74bcf4e19893e12947224cfb800233ec70c98051c395e4e92b92552da258440829792918b231426148799aca21e4666579f826e5e7a43cc3d1026e037c07f9023073a037c09b80ff10f1602607f9022b00f114c6205805894a1ac4441925b0982041449f925724aa097478d96112f7706a442087b525255e4e3da8392926b206442c441d9de21074bc94669911644921e9c4b12f750f466d88ccd1bd66004250832107a6250406f849b046612ec1e897a110c23a3a1e9c0df11c20f4c334964087a3037c24d82332c820904334833d87b20f4449a833caf43125cbd04f3babf65a5479d58039032597c42c58018002386a1e9c49b046623844c2889704820f4c19e57e785724a4abf1c93f1df15f2e76484891df95ede1e38efcaf43237c47288d3122e4d5e23f83cf067912ae255884b26ae3beabcdc3c7091d5d5639182a6adbf495c92a958f09124b1aa74c1d9277b1ae49de54ad89321a540bb8244a7e3127c25f52c789624b1a9f5c4a927e14f564708244a53f0154a7448ef837a1abc20d88ef04b93f3625d928107c93b8e22584511be939b694f83e6925b004c00d80b68fef0d7c1ae804d2a0d04ee29c86208017008c00a80fa800304dc005813b125a0f042598001046e1a8cc0041bfaf6e44b2000c137125a000422d800b037e0eccbcf4001837e222c09d892d078204dc00584b30fee06fc43c800b027624b400081bf057212cc7e688fb2f3609a49f5487991f640da404c8fb224900060008137001606fc1d997548fef0ddc07c94ad047a5b7a1bbc04d00960fea0dfc13b125a12cc1e08405001604dc77181bf08b639b443c87d706ca3adc811848f1e6a20243fb837506ee40bc81690312042405439c878500ca4f543e14ee3800204ec49684b30782002c09b80ff10f23adc9ee81bf08b6408c1ba9021261a5e846b2901707ee0fcc436901f1dc65e2616c902c837f002c09d800110f204dc07f97e3037e0ef2496c13b04d224b2b87ce432c673a3c5ebc84b1d0524b60009677125a4a7400596331116340c47d970f206e36c449f93eb1f9a037c650978917ad58ce0009677125a4a7409d800b10f25f8c0df8468925b39b400096772c66222c49688fb226d58ce00096771cda58cc09d839d2c6e1a8c88997cb125958ce000813b001604dc4978e6d046e1a8cb1b84692fce444cc018809225a3594401887307e258cc1ba97b721dd600e4029638b003123c419c32b1e5920b641986df10595c1626d9026adbf5c14b6f57ff89260cfabfec6bd24fd5fee2c785030b455fe62498342afef1e2c2c757c3801e067ab6fd6df2f855fd600c800f01f95fce344861713dd5fc6012801701f152b6a5680f9047a123ab88c2972e213bd62558ef511bd5fbe35884b104b95fb641e869f10e55fae2588ef4afd3010c75756d189625b42bd0d7a118815f06be0804707f540e681c8c40afcf24bc1d99112afcb4e7c98c57e3826e03fc43c9024afc34af426257df897e496473b57dd893e12eabc9c1332f255f6e3da810507195f663ab885cafaf0cacb0757d584f609e41c557d3858657c403b838cae5750ccb9557d18abe4d82be0c3fb2f820a92be7c2bd07195f363e887d30e095f1ebd8838caf5f07840ed802aae6703fcb074b1b963601f41c4572b871a59a4161802a882712ac3588f1b08260972a56c4890656) (q (ReplayFast.packedGroup 6 0x5066c568bb0a6b30b9487641878b5a061a27ec4fd25632004bf64fc59f56446c16f91009f8308e4a0c4f3389363cca630c7af2fd92d36b3c84c489fb203427e45d98d521b2227ecb4d0f5e164c43f92b12c6213f47e08fc50bb218ac4038c609f8b04ac1929875251917669ac85d900ee3f149a944fd8d7e4ac4b188b4d0f5e164c09484fd0cb6595c242835f30eb0d7402680fa89fb2d343d784fcad4b0a6cb5283ef07f5486626b87010dee21643145211892a091a824d0492422146490c572384f60d72958cb4d0d7e1ebc2c9866309fb0ccc08287d71f56447c88c92b1223a018439e851d09fa1e1440389592236270c384879ea41741247f78ff78a2e3fda824c51f0a4a482a6e8c68f0d1a3742751cfab223e448c890911b222a1cec7514b4d901a164cc418b4d100e1184c4f82d3020a4ac488d8fab222a411e03092a2868b16c41a248ad915a07027c1d043208e40f47c19723209159d6470899f0d952d36c4185930fae20344008807020a21fcb188b4d18e703fc811911d1f56447c88d92b10f0a1c24293873300c213f45b4895913861e7c071879c969b630408280ff20463eac88d92b1169a147c5b44b8fac2e52d4a974b4d8d96268c4618b4d2c9a04fc5c7809118e5329e347868d17652e3e36589a3118604fc04889dd30ea329a5c2cb852cea2e3c5d9989d16b1620e40698830d7e164c3318105100e627cc6682d322324ac47d5911b083e4452c66c80731061afc2c9866322323f56c4c91131faa3eaac4fd2dd09da4b2c3958402b1072034c4182d3088621fc3eb8801100e631cc60989f3197130c3548ec4b1072034c4158c9acea62b45d74953a10a3eac4a99114b1071afc2c98663020a21fc23498c9100234ecc60966131064462c64c6bf0b26198c6a6cd4d2231631e94e966f10bd631624a849318f9630e5568daaa35b43849038415235925c64b88946b1831a44347868d196154b602a952c95db1a3c3468aec9e73126c79c58bf9d1618b473f58bdacca21cac5dc48504cd3b363548eccb173005414d94bb06525994ad158b787860f14bb658b5846e1a8c34458b3a6b6187ac58c27704f20c62c54c27731512d2e5c48b4b1ed22d8ac57c0e1188d62b631f8b46ab0b0a5c02b41878786061aa7ec7292b090d161e194fc84b71aac1a2825ab0d30d8c1ae935309120dda7e1d11922363eac88082df3131318636589a9129204142ec96cf22363eac95884c30a3e0b9c6304d4db0d218d431f8e54837f06fc87745d98022003c09a45cd8bb217325a6d64d169a03840718c5e98c33f0c6308d4d01c22dbac55cae10c722c32c54c2790625629e4708f68b14b43bc19d912eb1471c9c27654e38e4e538ac50c045080161e6c3c8cdcb13f447488d911f0e121ccc3c287c11373272c4dc8762939f447488d905b223e445c399878500ce146c3e089cf286d3f06b9c82910dc23f02c4ec4a130bd46be03a80470175464e475825ca3071aac1a2825ca303011cb674fc5844e0fcc1164fc3ac9a2dba7dfcfc523023f0c16c82e51f7d46067e282e705ba3efa7e1cfc305be46027e2cfc523060b541708fbea30746bc16b8fe89f8b464c8c182db1f89626e0c7817f26e162665f8863f1aa954b602780532a59619ec338c3d0c5a30e27e5d8992342469c1738fcab13362647ef82dd1fad626616f82db237d625e28886f50b69625631d863f1ca5624e0e986510c4162462d493610aea1882c47c2372b4b4a3cad2848e99db5df484291150b7a33b2c46c97d0d91622eb3a8bbab1131afca5f588786da4792c42c5050a1a61b2c41d87b31032fa431d8d1ab0ff34843168d1aad730a44b5c587da0820cec8c6587b8d56128cc38587988963412c3bc4ad2d1161d6071964c8833129c20c4b85acea2e12c39c6ab0d4e3482c38c8a704bd61be2bc8688b0db619cc3444718d56128c238586b8d06163a5b6c457089a2db2c34cc3d0c66309ac33c6350c7639cab6ad6d5098561960919658b0c7006c00781a4b0c3048cb2d585f9ed24a1c556585d8e021bbc41f4913abf6244c7e7585b89421ac4441886109220c847e789f713fe2614c1489492ffe0f3c25e4ed1896a3b42693c4a50946349a79dc0e90f323ceac2cc7250f65615e34f930510dd615616287d30719614e1db9828b0a30754161843cb09f123c2108388ae3b08dcb8e584d84a220fab8ec6a32e393df63508f7c93cb00d44f258478d424ab2bb9c06f2ee602e20f4d84703d13b8e7718d49088a350295cc2932571612e35085ea886703dc0c4824c82c310cc0b05849a0463eac09c905ab0630244c1858478042006c09a5845862a0c4c05a877882c30584c0e584388c20a5c0568312b03b20841e548ef895223bac02c1310719600634f8870a85358dc0be94292cb55ede16494e100fa0892bd0c69f0bd149160e597b699f7499477d47a38d7a491219ec1d700de08b2124c2332f420cf412441c79d1e000470d8cfb11f627143d18451038d3ca635080f71e515cb6070917f1d655b7e12a955f06b55a860878ed6aa7312bca9c4447888e5a829c2c4b32dbd33eec0088fb1b6233ec0008d6505024e140718e6aa70b40dc9c290feabe7035c94e55d9850243b2736c3b71cd9513e37d87b299f73a3c16988fb038e57cc67d944f05a657cc0008e8d3016129447d95d92e5a37aa67dc001300e) (ReplayFast.packedGroup 6 0x1fcb0a478f892a1e3a7e1c6a91a59368e35495cf0d8d34fe25284a1093e372269dcbfd0c6a36aa69cd071310e4692676c49b048d04262cd8108984b339c7b48c5a96d338a44258e548f1f5e94123434582fe0d12084c80d0fea042227ec10f30ed0a7688d8fab0a4a4452086c4a31da90426084829d0d7e164c40097ed0cc504265b4810d0d7e58c422e8461053a0884403862b09fa21fc2c988010d965fb44ce899f0cb649544708c250212368c3c78fc516f11e3e25c94bb064e368c35c95e52fda6304c24834d01f64c74c5c8cdd0a161d6c23888410f1d04261c6810928125de2612c0ff309230925b4c807053a13f443f8b6926ee58c431586cb01fe267cc2488e1184b2e245ae8f69176d2da608686bf2c62201c14e862b09fa21fc2c988010d965fb44ce865b313e630492b8ced16d261a461281d9044a0fe443997792a32183c21e4c258c5630947e58b7919ba11c40878d3c984b4abc6124b6981fe446c7d59115204661245b44ced8d7257941c6972f04f233b41e084b303b210ec42a88532fa60e3cb3296030e0933b61c682792e5e1ae4af2963128125de4c5e875728a606a410a94252d4a03fcc2486cd16c93096bdb961f042a514a4a9c10f2d691e3e0878f1b1a7d0a7640687f512a61e3c08684fd10025c8c6769273045e08b40c7818b26a6630414e83f9223206a443f952d10e61ae433b97792bca142c30e8c2499db1e3c2c9880712a644649bb8fd492a720344a949cf8972123a4a9c7f51a7604343c78d3909fa2004b919779100e164c43f87d718c221cc08483f707ea20ec9a9835d06c6262c00b800f06524464c5e895308c2117411382c903521d6c4e7939319d934e63fa880709fa164c7e1846108ba50241c6911922363eac7e2977d1a713f0e2c988070f1e13f463087af1f86116c14883170dc24aba7e1d11930ce5064c42850b30925b94ab08fc29a771e3c3d78d3aa84b1ae41a2942490cf1ae4310478f8f1e219c117818b01fe49cc2c9880d09fa6124c459118a84b075caf294248cfb19f4c3555b580fe14429c9c841272554b6c3f98bf30e612c48c9d1930d9150b6355964ea563267c3644c7384fa31ca3c7d2b10fea1e3a9f1d7f525594d6625890608f1f3a8c2c9880d28321e3c07f92f520451e3e7518593100213f4c3386b931565ca42c7850b30ea1a8c3c74f838c7e396a751c80d223131ce24483c52f19219e95887f5101a13f443385931002201cbbc887f10e60fdc1fa883b09da34ecc60911918e611844a94c739f56446c9ac98d890cf20043eb8593100e15d42bd887f18e6219c41d84ed07ee3a8c1138f052fe53a8e4a9911898e721cc34586a318e64b749658401090612241e092b7255e0c5c98e98d898e703fc7518461223250646398fab02723e0a751cea308ba50247e298d89d4750b428691191f864f8c751542d9e8e3f0a3c7cf2d065e1e3a086c7f502193f967f185171fc935368fc851923fd30964128376970b54b427743778e0a0ca4bc7410d89fa2e1435f8593021a3184c6a410d970a31842c984fd0d7a57945c287af3196627ca16858f0ac220344039377021a30946a695b506ee0d8ab90d0491fed50b6406942cab6b09dc14d9830a85b13f411c86bd170a201c2c998cb313e1ebcaf2887f2e464ddcbd498c124c251ec1348483090a509cc36835d2b6a0a74c67850b0c2e5c84a1658db8d524bc2c67cfcb319e62fc63486a9094a634624a92f0af532e143d797230d7a13f4af286a310e65ea4077947b00fe2d32c65cb850f5e13f435e98cb0b1e19e4406887307ea0d7424292609fef3fbc7fb8ffeb197110c5c287af0b2613f435e95e510fe203440398d104d26304c369261090a12d41ae82912ab211a4b2c98cf319662fac68c7af2e461a8cb18887302120fd4bd4986d06ba03bc07b8317090a11a4bd782629a73149c69c58998dd214425c2d2b1100220345c2588db11a27f2765cecb0d91573eae7899cb0ab120c1fe4d4d831608ba5c2cb8530aa201c18d98a90fea164c35e823909fa1afc134986d1a9a163c331865b0cf2157c0e998d10eae514a6a6c31d052e0c6cc5486bd2bca61b42c7856130623534a3d586da55e3b7c7a358318cf21584439947307f208aa9e9d3d30b1d2da62928b68970b201c2c9985509fa1afcc6a989f10fe626413498c130da2e14c6c8fcb2a3260c46e68d95249e32b2c6ccd6d1a6e635e35484a509264bc2c4cc4fd2c6209a4612d86d3132619c7e58edf184961b68f091bd1fba472c17385251aa9615640687f51a7613f435e80ff2bca1afc134985508c2116c930947b090a583c2c9880731aa353418b935b255e163c88c86830c3e61b26a6c277052e59b46a658d1ae4221cac2acd3b04d213f43eb8593100e1afcc6a80ff0d7a579411c887f31a209e4a8c858f0cf2157c2b088732e4220ec1fb83f530aa13b402b8469059251cc00d9790b1ab198cb2c865ab1a36304c6883f512fe34dc6348d6d0936634e35484a525e163467e186bd10e619e42c7926128f6120ca13821308023d3475198cf871a47947ee91cb23c241c48d2852506da0b7c69c58cd8d9662d62b984c2b0ab61541988fc0b15b008400980fcae4709dcb91569186ba5a441af58838d4621ca27ec7f509f961d6c5a86a309ae62f2ad0c4a520c12e3e03c8b8e86ef03ec14d95a106ed))))) (q (q (q (ReplayFast.packedGroup 6 0x4d62cadc4a332b31254260507f840641faca2c6913289655e08692592cfd65563458a43046e49faca9c69132a31254be1591d89a264748a34a478d221a34523594f92de268aca6c63511d60432ca5c5130cc61912ca4c573097d651ec53899ead635ac474d59458d8a4a94a1248eb91d61b12521c6910d1e290ab50c4ad2d41650e5168635163164ceade9932a433134c35d81d32cc24862ca0cf4b100621cac9fc6bd324164f63518fe52c7164ee3d7886cb273128425d4fe58f5e3cb2474d4ad11d2171a6a6cfe51a9a3fa2c9bc9411df164d684a908ca6d71ebc9b559338f6658e2c98c7af2c71612e26884d730953f967f2851f0a4a47dac97c4d109ae64b641e869f0be164ae8948fad0a3e44b2c94c5191f69649e44581c6b1271aecc49592589a2135cc91c69f0bd5648611b86a324fd647e9438244b23b134c8aa990d0a2e45aac88c291080560067de82d722215d9e0d488410c495cbebb3972eafe31aa4c355059a0b21b0abd0c59d0ef1542e7dc9031027241a28edd02f0fbe40b28c6c591207d462e8a190c4a0931acc310503f8c8a2b927fbcb250c7e28b2380d1db23160cec81f46458c8a3fdc380904909a64634290914aa31b134c2689138a093134428a851b22791c0637b86ef09a2539c380851522291c0626991168c8b5e847fb991d06220bf4187980105a646f48d2806d209223dc934931f27ae191420291e7234a1d1403686f70e02542c42e504989a25e847fb991d061e472c184918d2092478cc8882d315320a2c199904102a258e4bf85911b2226472af3c6750989412682495e70ffa455aaf3d0492bce455ac8ed157209360042689048b237160434459178e665a32c00c4d322915e8626991490a261bdc377877f09a248368ab90498a2e44ea7fbcff7322d2cc6443888516613fde26884d31fee3ffc28986f70dde1de47fb84d309a23ffc40387fd323660027ffd0490a3a149c291920c9fef3ffcc8e88072f423fdac8ecfff32366474bd087fd30032c9431c9801162164767ff8ff710163f72bd0c4d309a2647c7f8c5150a363fc27fbc4d309a23fda905c4d109ae5e827ffc6ef0dee144cc8e84d109a6482c3bc8ffeb23b1bbc37b851309a6648428a991cb243134426985130dee1bbc7f68fef0a361de47f854d589a6135ca6a591bb22e646c28a851d09a2146c7f885130dde1bdc2cb8778b23f3fb47fcc5211ff1646e2cb991709a2134c28986f70dde646c7f6991d8a421de47fc591bb22e134426985130dee1bbc29385230ef24832c8cc3f906c5645e26984d1322b44ec8a485191f65464e35584a92325644e25b9260b1ff1ad43444a8589a61344c7f9903150963fec7f84d509ae1b44c87c6d50d1163fec7f84d322aa1454c819160b21b144c37b86ef09a6643cc869154b21f643c28c99111f7a1bbc37b94e72249644628986f70dde6432c87c5130dee1bbc2689147321b201c3bc55e78a261bdc377877884eb0f04af3427384e609d444b590b87324a32c84c59515c9641e1d0829106c5565e0709596b1ff63fc26886d10daa3c2c93f5905894a12fac81c6d71e4a640636786d324fd63fe2689146b1fb1544a9954ab8e6a1484a55545f884e517a459c6e911654fce03993f2812704e404958fb80ba63ea3b2c70f0ec963ee01981fd05c20262c7cc0c502724aaac7bc6b70db163d641e95b8a4db012493658878e26621ac79cd210c5e346ac78d8ed19b9450e8a190c30bf6454a8a1c5f90bee433a84ad143211216ec84a51438b7e16f48a158ef8bd6574c2f6532582b24c92c76c75f1a5126be2a58721135d63ae02084e69d9f01c476758e98a7205548d758878076621ac73c20129b963964da931f31c71cdc7bf58e180c200c41018098b1bf0554c3b58dd84466362a9ec0512a7963660aa80beb1ab2534c67d31f1efd55e63a39578b1971ff43be490d921a0adab41d4092d063d1ac5cc05d03fa55523b4c9b70ed1223e44789b0a7c31c3429293e0aa3b017c09c951cb1571134714485f828a217aa15d42b27c1623638489eab10f159c27255558a4a5552b46c7092d196216b5d916eb0ef01cc02382ef017561d6369860ab0db1cac92f586b910a57b2c34c70d0a2e4de2c18c72306060d5415158119f4e0b9416f90eaafe73d1cbf4c57526c15f5e4428eed0ae64fc2be9c7bb20c15f0e25186ab25e10a3e01e8719051d17ce03880450be55ede96c9536905f122c24384368dc71b8c41756f7adee2a22bd4c2d523555e5e03780b8ab1b0c0cac64c638066318aac6c3532b195e3e2fa933ea9cf1544a73533f8e8a4cfaa73c30f29cd5e362029730ae9b1cf44d5572fa1de440c16b8facae53010414756c7acc64902b5ad88d2bd938864428e20ad5b604425d56a58d56220436490591e3559c635995be97f7618cb0c4bd998622fec0748bd89d971aa476542cd80e60b32b27c01b2f85591e0d784a92305497e34c864724bd12ae1db84aaab730f0422e95b89d7f0f14be68ebeac2b1a445ae56038ae61b2aab3c2cb05921ba4ab355e58d2e5e5a32bc6a10cad573e442974c9d570b9475552d780664b5a922c45f248954b60a797e8a9770604b634f378d323cda5c0c03d1701515638f96aca84b1264b38539382565f5a3e8c7d12e5d240e03689029e7f125c79f53778d62591a939c06728a927c626489f09fab) (q (ReplayFast.packedGroup 6 0x10ec1644b318066017404c4b2d82b608440228e9e964b1ccc96f968c963b0cec6974b19888a4fc2589c395072e02ea588c44d2fbd2c0603982fd28392bee3a682fd2e612bb617a951095d3017c6314ae58a4e355256ec37d1a652b5e0a7939a959760a44a04ab7900e1e02550c30b31b12a160a88c1c94f701140388211017129de374885694ab005cb37966c948f1254348942d048d290e2299956946f16a432385e8848705c41214a31802e0d7c1ae80c9259128b619284b314333c142474a138a16514a501c48907f51fb606292aa8d030a041a04661802e03c4a0744d7a17e3eb40fb908689a72fc42298d4489a3538cc0c8872898f005c394969c88db004c9ce4423910a39c2012c7fd100e21b200fc22f0846089a00bc4c7002e18ac81f401788da13443308681108228b40128b37094a005c5928885003e134c26b8b110d1a460c0d4995d24f111b62688681108228b40128b37094a005c592888508da134c5238471230604140d494528d0300942638681003d198601284c7003e1984340c64b207d19864208661166e005c5928ad716222b2c3468491088a5f5a330c025003e134c26b81d932c5195e22e9504804b286453b8025163213442638017164a18cc57244d1966e005c5928a19146e61ac4fe897d110a1b2a012cb190fda005c59284c715ca18cc01284d114251356221938489a3005c59284c715ca2cdc442859b0cc1009659b84a5002e2c9444284d309aa1b2c4ce89a924ae4ddc4a495390d02009455b8aa124fa60dc56544c78b26131c00b8b25003e134426b8aed0cae290a263c017164a2cdc4428a19146e1b244ce92552fe2210426394d5002e2c9459b8a19146e2214364899d24aa5fc492b8a2d0d9a280c2fd8b1894072cdc00b8b25110a65c4263c017164a2cdc50c8a37110a1b244ce925532aa007c315854f0ca215345168b19002e2c9459b888508e212948c18063046a5fc439d888b10c2286451b84d3098e134442181b70bfe17f45018b2d241e488c7fe94b90f6e1c3401a80c72bdd28b650c8a768c8b17fc8a44029892257a2012c4a5002e2c944428aac802f007c8c686550052005c268802516222b94542864514aa2cdc4418b2d2b9204045508afb09b603a48134a19943208e434f97fc943308e450c8b253202463250cc6bd003e49c482c9219327e005c268802501f628b459888851626644c5808a192e0928b6c9f8a47163a29543648495133a267c92a88e1048e28643f6986a94470c949ac40298052007a50ec1212cb525b64bc896c8c8b21fc00f96210d3a1954c2e886e805319648c6401f8052007ca4a8b24803f1ad434d918d005221fc322927f003e21c453d8f05100a1644574888315b900a60148b2532064632014c02914aa28b43158a1d32be0664c254a1d945a1afcca1997532421a9435d8ff7145a18ac2698a3114462874248967f2ece24fa516cb370d5200a435f8a55145a08dcc86994b16222b943468eed133a26a492a8949324a12442498acb154248fc56b927d156e3f3c2c98b2cb24b6434588868d094a1aa4984590d80522954252990d32ea2b2c2489603097d00a611f997700521b2c4cf997b11c265e4920997502d264ba905d30d18c2222a014c62b0052005cc92920b107a0672cbdc6910c8a267c470823f092a286412359798d223bb42b99904b2ef28b4cbb8171162165decaf96752481528ea51899eb23b0c941cb838eb21b0664c97559989225662bb3d25724aa1b34bb3986ab2131a3c76250598d7a4162accc453097d4d6625b9598a0b311b426984d50246163a37bc6a920b23f3a377c6bb26b119162ca8ae532122c948c686f70b2a1bbc322877909a61344b479900b213191435f949532121986445991c8c8b165457285950b422c94322866132961a7ca4a84d309aa1344c86968f26c1641624a9904b2eb28b42298aca93cb0b844f259739f623ee44e68f88b2e3222c8b0596f820a5df2cb6c5ff222d65ae34897d391025f4acb4c6a91f9d5f4e25797d2b2cf443c8ba836d20d5659607a835a9fef2c947fb99430c762cdc53b8ae52c8a2c42cb1c6b90c5160063d98870a36f263c16b82e5236d56b6c0090fea773456c8a49063139a442200fc01f002e153c05c4a5ba772296c16a95acb2c303f494e4b1d8d521a9c58e595f945a18ec58847ed95ae2cdc4258b1888db1fb4592859708d9296e8d082d9237d28665808a5b01c22862caac8852b415436a86810c8fdb11b43fa94950fda164cc8e8ae88fdb11b43fa87ed32aa52543da95a0b2bb19d43145955ac72290ac89c59315d15ac6b3a9424a92b221459b53598242644a79dc4a315593ae6ca386c295033d2c502c5e12c6d1bf625084c08b0324344b0446d8dee1bf43ea8a050dde134c00f801709a2160423686d70b221b4c93f8f050ef221c475c809d072a2a0253dc4d309a25ac2236cb2514f616042368b3116492a06b478a8088db64842364a7b8dfa1bdc2c087d5140a1ed42cc8b2504d22cc4315992132aa568452d8a7b14d712549c14a6589363cea51bc6a90d5629ea502ca050b026482502c6fd0dee1f54134918d164a1ed45218a650b2a2cc4236c6fd0dee1f5413487b508da29ec52d8b010d563d044d4894932b511b652186a920c21b2423684b1133e281451b949514d529968c68b250c8a2ba456e8a651102) (ReplayFast.packedGroup 6 0x12cc09b971905a600540118a63272e406c2db85e71d26144c3bb80b50aa260341d787d70ed2002448180fd2059240e28987d70ed2201482b89028ed309e400a802704ee43ac88591051d3e1da2004d05d20c6419482f873900111dde13c82770eed3a4e2f381370df21bc413c827727c209e400a801d004602e41288e92a03704dc53193970de209e400a801d0e06008c41f90f909e6525405c818b1d27084407c901b20424094815902700d23a4c811830f2059525637c86f104f209dc9f0d27f063143e609b827904ee43e43bbc31306321ddc1d750f9804604dc00a8027016a65840cf505780ca1c3c15a490384f209dc87790eb21ee415c87c806512054e5e2f09397004604dc00a80fca72f1be43788279002a009c13b929d033e087c18c854d24fd298e09b9719002a09f413b802307f658dc07c901f204a405480b83d914c54be6ca18137002a008c7b880f91d6e4a3a819c3d9262a081c97c400980123a4a7b8c237251d2a9e09b80150046650c07e903294c7298c0878aa695270f645634a1b826e0054011840532864c7422d845f01fa286a522c6b12c49286e94e8279204209dc80f82d30de200540138703033a405c01e8a1f15260f845229033143620fc0bb9023061a0c2c8168f810e72017ca1d890512164aa445793e11ee2409c2ee902a952709e48108277203e0b4c811830d061640b47c0870f0e72017ca4f4a4584f2408413b901f05a60a141f0816f02e640cc5229023061a0c2c8168f810e72017c102808f287640ac48285dd109a409a50fca93143e05bc51d531db28604dc13c8015003a09dc011949514fa539c221931d01f2407c810939705ae53447c08a5f329602da98ec13732865254a73844314fa005413d801d0046101498e94d10752297c259994b2bd26572a73d4e714f952565469495328604dca73d4e732eb005401180fca9cf09e413b901f20420b548125495b28604dc37c86f104f209dc2029495203e4084546931d05b20b5c81694e71f01525609b8015004603e411b86f90de21c0c13e840532ea4c74a4a83a8b2eb08dccba86f90de21c0c13e8a7f292b12cca4a5975826e0054011994306ca65d407c8237088609ec13e840507524c742508ef9127e495c24784b5151e54e452e59758752408a5d6c13704725c647828f09175a0c2c74d597182723ef2bc9d793127d419e82b833b20cd658e88e995f867643b2caec2d308d5652e09b827904f6117454983a9076612cc2518491097624fc92b87cf07260414b688aa2a9a312d411c928ea72f04dc2029113263b09e4880827721da09e498e82d3002a007416b8fab29b64e5c05d80b729a2533485e91190a26087488b911500d217e4842871b13e1650e06b929d327f294406f8a9e88370edc20d4e6d888a39b2c97c0ad05260c4aa7fc83d29fd4bee15c92fab24b038c0708c7ea8af0e3ca2b83889fdb3fc47f659218032003c07d56c9ad920972af8c3c12be1647634b80e10f1d644e34b81710486136c47288e312de25e4c88c56b0ce21712b12c4a32c4a254ac86c39b22493afe3d8835706b23afc1fd59038d1e5f0ac80c1b10c6a460ac75c12328f563a625b812104c546a625b91a891cf1a4c47358cb918e04fac5ec6350d8d5e0e35e92612f063caac4dc6a72df5623e2d881dd0c4561ae31a8ee4b0bb035c94158578d56254a3dfc0df0f7e5972c25c193322160664429598a1e7221487957fd8a06219abefc62d0b4e1b14bebd4490b8d131e19284c6ac1f0c94c8e8397098f0e2494684c706b504ae19280ef0256583abe6c495323e641246dc20f11b612fabd7c88b1389567eacf8140adcf495c36651a98d6e4ffc00b8266a1e7129476648e98d2a05dc47450d3885a538285cc03305ae017cb73943a9a2f103420491a893b3436c20590d2936702bc052802a92070b7438489b313b20ad485c90fd080a01c40ad8d171206187487957918192012c00b557faafe5902bbdc69b0d6e1314129966f27fe099c0648016909b00f495492d9109a63aaba6c71b0b7a63aab95c1f7166121f602d802f0125180e25286ad10fa180ab7dc68d0d8d5a762d386a70c0151d63599474ad1b1c74c6556798ea60dfca2f82caacdb013ca7192ed24c71cac4394017802e498a75fc0171d7d2d3600b8b4caa47005ca914377802e0ddab33c017317931ce00b8c72accb005cb7d55ef802e626aad2c0172b4957a600b988eabc7005cc2b55d5802e59e2ab7c0172f5d2fbe00b8beea8e7005ca3954eb802e5e42a14c0172851535600b972aa9a7005cbe647c7802e1f1aa59c0172ef550ce00b9432a6e3005c9b84127802e049aa4ac0172965123600b848c9e57005c7955457802e5a72a16c0172ba91e9e00b87a68f93005c3e4541d802e59b2959c0172565503e00b9666a73b005cb3252b5802e4ad29a5c0172add4cde00b95e2a663005c9a55305802e4cda96fc0172609069e00b81a68e0b005c382402b802e00aa964c4cb2e994aae39c805f0e1e0b8401992ab28764b2404c844929a655c2964c70f26214aae39c870f05c2515a93fc7790efe202c18948ad80ba07dc0ac88ad166148661cf838ca41f052cb6746e38e161b8ca1e518d80a2163282cc2eb29d540fe18098e89fef4cc4ab54d339a663ec428a8fae9a67148c28e91389a5f01cc17a941c98c701242774b37a96a))) (q (ReplayFast.packedGroup 6 0x1c6457e916c866b0cd41b38a7d07362a42136c0c504ee43ec01982d700ca2ca48bb86f904da2cbc47b88fd11fe103c4ef88af22ca1f9404994391402293c289888d2f7254ec1dc83bf106245ca597c28b051a45b41ea8afd90ca45ca207c73900ca23dc47f9269115e50eca1c8411081e144c28f91752196509c8a74af594362ca48bb8087093a24fc2608a1b1476054c94e499b8dfe1be413c91111336443251dc493092a28ea563ca951587286c2cc888a95731c6485c4ab38d2e1e3a54acb29224929e613c901b23560b648f84a738946607c9f54a7194361bfc378993294c3166450d4a3da4a2584a50dc00b141d03e644596388017008c09b8a1b00164a7407c887f158e2acc519c6a31fc9282e22283b707cd0ce63d7972284f74a2488740f981f2002c351813700463cb44e287af101a5c8a07cc00b165e286c445400b801609a450d80f91566294413d8339148e29c219cc27b01c2654c533400b826e0ce4b8c827b01f228cc443800b1416293c80a80e115e928ce19c827b147a128413d8339143603e451e8a611466070c5334a61826e5c64087888b20d928f651e995314c129c65198a7914af1a44520c49514710ce619c823904f603e4520849d251d29065388691092a28e457e433984f6286c07c86ff0df2293c44387d513b6222c8bb427b94362c8207cca1b026e005413d827d04ee008c19c876901f264fc75b9023073a123c24e902304ee407c13c902114e6202cbc44339826e002c50d8b3314ae0024c9f8a410672292c0008a9b159e38645618a8f888a3ce219cc2792042408c13b901f0d1e2a3c3fc8805206240bc1b6833914722ae252bcb3314362a5452b8a4194822bba52bc9dd14961a3c2498a3914ad277634b89dc952b64fc51d8a9524925c2a599c27b04ee4f82597d29d026e1bfc3788ac7138a1eca57ecafd0386295a569c4952d8d2b1eb1c800a956721fc0e38a71910e2cba505ca0b14e12a8e35199409473129451c4a41952a2bf45208aa9110a1a449274a8f94762a8c57b888503852a2624c8eb2950f09f413b83fa94e72a2453e8a87151e124c3478a39910a636a50dc13700461a6c51c8a1b2b923cb250dca391ee22b1c50d84b7096652545948a29166629cc261893f24ae39dc5694a1b9472286c5594ac794723dc409b86f90de209e413b96211e1e58dc56384b7175a3e9cad586f90de209e413b821d08ca0c5c2c88778975b1b741d74ac794722ca4b108bad158e29cc5998ab3092229125d6ca390d363c3c59496211ee2127409b8279004612cc5d68ac714e62ccc24884bb127e495c92a8f2d0dba4be2a68c3f708cd3c3e37887032c42613268bc0e32c692eb65698445158d2bde25284a115712b86b8d970a947328e4b7d859715ee1b5c37c86f1002a16443bc84f114a20384570902b204e14848164b0d8c9e5cfa51cc69b0d6a1b645d6865503ea0054378859109e25bec09b801d147202ec5288af729a22c340709704947309dc13c86f90b2e1bc42c887791d2628e418c8a8c947309dc13c86f90b2e1bc435a869b0b221de4749801509e2007436c8bad0c9e14440fa821b1f3628e49478e9b1e163c0c787968f1e265494aaa4a3988861a6c35a86d9175a19542cb86f10e061274437883f08c228e45438b2932392eb635a869b0b221b645148bad2b365ea25d6c5970d361be437886b50b221de409b8015003a02e4bb698b11a2e5e9422196fb072a2eb443782792e1a15dc2bc950b15ee2acc4ed80e120420db480a57a98c56294457b8b0d15c20384c8957a58d361bfc3789800aedb09dc13c8137002a007405c86f90de21de47498a8cae1b009c38186d90b9a5db2594cb3311062ca2b7dc1370015286e1b281370dfe1be41298a1b0faa5c3488f83af2df6571ab86d70d16515bee59486f911161bfc1b287d52df65c363dd8b32adf71be437880150b221b5c3bc84f122b645948a0852115c15bde2489902ad8b615c86ac10f21a9021e13d8277010e054c1b055e9843611a24edca3d149e1eec52b408793b60e8443f859902aa56f40438a5d94ba28e4ca98a88a9cf085c1118622a643125434b824495172194c2a49db896a1e441cb83a1093a21fcade859902aa539c54589db010e2a3a545c0871515276e3dd93130fc61aa44ed8a4b2dee252499054e794fe021e37c827904ee021c74954d1945202d4570549f90ae1102a4aca29089a2b4a240c4b509013e9ec22877b1f4d4f861b0880506b523a62d388e8a5f7116c97d53d384fa09dcb865397b2c640bccaf9022a6d72214599531d892a5e94bdc52f9ada25f6cb0851a1a00a43a40fb90b2a0af1aac3488ec5097d2af613c827b096e415a512ca41144a509455e4b2f910a2cba86dc63b2df5345e37c86f104f2005400e827701721de418b49d9a1b6345c4ec90d89a2f105468b91a0a1b7471468b90daa1f309e413b91912f52471a875c2d30df21bc43bd505782420e2280dc27723213e9e52d8a8c9d3f46247eb82d7234134ce69999149d2760447d3910b05ae43da553d2e327a5298e05898a89417282c0878aae91df212c4774a2d8946129453c4a1b802a008cae480fc912f225cb6249038932603a3bbc39514591da61cc936a801309f413b8a1b0012209c1fe8ac7026e09dcca18a1b001265d480f83db2049002650d931d3286101455392f9096a) (q (ReplayFast.packedGroup 6 0x3eec2a498dc937f1c2c02f80370ece0ad44da89bd080a49a445782b30132025ca1c836503ea07dc09b906b219e09840f44431a246024c8b490971e3e457c5928fbb0a4e27ac8a98431226a4d1c5f690fd00aa553482c9179221e1c2c16f89be97db024c8b4912313d6454c2189135268e457c5928fbb0a4e425c38782e517da26fc8874bed812645a45928fbb05ca448c4f59153086244d484b915f040a149ca2382f3044e14b45f653478e721ccc8879175010249ce17993b0886327ac8a9809322d2457c5928fbb0a4e448c84b82e7086243f495592e72066443c399840522ea0dfc957443193d610c48a949eba12e457c5928fbb012645a4293806113d644d41738e99a68e63824f5c09322d21cdc84b915f164a3eec10285270062448c78f8e9921fa0154aa691790e1616fc4f594df05be433c887807d26693a661028eaa964b457c93990fd29b6454c04991690e6e2c943879123212e5084a76913529ea257c4de876705b2443c3b591751d326212a7ac09322d21cdc0249431219e1514a7d54ed85c64b9aa10c2d306165082a6dd15f24e643f484b809322d2448c0248b250a6601d40aa857d017645d4169830b0e6650869739134964b0124891809322d2425c289851b22a601d4b5d81550afa45bc05d917505a60c2c89a8b25262949ce8af9123012645a4939851b284149ce8af912324e6508681f9152a4e7024c8b487370e5e448c1809411206a012484b854502aa483cc3b80bb20d6443c038827124e6433a937d343221d3dbe2ee954a9ec745d436dc57d22a5024e04991228a634b7487e40938a62425c04986da8e87544c8ba40938a8e41acaa096dd206a44d401b8aab1f76536c3a182d306060bdc0494743aa8240d440587211ede55e47b1874d22ea454c88782db21711b6e36d8f491f751b6e8af8531212e00c4102874305a60c3418182f7226a024e87e83d9221e41ac02d9541206a024c45588a925b249a4143828d05160ccc36d916f05665a8ccb34743a0d61c8440595410a8655e47b1903522ea454c28e95148a63425c298800f00ee01bc03d8079219e3eec8a9910f03ee00c4a7a90fd22460c0ca7b975529da457ca10851d24de4cac99f45318e8643f4298915f29db151c96e45319e3e1d0c87e853122a653b48878055212e53fc7dd8031040a1474891830329ee5d54a92926f80be3c7c9758095226a04dc93794f28a63015429854ff80aa0c242a5920e8e87425c3a1910f259a448a3a1d4d9224605247dd803d1e3e53fc3a1851d22be150caa1808a8e870b5c3a154ff8406081489a96dd22bd53d689181491f760b5c0198721001e01dc03d90cf22a65acc8af854712664f34279909722f216dc0fb94cf82b2533aa6ed49d22a5536e104820322be24cc84b54cd970245e20a4c06f02920c3ca6654d98afe454aa6bc57d22e953562bf838ca8eb18448af545b85ce3eea869c54f0a8a03068af82d30a26451429c91530e6e0554060910f0ed645d4869913505c643f4756916f1d3226dc4da92a9263e252ca1890971606433a869c76b22ea1cdca2d8045212e252c4a6931f286227a4867906b06fa434aa2dd4d729b607d410e90cf29ba16f484b542b80e6011c99a40c18e6e0b4c16c82dd21fa44d40238ead0182536c8b79179219e16eca1894dd12b207ec9549097310e0fcc81a835329b13dce7b9873730d2516c4da9097263e2c0ca1890ce9ee71c34185830105ea44d487e910f111a53d47b990cf165b425c59689b6a84301dc03d9142a7e708140ff90972f22433a9f0c2650cea4ab29d2c5cb0d114d7e1fa9506a6af00d4a155345806a148caba53418a4655da944c013001e07ba928c159081a07e40e2516d808e5442865c7470e460c0ca1050b986da54749d28f649f4f12cc1cb96731f4d41a66a38c6b1ace358c5f9901ba84a4a94c354ff1894656627f2d56f1de13f3625983c707924cdcb074fa789660c941c482c31f4e4cdc11d979a9f4f12cc1928f051ee34bfcb074f19892a4c2278bc495127e250492b88e10d9a07ec1224f0fa15607dc7f34ecf85ce556a48ec49112392236034888c906312cc4184eb78c5a5a72752c64b29fd290e2488a4284871a541214bad84724f7a5c2c51d1fe112ae17398b8889311242554b338d564d12597c88132d12c0e0228ece9603191ca3a4afd8d76623a57acf712ef528de34c8a3695e7154c5804aaf85f24fca555c30f31f929f638d9728851f0f84147448d890a1232124c49b0491101e1b68406949f12ccc274a0184722aaa4cdc23530b5247624f8fcc911b0b745814831afaa53523f0c4a126bd11fec518b8486ef1f1c1bb446f891662da207c46f26ad0efe2309710877316a432497fc86e71a3c6ad4367b2921b1a19cc3c703964db219ac339158d09b600a801d004e008c3c78ab30d222bca0a2c6f90de21684bd040878dfe1be4563934114362b1c04381551f71021e50d8ac70772035c94e8a1b158e2ca44cd827721f645dc043826d05ae0cd457a8f191e2e12740a2426d958e286c0a69068828b051451d88d2828b09dc87d8033158e2ca44cd82d722ee0d9c57a891d1436021c24e847f08de13044a0894511c2228c136906906e60e040a28aaf152240c419d8b2f0fc223dc9348ea484db286c13683b982a640c2136cb2922ee09dc87d836701ae4a7413643678e2a) (ReplayFast.packedGroup 6 0x4c7c03e842d2d4e4bca017c055000e15048af82a7221e08c48a987370a261cbc01782592ab201f489a85b731ce433a153c05f05be001c28980550a8214b48af91531d3a223c8bc402f805e448a12cc2ed2a7900be02a80531e3e00bc17382e5226a4cd487e402f8462454c003825922ea49cc89a802f0a82457a12cc23122a61cdc13c80070a2601540298f1f04b2457c017913505e64cd487e82a7206a0ad486781ff28624cac59842b584f20154029815b1eb210b41648365024e63e483542a784b2457c003851300aa3a748bc89b11d5626d49f9931f13d241aa12cc541000d00be02a82091d5643f439782eb2822096481a916f005e6232118c52d000d024ebc89034800f0154029948322f21c2c0498231000e3eec96e90fd006654dc96c89b7054e57748b7991722ea0ad49bc86da856b147c36d42a7a5ba43f41188055290645e404980071f7600cca9b92d9136e23f44ef83db0b6e177c371852722bd001e003805500a601cc15a90fd0e5e552c17782a7032602f215ac52f22be001c118809300aa520c8bc8f1f056a17941ea92d9136e26c4bf9915287ab0154a4191792a6e00e41ea42b580aa001c04980532bba45bc15a828b07ab40d4a969122856b015402995dd22de14bc8af948322f2024c96c89b71362645c7b1400780aa55148878055290645e4118809300a6457c00385270a363eec8a980752d7615f48b79175322e26dc4da92d924d24fec86782b50be5001e118875d00aa520c887873922f2024c3858053287a22346aa89b7137a433c96c88af000e3eec03882b5842202e48918301029e43f481a80392a6d001e22180551aaa457c042820906320c6c0038c272a9640d40c983531e8908c602a9135056a43f411882ff22450ad689a82b5221e0f741799122856b44d421883dd01260154a4191790e163c74790873922460c2c7dd803300be14bc8af9571056a26dc4da89bd25b249a44578901051a0acc04c83d507be129c19081ff298910c61ee805522460c2c7dd852708610f761ee8fbb012614bc572915e8a5f551402a4431aa8a457a1eec055043a6364891409380aa0b4c0499135046243f417282d91f762abc88742318e5e54f2049c2d300aa014c17382e305ba3eec87e910f22da1cbcaa58193054d01560499169224610c402a91350e8608c416982e705c60b747dd90fd221e01249d9916d0e5e552c15282a700e62c4cadc94e0846308c48a987430a5e433c2988055226a448c0499169212e23248bc8ecf07ba3eec887804902aa3aba464c7430462454c02a91350862024c8b49097276617747dd954b0a3e6384b7590fc8e8708c48a98055226a10c40499169212e144c2a48fbb05ce018474c452f8a5e14c6218809322d21c3c38590fd1ede45e2297c055226a024c8b490970462454c21891231d9e3eec0248742846310c42978531086214bc02a91352246024c8b49097007a0b8c1188fbb00924ecc8bc8743219e0f740fc910f2b061d6417a978c8e870554a8742318462015489a809322d21d0c88789bf25551d0e02a9135212e080c0499169262a23fc45788f7119e0b8c218852f22463c7c7a98f47219e17d402e81591ef2071409b84050aea61d4a0492d5255d08c602a91350862448c0499169212e3c7c39b87390e66454c88791750a5e41647a98f470ed60dfc87e90cf0bea3eec957931500ba07dc0ac840511910156891809322d2015402cc737268e454a02ac4312246024c8b490971e3e016488782f313d63eec118803121fa01543979059266a5044152915300f201f481a83470a3e41ac8679679027207dc3a14231886201648878a830a8208c2541c09322d210c489182f313d63eec172909715ae234496c8b812dd245e2118d12300b2443c179843113d63eec56e93b122ea024c8b482e5046240d4a32916f0f0a1f643879097007a09bc5418765136e4b644d68b81051a20448bc83cd0e565b6a56ec09322d20b9484b8431010201f48a990cf0a3e5cac455854125b24f34a6649eb8092152411195108463448c02c910f05e610c484b823122f24ecc7dd89eb264a5caca1c90cf20d6415456e49eba246024c8b4909715ae2c944684231a246016488782f30862024c8b49097170223dc467823115ae27ac7dd4ad78a260bcc28f9153288e50247a39687219d08c684b8b8125b226dc04994c922d101660499169212e09c411890fd05b2537c02c8fbb15ae013c81a93ab22f22e0447b88ff115e50e4835949d29b14eaeb748430a64b22ac592d2d929b52b5e138823121fa024c8b482d929be01647dd843115ae45e439585dd0a8213ca56bc05f012645a416c909708622e0447b8541164a537202cd097007a10c489180490a924ecc185946704464eac05e8ad7150645e483590cf00b240d45c080c52649537e11890fd0862448c4df8fbb061627aa4dfc513012645a416c82ab00be147c8a98b25009e15f481a94db11ee49a44df82b2a9b710c484b8b81051645e45a9916e964b10c48918f1f0d0e45bc5928333067640d44c5815328431ba4aae97f52536175c5f6c60b0a212c96049916905b2425c01e82ab120223dc93482b30afa26fe2bf9966846308c44df49eb8a2663724dfc431012645a44df82df1f76152496e49bfa246015439782ff054a3c7c15394f3282240d4aa691790862024c8b49097137e)))) (q (q (ReplayFast.packedGroup 6 0x257c4de986880ab00bc8b4806d286d00d69e49174805f00bc02a8fba805f001c8a28089226a00bc2918096805f022489a802f221e001c8a2809300ee00d484b809521fa1c8c18394a92245025602f871b05ae3fda01ac0770126022489a802f221e54fc87e9123061a1fcc04a80350fd245ba04ac30d0e3e52a201ad12305ae001c8a2871b0c56017c01a8f1f22f216ec7b093451ed625344aa81f503fe0ccc19d92691162227c867903515d20a340ad804b026e0f340ce81a3075a092c1b2838306f217a4157848f0b561014abd40778126022489a802f221e017c003914500ee45bc8918095017a54fc378871f21fa45e416b85bb1ec24d147b5894d03fe0cec93490cf206a5e440a440bda2ea01dc8b78785000e4514389802f221e1cfc0498089226a017c01a827109923c7479080952a7e43f416b80bd22f216ec7b093451ed625344aa81ff24d226ac44f82b328762054146836b305224a420d40bd805e443c0449135012a54fc87e82d7061a01dc8b78007228a1c4c02f80bd0dea202c3bd40bd87ee0c3441f85b726ae07d42354095805e443c0498007228a01dc8b78713212e55ac4a6931f00be3fdc16b90fd2b1a40d401a820512aa22c404a8139056a41aa03bc093011244d4017910f00be001c8a2803500ee0b4c16b90fd224654fc3ff983106aa425c1fa820522f23d744aa88b1012a04dc1d940778126022489a802f221e017c003914500ee43f4a9f90971fee1c5c8bc83f53062448a03bc02f221e45d439f8093011244d402f8007228a00d478f871b22463fdc18687ff212e02f481a92a720d615fc067814d22a65acc867821300ee0ccca78931a80ef01dc1d6836507020acc247890b10c6257cbc740bd86ae548204bd15f2dba448a049d15f22460224b6e9134811300bc887805f000e451401a82db0126022448588af12be4bac04c915f03fa433c29d82a68127024c87e8007228a144c28c91530e9608c2044c08922a600bc88782db00be025c2be8148812f5364044c09321fa09dc017910f05b6017c0039145006a26947b293d7219e0d9420280bd12c222c497580890132025c8af909703ea04dc028815b04b24dc40f44259812643f4017910f05b6017c0a4854d2196448a05ec02f24dd024e017910f05b6017c0039145006a1c6c04980bd115622a495492d9263e2a641469537079e0f5c12c82b58afe0a9e9a1915284b345e438f8333000e45147b38e95263e49a4017910f0e3609c42648f1d1e4241ac0a4809d22de0cdc3ca857d22a61d147b2933f13560da42d3893b102d0526887917532ce549a05ec02f221e017c00391450126279484b82db006a4bacc7d915f219e14ec8a9802f221e448c00391450e36202c2a694f1051a54dc1e691792a761784b2f4093805e443c89182db00be001c8a280350a261464291915322be1d2c29d857f1016433ca9d840922f254dc47b9269055e15f4cb3402f805e0bdc89140898a326382017c007228a00bc84b80551f7602f487e9123259a202c835805b011244d4a9589e48113448c40580bd21fa024c02a8fbb005e425c04482a72dba5154867895122be45e40ac88cb1d5102f689180bd00aa3eec966958d20d604e481a40bd812601547dd8007228a00bc84b803f0e9a448c966880b20d6016c05e88ab25524b640a4913504b255cc87e425985c2244205ec80b2a560252049c0551f7600bc84b820303ee44d404490ce80ab2aac891402f805e1d340039145056a3eec049854d0a6e457c8a9914300c20224b3e913500aa4d048bc871f04b21dea049c09322be0964a8f4093856a3eec0039145005e17d47a391530a321d34b46916f04f23c7c8a1808900fa59f489a918d017a015410490fd20d6364404942b5805e17d4579855128fe457c2f99142805f00bc15a8fbb0aa22aba15ac007228a022486782a712a2263412c951f28aa457c8bc852303fe16ec32142a78292096640591228293001c8a2951f28aa457c7b09178805f00bc0a44231adda448a0a4d533224502f63a6968d22de44d400391451e3e015405e915301025cf47a394090afa46342ba84b322ea43f40a4852322be14ecb4193a70c0a173ca828489078e45e4ac083db206a0d8458e4149a2465a348b7880b1aa61f6ca40917c817b1d340039145006a1464891837f10165bb48ba877d21fa27a438f89592f6e45e2017c02f0a6e454a02acf1f05c243f4891805129ee5d541bd83ed24f500be0178fbb00c2144c89a8007228a15348af84fb12b2258495488b11ec24b5c8bc955f21f900be13c8073008a5a141b2802f0be6056c58185130a7e00ac09b811922a6030c8358067280e13ea017c0732d0a1d34b9884b32a0a10ec2a8804504f201cc3a69731078e00ac244968509663c7ca7c90fd15e6457c0039145291602f408c8fcd005e454ca3f94e92696046a017c4f70a2a18946a78dff0502364a003c02f1f76001c8b480552802443a02ac055000e45a4499915f005e3eec2a5823122a60aac036874504b217cc8679143224605244d7996731b20874280913512c210244864259800e45a40178fbb061e448a003c02f1f7615140034231805e3eec74b8533000e45a2017c055005e45a439080530a8613c2017c055000e144c153910f0462454c39b8e9d22f215048af802f21fa0b9475589b1041207fc4da9135219e) (q (ReplayFast.packedGroup 6 0xcd400a8027020206748428a1f30be09ea080c087092a13044a088e1224a0cd4153886502024f4cb6342a7810e0cd400a802704ee5fb40cf82a7210a4844514817132c62a5a12cc08704f209dc2219495062a1fec12c426d94c207a20a2ca8d04da286c043827904ee02c40a2831684db09b40048a8d010e0b2c5318a1a859729442218b21010e0cd40f4849520ae297c7998a6684db09b413ec087158d09b60048a8d14a21be4381827d10b2001c0f48087066a2a7c16584950466021c13c8277059e09b48768f07220244742608337127e250446988e1082233b43488ace859f021c13b880132c509b604387fb04da110cc0642cb810e4492004c2cb0012127c2528ad88013002404384a5145a2bdc55e8a148597021c19a42b5a30a0ad48da82d7200d0ad617282d91fa509f637c82790e0609f425a965703a2527a159d30724b248fa157c1a92d910a9e3488695160d0a9619097bc8463124453940879436166c04341e9a6d62c820aac4511e71021e59480868203292c54d8f3915dd021e13c82a322223c940aa81e9143629c4947849d010e16640808123096e41b44ed836d04620e8453f410194e2286c08083a114b90406538827721fe1bfc37c86f1002a1c0c01187b3020245c443890370d161a6c19d8a9d14765f0c52f42a383d22b0a150d4710499096600a80272fda116c0cf8a8682ab286c0aa81e904b109ee5128aee84b309e413b90eb1d25092e8b582d9222108c6548985f155107a62cd8a1a82933e1c19d900e819f46dc4c7918705be467a05ed25524ae1ac405e825c818306a4bdf40bdabb63c6a04ac5a90c8e188a049c2950dc102268369971206d016e2e984eb1dc1016615d980480ab148c7da40358ebe0244295402f80c6031444a4007800e45140179169006a144c28b85250a42454c7dd915f00aa448c049903f04f501560179169000e451401a85251f76145c8a9805521fa40fc891405580aa44d401a8513000e451401791690a2e454c05e852122be14947dd80590432087c8679097262a23dc9349509221e024c891405980aa44d401a8513000e451401791690a2e454c05e85251f7601d4290915f2246024c0aa910f281a02e484b8013262a23dc9349509219e18442bf933c80ab00bc8b48007228a00d42928fbb0a42457c28982231542448a01ac0591f7600d40039145005e45a43868055115222bc98f89bd31c6033a02ac0591f7600d402a802f22d2001c8a280890a6a15fc281850522be41ac02d92d12aaa425c0fa81ff2886433a044c007228a01647dd8035005e092c8b44073abce099a02cd123006a01540179169000e45142a781550a72457c7b99152806b00d48b7807300b23eea039c073221e0b4c01791691e3e0b9c1729123226a052487e405980aa00bc8b4800700b2448a039c02f22d20b7c16c8fbb011243f201ad12300aa001c0179169006a443c16f8072806b0154003802f22d200d487e82e500e73eec02cc54f018100d602a805905a6001c8a2802f22d21c3478f8035276245d439987d9266a013481a9299310d01660179169226a434ca2d403585a600bc8b48007228a3c7c00c800f00f201cc040906b1f76454c173913500b20d4c1a390352cf200d4c43405985420a941f486e90dd60dd4165833128bd01560039145005e45a43868f1f00aa3eec04a82d305ce0b7c1729123226a443c87e8059029245bc0f48761136e4aa4c439035009a0d4c0a997f5266907a678f82d3005e45a489182e7226a0b7c88782e521fa05248b787df0fb245f48ba837f2ba20eac21084272a2d052639483551e7a0a8c008800f07d20b3c1ba86f30662517c164409583d201547dd89b524d209648a9823122463c7c04a857f0afa4b0c0a44259800e451402a8fbb005e411c8b4424ba08e454a118d135000e451402a8fbb005e45a40f489b5137a63949349153115e12ac867857d0afe41ac02d955502920824a3a8f4683d3001c8a2802f22d21c349bc80cf8ece454c05ec02f22d21ccca6b409580be01748879447219d0166017805922d1015602a80bd1aa9015605e802f22d202548a9873700aa443c003914505de0be487e9135019e61a49738b2c819f433c035802f22d2001c9519144817b00bc8b482d3017a43f41719123226a033cc6e915e819f0154887802f22d202f487e82e3226a2abc84b91230ed645d404a91530e6e001c8a2894b129a4c7ca1889e9219e41ac10b92ee817b015488798df224502568918055221e3d1c2fa87592e7a01cc13c8007228a00bc8b4870d05ea54b4a3694092a3241ac20293930126457c04a90971296255444f80bd008e43f498a913528de433c03189f0817b01cc13c8aed0056076404bc3c72c35025602285f30056057c3114093aa5a0bd4a8c939306f60d94a0484050eb251b48358f470bea01cc13c802f22d234bc3089097219e05640318093226a5a0c0fc83c7038a00ac468804725b24c5487e4093aa5a40d40628007228a00ec2648f1f28564e6c87e813704de225203bc1552735015602a90fd00ee45bc044cead224501de02a90fd008e00bc8b48007228a448c180903f02aa454c05d80772552621c81a83532fe901de0368959286d015602a9153005e45a416c8077136a49a4155857d0afe41ac032814880ef00bc8b480072936451202ac007228a00bc8b482d900aa) (ReplayFast.packedGroup 6 0x1e8e9c280bd05720eca23dc47b145519862b884b50d42098c2efc1db0cc115c608e965488fb133c2668235297111ee3d381b108fa28d40d98a3f096a1e8a23ac4cf099a1b1c23d899d08ea11cc4b3447d8f4e06c42b88b0f14ea06cc0d48ad5292258dc16b807b0bbd11ee26784cd06ce11ec23e94b88bbf132426591390bbe45223d3c8a10ae224a452984cb099e1a9c300898711ba58dc0b4820b2cde21fcb1c8f4b0992221c22987a709ea2052450c9290996133c353860111422684365495f84f2093a2b8c5290ae229344af85b712c71a8cb36824d00a63a7497687273105257e2db85f50a52132432e913a8ae315c434686ad10c2132426784cb099a221425286c5297226744cf8473130225dc1b3860103f217124aac5c512a305a4126493b910a12fa49bc5c528921b0a2b8c57114b124a62948b228ae3132426786a312521a9c34687ff12f625dc4b7899f0d8e21fcb1c879115fe132426695f30ae124a62948b26921b132426784cd0d2615ac4b685c491f3628cb74886a91b7023c46d40958d66025247ac5fb1e35234615394868a5314a457c48cf89e228da465d5f90ad92326b2c81d3112716a444943dd84a603bc26280f707b922ae34d88890db114a62cb85291655227e0d498ea8fd310143f4489590b6001a447c4ef09da003cc4c488d89da628c395886a902b201488a45298b3214a440a8b35253a035cb1b888d0d26225458781991422164444184a3111d22561288b0e911b132459a8861099a133c29486b1046a259c4b4856b01ae220c49f84a30982125494e8a528fbf01d405c47c98f22180e41398828a531f245298a750b2213242658af5253a58dcb3784b5096e035c3018ae715762b6c4468aa52b2a03bc50b8897145e11340478141117e2304461896b12c625142b685290fbe130a301d29d14ea2bd425b84b52cde1a6c35b87d70b22225444f88ab01d663ac0d482a70c0522aeb379637253a08e426484cb075e5fd4c5698c71e5a0d4ca2185610d124d8430b966d2391227eb379637253a08e426484cb04a205f444b966d06a60064075856103a60ebc34498972391225653a929d01de565406b8af5096e12d424e966f2c6e1a6c2c88895112f05f41b54895912a060c1d683530352078c301489591062844447ca2b15c62b24047959f2b3122363cc84932bf65b5c48c481782e6236a3e4c7c90b32284240ac81515f2220c40b8a5890c7125422994451eed205657c8a530946070c2cc8a1710c21ac440a48178f92166450b48158d2e12542518235099e133449c89470981180e59a8ab50f76133c2658ad5162e212c30147ffabea13123f9c69d04a60fb426247e990b6212c00347db8cee219a3e4c4c9099a5c2c34b95968f8f1e44c414673846a133c266867311ea09723d3cb0b03322b123cac6bb2b7d1e261d182950ee60c723bfc12704d507aebf6883d03d51dae1e095df0802116cab44767894a21841908493112d1d8619283c706ba642c02680268e874e24269472f81c21c8e86a89528e2f221cca947058a761c0e9528a888dff133426789368df31a8cc1a46f3866e0162378c7e513a65842375d127225a145c89446e3889a111460a46e19caa18e473946db8d3621ca330c3cf2559190e0be83ce8c0b0e5476445f38d6e0dd413345e58d521aac68e45bb8d92168635486ab1a5916060e8965b044a045c08e82a28aa7598c123453b8d1e1762299c7af021258e2298c493147114be2fd85f721bd14b68d9841521d114ae013819d034603bcc23450589064a42036c06d0b024d0a27fd0df21ca17dc87044eb89d613fc5e78177184513fe0b78173195113ae6478c0d02e237f2253c7892fed10c60a8804300de4d3c0f48a84884f0f8499d828c88370bbc8b6400980125e0a208c0091fc90fb6004979087d3002475f43df801226ca1eec00923510f5e0048a5487ab002451843cf8012198200bc009002d0eb60048b4c86ef00241bb43ab8012599a1c0c0092bdd0dfe00495e286f70024aea437980125c721bac0092add0dae0048bee86d30024a394353801253aa1a3c00928510cde00494d2866b00243e34331801252ca17bc00914010bae004943285b700249b841278012049a16bc0091e550b3e00487a6859700243e442a780125072151c009256509f6004940e84f700249ce427980124ad213bc009266d07a6004942c834f00244d3408780124b7a034c009034d00ae0048704804f0024015401d80d24f6200ad3ef10dd0026151800880170a0479f40098012021c54a400984ee021c00482d3002a00740058027016e43e410e827a804f1be4378800905a6021c0058a790efe09dc00a8027016643e413d846b261a0fdc7a5819e8017002c0f485a1141d09de0058a0f0df21bc4004827704f2021c4bf82d30b3e1dfa13dc087214a002413c808704ee3f8487c8a792356464416986f90de20074013877f27ce144c2a9853f23aa47a48ef974d00da1d144a6931f286213fc9e790dd0bea47d410b93fc84db16fc01e94ce84b323e45c04145892228e2080c5cf0cbd008e0a88316801309f40048a8d010e040494e86a3066a008c0a88f2c82031a8c043827904ee0c5c3fe880710e100265288a8d00120514530808704da4494080827b04b22b1a13dc277010e43b400a8027033a2a4c8424101892a13044a088e1010e))) (q (ReplayFast.packedGroup 6 0xf8c1418285145d0fa64df823712e601cc1f48e891a3e399429d899d24aa3c6c541927d14b10fa61f4867f8d1e399a1f4c973137e222c518963900e661cc364867f1352062c4a4824d098603dc22183e8946301cc690467f80e60f74c3992f10d9212444ce89a91c2e495c4a4812b2d4a097426188410352110c33f985109664a7421d80f7078e009a4dfc9bf075e19a24dfc973137e58c453949bf977e25cc4d98a5f0d1e28c44df4a5f9cd23444bb48dd2937f26fc69149b3ac6e06244d9929c935f06344d74a31b0f6043c6f241c5838a00369cc800c92e725cc74149df98f236b424a869131a525ce52f8973146229d24b9cbbf14be29c453a897313be124c53f4a759b523a24732868f0a61277e5388d991b5a1a3c29d89df147226744d484b7092249544a48d7f2fe2130c91f884108ae362c97d8d349463221c48d497397f219ac616491b9b56124c518466b89261a3c071879915123d04335856f12e6252448d8a749513124c4cf89a9130a252453aca6908f22ab2466c8cd22c129a607187990685297e5df992714be29d45388a6894bf09a452f4a878d221a3c6594a5f94be2a1a514ca291ba632cccb58e68945327c4538868f038628a252fca75177e297c7434a87b24e2efa541cd1f1cca5bdc7094a7f9d16399c3478a38946328c46904a798f621ea40154a75977e649c53897ae94e729c44f88e891c261aa424892f10d1e3992533c45b05220f045338fc094e3221c4428e888ae715cc29d4a6d8d1e5f4a534cd2132a6331a533ca0329625d4c1938183004d298e9be908694c305a41f34a5f910e1ee66f28e67030a331a3c9c7b90f261f8a52ec4b32c01296674495a71c792056b79825e8cff33e46f997eb1c2d01ce25b8325086601cc40a812706d219fc9304073839205f40394a558d1e4bc2529d28107cd294624c8246949b4a94b854a4b809208ba51fc69d086607a42628019112d28ee41385c8946b09a462a4a31b206399a4f8c4a513e128be44c8994945b0e8cb8f4a29998a28a46644a2b8a76399a514ccc32fa6321a513c7990fc1264e3e189cb132528962298e14943f129424f8e4087bb12942518d22805f1a741ee4003800600ba158c00305610036001800c913b000c44e49938006264a4cac003132926b600189ac8dcf000c37349ab800626aa44cc0031131224600188909437113471f4a17a60e327a50ac0e10c7a644a508c08f0281283e18880be9417451c500c6d7227527c62508de693d71584bca4419876e10624f2ce3b10b658cc003433186ea0cc24efcdad1aee5f4c6d449db889a546a4e9d8670cba44624dfccef2fa6347a4ded5391bc917ce34e8253098a012c25a85f301924ffa1f6d63707da4a724dbc2cf0ec126ce0778896935f035c12649a5b0be1e640748f6908f25a54bfc49918cba45824bac4a524a63f3a49bc4a125e1234e2588861046a495c92a841311a524a61e0845b2dfd21aeca38f408dff1a5c2588ab31dea4842339c4852b1d133e23a802a899b13b4c51872b10d9000e59a89290d5219cc0018691099e1334b3592b08d831a7c043886a8ce724a44428b348a5316a4c1e44cb892a06f435796c888eb16bc41241858942070a001c52900062c8a068d2811415000e529847501a2061423a80d1000626ba264caad0f4624fa001c0d1126e11d40688b3500061e9c26484cb2c6e4a74b37817d0ce65964064802700f644e2339c6a910c229d411a86ff0d82267c43f85ba800711d40688b350d4618ac26484cb253a58c428189a510fe000c53a98930b5e134489c40038d52218411a84b10ce61bfc0d489f700061892360d29d2c72538c3c88f4b104e035cb1b81690992133c2668f0d228e1b044b3899112ea2bac26484cf0d1a17224d2d6390992132c94e94e322711e9e3d3924b134a09324d8c71f0e3a620a4c7c50d10cd034623a898f166a0944515863f15c618acb1b80d114ea5914b1b84c9099621fc4408f4b2c722cac41a85e704fa141c89c498f962e18d44c74185830a28aa4d7cb170c5a2c3a4d3c0c9044e5c1c0218026830b18ec58740d18d7616a40c2819708f6034415380270a121e5223dc6bb0b521a8411b8265255a50bc153447588f611d458b45699142099223ac475166a24a45298569134d1e9e02994832bba620a2b4c4a5110a05a435488610a52132426784cb099a1e9c34786c3133a267c4b3896b0ad21e44c418e9d1ebe3d6c2f093b48f4f289c3d386cb15d626a42f889492b322afa4d3d63714a511d659a8929110a1aa4529847b134e58dc44286a910c205a40c5818d0f4e2b0449b847488fb580c260447588fa11d453684452cc22b323d3c4c9099e1e9a4d3c4c9099e58dc12881690f4e2c124c3c6bb12f517c62d486a1130e20f4bf68199203a51942f849a5a9c6620a3b8c24d0d461dc4c41498f84a228aa4c3c6a30b5220f40cc86490bd925ee351812304ca4ab4b3780eb054d24362d881dd0306523a46ed6032b3111ee529892908f62434b1b86a70992133c2658169031206340be893712c62bac2e28975130218040d484c9099e13341a98a69046a2372486c47b2c6e05a40c6929d01ae2434587496fac6e4a74075896dacde225a49bc529126e2c243498af092d322849f049378d1a1a3c57548dd9e1a259a450c11d022e009a40ac4b7024e098a3d3c68d126d) (q (ReplayFast.packedGroup 6 0x2b0643386290c5621048794abf81ee0a4c1b14abd8cfa219a55dc53b1a252ad623083950522028cb174ab393522524c3c84c28de70c941ca835b052a1bca557c5af27212aa62488b189463075c5184aa58f6a655254fc6b90d521afcad0987b0d9226743da81051e861a0cbfd4a8d8a062a32508c255050703bc14148db8f6220fa44bc7af32150abe11b889711b628441578983148e2a74238810f188a37c4b23927d1c912a76622863b1cfd0abe1578a938d1e39c2157c4a30d560abc548c6c713522524539cc452b32388a157c4a30c5629cc35093551e52131429584a30d56311471186b90a1a124422982af2b7d29ce5398c44942358c45084a478d1a291a508c89711b639c4b7b8e2291b7225c54888db13062a54bc0898309621aac35f8a9308e21b1c7668da3230604144ce88410f6a06a4a2993b514212a4e12b862b1525236e2588a9d0d161a3434792ad098a03bc0b48e610b52591413c850d152e18ac6198e0b1c9a114c24888da953b12c435c8a9d0b521a849aa8f29098a14ac2868a970c563b340609182953b1ae425886ab0d7e29fc54486c71d9a460c4ce884103523d0c54dd3b50c512a2635c82570c563d0c5444a978d72219cb21861e952309445488a958d1a1a3c7304a91912e10cc2589637253a05f4077802703ae1434546862b08e23b345488da295272a24508c6b90d563d0cbb386770b6214345084a9190821ed40829452951b1ae412b88670d064ddc544c99d0b7529fe33b85b1255a131407b81a294e301d4ba3489794e234b4538889714fe260cc408a591dda26a44a489a3118608dc5f4923f1a0a4a7493e80d719e65f4c4e281411a522a1e042810895070a443b44a7f894a344c2b98a7597d2566467e4a7193be29c2539ce231cfe566431d960294e3225c4df96610d7608dc35f86a3304216c40ee82650b1218a4c018a5f9e96620c3d7888a93bf4d5479482db13bd2966346868f1a1d291e3478e62912f225c6968d130d1e28e4248963119f928ee3548a3589224bc2518c1cd004d28963288a2494570f7c2aa4a29a662123a512c02707be588a508c02701de4ab24f5c05106c1277e794847a937f2434bc0835305b6078c153933113d5225e219836bacae120cb2c81d302520dac44b961a937b595c24181d329760d4a453c6ab114e615a4d5ca032b86100a4c8c6a3046e3cb4065848f12e73a9cabd9883123b1bb4a27491b8036003c0d1489d987e18ec73a415d80420574aab42f7898a59bc17b4849b0ce3a0a17bc6bd2a520bda422c2b908be60522b5c215290d0f4e08783d2836b06d42cb856a9053114c0b796b68fcb21942f747938fa20eaa2b5ce871cce2efc0da87930ad63a2c25288830386331a2b5c829108a15ac7348c2d11061f922b5c8450f720f742b547e59e961f94b1c456b9d16220c2c8856a908b399c41496390f221ee411b859107ba34847458e550d62220c04782b3252e211476b8e3f0f6a289470a81050986124449f89452d92495445181a91e361f9c420875f2fce3582414c8291cce164443f87b907ba15ae72a8c3d2c620944b1b929d1c2a39cc0b480d709221a4c26d84c1128225ac4bb856d0ad61e443388a3b310520a67338e8b1052164472a48459a421ac41598e3f24fa24a46d598c31ac225144619350905321fc3dc808f105239cc4c18a2509865b5449f8945020a495c92a88c31422035c690824d27265fbc73b96111e3609e40d48e3f0f6a21041619292905316dc26d863d12c628023dcc4b715e91e4e7438e67177e1e4c74588830f711e4e0da869b0f2621c47458883253a60e489247e5ac6209444e2956c8f272efc43f8e8b0f265da46f2479390fe348457a84b5253a035c6f287bb10b6001c58a8e3f109221143c98c3d147e09446d597c51ce51e4e91f89451186228c0a08a110f261f8c3f2808d0f2e4f144d589b48dcf40dc1ab9124836b06d4741467f9132242a2a9caa31e96620c3f586f8836b154c0da458d8b1a0e322a9c8851d1514ceca7856c87d3619c4c843e3892a154a0dac1b507c63a2c1f48533150e14c44ef453392361a8c11b963704a21af40c48897253a631ca3d80cd13de3d2c400988287d306d41f18e8b07d22efc373867f0f9e1ebcc8580ef31061da4396804d064a01cc1cc86a90d92267492b92551a424b1c36692f9090606a4299950700b20af4013837702fa206c0b345338ed214cc2c998768dcf1aa44d986e70d1e104c6e98d1118c258942488e048dcf26cc35486c9133a495c4de8d2087c70f8c7458a2b094a26a44a498c288271a343478e5c87c706d41f183e98f5e2efc3dc93e53216035c6638a471a410f8e0da8e8b177e28ac3d784a5134626a4461894907c6035c61e95991c2a0504042853287c7129461e95990986385422b97391ac10a161e0845d175a596c0e884b5171e3b0a0bcc491094a130449f92551e36495cbf78941124605e4414828512390a0e07b8026836b3a0c5df8a71036a0a0c66286911d121aa4364899f11c25c2c732428394e206d44b98bbf14e228a454382830d52129451c86c9092a12444ce89a9192649544a497f10986210451a925704ba5fac0d48657193d0a0e7348cc903860f74b248a1e836b26fc1f48269123505e692a96110e7621140da82830dce05e444e4283892e4954b08873b24ae2114bf58413036a) (ReplayFast.packedGroup 6 0x164c01044e5809a4d3a010c78901ee179400287af0d7216e427283250f9e0e643b4990b009a4d3c07d838d071e00842b09877096606942c791190c225024176822489cb1b2c4cf88e1133a495cc6084e5028a1d04a9c8a39092a312a3a0cdb92e1632022dcc78901ee179400287af0d7218ac3a087cf07321da4c85804d269e03ec1c680210ac261dc0d2858f0b72089a3c4c0050f5e1afc07b85e50cc62904c4098c1153a2a2433b88730b5e20fc2d885bb133a1aac3a0987b0f9e0e643b4990b020a64840269767071a20c405c850b25ca119c3c44a419d4645822f2c0050bca164c4ae48d58d7e2352515c467058e44da2f2c0050b261792272c4e50d95179600293e501ee63043a086cb09ca05145208c9689cb267c47084e50bca2626a568cd48e8363043a085638ac628e40a28495191d179664c8e0d030a36fa2dcc1a903b2185c2dc443584721ae430685610af20a9c93084852dc60d7a002c5f5000a16dc2d494c3086a07d43258ad50a26140cbfe81d922c245542afc989007d13ee024945889f32f0c7378cd1030a37ba21ac5a90d7e2c1456a864900db140c8aa8513080a4e44bfe843522221d1403693d106ca0b4ca3543878d3e157c2b08087054617b201fc4fb268613e403391110e7a41b41c39176800b03dc35f803f000a2c1ca618a2b03a619442f281c0945758545b286ab14561b22583c00512bb622c3658bbb133e238407b895c9457267c4708bbb12bb2d74a568ba0915b1aac36496e7133921462d78a78902320444288517325121468a585251f61204689c913d0a3e3eba002c03f151a00123a0c6391c1e051473f462784763b020e6c04900a6089a035c83f1036187a002c03f03ea03dc2fa98c115aa144c28194c3039a10140ec97fd0b6245848aa90d100d6001427d895d2732506c84c81a5009602bc81b8fbd027261ea2f2c6b924e10016002806b0c4d0736a618ad50a0600fc07b85f5039a5ff42d8916122aa1d0423285e483835ff42d786850cee140c312851304ae5ec44eb88590cfa1d2456b8129015e07020e6c503318217d40d481cd03a645848aa874108ca44dcc3c9193153e39223a0c51303ea0b4c05a8fbd00c213ec4b088b1013250d401681a5213117961168229015e06920e0cf9b005a07d435c85f51456556402980cf0bca1d0427d895d12c24e6445881c1013205647cb4741a15e465c4568ffc8bcb43a487390d72b0e3e922dcd8c10b7218e42f286c9133a267c92b88e10e823d0c687970b18a51d063668d1c8b7316e468691931c5516e635486c9133a3d0c6278cf70e0a34222b1cdcf1c9e061465744e59cc633040c28de0807f2b54281851301ee068435f85f5160e222c582909922aa10144ef895d2732153c7de80612742434435f8ad5160e222c07b83330a26068484c850322aa277c4ac8b0922f625744cb92a9160a59842fa8613000e1d0401f854d22d500feb2f98c10d7e2c14202888b0342426401f917114f22044428403f8e123c8c793862b0a2616ec4cf854111c2451c01f84e7310e13942dc856329721aa4355921118b9277e2fa84f909f61d0403589de96134aa496c8f5d051e451caac90fe960f03dc35f8b072cc263044459161153a2a7cc4048d58cc62352583c6bf160b119c163974495ff125449b48d58342235257cd92b00921baa46ad8c9211a23545ac8b4502de2e6a57bc59331152bd6013828303120952577c467058e44aa572c36d22112a5e3559870945718842d185b114552a363288ad48307075c0e6818294231ea4502d55131051b8eb308466858f1b8c16341e783ce077c0134535a2c2198c2a685410a9e14d4289916b228e3ef48aa870d05ce1cdc9e0969e93bf001c30990d08a134bdc8b043f185220e8c1ae42c7983e114c6fc42af9b8e113460340f7855e2f1435182af046e1afc07b85a91e52297c163862b26c2157c2b080870a16219c54b82a716c90b1e07b85f11e5216a435182af046e1afc52f82c70d724d842af8561010e142c1f8868f16c6281454b43f19dda2b044d48a3115dd0b1e4ef80f683070a0c94e40f7855e329c35f8a5f01ee18acc458add030626cc5b282c703b22a32163d88b0c56600c5d485030c4a06a48c941838d4620dc0c58a11001e075cb818509014a08ac572845d10b103de1578ca701ee060c5d08b6509224e0a0c1d6310d7e297c41b80f7055e329c87988410d461314956818307ee0fe414183f1175208dc93e81e7087a54bc16382bf090a29e41ae9639101a0ec21f8cb472c8e2d9207bc9b3055e329c77689a9129203dc1f8966117510fc625286e3127612445d040f7855e329c77689a912921afc4868af517523b7c25a82db025e03dc1f84af5a47e2d1a579c4a5133a26a4bf5894912752bc62258b4095d72bac7be4aef92922d945a38ff1174128460c5834514212bb633b950295d7574c9c74ae78b52219a572c6e90e924bb42aa4add95ba2eea571c3c108812b7631d8b4694df21544298a6e95b71294c0c4ad9b1961b2a1f8c237049a065452f933107e2123a564c0ef15912b5e16d85b10b12219a56ac6bf0b4527ae4f5824c8eff12dc3bf4acf889a114c6fd48c78d96231c0a04acda3f63fac28c92029477129451d4ac981ee0a9a33cc67901a92b1e192839525712a965608aa50cf92b160d1802701de0932561ca793105)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c51d4a89988a22046214a7f8c7e3732520ccd51ce2285473f496192c218923bdd61b05b50b6688482d921e9141e283877a87cf28c41f34a3b802a29e231dc63b1cc1286608581071131162e438886d0d3e597a0e0c6b90b1607024dbc2c314320f2416289b6945b1a7c9b049ed988a301cbe98c4293bf35b46b497d31a79271e2d499228a0f141c3a48624938312240b393308f071bb43c149ab8812371a4c4c2932ea125862d7885892bb16a42f588eb0171035619380d48bd7012402285ea91d701c403a95be91630a444d5409783be025a3f6d1bd23c20b748d247c1a6620dde2478377303a188a3add1ab23e20b648c841bf837e1d6c16e97588eb743dc16a910a83e307c47c78fad040e3eca39ed93522ba170489d4729a41a4522383c23b259d1926957935d0c491796c908c1c8b1b4abcb0b95d10592587c63d455f8d5623acc2b454f8aee1a22289c35f0e520d6a1e8c5a914fd0dde1e8848e8043009c14180d4800b1afc00280212d990a263b98a2c80430a24002887f004256bcc9d88372f3a144c442833506ee142c2118cd52ef25c2c07081052491144e43f993087cf1944bfe4021800a21fc14487af2c720f9c1cc87cf0ed2225c407804d1eaa00821f3c005110a0a2443f95af0d3e64ec41387af2c72108c66a8e7f09ca388c6f88e6d01c22394b628e49118634b41dfcc2f1dbd0df641383e68513001407dc885110e3a4201fc2cb007d03de3ad916a80db1a7c75240398f6a6102002c03901ee001403680fb1e4a1f3c3d7803f87320c94c85835d2d22203cc90829b0b1900e607d91250bea0efc07d8ad50a2600140368f2524fa140c8aa803f12b6272c4ac92d9064a0d9407b9615079a0ccc1ca88b1068a19442f28841051245dc39e854f22e20d5c1aa86e7272643fc01c87ed07be0a1c836837d2b59153e3c284350f890a264eb83832a8d03ee036800501ee530c44b876905220a6c9a780fb019a1ae408487cf1d42163a0e0c62705d501b60e087d700da03dc1df9615000a0ccc35c82890a9e192c328847f228e1ebcbce993b2b5e45c441b86770e260ddc19a87310a1645dc8aa87850f3e270498f89c71efe1f047de82191581153e0e08593000a01b414486bf261a198a27cc2910746116cb9c8cdb282d0a26002806d03821ae407b83bf2c2a04243d782890ca20864111821f282e13e42a79775154a2f122a7c50d0a9d13e6b2b9659090646041fd428998c21afcb9a41c180da2a34002806d0d7e530c56a85130c924ed48aa89df12b24b64a3583cd06660b4c14890ff05122a6438791470a8e45aa036c06d0b2601b41df800518c2622c520406d8e0e07d42fa94c322c22b54289850322aa07042db85a900da157a0e0c3bf15aa001407b86bf16ba07045b2871709f1179628196150c4a06a40e985e4916311a489b8b6d15e22de2383c0050e0e318438385a9077e00142fa86bf11162b542898503272201b4bfe9155007e4d6c4ac896122224b64458946b079a0ccc169829121fe29f41448ae9228e1c3c7de8f4922d51c1e1df8add22c21c1c2c980f7000a042405f87af05220e8cb9c804326a51c1e1df8add2986458223fc4ed0e5611fa2a7c0bb235e010c9e143bf800a0efc63083bf000a142635f97aa877f1424002854f0e0e0e641df869132a61da444b87af0522035cb72927d115a61e43c747078d7e153c28483bf0d22654c24a800511163c9493e88ad03861c1a456c4a5093e341a383ca391a29153e13485088a9b0fd49db45358e961892284c3bf092a142426084a5094237c2284c3bf12822384b8584950d2228e473844ab9cc605c461a43bf8e0e164c38385030a261afc07b83bf115a267492b8005079a0ccc2fa888b1e4a455429a927d007e25644b092d91162257428491610a82153c2a691471f7a45ac53e90ff05222acc23486cd095644da4aed8c10c56335454f8c5a8e0f03dc1df88ad135225244ce9257000a2b5429a83992dde130c66a8ca32fd6316a29ac95d191654e462d43bf8a6a164c29a85030a261afc1348005079a0ccc2fa888b2cc244948aa83b105a60a4401f90ff12b24b64143828914fa00b438392ed228d070632885030472074cc4981c10cee0f0476f8285077e2b5a29acad501ee001445689a912921afc3ca85f5098614d41a289892cb114d63eb86632232203429a4989820a0e0416d829b0986593456c844301ae0214c4f805692bb3174c2b8c8c915b03dcc6080f70d921aa466a4795995a18e465f4103820a040a3adc51722a9158ec60856289cb388c4c48e7e886b1aa4b5a4021a69e0e32002c00500421a7cad784350f5e21cc41c8835066a0ddc2858807101a1b2c4d489492232192c27288550eb60b043a184c289cb0b1c2614435886a008400286b901ee18ac3d7869f10e620e441a83770a1656fc0d4878909ca17964568b6489cb00842d480050f5e1a7c4398839106a0ddc285862b0d72187c4f683352b5e03dc40687890bca1da4c8584e507191e26348868f196d10d60108005086a008400285a90d7218ac3d7869f10e656bc41c883506ee142c30f879510aa20340e9874188ce0b1c8894435847216a435c87af0d3e56bc344880d0af210d432581d3312110d676f86b915de10d413245e58bca28ec7388cd5030a37c22f2cdbd192e16e60c28e0a804300142c9895d000a) (ReplayFast.packedGroup 6 0x2e2627c6b901823d0c28585af04f91dc65b885610d3e08dcbe8850b0a1a021c3b8429f84ee29e41af836306524cc414f802a98973174b588cfe985f32947b48d8e981b30a426d8c3a97df33a47b48c5c8183495492b86b926ee5fbc78d86830181209613d8824973764945af80e917152e3e8b08af9b12a2be25c1c1f9294500869988020886b221421a493b894a24ea5bec887319925d64418974947b220c51e44cb8952132a218c43127512dde3488f16909b1c6c4264b2b8d4e2caa5b8c237305d2116259884496db18b4c4d47e98bea1fa25b5c88532f12d3625188ac968300140da4605864a181259ac4b325f52a9e35c8aa6965b1ae4c48440790c2101a595c68d2fbd2ca625196c8964f0b8c81947bf89361efa592c6af32992c8e34886c496431cec9fb4b1d8f5e21ca58bc4a1094633aa58ac8871cdd2c4e2268e30961f128425284a319e92c2625084a5173129fe0028b82944312842528dd891bb1a4424a836691ab113446a420b84f621ba0eec20b110a37c410581dd110a34b435584a1110a21fc2118c450d1e23749868e2308a6124425d893f128e495c4be825d0d8a06a41dc8f8291bb1a3c44388851d221afc54e855f0b365b32105c8dd041627b63478dd684172c3c4f684a30d56237436489a9129256646de8a2114fe082c4f686ab0d9226a44a484a311ba2ab46bd4a7f94422c3c4f684a30d561b244ce925704ba61ec0d48b09086a2104caa87b5020a237435f888b0be21afca298503276a29fc8b04b0f91ba301a105c6bf000a03d452f83a50f5e082a584c8dd1be1288646e8a2114e71a443478c84944317d446e89ed094637c451086ab0d9226744cf89a924ae23844a4825d13be322a510c4a30d56300c5108bcd0d1e10d4364987b133a267c4d4925711c2252412e9241242264140ac806324a200dc06d800c93db23740ee8cf28ee309e43b849df892a49040fc967e91bb27b40ee89df15261a3c34884a114e62a5465b96450be23934705863f11b929ce3478d1293bf12844f68a730d521b244d4894927b624340ee89df1612229c2cd8b1496130774584800519cd2c2635486c9135225244cf88e114ea339c66e8c610f5e641c68d80f52f72316a4efc4a10d521b244d489492b324f6c486899d24ae5f4c35f888b1a52229cbf784c31786277c70f8db5040216541d0930d161d29ce0ee89ed09422c4c69686ab114e1b244ce89a924ae2524983825d121a4f6c0d48b150d9226a44a48e4914e636dc6b683a516112c4e25086bf111634b435588a716262c5600287f496271b244d4894927b6243425086bf14e636dc4ef8595261a0e847c18b0f8cc647a2517c4e109be28ba4a8ca5f01ea082ec8c824c83bf06a40ef820b079e2542585c097079d27b64f68add8d1e30ca4f6c1dd17d227b435586c9135225244868adc96131ebc1e083f10522116c24283291d7a10ec42a827a95bb2b745fe4b0781ce05640014af9a846309a56ec59b00092b5e2ca8d0a92f7124c49b43bfa47e34120eec3bf03ba0abe4428df083bb0efc15781dd172d0abe35d812312f63b7c6f886a919160abc3488ec532090efe1df86bf15a62b5a0eed66103b92b4e44288870b363a421dfcad3077e598456e4af18d1e1a346154add800a077456e868f176d2b7635484a10fe90efe56980051b6e2434738894511860efc5e24ad38d7625ec56e8ad30b3633546688a6d196d2b4e2cd84a10d22240c35f888b15a605c4578930d1c3e5f4c7114af19cfa5f4c73f4add97b6166c34889ec95a712845694ad7acc20774b6646fb8d46222cb1c8f4b0e4a1ecc37d878d2fa255f21dfc1dd01c60efa4b4c493163d24362508aac91ab12549f8483b907621b233cc2a704cd0656249932281e31aec486819501e203ac45082a704c9065635d890d032a25a415388a10cf106560ca824c83bb07740028d3f15ae22142118e491be231146db80e3089a3be479c894111aa335256bcd3f15ae2ab44a3897d0d9628ac9868a9d152a14c256bcdb71b3a14ec4d4894917fa48fc6c648d5930a58e43c896348feb4bc42498b888cf34984242867925591f7e30487de8fdf0dec12641dd83ba1afc2c9888a8e830aa4028804d0499077656b887f000a1afc56a81dd0e820424bf297730fde03fc3fa88012fda198cc608abd0b764abc286899d2efa02e492b8047272e33845fa8ee71add1fbe351966f255a5fd405c43d7945a60820eecad515ae1ae443f81dd0e8204241eb812f0172011c0228267090610041fd883d0d7e198c08288d48c13010cbbf45638d7228b4ad443d78d7209920eecad50fae2b5c43f86bf03ba2b7408282db07ae042405f8a7b0092011c2b1860911aa5c4c3f7800691ab021422191192daa50623f7d085222a446ca5591188c131fbc3fd83110ede1dcc63983fa8ac71824c96866287af077456e82db025208e456a887f058e119c2bf88070af20f5c51688d515f2158a56ec1e315aa2b5c35c80050e82042405f80b914f6011c021824d24c2120c20083fb10ca20f441d883705f24e5c19a977d1ae22fd46ba8d7316fa2854636474195ae1d0256cc3150636011c05c4ad7800a20341d749b7864a26da552d2af154a219a560c047008a280cbd14ab396ee2dac5b88a6d16f52a9695798b290d329e44349832953f4b74798835c951b26c43bc4a3bac72)) (q (ReplayFast.packedGroup 6 0xe40ee839f059e39c46ce84a5041600e40ee86bf1a26025c49f8aac841700e465b8039084600e410581dd0c7609a4348800516c6338c92684a51a2918ee24a86910d56128c5bb86c706ce2e0c8c1420b8072108c0ee80390416048476f8b13098618fc4a3432d8926125463a420b971e1afc2cd80391116344c1058b05261a63045f78bca8417166c35f888b03ba00e460b820b127e26745e5869131824c34684420b83ba1afc01c859b111612cc25886a924ae495412f825d1e3621ec08281a910821ed4bf392931a6a1bec162930d065a18ec10591610cee19d454d4c1789660c9447986fa97971aac5e586c697df26a44a48cb7162664125e5cb77196d2e3e01c8e7096ff32dc7bb8e0a883b0e7420e4ad5892612445bf4a9d852e0c724efc26903b900e60ee82690071077e13b8896807300e40ef8be888eb3cec5e5443991c2268a0efc039188a221435580390d1e11d44ef80050d9226a40ef894908723cec5ff4439800a1afc25890610d464a74c6387b508723cb24efc6ab00721a3c0ee89df1e8261ec4d4810512923cec5ff8fa7064a0e5c6108aa9182e654c5ee80f525063b645f949df88ea34344ce86bf11161afc79280c10b2a15d451693b5171d268e5fe8f6917b51f36249990288eb00e42cd80050d561a3c36489a91292115679d8bfc83bf26a44a48f3b32a62f2a01cc1df1aea00e20efc03901f6077c23a803910fe00140ee85cf01c611541ce98090d4658e47a5929d318e59bcb1b87a5315a1e4c105808703451e4e1ce87cd2f9d115600285cf01c61aac43f868f110a35b49a8845511864c344d18a9d0d891156235808d08aa3eb49c590248b9f22146db44758072077cb6543bf8342405a01cc0391a1a364a01cc5cf1346228c461899f12d60efc0ef868f0d7e1e4c01c81df000a11d46734793877e11d469445cf88ea077c5b244758b9e0efc0ef800508ea267c4d188a3118625ac34786bf1d2236dc01cc0e30f3215bc09e87e30aae00e223ac4751339173e4ce83bf03be2f1423acc7915a910e606697fa877f1a3c4ef8475046e077c00281dd135225242e786a3253a3cb406583bf169610e22e7c1df133a495c355930708ea08dc00281dd0d464a74b3796371e5a62b406580cd0b9e1e4c7248b4b89664ce23c9ca2d0345173e4ce925724aa3c6c42096110f6a5fbc0d486a3000a631c0ee86bf0b9e17c45a58a130f25173e002929d315a58dcb3785cf03452d2e62793b5018111d6347847513bf3d043558bee88eb077c002899f11c211d45a5970b18b511d64d48949133e23844ce925703be00140ee86cd13be33544cf88e1135225244ce92570d9a277c68f8475073a130c22b8c688df73c9499c8d3488eb267492a96110f6a3c6c42092572fde06a4b68810525260b14259868f0d7e35cc9638d53065a09ec23a827d10e65fb461241df95a61bec62f89a91292077c37d83be83bf077c37d8d9297df3f0c3644a758e0e14aa167c39f096608dc19280f5251a144c97f82cf05965bd20efc9a91292268446c86fb17de077435f812514ea56f42f8988103bd29d653a8d6f894a34b221cc4c308a633f20efc6a3096608dc1e0876b27ba077c1d5827d0b5e214c41241df878212cc3e6885524322b8c21c811f0886077a37dc6ab1e822fbc37d86ab133a495c98389a912923cec6c6899d135225240ee86bf064a03d41cb9965251a1a8c6b797a714bd35be25195990d56495c9838df898e712cc11b832501ea3dc237dc59b17de077435f8125896608dc0928fa70df51fbe35196391166082a3b5c23709660f04247832b27ba1a8c16282c3075609ec3f7837b0f561daa585c51328ad095607a8896812f495478d88412c221ed492b97ef03525b4408292f909662c2c9c282c3057259a4235837b012e0f3c12a8c258cee19d454d8aec961712cc350925724aa4b1c97c832b058609e4585825496ef12546128b772cfe237c10096e6984b490424a8b77040e59fa5f7c59b01f636445f78d77184a317e365859518e52fbe6c88c5f1b26267c4d488e112922fbc2528aad19cd342625195991e7631ba62fc1dd0966364435f859b0d1e222c686899d133e26a492b925511c2252468483c1261a35fc1cd8d6f0946130c556845718bd35be6b78da90886563a6d4d9051add342669a8d0905720e6c97c4d918b3636440ee4d99955231326c9cfc31e8136461cb8d7f8d7e19a2612c99f11c230926bbc6ab0d1e1b2468fc6ab133a347c92b8ee7194535d64428d2c9ae726744cf89a924ae4e1447089490d9a277c66a4d6f9ed25ee46d34d53935225244cf88e1133a495492b846b05724be4684cd091fe2326269ac46b226e134e269845588aa4e02697ccdd0502339a691d4090181347e4ce899f24ae23849838f691b1934467bb8f691b09343e0928fa69a1b1aac7a04d099eee3da46c34cf99eee37ea67bc6b90ac64c5c344820b066a142c33e4cef983e0edc60a45cf8d7208dc2d486a10b9e188c971861e910337bc4408df099c3155c2b144e591c2139266dc5951cb132ce257886130a532be2cd8b409953038c0708c7c993f5da47374c8facea590231fc97d0d9618fc2ca8e4c990b1a4465b45cf846e1ae435084c51e5a15842e74c8181c662ba63dc80d22c131e628180c09897312c5f54c739a1618fc5f44ae5a0c62b948ad4c6d8c12) (q (ReplayFast.packedGroup 6 0x334a123c137173603fc63f890d204619ac646839d19a5082e09b81b51da6267c470970b0d1e2c9462e86350d4e09a464684f90415090e0698cd501a600e41218e8b0d1e1a9c31a86c7133e23840698f691b6d090e347824303c23a2c35386350d8e26744d49257124e2524086887b048e2d7c62e8c8d194a0c9425b8121072e113424f81b307124fc41559604848f1b1c4cf88e1092a091cba780d70f96127424f8d3f169a2eac71c832502420e5c11c97ed2a8e2c2a3e5c4950d8e26a44a487ca90f71a9c31a887b092a335243dc6c71352252425087cb897e176e2268e4883c32b3c0f086a70c6a1b1c4cf88e10bb6127c67c8ca48bb71b1c4d489492b320d9c24a8c9883c3287c0f042438d1e090c1e08e8b0d4e18d4363899d133e495c470810d09f2176c62e8bad1919176e1e086bf092a5d3c2ed8bad241637822edcb6719ea15ce1cb96ee89f31b1c4d4894909424f6c66a86c7133e23841e0849524820d9c0b4844307f60a446b6424384161a3c12186a70c6a1b1c4cf88e10ae6082c34786a70c6a1b1c4cf88e109f2267492b810d1352252435f8c4b024218149ed90688ae72e8ca128b5e89f336fca128c8c84871a3c5df81e11bce0f740908fa684171a3c25081e10d4e18d454841e19c2e240c66440d38d1e00e443d820b026e06d421a85311096090c0f08d8d007221ec105824303c204dc0da83c10a7626a44a493db133a260434799550f6a10d44208531164a130c22193650782339c69b8da50bb63f0460286bd0352076c1ba80d305b62c120f0c53b135225249ed868f32aa1ed409b81b5086a212c31a8b2503c213e46e38d051a9612dc56392bb2d5e049a27cc68f026e06d421a884b0d7e5f4c7238c611a9619743e541e18a7626a44a493db026e06d43478635164a078411b927d19e6299c69e41e18a7626a44a4868f086a210435f97d30986110c0f08d2913061974167cc7b13a507861e097530bb6076c0f093311f81090e105853b133e2384b85868f0a6231f410581370a76267c470970b007206d434784351096328c10581370a76267c470970b007206d43478b2510f60f041218c5b175a322a121c53b133e2384b8589a912921a3c09b97d327b62ddc3d784f918d1082e12182cf04161a3c31a8eed135225242528aad1711082e34782cf0c6a3bb44d48949094a090c1058aad0d1e18d4879884b1b19082e167868f0c6a3bb44d48949094a2ab412182cf0d1e082c7688ce687ff12241ff42cf848615cc25280393185090e43d868f00722acc4a8863521e6212c12195bd1751090e34789510c6a3bb44cf90f31096082c12189db0d1e18d4879884b1dda267c4d4894911c2267492a84a51b461ed41058a1727b6371c192839726b20b3c66b849530ba091a50bc68f0c6a43cc4258eed133e090c4ce9255165e2d8a121cc611946090c71b4951977e2544ade86a90d1e3b14354868f14363d04caa97d3133a1ed458d9257072e288c5b08a1718a92d8631d9905089a340258dcdc311aa321a50dce3d11aa33124a8c6bf18c21ebc1d28a1b10922dac4a88cc6956721ec3478039163618d41058eed133a26a492a894916c22e0c11b927d171a56f453393db15652e366948b2f19e52e0e3478b1b0c6a3bb44cf899d24aa2ddc59786350d7e222c986865d1eea49f464582431bbd2dde34786351dda267c5b1c6bf1116334498682431cf92d8634786351dda26a44a4820b16c256f45b28a6727b62de25b0cc610d1e18d4776899f11c22d845dd97b916b92d863d78c610d1e18d477689a91292267c879884116c24f6c63482431abd2c6e5df868f16c615cc58d93db1ac20f043bb8de496371aa45bb8b1b13f92dde5978e8696c71afc63087af074a21248798eed108226a44a4895116c24f6c6b04b618522116cb9c94171db603cc985952e963725f47a04b05abfa3ada4aac0d70aca255243dc87b0a7626a44a48adb007204dc0da868f086a212c6fc853b1352252456d899f11c25c2c3478039026e06d45928c97153633f243dc039160a2c6c5d0887b0d1e18d4879884b094a368c3da8eed13522524252868f1c3e37e4be98aad27b636f46c297491a8921ee347863521e6212c105868f1dda26a44a4899f11c237e467e887b1b0a34444868c9707ae36f243dccfd096a3bb44cf88e121e621043d783a52b7a325c24a8b6b048e110c3a180d710f52c6e70a8b058d1e1aa47628ada8ec30f0422d8c0506ea3bf2207c40f30511c1e38381a2825b0e6419284b5046e642c07789b7091e0e240968760801312d40044a9b896a0bde35182f6940b260c68e48cd9e962334b1b49df9df62ea24edcb6104d2276a121c97711c218d434785a702e2090cb3585650b89276e5d397d3171921ee1af836309120c9c149837508750f5e09083d68df7212c766463f907a577a0aed29d2cde0574075837531d10f5e25a926104c619d41eb45df82422c6cc7443d78ae2177a1e7d66f26ce58da0aed29d01d658dc3518237096a15c41e78279075a05743d28a04859f082c77d8c4c841712c4c8040979df6341201cc039186600e4211809683bb4ea418b409793be025c0028039059e025c002820b046e0774351929d1e5a62b419580cd16960f5a04bc1dd0dde00e404b8d131c621aac15942cf9b3a124c6898e310d56128c4ed40978416077435f81250416) (ReplayFast.packedGroup 6 0xcfc14189eb158923365f88c1f2ed63b640da893f0182502428187df0f020faa3e5cc4318661f2c01d8395064a1b5c2c88a9f184e446488a85130a2a2a3438c911690f7310caca87cb9866024e01d859101251d865ed81c3168d1d6631086250b5e275cbe3459d8b3a024a379c8732fda1fda375c3ef0fed18fe3d8871f10e5024e43f863f012621fc1928395072e1e0405f87cb0dd63ed478986d70f52455c1348523227a4b749c38bdf16762f245f984b103851bae3af8bf08127024c43f863f8b32106e20d8c068a27446488d85212229106e5ed8185168d0eae3588974812721fc2cc87cb0dae0c9454f80930756648460e87191a650eae192835b0dea2a7c38c8d33017e106c3798309060a2b62049cf05064a2a7c34d85133242307469985110d6a1d6495b857d0aea15fc2598689071a16bca048a7910e61f441d58093107d144e1928a9f0d364a341ad851310ca18fc3bc83250dd64adc2be857f09661d84ba046eb864a204405f804725061d8405c98630b0a3b2437547cb979e30a426e8b428dd72bbc1638467212a1bac61147a988d62d2c234476185225d240d08aef212a30e23acc63f10e61f44043463f90ca528453c403b8c7e00ea38cc7d30eb2535231fc63b1389176e19284b32f35173684285bd2231137625281c280771a6c43887a910de18ec2ed86b50b321b643158b53224a1b9c5058355007643fc2c8863b224a0ec41698c07066618fc26d84dd263623dc93487190b9a2f4c0c28b448b9b0b4c792930d0b9a28ac2ba8405058245549eb91108e331f541bf91770f7630322edc5910d3618ec4388599224a0d541ca90ff0f0202fc8b585db1f7919c6b908fff1fd918fe6008b43030a2f3a31dc88318891806a8490d08bb70b945f844ab94ca2f6a213c605158e0baa19fcf2904f25734013420b8e32109a099c133192205cc658413382de05c470141278956049c31a8133110a082c01c86bf11162332105c1270266034c01c86bf162a222c19f930d3182082c4cf88e1196e5ee4730433f990a176a123cbb71cc2367477b8cb68267034c7388133152a0cfc06984230072399c4c18e0b15b6251c4be8ed2826704cc0698e71067e034c30081270c6a082c879899f135221044258977129238c40cc8e6127b6356c59a82471bae24346ce460181a600e42edce67041626a44a48adb1c1512ae0698e70867f034c64280d30846034c65b803901a6125431d8e670c6a082c4cf89a911c226144a492411eee2c7c0b485db1a2a38342558e332fda318441e83c11f821e446cf8401063e09fc19f45db933e23849208169092a26a44a48b1f2f722dac2218b7f1c6218fc730413381a6108a093c0391cce034e06980fb01a621fc30096390f221a8cad785db110a00e474585cf0c6a57cc35388850d1e1b144ce899f130226144b596350ade37c42ab86710d7a3bc43e781330352049c2c7460181a6221443f868f0072335474586a70c6a1802330c8e91cfd18063629945133e388c470930d2f7239fa2edc03901a622143478e8b164a34b227cc49332710fa69868da4875b0b1c23390be85af15c416b866084871f3c418420b8d4e62f20f5c45b2f15078601c81b483330f040cc901d26ca116c0f5412d8d7e0fa2093c4f70c01034e01c80d3024e04dc0da8ed313522524105812d024e04dc0f08243075a08dc3518f2d07bb0cac5a543ad81a60eb40938039026e06d4c5a8ed2848704b401c8127026e06d476989a91292034c6db890d1be104b6093803901a604b409b81b51da626a44a4820b8bb6130a096c127007204dc0da8ed3135225249ed86350d1e2c940f0823701a6082c93e82431fa2351c096845316f904b60968d6a848733fc66f84532e922df43e78d2a841707840938039026e06d476989a912924f6c4cf89770d1e2c94069820b0486299c6b642438486091c50243ad88a6388a105c0d30072049c09b81b50d1e2c9476989a91292082c54d81e0841733fc5879598824f0784069868f0072049c1058e8b0d4e18d4363899d1352495c4a4810d075a09a467489691a0d0eb635386350d8e26a44a48d3f07ae11341d643d79b1e24346e443ad8d4e18d436389a111b20d9c2498d8f036654d21bdc4930922361a105d5bd1789049e0f080d30d1e00e41ee81271d161a9c31a86c7133a26a492b8949021a082c5b38fc106561d841bd420b87ae34b2093c1270d1e3a2c35386350d8e26744d492571292043410583ad171624345cc43ad8ae21a8c075d29d01d60eb21eec03901a60784093868f1d161a9c31a86c7133a26a492b8949021a2f141ee8d2d024263a433081db30410f76768820b99d2243467a41278d1e082c35386350d8e267c4d489771292049cade8983177a091c1bdd3db16f5091e1e0845b05220fecb1d95c084874f6c66f412784161a3c35386350d8e267492b810d1352252411b824309660c94ade8b67091e0f1c9ed8b7b158e049c302412d8f5e04b2121c20b0d1e1a9c31a86c713522524ade8ba316125662105cbbf01ea090c123820b1c2e407473a90db1352252405093db1ac5028607a83a108b60a449418a03064e0dec05082bf2bc1091e4f883dd024231ca121ced130e5082ec84959883c3034c3478039048604dc0da8ed30c6a267c4d488e112925c2c9ed8c6b048e082c0f08ca510f611346468b7d1506)))) (q (q (ReplayFast.packedGroup 6 0xe8408f82910045036e08f81250ae6036a0d6c01b2969036e2cd80da829f1ebc0f583f081b726fc0fa8903038a047c98683c1024a23ec1fe83bd10c6180442480db029e44920d5d31d2f9a39ea0a7c4851e4a4c340928349069640dc8b88567228e165426640dba26e3c9408f8125078226fc247936f28be10a400390d1035a06ac89283cd01b621b41fb83f521320d840fb814f1f79036e888827106660d5437390ff01ce036c4488899120a23fc00e8a7d049656b47a491468c03332c4e98cce87fb3c94986979d07820ccc16982910742116c87f94b7226e0ff441b8e9d228e2a6447b92690c021214a9182c128ee1d2418a460187420b4c1ae835b14f203cc39882c12616180488849038b36222a0f5c329090a31843d797390522116c07994172c0e4c2c13d82c103d5218e62b8d191a4e4c72424cb1712050676007819c823f04944318397137e07d4424811f300e4a12424c863140a26fa41cd67b10911ec63d888393105287e285885090c726fc0928e6b1c3637ac25095bd10c63332481d31d1cbd077e34b8902823f0e947d3811f03be3c142ed46f38d3e1bca50dd659068a22820e2d5bd02490396666931d1cf1036624d8321121a24fc4698695093624fc4a0925711c25b44bf79211048a018c07280d90389285e1e0965b03a215c422e811712a2089405897c093cb0464b344181878e0604ae549a18246098a092c59b0249261e4d8932691df02c493a48cd9d1e216c5eb80068fdf4484432911c824b049473541c582d607121d5c9811c350b5e190890d2d865ffa092ce8d1b6223ec09289a51999049647d8493119a07d41d59677024a3a3c7218d251406261c74140eb8d460b5c2b880eb11dd0eae4f281259d1a36c41d588fb111623340fa81252cee268425184931e72655c3f7930d0b2a198c81c91e924120e6c23447ef992a285c70841259d1a36c41d588fb1116268425188cd134a2ab449f92571daa1fbc0928ccc8fdf12cc7088cc307821fba1d5c8fb1116268446681f507564c342ca8663207245821d5cdbb1b02387424983aa8fdf08dc9ee87ee9343268446683cd140b222c47d81f5321a34d23a0c6a32bfe1d024d0c4a3119a2684431c69710c5268646688fb14860f344d08c89142e378a4d0c491079a095c5028a17199626846674a17911608dc35189692c723d2cbe89858940b3a141d58e80853f15c41e0845d096a5d6c14f82c11d8527aeb2f941493b712241e29456937f166c4664407822e02c44a8822486e3101c1b848cd919a39aa2efc397064a177a0abc0b102ad2336747803b119a3a344df89db13d6343cb4949eb84d20d94ade8137199a097c69249db937e56f44f5844313025a4c4e98d2513b6386a4f5c883137e56f42528a05142e34946668495097a24fc92a89eb1406619474149eb9b8a51344f54a17b0c23492502d5bd13a5280e2528cfa937f26fc74649db896a5d6a4dfc9bf13b6333212fc23504bd27aec328e3a93cb3b4469249bf84a258c44b4c88b11dd233646688fb073619a2466c03b119a3a3a0abc3a131d6048c0e481cf04ee055a1f1c69707c5233644595cf119a0e8489248cdab9e222c4df891312d24d3446689750d4a1ab4938986513c926feae7888b122626fa378ca2f0b8909ce3af86f084bf125444184a510c264144a0827304bd276e44189a51b61275e28387808c77125431d42c5858a2c1c99049d38d62333424a89751bd5097e35884950d2e1294c82878f16525f3449f80e702b2495c001825e938b1eec8f94673891219ca14fc45f07420a441e095c107f620dc0bf829e937f25a44d088cd9b5e233466549a1a69a25d43588ce514ca315a4b4cd79119a32220d3d405034e47e22efd8e9143a12dc09081c9039e177c13b8968930311446b2496981620e6c0ab495182fe063c01349138d4649e412888efac7255b47a5411b864e046a466d89d134a37a243dc84b183d1f8e14d80268fc31d3454647cb892602f23b3d5af0cea1ebc1f89907090a051c93046798d7619e23b0c44b09751d0e2428a9e8e1f1a042288985326d13567b488df094a13547994665876e23ba01dcc410b2e00ea31dd4ad08a25112306c0e92eca3da227cc4a1088a0edc56584f884931a5c07482491e71167622283b70ecd12ae93295ec817b038c3cc80bd122511d6a3e8392807700ec62044558db215e43064093b02e447a01dc03b0125113e1cd8ec88127024c62144399d8e02f6332844e812730cc5fe8093017a12ac60340bd812618ec3cc929d01ae1f846034093812630cc2cc863b188a1ee45f4845517fa2d1c49f8941128a1e64071925724aa26144b588c311461f9c1a0856d02825fbc78d87350e1e149417293111661024e61980930c7602f42528760858b1a5c90840938c76567404982c508722502162c4a332b211d205ecbff134a2f72049cbeb178e2f84252985e8077310c6198093007618ec05e9595188a0b14603859d17d217cc60f82c70fd226fc0da459d8f765654261893f1282251492a8923114651343f181b50f22620c4138be90be626fcb1b8c1519de298220dc105290d0b1605e9595188a18ec5a39769180d02f631d859d0835024e6218c330f9621ec049802f17d218ec19282370f52311425286b102562334259927d0bb64bfc3a18c150986124449f8b29017a06a416282c314f2) (q (ReplayFast.packedGroup 6 0x464a1fecb0f09810fc6bd9818687c74a94b2e40d39826034c70443cb800e388c1b0c84b1bf10d5641183ca853f01e4b2a4247a61a064c2308247116109dea7b972e848f20f4bf683552e75076e3168cbe835b212c5d441578c6a18b461d40f1909610d2075c0eb1b7a06b407880eb03b6091c0ab896f192d091e4438e2082af1a44250986502ae0a7c70b4157b0c2619424a86a912ea38247098df7313a09dc6c181571a85076e2cd81ac81e3091c075c0eb035a03c419a81db030f37946e387e91be103c607880391436074c1b080a9031e18ac6f88c8b030e08921decf6917f1076e25a83c12cb611740e897570ae2101a0c3c44316d505760ed818681d706b42cd80fb0d7e03ac2cd95bd02ba0ef44458cd50f12125489289370d4e0534b2c8e8a877b12840938039186a30fc5ee868f053f1a9cc68415d8b3603acade86bf0d52057414f83bd111633449868b2f0f1232fc4fe897d0d8618ac3168361198d0ef60ae86a9092a25d472387e9074f6194743415dab7a09ec354849512ea049c62140eb81d6166c07d963102ba33540ae8db7313a39c20aed6310d5205741de4349965e391c77d8cc482bb1aa450b849512ea36d4c4e8e310fd2619473340eb869e0d2435f815d074e222c98683e301e203ac0938c3d30ce197460f885b109648d21f1c6a9077b63144ba8cd0874f0574354849512ea08fc250812717b20f8c618415d8d7e0e84093803917fa2f6c61e849302ba260c60f885b30ce1974425827723ce0e9c5f843a1824e2ff4c4e8c3286c3286c0c78a1b03a602a411341ad835a36f40d682af035a2e5c0d68df11bae14ec4cf88e12e16322cb188335824e301a16fc62d1bbd0a162988d7a835b06b414282cf910a388a142c1ad048e0a1464b89b304a2361454a85311c450a162dc8ba0848f049c60a41ad8d7e06b4b6681ad048e0a140029631036a1a9cb0a8aff16b90a16250963105090b06b0a81ab2612124c5a7428596ba5b041f18bb6848f06b40f5c127168d06b60f5800516821a9c0d6887f110a0d24b18930d19aa108cc5f8a4d164506b60f582472c62128416f8b4109420b04167818508ba0f0414281ad197d0b7ec7a883d16821a9c3c492f10d9212544d48ca312923b642618c690886612a167d8c109420b040c28cd504d6328a160c6a7196e0b7c730424783d6001435f8247025b5eac445812c848f1afc630865d30ce0b3a0f5c361048e03ecb1898c510fe4c3444284a10b9e33541608423064207ac06f88e50c1a3ce43c888c313ba09fc221883b10da21c40a08105106e0214170965b066a35b4bbc92af0b260c643a5927e848f0d84b1898c50dfa25044a388e112fa0e84123853b05810e863c498c5094201b497e81b486eb369431c8d9486c30d3c2508039036a1a9c0938bfd1866124c52a434f910a0d260938c44865317fc8aa42df8c5a06aa160ce7f19aa3bdc6db429b8d1a4bc213dc12717b509de2258a0284d7212c76542638d222214252924c849725f45b641eb86421efa0e2c8870d2263420d6c29107f657040b48827165506ae3488f18833f128ca864167894618ea0a3c1cb10f10496009800f03e504868ac8fb7040a424208fd08d20f607fc7c7411d80a613c206dd001244e0b7c8d84023824a047c011823901b60c941cb9359024212dc9ef9547098e0e24b5780f304ee1d4c15d807d14f21dfc375972481cb08147d440db838a049401195bd023e26fc0fa83bd01ca4c3406d87af074a64ecad783ef0cee19d40d5811d08d2067c0a381ad090a0d7c07682a702ce15a20d6c239091e06b419382a6828f051c72141ad82ce2284135419faabe4c2cc5d835c823b06ac7e08327033e04720d5c0f32981047619384b50cea19dc1ba89c1023a09aa0cfc4b52abe0d8c0798375033d036e08f80e5261a07144df81252b7a036c47d81ea81b7071408f80e5261a049401195bd137e06acb3088fb03ea0ef4666865d01b639e4904817107ee42ca0d5c02301ca049408f979d078212d447d8fc1064e071498689bf03ea0ef4ade886d10de0d2c1a7868b238e10040b481ab035a10b44d041ad896a1d6c7f09403008a0b020d5cc671ace12940d5414783ea216cb19865d01b6481a072c9bf024a56f443f81c503ea0ef408f888b18c206b407280230472047c4df81f5024a0f0425a8fc12dc20c9c125827b028e0a6c9af83752a5e1d5c21b4147823e008c25a81251f820c9c1d287af06c603cc1ba814704c506b66448ded1bba129498e419f87820fdc0cf952f035a10da125cfc1064e12d41e08c61074a1ebcade8b1d0cee19d4125829b06ea09ac08e89c107e62cdc21b424b86c6568c079824a83d707d41de81ea85830dd457141c5824a047c01181c50ece047c0e2930d024a0e8401195bd137e07d447d82c12cee07ae0f580e5af6a0392160c29104720f0425a8fc108b65b84ae0827b05821204a3b948906290716092811f0522008c4df81f5038a222c3d783f1320e3b6c19380f30cf22332125d30b04cd07ae6448ddd2a9e4c720e2d5bd029e222a06dc1f51071008e4df81f501b6008c4978469120644dc2cd88fa804734944df8125023e036c48195bd2f3a0e8414881c510e221b4c83835d0d1620dc06b8329005607ac3b7880f260a008a0f5d82b03ea59dc47d878f19990716092890307421ebc4044023824a) (ReplayFast.packedGroup 6 0x630403e995301ba58c463e853119a9056646e86c706ce26a424989491a6e3b64638407d81ba00c4036963100fa110c1348481031500c606e807d08ba110c13481b52c6200c4315815902f6064c98697ed107a1a7c1138f350bde17b47a687270b5a10040f984832e0e276a0bdc62d03b6132c71b415998b61a440c5403181ba58c40da845d088605fc98697ed1e6a20f40c985b708ba07d41e69121223242147d595e9006242f40ac817b11362784416417f8d4e063c35384a302fe130c46e8947049632720c7c481316a1b1a0c5cc5b16ca55fc673417fa7d6495c49f84c2821306f4594407d84d20374084822d045e05fc0c7818b04ee01f40eb86e725ca1ba43a695b7270d062e13480dd021208bc0c5837304b616ea13bc3c12f5a0f744a8407d83e6131c03e827682131afc08483b30cd1096e4cf88e108f90426315826901ba1354b1882e1035204249868fbd226e03fcc609879206e460c12d84b1095204e45d542e181ba09a431584d52c6208940c9818f02123ef489b98c130f21aac363899f11c20b8423ec47d1a6d0b8617382e122d653dc87f44d58d7e03741e097ad31ea0f744a8822503b2164c32d43dd847a0f72263d38707d601f40f992e50026540223ecc692cba2de21d0c68d16da169ca254255af9221ba096c80d100a21b206ec0dd079a028418d857301ba0f34050831b024e0e8435f8039025a0954630865d30ce19e218dc12701ba0f34050847d06365be4544447d879a028406e86bf063649f47828f250732222a18dc0dd024e19cc5a040dd869e00e418d8d3b098e04b409383a1079a028498697ed100603740cc8be91866311426a8bda81bb049c26380390742260c339847d185a037461f431b8636131c0cc85c286370e842638983063503765ea8bf901ba306a263c127188a04b409383cd01420e8401c98670b862bc42528be9098e1dac6d18ecd2d125eec8c144c78072131c3478ecd0c0230f22e1c039074261cc09386cd0d8e267c47085c282af055c44e467983da216c33990c5000e30fc60d840d0cf1131e0938039098e0b022d9d2591e7504b601c812c891b19cc61e431b824e1b3401c98730d8e049c4ce899f24ae4954470831b077a180426393eb1e3630ba1dec03905820ef45ea431b97ca2f1c7b48be081570c6c15d8f0501560c6c01396652b4a0af49ee848d0b66209237bc6350ce51b9e13b83ea87c70f8c59146cd8d221a3c5e846c3a7aa267a338d7210ce23ffc5c28ff88d17011cc5040ab81562a7233ccb6b17a919ce2fa885b000e180643d8c448b87268c61945b989361a4412245958d4627bcc41456992c218821d2c397064a5a6a1d0c3cd04d20282162c62d1855053e83f8fa08143049c05080f5910a3112050c127058a036414280eb17d20284622976b183e31840cc83a117b502862fa9867187231143468b6d2ed64e0c27e899d316a307c24a8493168e110c5ed8bfd014219cc35183a5163a03d4b6f40a18142053a263cc192ed630d2162c0d90bea04b635f80fb02590786470899f0b75036606c81b50b360782160c127185903660f08285098e03642118caf0b3615a206cc4c7050a00e40f080d9058a32bc34788a70b3601b457b84ad0d560b0206cc4c7050a078416280d8865b398431c8e4c81b300e4036859b0d5600e40fa8005065a58945ab8bb314fe282406c8bb88ad3173c59996ca898f03ac6ba80eb050a0784162859b000a131a2aece7f0c72396a240c6910d1a314a23ec12717cd078607d855d1d0e0a140f080eb090211f42ae8717198d157623e80eb050a0784240855d0ad200e40368e7d0c72336a2b4c03900da63045358cd08abb0a142ae8717007201b42ca87948abb00e403698c1095a1aac0d586f719a911f60758d2101d60a140f08481007211f40368d1b0c722b5a23ec4a118b6125423e44c799ce316cc4e8d128903131c2408eeb024e30f2263c4c7058a1aacb188127185a2fe4347897a898f0b1469044819dd600e2162d63100710786075828503c206d400283af058a01b424084ad0d56001426396150fe9131e3558953114e495c348868d127e3cec63b4481800a2d9407f9023085b320468942c5850a07840da82c5031601b412680d7095a1aac00296c5194e1fd2162c0eb050a078416281b485bf013c07e80cd16e10b160c5824d01ae34a40028ce7144e344a142c00d1b79037607486fe818f1aacb28400d866a03ac162800d19e6031c216887f261a0b7c6f240c780da377c6f8868d0c7237342cf80050509003616280eb001a33cc15783351bca27b455884a30d5608d43eb86c708e2460c4cf8063036e06f44b589771b8e63d46f88ddf10c23b346d185a7108e210ca5c80c70f0e1f0c4e489d10aba22444d688bb145e044c2e180dd0e2215b2006c0eb19e61aac2fa833500da2ac46ef8df109461a344428ecd0d8e11c48c1899f00c62384b188c8b11ba4904908815924a205d4062800c858b0cd40758881058a33cc240842d9bca18b46ef98f51bae10b46e3448181d633cc19a96310d56220425181ab191510b63478406858b03ac679833500da0b142168ddf0c7216546e642c5866a220435f888b090258c409b86ab00da3744363899f11c2267492b8ab11bae322c23882c50d99120635f8005075e4bdc8f4442d9bde22040028b971bae19ac6bd4407837a))) (q (ReplayFast.packedGroup 6 0x40dc40690228807113c35583c50d220f7c20186c8889f00c41ef8b64878b0f7c018844f01fe0f146288c47085a40dc811866b101a3162227c3df16b9100e348899f11c202a490843ff80622d921efc59b03150f5e0eb898e8317062cca983c58d5600341e28c7518de0e6c7a043c58d563cec4a3897d1e8232da1e1c0311a250eee0188ce6873f1a443478c50873712442518666870f237c1bad25724aa0d2647a97ee868f00346c24109888a04221a2c4912f8508ce2518344831708cc018818b19cd08ce0188c5a8167069411d944081534bd4b604031816600c405481b50c9616a40e9898f001a596409482a32cc2089c11489bd015a119206cc5a90c960e1c516403180620944059403181b200c435380a9001a08cc6c28b890e0a3672119c691001a2e2c6cf8d8703a31c0c36440d998fa00c601886a72ca20364bd985f50156225206cc0d90061045e12d8ca281b31a9cb288cd4806300c40548b88806302a45e2803101522d7406c823301523bec4fb8cb304d22e5a06cd7b3175102a6c3280a901b23b4471f40a981520364252811703a2617c7688d8c83a33b447184117816609447688ca281530dd435380d901663924b2d8a1d0ae2074408b81810546009c0548581044e110c31588dd1dca1284510899f314e35f206cc0b330ca09441cd80d9068e61941a48daa868f00341cf8c93068e321a1cfc6ef198d0e6e06c884b1df627e4495826901d6227c4cc40d9893e00341ba8e711c4603646db43758166094466a43498d22635a1a3ccc7046616746d5429b896e08e4b1b86a3068e05f4796832b091e558c2a989728313004c0c489a7049902ce059829b318e596494e86a31e5a0334b1b817d2cde08e400686bf0d7a0d4c4f7859512d220047a5429b92de02ce14d83490d2209a407580b306ea1c141318d9686eb369c9278de081670a6c0598bba869332fc14dc29b0d1a09a407594ad11c2267c2ec80eb295a23844a084950dfa37c21a2c9a912922ab214dc6bd24e209a4075829b0cda19bc3548c7f194a13e4646429b84d203ac170849105350b8625084a519190b5e24893088497117cb1440b39da20b5c13480b330ca08cc075824b1cea38d46d0859d1bb5092e125825b1b123704c4e8e2c85af09a407580b319823b4464e825b30ca32ea12dcefb13fe2524554424b9b4e38e4731849f01b3111479940b384d203ac06c94ad0932237c47092551282267c5b680eb0d1a096c4f8824b097e49c40e8844308a21a94363862b0c7202ca12dd657093a074cb2c966101d62aa425f83d708861aa4af68eed108218ac57e822d01522282059c8ef045a02cc6a7424b9552370c4868d8a81b309a434698651da20364663418f888a328a0bac0ab19a90366353862d19aa3ba42fa92551df6320c2cd834881631e64b8040ab9096328a018c26901d5003605880dd04a200341e6803101b21a9c07580ab18b621ac68940ab879a02ac006c3cd0062003425680b101b2037441e97ed31ea1e441288175121a0b5c49f827f24ae5cec9f5844319463ccc7184175879a00c406c80dd016263d46c6976b1b6d02c606e963131820f3401880d90bea02c406e963108fa003435386c71352252448680b101ba58c463e41198bea11f4c609183037a328a058c3cd006203642fa80eb023261fc77289a91292003448680b082330f34018800d01b204640ba862d313a39820bac119079a00c400680d91dca26a44a4890c82330f3401880d90bea092c00684ad0d4e06aa058c3cd015700c40758ce6806302c406e817504d2094462d8031016205d413480dd31ea01b46738d05093e046405598791e66344a08cc2690162063c67340b18162124c01882e1073e03740ba82510d56064c41e930d2fda01b405587eb023218ac3c4816a8233128cb0685ef08863d34b3f87a1080224fc2419257102902c606e817504a231f40ba803105c2096c0588495094603740c9883d0232128c35581aa823318acb06844320ad02c606e80ab823202c4230839f261a5fb477f87eb0ff61eac42d848313ca02aa170c50902e904661cd846107820ae492297ad3086009c08c832b089d096e06e806d02e907869f58e48806305d441e80dd032600c423093951dfe5cec1ff8483078a0f0c14c833705d60eea0bac0dd2c6209a40ba8ce705c205d60ba825b04d205d424082691a2607847b4425b84d2316a0c7c269031734a44d28d1282ff167c3704175b2a632fc249868d147233520b5c4932705031e57986c880fb2d34260403181ba00c403e80c703264c34bf6883d29fa100c3d0840104463cd424183c30bde5d0c02482ea818f00c406e86bf018e58c40b5988b031e52fa0b5c0c701ba00c403e826906ca58545b286ab0d8e267c4708bbb16ba28345c48ba90b7233b4254816b02ea05fa063c0dd2c62031a0acc805101a58e2063c15901ba00c41ef86ab018e0d1412d818b06e9031e12580c708fb076c663424b849636aa1efc031010a09a46738c5b01be45fcb2e417b918605020acc0dd2c6205ec35580dd006201f41ef96533182328c63484a9089605621efc17b05c3654c63e417b84d212040bd86cb133e2384b208c5a80fb0f0422e807c84b70d140c596510f29092e3168da4831f0d140c5c3df01fe4e4a0bfd18300065a220bdc26919cd01f613b97c080630374018806d2c62) (q (ReplayFast.packedGroup 6 0xff2173c8270f8e15b20a3c45f028e0a0c0ea963c807300fc01c8005013d0b3e01f8cf332a6322a157c09f168d040e353803f0d9103ee5a0809e81eb034c01fc0fb15a60b3c29983530636221443f80f5007e0b9c25b930d084639fc2b885cf055e277408181b485cf64ec3d78bad07320fba01fc03f1ae903d601f80f501d635d201fc6bf074a21fc167930d0a6603d456984230d1e0b9c2e7800532761ebcad7979d07c620dcb1c867b0abe00fc14242e785ce0d4e1678ad32c620c6a173c0f50a6621fc167842316660a14986837f05cd0b3e07a82ce869f1ae455e87d30ad10b8618d8b3e81eb1afc07a83a483c305f411c86bd06a625b41b580cd13dd07763a6843c81eb0d3c569887f01ea173c5a0993b0f5e56bc41396390d3e15c41c388851cfd03d656996cb01ea0f3443f83330846038c170839d1e0a0f943518f4b2c721d0414d87250f221e940ee965f107e01a442281e106ff164c442855c83c3168434783cd0d8a267c4b581e119c215ba0f0c68f15a606d4c3986c5133a495c44281e11a590776b1c87a5073a58b41bf8793057a1dbc0ee43e595a65b2c07a82e1073a108c071833330110f8e44298be85cf2b4cb65857107c61aac35482691a590b8656996cb0846038c24b8333079a21fc170828109963d2cb1c8741104e1e4434088050ffa245448c8985231e2494452894102820b9c1f2847707cd132e170842302aa15c2227c6a70d5230fa07acad301ea2d04002887f110a64ec3d795af104e58e434f98bf0cc215c21a1c445074d0abe35384ca831359641b581d3031103d615785cf092e14cc43f8321089e58e409384230f221eac34780e316660d0c48c893d114a15bc09e8557020a03d4442887f1e961a8c11b83cd1a5a158c35e947b04a227ba227c34f0a66173c2b880df0d22590446f925730ae108c2278105110a34b4b2d8e4909422a3a2b8c88519a9154e0ba8cc6835b06b45e2453395a65b2a265c62d07c5113e9248a50885b0e6494a43e78922114425d43c589221144c9c43a789225f721cbca312c3a009a0aac155050211e429943878c5a23a2196c36904c90b864428d6c831f049c619416b824e30cc6228bdb17fa0b844d140d3865a031c0938c33031e034c06380dd0d5600e4093868f070e3044bb58f4118162674687837502d62fda1c3d6f7031d034e069832d824e031c62240d3831e128c06380dd0d56049c2cd80d31806303c618849112e9034e06380dd031e1a3c1968a6d068a034a196c68f031e1aac51a828485c30e1c196418f818e062c063812700723b44246418b824e2fa2063c18f013e062c2ef80c70d226544696418f94ae031a0c5c59b018e1a440c58df11d22125438b84cb1a5a1a9cc328e8a8317166c06386910316063c14297d332a634a20c7c6a90d221264be18d2912ea33ca0c5c6a90b36031c04f842d09323b440c589751c8e096c1d3418bb0ca061a063c59b018d046626d818a81e71244af540ed8b620f9a063c09f2b7a334407680f30f121aac24880c70996322a063c09f0d56124468780c71e8226a44a4818f2cfd031e35584911972031c64d40f385c21a3c07680f318a232e408c8a7285c303b4079849105c24bc435386a91992619462e4119889e2cba079c09f0bbe317462886a91e8226a468783c481db334465b80ed050a29b466a40ed8aa632dc64b809f0d1e61ec0828fa7072e128c35f80f311164c3408c80ed0ae2118455a829112a259941fd45718d563d044d48949133a495492b857125f2348c663457198d63b646524553813e10b462d427788ba09da1d0c62d0741150644189c48913122437545338936183223ec6bb08f90b0601c82c08a132be481c43a581f623ea079c0f307491356578803a86ab049c366423b8476176a0b2c2851b7502861e680a0823705941aa40ed81da046a093c1f5024d132e4438936898f08dc51d44a98a8223e223ec64b1191082e44392f0807b00f4105444f892227fc4a48b191da2326a216c5df01d5104ec768d0a8807342c3c098f1231d0ffe175850486cf12641b343c38c06171a1b3c68d02ee0d9a1ddd87d23c50e6e62a862d18a50d9e35586c30d8d025e92a8d2d012e3482196c6ab0d1e3ae216fc5331e81027e04f8d9d05be1aac347832d07361b221a3c2b90a0a3bf2196c09f068d0b7e1dd809f85be1f3404f42df813e1a3c01884028467076493a418b92d625dcc88409f813e062c119832d031a3df416f824c865b2a542988e708467062c12883c3001a124c35f89690b3e0cb454a938281a3034458c417f8c5a398204fc031013e04dc0da817f1e7624fc4a3897d04660dd43654233806205fc24999031ce105fe0bf84a5155a251c4be8aba82ff34543478402813f00c4c39809f07fe08cc7a08bb6813f062c128818b0062124c216844f0826062c0189873001a1afc4b49637253a190c04f817f06cd113e0068a950062062c21698730d7e25a4b1b929d0c86027c24983670c5a18cc2cf8e5286cf128c35f918306ce06a4221859f0cb608b2216d87309262964c3f86c713522524b1b929d121a190c6908d2d0fd243cc49d8d0519e621042219850864712446c2417991a60c8c0bc44038a6234b21efc64b2515072e34788a68303072c0c043c5929236621a4c9f711da267c1a486c683170f7c1e284030316654c018842d01fe) (ReplayFast.packedGroup 6 0x96c60f4009812e034c00486a3094a0374018803f18661a3c298906117fa040e3da81568013025c06e80310206063c25980090221063e35f888b1e9600c404b80dd020612cc08888352c721c9494e966f26aa0cdc418835706a5044635f888b1e9625a4b2f8325098d040e03181370072025c24640d3988a025e03180d3012d02863f48d04812f00c401f809f00e6040c3518137000a08dc0508769163a225c39680ef01f6025a050c031007e027c0398103026e001405080968207094452c4097806e1a9c018803f013e01cc36480971339034e0318111006e00fc081976b01a61a3c718411180c6040c25880d30d1e00c401f809f064a08dc25988f306e602841cc927d258e24fc1f38e0a82072a4c069c103006e034c088897712d600fcbb58861046a1a9c718853b32aa10d4c3d899d0e76210c085810724ae0dd4bf781b70bfa259c3c382d7031d040e01f809f0062040c01b80d3022225dc4b5803f2ed6218411a86a70142391c09e96a532aa61ec364884710861edc0858107133a495c1ba97ef036e17f44b3818f806e00fc04f86bf14be38c45688df9107a063c71b40a1814200c20c7c03f145e255417383a081a7034c01f8037080e00c411b803f013e225c07787690d462c743968e4901f70c9425992ff059603ea081c12b0f9e03ee1cc84b3136e10b2069c0370062040c4ce925727d63924050c03f013e0c9435f84b301421ba444584c6814304ac3518325046e12cc11d92ff091e2bd419b82c302621412031c03f01a6018c1708237007e1afc04f8037178a02844ce80fb24162e8207dd4bd194e3bb2050c03124aa03ec93e8ba080c700fc069806304a22d1a031c03f01a602845e28063079a00fc5dd8b6d133a49545a380310f9e1a8c01f809f01f6055e3d78b1d064a0e64ba487f681f700fc4ef4063807e034c5e283cd0d7e222c0318b4112d1018e7a583cd2cbe00fc5dd8b6d133a49541578031007e0c9426384b313bd00de01f809f018e2d02018c1270062018c2fa8c0700c60fc401b4031831e018c01b803f01f604dc5a0803102ae30220c7c127006e0e1c0318c0682af00fc0188bf504c62f3209ec6a9094a04f207dc03f01a6018c01f80fb1679018e093806281d71c147184063831e018c354803701d61e240ab418f806e0e1c03180eb0d522b740ab418589ca267a031c127006e03ac03181850317062c01f80d300722f7461a8b49089e07420c2c03f01a6062c01b8bc52f6606120c5c6910d1e32e20c2c037007e034c04f8b41007203ac42d8103000e267c0ba88e102ff12647598e7080c700dc031825101d600fc0698039036a1a9c61a868f02af00fc2508a3480c700fc0698039036a1a9c523803701d612441bf84a1007e055c984403781ea018c01b8cf282db00fc1358c4c82d700fc1cd86fb189900de0318037007e2d9462d81851a2500de031818b02da05ac031803704a200fc04f84af16822964002803f0d52218435195af163a344cc3f8d1b104e4c2477685a7074211cc248899d12ce159467e8a87118d05b60318d2c82d7018c5b241118d5600fc1a4406382220b3c1ee803f00c6027c088816a80c7044403186ab006e00fc630816d2c4a654c2488c9682db00fc6309615068a2e82088c0630222094419a4111807e044403181cb04a2063a088c06304a207aa050c039177d018e01f81270072018c0bf80a1022206ac10581cb02da0b02105c03f024e0a146018705179906ae5a28bbf167e0d9c59c417f80c600fc04f8b41035605fc1428c8b06ce377a0bfc03f013e2d04c6081cb02fe13f20d5c03f013e2d0403181ab050a2e4c1b38b50835700fc04f8b41095a00fc35594bd03562d72031c039024e06d403181eb180e05b601f812709aa072c16284fc822300fc0938c351812072c5a44063807206d435186ab046a00dc01f809f163a128c413820b10c2018c08882851ba2377c6eb8ab10c5a169c1d083a508e210d46d194b909be13840b6884710861e1c50c8994822300fc0e5810f02fe2a54b444063894600e401f8ca731125a248c18ecd1b462e5c5db8bbb141a018c0db884710861ef408882de841700e401f8a47317e2f1427e8df0806f00dc69483e3041600dc69683e5007e049c1428be319d61c141288c4887cb049cbe98a6d073e09445f243e3806e296401c9873007e1b244ce9255007e34b47e78cf2841700dc5b24135847a04d2073cb71036900de01b80e71be2375c01c81b5007e14ec4ce92572fde12c43478a9720c23b2c39d8127108617f41058c0685bf28bc1d0420b820e042c10542d7807e1a3c25886ab05ad082e01f82850e0a082c1288c8a841700fc11a868f0d5614ec4ce837510c252e42ac92572fde06dc4cf8977050a1c146458ab11bbe1a8c51787fe827b124410540e7807e072c64f985711e2230c087803f0396049c61a88a70d22291c09e89af197100de01c8bbf007e049c355823507c62e6459e8a07172a2e4443084b11e821a3c54b8ecb20c226744cf8843108e1edc92b837512ee5fbc0dd81b70bfa52e42ad8113116a22444d6879709c60b7c06b80e7006e2d442e2962d17250f8e5e28bc314da2eda1eec039036909de22e83dd04ee0f04a5b97ad0fc50d9e01f862d06cd0e9601f8b6d0b4e18b4beb4387807e0dfe4d9809e86a700fc04f8bfd17d21f34619431b8922))))) (q (q (q (ReplayFast.packedGroup 6 0xdd41109118831f03c46db8741030a0eccaec8d6c83171abc248803709661a7419281e9098a0b0c0bf81690316128cbc984c083170c942518491046e35b4247925b08a200a41da810512820e24491837d0db9061601b924509661a742fa823710663cb497f80cd0b6a63fa0bfc1310c0903c600280f11c3505b600288cc82d700146b24157800a390a0a3c0051b610516ba482b908be0a24165413d888a199208bc0e30f320d02088c883094a1322081d5af038d03c601b80f1000a0034081980b1a4a19947214103800a040c3a086ad006e349c01c99271a4a36c408881812c5a035c00287cf027a110c4c0839d022d04f60028ef9127e250492b89851246525c082963f1aca0a0438787c91e7d04462fa80050222110c4c0839d248a045e15c83130c12090a088c0050f9e3be449f894524ae243ca4b825d020a06a4b1f8d650502044417482ab25260e344f58aa28223001404885931cad040e00286a30d5a17d4081980b018e12446938039324e56bc43f84aa8207001411b803709660c9497f86a3091e297c08199271781040e3d783990ed2055c2448295059503c6039829a815700146924037806e040cb108dbd0bea040c05595ab006e216cb1084a11c4637e4356836101e2387c44187bb1f9e27ec4ff8921129228fc6c283af0642124c15281951ea20dc2083c85b079502ae0838103006e094c06b962119fa128405541078206588401b8ba0820700dc06980f5800a00045e040d3800a386a01bc037000a37ac0698037806e58dc0be83cd01e24a74128869d0d6e17d411b8a3f318e3cb4a4380cd0d12165448e85b481e31a7435b823704a24a74b3788892b923d2cafb963881a7034c01b86a32c6e094494e966f01ea21fc07840f5800a00dc24883cd0bea03d408180c730164c8c49f9255001a1ab4af64103b18e596a07ac0052c6e05a412886a301e612441e685f5163a209cb2f80d1282a390c00280f30d462c74413966f253a03bc1b4963702fa0a0c0b48491079a12d414f814708820eac1da8a53264503ce002992681e307847a540eb93224a72069c03700721adc34e80d32c6e5724455958b0ad5034e01b80d310fe26cc48940d3807200dcad580d3178903760029798818f0014b8740ab821e1abcac44037806e00146f580ab006f165c01b40ab806e00e40028d250d4612443579625293221fc47696392b5e26143c880051cd6345c6d84037806e33cc5cb809f01562c3cb1b816904a609440639639307260fc6f740c78d5a124443f8def0636377c558925b127e25042d3810b020e495c92a837512ee0974af696111bae06dc42388430f6e1a4c37840ab84a237842c887a71b9e376426d862f222a2804c12409f800a37aa01bc09f006e02ac35680c72c721e449898d28818f031c01b8251092221fc12d8d1b1a5234142d3944d13ee27fc4bb8949264603cc2218cdd01ba339cbe28d1281bb094468d963702d2094c06b81e91a26075405184390d2608b43c8862b0785031e01b8b648157027c696803784a6094435780ab178a00dc7a5963930720f34b2f93730a822f0a01bc8610d5e08d4b1b817d04a6035c12884a1092221fc5e18fcf13ee27fc4a49323006e2e240f480c701a7096c5d440c783aa2184357823509220f342fa8fcf13fa27fc5db8bbb12921a4c2d380f3264624e45bc84430d6a155c15f962b2b0102ae12980d70e45027e0028d2509221abc01c8005038e21fcb12403f800a39e201cc005178100de4c2840e806355ec4e7400d800a3a3a004c833149d00160188269013e00fc01c800d01ba00c401b800500120e6405580a1007e00e400696ef00610026002803901ba034c348809f006e1a9c25281c501e2391a002c09f007e00e400680dd018e001401b8031001203ac07a806318c21294240816a81eb00fc01c80dd006e5dac006803107320024782927d194503ae04f803901ba00dc01f800d006200240758063094a0e7c0b640eb801200e401f80dd013e00dcbb580d31936391c34781752d49034e01c80dd007e00340318030813f05140694063847609da01cc0630072295c71140638012325c01cc0f50072044404f80eb09220b1c49d894111c21bdc03140eb806e00fc12d800901d6045a04fc09f14ae044204fc0f507ba00e4004863517b600fc04f80390222002401881db0d3e1e2409e8cd102066552088c0f50222034c01f8e49178a127c222991d1ce1044601f80d30222406c0da9661028b02ac6964111822200c469696491889049e0708e708223034c055c03f32a5025e32e908c807303d401f81110d5200e405580970d221b1c4ce899f24aa2384a128b472ca61c140938bfc812f025c055c03f006e02ac772899d24aa3bec075c0eb175102ae01f809f000a216c01b80090156001a093c03f16823bec60c4097801209ea01cc039022200241aa80968073044401c8691028900e601f809f022200e434f84a5001200c401f8789027a368c0818cd0822300fc0698111007e00dc772899f11c205fc5e2411182225ac4348803f1692323c5ff4111801200fc5a0901b0315034e0048cd4812f129424886a9007e4c2201cc009318200fc01c86a90d8e26a44a484a5306d018e0938009006e2d041de40398012630401f8127031600dc35381850d8d002609380d3012e03740318137007e00e40da8009182a) (q (ReplayFast.packedGroup 6 0xa40da82370d6600d4b37929b0d1216bc26880d70e82193c45586d910fe00dc22180090db61e44c638f2d0186032c03c805500d22d34068810b025739646da8e7d1cde34a4058c0b11e75042e08c810b1ca50466083810b8986251446188a302821f9c29285272275041e6ca8e291a16380456f88c50986124c0858179127d03461bd8e5b1ce239fc25e80b1abf25c02034c45f28be0ecc4bf8a4f1a6e35b46af8d691ab65f1469e405580f200a40da800b0d66193c00486db006a4a7434e8791006e110c12880d70db221fc56a8bc5094a12f44a0896b176e2ec4b808bba8013002cb1b80370426094494e869d005206d411b86b3006a59bc94d86890b5e13440b487410c9e22ac36c882710ca597caa88079016200242b4857d10fe034402a8e471b6a01a470f405580aa5d8c29385211f5d03466ca8e2900d23802066cd951c9a1e643f74055a2ae015489e4009ac6e1a7401481b52cde05f4359864f11561b6443f845f076600241d9966f253a08dc79680cb1062517c4bf8d371ada35a469e87cb1ab502c603c800b04a200a40da864f0d661a7436c88272c6e00dc1098443253a08dc01a966f02d21d04455887f019a035c083849d15aa12f4068894112d62e245db8bb101622eea068ce4701a22e7a066c69d08be0ecc11b8f2d0196517c4bf8b7880131a7411b87d50382002203cc591001501a624b80d0806f002c128929d0d3a00a40da82370d6600d4b37929b0d1216bc26887410c9e22acb1b822d031607641f686190c2e03ac33884b9154e0e0c9c380371aa900ae01481b52c6e4a744d88251043e08440158f4b030a04ac08c402b936200ac3fd8131310500ae4d8811902fd002e0058035005206d411b86a3253a26c4128802b00d23d2cb2f9551019a2a32034c02b001600d403498830ff622cc546406984a2002c015965f100e2a32015c251001626c43518029036a19440158f4b2cbe5544034402b805206d4328800b1362222c3fd876d2486620c01585af10324e42005c029036a08dc351963704a201e4110821300163d2cb1c965f2aa21c940c1400b911658dc03c822104a2002c3d38073101a144a03cc029036a00d403c8f4b2c721c941289551253a1a8c11b8913019b64f4c6380cd19ed01e601a8029036a01e40c7d8c72cb101e64459637031e084443f8035318e06544068078832b1e6c445418f84a2002c3d380350e821a8c01481b5046e222c0c7822d03ae07640d3819525c619c20d3c319063a2a8c1ce965f2581063e01481b5006a58dc0be800b04a21e9cb378741253a1a8c11b818f010606546a6860b019a009c0408fbf02d5065600293871aa1063e4458741101a0c72005c2510d4600a40da865100163d2cb1c965f2aa21c94034c069155e20fa005c029036a1944b1b8251031e0014445929d01ae58dc0be966f006a00a40da8a25019259640c58085016a020c693800b1546444a005c08310fe209c07884bf128225140bd800a83174a74b37963702fa2894066865104a21a8c11b822d25c2062a0c7c21d0a06062e4b18554830b26c4b1c8f4b0d4600a40da823728ca3df4b2f9551030701a4b25856282ff2a344f98534826320fc2d7881928a104ae3b6853f0a9618947be893510a620fa08cc0b50a0d01e600280830072602cbe580791c35041ec5680fd01960dda005c005124626145ce8b8700162dd2081c31d23123f5c8df82e502d503c6002983a810700141d54079800a12446928deb148a3a3a039c0051cad00de18987e1063900d601b81e90866006c03c82eb00f201cc1928037005206d4359869d0c9e1b6443f825301ae07a40eb84c504a208dcae48a110b2256cc2868abd069e215442987b505864dbc3028a8d1586020caaf8085006a03c408398f119fa33742288102820f05040df88bd018235b2078c141037e22f466c80c11aad00d60788bc5006a2f0c1398b78820748140d3851523fd03c60df8b6e80f300a40da803703d2075c34e84c504a2094c3278237142226ccad9898f0b5e01e4018980306a21b6a03cc029036a193c0f481d70d3a0944ae482532cda263c341850d2b6608dc53789b126d20e4403c806f067a109488a8fc5222e446c7d5841f223100de01c800501e200a40da8183064a04acc938a5f07321ebc3b487cf0fee2afc3968059006e20fc40e839681e3001401c929d01ae26cc6f580051a4a0f4c747409d800a040a01bc3b915d500a6014962101e900a6098802901e21a742fa823704a258dc94e98c71e5a05f4bfa80cd0d6a1a24c4b85b50cfa1bb440d809d0db500a6078803704a200a42fa8119020d04f63cc84db227d04c62c880f082331ad4259869d046e0c940f492ff091e006c16181310b6a153c2824029805203c408c8597006e09a40bf88831c8e04f4694417f9a5a08c47244119805221fc078803709661a7411b82511e9658e4392883f25fe04261928832806b1ee45b2402981e2165c01480f1006e1ee401a8d2d04b6341201ad29d01ae58dc0b480370f72094424886af021238dc724807d127e25042c883751c5238c434981188053094407895ab006e17d40c58b65253a00a43a08185076634bc2c88402805356ac69684a51a3634a40f4817f1a26337401489450b22259468598f309b600d20c5c0f103164a74b1b818f094612440788037030a0ecc260893f0f46) (ReplayFast.packedGroup 6 0x75e24a813d0396075c25096ac867b619407a40ed83a6073407642eb898625044708069048b5c2c131417785d608d2094c4952e1609140e8817703c103b60e9965902520b6c2d880ed10ce142cb308afd27f22bf4a5d878309e50cde0a9960b04150cd696584ef009208aa190c49506410c8e24a966304890c86c8f86fc82ff069c0be81ab02fe52b418dd287074d0baeb85820a85d310644a183c484eb116c13a425f947a097a173c88319a90b861208e5885bf14bc90042d7a1923edc0fb9090859f115c2268d4a823f047c16781f7040a4312167cfb303f63e62165c46504590b1639586da858335b46b087e91a950afe24a8828855f127c3b042ab8b3201ca120c8831cb508264418df0840f05049238240826b08e409a420389ae3e64101907a829f0aac0a78209040e3e32155cf9d21c2081483e428180860932124d12f1f6e080c84841478d5a3b1a0a2c2ab0389027600580688107020c07a828081070aac0e280f5001a129401c800b00d22184079808301a602740a38145013e0c841248262828b051c06f839d30110276079809d013e05141e48776813b125404e80ab2a7223b44708eb304c5027693882af0cea21fc04e42af8942070c13142ab88a60a9606982a180020a7e002803885330a64267417982ae027cb05816a825704ac0bc960b03d50a6e2ba8688851f010428a894f277d0a2e2df828b051d0a5643a873b052a213c37286df13722c8214ac73b13c6265c4e589bb28d22c82146c5212542252a145c8fd131a092a011d1570bf2452a002c005004500ee002803a838f00140e34289800a3b8a142c0051a4d0a0e0028e1885030014c054001800a000213dc0051a0509de002954e84e70014215426f800a2e92135c00519e1098e0028e6a84a300145da424b800a1902121c0051b8908d60028ca0846300146fa420b800a38ba0f5c0051c4907a60028e4483c3001472f41db800a37720ebc0051cf507560028d8083a3001470341cb800a38720e2c005188107060028d9a835700146a041a7800a35220cac005199d063e0028cb48317001464a4185800a2d6a0c1c0051acd05fe0028d5c82fb0014633417b800a35620bcc0051aa1054e0028dd4829b00146444143800a3a3209ec0051bd904c60028db2825700146e541198f0627ca085c00f00360a8495641079f7a07dc84c40eb8f5a606a064c0c902865e7a068d9212db1033634e92790011016e00c856100b5030e24a94452f7102c6357872e813301d42884079a37e46e428b91ba80d30014666404f800a3eb48968f093256149429391272256013c0348f471ea641742ba954930ea175c96e96e92aba627c96590ef22664094011908709ae08941f08139167d013ec95804f0afe4172027c3eb22063eb4896852722561494893992b00f2013c48240799eda15f4898404f9e124b6496e90ef0066013c480912f06662014c5196990e4e22cc3d985d7001e1e2c5f6404f9e1200cc1458901204a0ccc0a9898b009e5082034c57f325501867d690ef00660b4c784910306260c643a28061224e026482e8079265a202c2a195410a3a01a4812912b314642e42e585d7226215dcc8d4099800a3c244058543029a01a42bc858331463aec2d186990d12172c0f8822f007501e609c9541204901863a2851900c263547b3406185a602c482e8745319e146438d8061006622a447b894d15d2026454c828d09ce038c1998173204a01e484340b18a321c6c03080330162139c06188a911ee2ba404c943915320a3409b81f5204a0ccc0b998ad210e012ca3040c38a325272058c74531a901e6025885e80d343bc897871504de5504812828b11ee01a489987210ef24e343a49131000e1e1440992c880d355048128fad00d21474b74912a80d353c41454055a2861914003403790ca17a2015c0050b32008a004c029036a59bc1b5800b2c6e002410e8211010a094494e869d005206d411b86b3006a59bc94d86890b5e134406b864f11561b6443f98c71e5a030c065802b01d600c424e803700d201e402a8e471cfa387c737844509b6449a02ac055016234146738d1b1a2633f42228799023102c60a088c3128a130479d832280ab39c46db879900a901e6b138e5b020e394a034cbb117122f0c5db8bbb17422ea426d879911962aa201bc0b50a720ecc3ac402b80164a7434e80351e5a032cbfa98c72c6e002410e8211010a094401481b50d6659bc06b864f11561b6443f802b0db61e442c880bb006e04ac02a80691a16339c68d8d132f8a5c04679896b09660ae44ea847480d31294bb48141117a22fc3d1896b1b9a375cb808dde80ab396c7388e7f1a5a02c46db403796ca2e245e28bc31742128c358899b252e2e5c3da83468057002c94e869d006a58dc004802b04a200a40da82370d6659bc94d86890b5e13442d281690c9e22ac36c887f104e21942c88055006e39646da8e7d1cde34a426d86931e7625c42e44037ac6e0844c6384a5006e4a74bfa966f0176021494d80d710fe00a40da823700d2210430d858f0f6a21dc0bd89fa80d3092c1d785130199015672d8e711cfe36dc09e8e90806f2ec45c48bc3176e04f45dd4009805206d411b800b0d661a7401a929d2cde4a6c34485af0c9e22ac1288037001226c441f86db116616445464037805206d401a818e8013002c128929d0d3a))) (q (ReplayFast.packedGroup 6 0x30c03481551e7212940c140c3826e020a04dc09b04a203a40c2409b81c6037c0c740898e6e147c3b280331055019e0b088ce80a31cfca1f404b809e026c0e3801101e25de42cc947b01da165c2c8867d0d76163c25a84b7093a1214241800b0076019c9a48aa52b621e0c08c80893156030c2f5816101ca2194a68805100965c54b978061204a629469840c3807662ac27680c3022a0394028804b03423a4cc2493b90762062492e83f71b9a396c3dd914f22e64504886828f21f5039607281f108d20b4c9dc8103040a65ca08ac00f017e29ec60e804705a6040c27583fb0d162a84432977d13124e5c6b84103a126422c82989cd21050226ad8887f007602242f58161102220f4029846703e1022627687290c7a398465f81c31775019e027809b038e004407897790b3251ec07685970b22003c25a84b7001600ec12b85f50c8e184c36b8089000e040c04781d320da45dc8aa8fbd0e76019c60e8501206e256c06288b7024604520e9c1d31cde39f450a8cd083a7220c5204123a0da45dc7de912506da02fc17a9110820700b4064817f20da45dc8aa91370e76019caf484670a020b4c1e6829712b243fc96c82870666531a076c25315923cb2044c03b096a62ac36b849d01da0114025825301860b8404440ed896e12d401d98ab01da0b4c36b84c502060b848bb9155226e4264254886f13d2119c8a383f512b2213487f40f1838e026c25a849d0906013c130859103a603c40278123020a002c36984c502061b5c36985970c8e041401d81d7019205fc8689137213207dc7de94672249075e262803b03ae110c1639413059d075e047813f117e230c437887112d625dc4a288270f2212ec24a8cbf11ce32da078c1d3009e026c2c882610246041425a84b700161aecadf88670cee131408184c52b6200ec43f80f083a7013c04d859104c2048c08281c7096a0114029804b04a6074c31285970206046433841d3809e026c0e3804b04a6014c022859104c2048c08284b500161aec11c85970af21b4c344860702061b5c369803b03ae03240bf81d3159905fe0bf8bc283af00ec0478fbd000e3e647dc81d7081a4ba20ebcfad03a7534443741c7838e013c35d858f0ac223420e3c6bb05b6013c34d85790c4d030e5aa80c3175d058651b805324bd04ae0b883208137013c2c8859901360794005803b047209a49ff81050af21fcc0ca81610255065e27698a324c50586027887f0d3605820cac69926c106267138cab1ca2127c061417f91062f120bccc1d29dd058602786bb04721152030c0612251039688480e5210504be4ab86d8825703c4081cbb11c9a2b8465640f1820a03c40648b13089a2b8465140f1820a03c45ae8bbb1a7e030a078c08f2da903b6af49716819311345d4401590de21c400a88da813b191c58081612b7d01e625284a10279013e027823900f216a43508a2d0ac20274064819704f20a9c4c7888b0bc20952064d637009d027603c8239145a1584027829f026e64f40e34079853e03cc2c9804f0d460a7c079825500161424331804f0076051414f81370542597c03c9661300602740f18073011e31b47f3409d801600ec0278145053e04dc35d8ef10ad21f7c9578fe7235a023c0f540798542002c371404f84c6013c079829e809f0a94005803b053e04dc150845304d2598413b804f046a05340ca886100f2027463e80ff09f2038c75a409d87464a1203cc14d046a118c0be858d088d013e07082be804b020c0eb84a50682034a005c09d0c9e1944039812b2de2619404e864f0ca2598408180792cae1214b2c864b03a603b400580c902f20094aa5804f00a2089417f83070539013e04e864f30ca03b400596610c965bc4b2b849d02561944b2c8485020601e4064802502fe020c07884bb128223840bb8179090604bc0e986bb05b60aa4b0d86e90ee61e0c11082d1009e27620bfc00b07460a4c3d7934f06bd0096b789865013a193c32586512cc25964b2b8485020601e409580ed001603240bc817f004a06241d198128313002c04180ff00ae628c436887f05d505feb789865013a193c32586512cc25964b2b8485020601e409580ed001603240bc848303a60b6cb0d8025844204b4012831c82f3595c2419659013a074c056821f0ef50326041858d08ca05fc0488fad019246040c483a902f10626b40993a8257619404e864f0071040e079803880f35964097966130ca027432780830ca2192cb7881d30d7608e42bc857f2dd203b4b2f980305a218a433b85af0b62158c13e82db0e3e1cb4438880d00f20c5c232810281db0274327833c80f3088c05680790255027604e81d306a20b2c1a780ad045a110c1a4965902d211f4ad59657093a062407698650d7615fc43386250ad219dc3a495bb0ce221fc6568bb10646647434a8e4a869f59640e986bb069d0d261a882cb2cae120cb2c81d3044e586c1a443518b220272165c09d03125964ad580ed30ca5bc40e986bb0b2e4b1416d82cb134e0d42165c381008a0b2a1a8c78107625964b2b848503a607d42fa822723020d6c05490432032410481e828d8b7a0a321a7d2c505b50d2605682da813b5964b78809d0692027a04ed865067a02721a0c49501060d021a4c495067a619404181d30d76128444983478976250447080d3295a00fa1a2c1290d2a07821a0d6ad007d) (q (ReplayFast.packedGroup 6 0x99e09b80d1138e423c8ab913d205a16f40eb80df2296142c8d78575276e21443444261843a002411f822304a2090c3c0816b0886271c2cc8bc304aa423c8ab913d0b7a2ef45ac825f176509560fe8b7884a73b747858f13051a3c42128c0490221091612281e503ee44e2122d14903c244ea121c597001109068ab85fb218d08fe2c88008846b012427782318d3263ba110d1ef23ce07948ee420ba39a47640eb91e08403472c0f291c882d70024066821d02a24f2a071c21d042e002435b8267290e002c0238013090608e40b58401106e038c41e85b530dd05ae00495ab08c9052e0a594868047008c8634009800a00e4100816b08ba002403480d3001a12941f3894111c20912101cf47235e0b62100c29f00021192039c52300e507f63af807283f7149403941f78a4201ca048c09100e507c631b807283d718bc03941e98a3e01ca0f3c51d00e5079628d807283c7146403941e18a2e01ca0ebc51500e507562938072822b596408a41a78a8e069a04ec6b30139074e0fa84d283171a7c0c541778aa205da028c06500a1074609b80cc8397575c15041c781c621ca0e0c06500a2241c4e5836d0e7e1e143e241af8e4204720cec01b033906b601583b0835718f4039405580aa462a0d3c03b0caa022a097c6b3025d023e04780728337438c90281ff1fd1060e11781f10075053e0a78183040506560af8163023f089c08f418f8b9a44520a7c14f1e1e07ec0ff8f90831720d4a50404f8336013a0c4c8831a59061673e817119a1060e0fc820103fa3e4a0bec4531c3d05eea2c82c509e1038e071869b01e9035634185b101aa009a0bbc311156d05b603a8575032a144207bc07301ee451a0abc00101a505560d68bbe82a73ddc0b788d6819303245a3414d8ce201ca0a1c7d715360092081c4db00e5039e3d88f290d4208dc0da80e70b521dc4be886b90ac2079c3148a6f067d02f6b8493bc81131294acc893f24aa114c3588a431e362ca40d48841012a06d2039c14300e632b472d814d09ba3932039c07302a602f40448d0a817b396c0a682691b9a040c6ca8493017a3932081c073026e0334613869d029a4ab42f980d7020662ac4628ac90835054e2cb8e5882870aac5d8412991c2250465e40df995232c406f8d96823f047c01d4089894639340448cad0286396412081c2811302240398137019a04a401d408981120536039859705c102267268073094604dc0a18e59038632b411b80cd0076396cbb48dcd0112365419288f324fa355405f87a909a6247a044c6b1094604dc19984930f323cec044925b252e250408287b5130a3e7c18f8a688287165c03941299c5204a40268e5a82530b84c558e2900e6128c72d8e772b92495cbf18d94824717e48a8411189e261b4277410390b6001c5b48e5a818f3bec5df40898fae0442027c83d0f41013635882b2804b013c0e2829f026e00940008089006a0134060c491092a062a026c02502860a7c0008289026e022401a80c1009a0e64081820b031e07440a983b7093e0abc17482ad0c7624fc42081e1124e105c17880c682070a7c0128001026e022401a80c1024608c4081818a8247050c14f80250112000409b8035018201341cc8123020601a2091c177048623844a083c482073acc4708941055d03ae00581b481830a240d581a702f605f418d8eb2809b00940a1829f00020a2409b8089006a1ebc0268363112e030494f956708ca47048dc8567066d013614487af32425c24026876906ba0b24193979f08ca3a7a026c2890f5e4a7c026834d2a0e1bcc0d28465214646e48e185c1007d0306232903a8113000402f828908ca048a02fc1370011009614f8137028604a42308009004a0e743e780590206225cb848154804b050c027829f025204dc230800902da0b4c04480ff0206026c18682ff06160bcc816901f1f02408402f873901d6149c81587f90182192c818901506da0092075c033275e1d92060c5930afe40a428f8072811304a414f81430f5e0e8c04480eb06c60a4c18283073092164c2bf84f1102201ca044c29f026e050c1d18f050666030409484b908c200240b686b932425c249b181571f56164c0a6911b01124b7488a852500e5022688d8fab05a643b418b8089255e445a0abc4610446085c05687c082ab1ebc3e78769064a0bb41ea838c829b3c140b6813708c200243b782fb0fe20364bbe802482530a7c0948142813704dc04d4129826e020c000800902460e8c8894025800204dc012814c824704dc07f809b2049030614f81370286002c0da802900d2000400580c1007e1a5409488df124e000409b8083018e009420e815681830a0c0918001026e1a7cad780c103aa020c79c8262824704dc43f8083323a098a060c26302ae5c2c47089410685013e060816d009e02aa08cc06524d2014208ad66f0d7611ec1e78264820703fc811809b9952026c0e040c1800a03040ab81af04ae050c07a808303ea0eb4233939f01a6040c034993d2c6e006495e410383ea08fc0b78a628183095c0fa887f000a040c137827b00020b1c233823102da07a4acc893f128223840608c7900e605dc04787df1f59040e43f80390002034c2488b11001903c661b860081db0c443c040e99d22569c72340e58dda29da071c69b0009030e06181370012038c0c58f39094a072a071c1370012) (ReplayFast.packedGroup 6 0x1214ae2973281070014327803903b2020c22e9737313e08b42cb961901861434af881ad0401020e002864f00720764041822d1e5e2fecb0c869d006a4f8a041c0050c9e00e435c81d901c6089c9658597018605342be857f01060ecc0d6832509660e4c21784210c461a1424740838c9e4b2c04b40398b32001606980bd0d72001401c808329d2192c4758f0910aa0362069c0f50c96034a07ac1d901a616a4a74898f10aa0364113823d0545030e3c0845f05d2030a073c1d500e6485a06ec2a52009034e00280388187027c0ee8778817b117c071409f8f02026e17489f2807f3c4c0ea8f10807300e401f80f2812f44647d580732229021e2c2857f009501e625185b304b901a687385fb2449002642d8155000d000600085970b3601a43eb80250106444c22f8008800300042cd859701ea021a000c7f90b36165c01c880b100a01a43eb8001013603fc818902f205a1ccc3848079004a117c041902480f31e1401c80f507520d943e189c913861e7c061879c80d3166c0348079013e0ea42cd8597007201e42c980bf012d027e03c85930b3602fc2cb80f5007200ec0478fab010f1ebc2cb859b101a1fe4096803f0b165d74043409785a200ea03cc0690b36165c01d82570b26025cbb980bd013e166c01c8593021e01e482d90150d620e8c402830120ce04c205ec0690b26166c12b80972ee6165c01c982d0746499c04f40978b36165c01c803b0b26023c05e809701a6166c12b859700d200e401d8593011e5a2c06e8f8881a7165c2cd9847007d02f607a803b007203ec7c780bd1f02026c04bc3a31f5501a62cd85970072164c3eb87cf01a601a41ce8059012e04dcba48024812f166c2cb8039007603ec2c9940b183a405c44b809a80d3166c2cb80390076034c07d80f500d2164c04780bf1f1e02f404b8f8081a7165c3eb80250b2e166c01f86a102121f3c01c803b0b26023c0ac8a5d2759030603882ec80f3023cb50405fa186431c0f090c0806b588401a400d801a001402f803901ea034c03c8069094a0afc04bc0e104c501e60028039028603ca02fd7b3038900fe07a80d300be071401f824500be03d4073817300f20684b3081b50c62025a03cc14301cd017e3eb802501ea00e402f80c1050a020c03c806909762504470970b06890a16b2480e781ea0bec01c805f2c6e020cc11993d10fe28cc07380d3050a124425f893f24ae02aca9c800c85f70304034828501060d1a179d3c705d25232178c5d52aa503ee07d806883cb079c0f281d71f56446c7a4911485db1a6405c92890c8e2572175d2e32b690ba63b98775036706cc38e871f0db50b8613c8fb31416078c8a4427984f201cc0f3913885bf102c00342db843211b4a874041808213a216cc57d24610aae15591d685a3023c7d541b3800a168a080c5752a92040207cc1b301f10b3e36b80de833f12440cf42cb87d23612164c45d04490ace0a694590565099e21f82668467193c11942c5b1462194ac942b385660b140f281e920010b167fd81d524350ace803922703ce4882153cfb7227e078c8a642a19f7a451c0f1915480fb5afc03e4297916621c213dc27b1ac109ae2258ca283b73ecc0f28fb082cb06ac5dd41579f6a0a5c7d94145a056409c0fb902c827b44a489381e1225903ee0b7815681f307c4047820c81cf039c04f80f902b21f5c01284b30f9e1be2073d63910fe620c1508237007200d407c87d7004a051494e966f2c6e13d4077803b04c603ec0b2826b027a1244b3f8a43127e06d40738c7903b6246c3318c1d054d03ee3b4872d01f50abe19284b324fa1c1a156c3bb03ce1c02155cfdd03c6472a105c1e703ae3f62100c20b040207840fb91d6855344642fb91168277609c09d42a7811e0a760d5829c854b40240fb8ff4853b040c7f7429783ee3eba147d005201207947fe42799f62075c7d74029805206d213bc2791f5e3ed40f08fb0826f04dc07f809b30923e042d1857f205209dc0f1876f0ffa201c81387d10d82022a000c00100bd0a2629e8266850f040c813428388c2038a0d2d75f034909f606f8053149509ee6a5884b1ad909e613c913d03c6452a13cc1e903f644e213bd02903d240b2137c04909e2318c374816c84cf3d1c21e42618922205a12ac4ff04aa47f42ff920684ab17e416f42539f5a44ac0ff90be848b1f5c01242438d3a00a4add81b48483116cb03423f8aaa037a0a5c2551785038e12180d18012085c11f80d1290e052c07196ce81a308fcbb880d10012085c111821d048a3c4c847915704a609846908023048210fc00342618d322cb2129c2451a3616fc2de916724da44f2122c41319b9080e57695ba8377425439e41b7892a5cb20b5d59f0985048e8ae81232199034611f80d102d606dc0248009042e088c10e8c6309e208c43768599036a483c02a945d0cf906de024800900ea166405d416b847e088c0db80df1d4205aa0dbc243047e1e020b5c0d1047e002410b82230b32037c21f8007036a09042bf816b0bf607dc860416b80ea02ec016843f000e3d1c86290632212080c81581b703760314138867f0039037e122914b22ae075c89e40d184c204dc0fa821d044617d4121823f0f02002412882530d6605ac34d89c701a2099c122850b235e15d434485af04de0ecc06f901720560a3481340df831e037a137ca79276d)))) (q (q (ReplayFast.packedGroup 6 0xaac10882fd06220c3c00291d7000e422c8839129081616f471b404182aa27cc312400180020afc0aa807100ea029400282bd01bd000615f80ab01c605540fa82c7015e011410582290082000485490a721560b3c0fb90ac800317d40009127051a44aa000c12f0c3a47dc8fe800123fd04be89682cf156e04ba020c15501c60b1c0228229015e001402382bf0bea07d402094090c3a0b3c16882d505be08c40df891111fa26348ab85bd049508c61ec828d05c64c5447e8931221208c400342df85aa44f489d8b2705be441216ad08f211a07dc84442d185a2426c85081f7213d0b4687890f7051a43d2167c74b04fb03bc079404181c6011410580af008e0afc055815504fa44e40209195213a00062de8d1b00021e02020c0452116055401582bf015602bc0218045000a09f457d91390e360934883914920520b542de891118ca2dcc47f80e125b6010213ec0e3015e055413e42c7805603ec05d40ab8302055401581430b5223ac2f59923015602ea15fc18102aa00ac15f88eb29c90afe0aa802b0092038c15f854525950afe2a296bc857b18943a481810ad10aee5b28d2918b606240e140cb85ea61dc32480cb27250abe0ec81dd0b5205540c083d72ffa0a8c02d8066855703cc04f85348463102c22c40cb81fe032c1ae41f3824a07cc277819504610a9683981f720dd0036170800c853f643c00642858db6003213cd4a700190306060800c84df0b3c006425184a20032121c2430019098e137800c846308c40064235846a0032066c0cd0019069e0d3800c81130224006416d82da003212ed5d7001904be097800c82c30584006411182220032033c06700190956add800c83a3074400642538f720032122ca0b001908ee500800c846710c40064095812a0032105cb0d0019080ec7b800c83db2c0400641dd946e00320ecd25f0019074ec3a800c838b3cdc00641a1ab3600320cdd5b10019062e9bd800c83031acc006417b8d9e00320b9c6470019056e32a800c82b3194c00641558c9e00320a7c64d0019053635a800c82871a64006413b8cb2003209bc6b7001904c636c800c825b1b5c00641098daa003207ac6d3001903c6368800c80f71a74006406b8d36003201ac035239607ec7ee403583aa07dc7ec402f801a00ac0e395c90a99008602a81b4802f003400b82bb072a0ae45639595006a0c940178237058e119c078806b0d06123c1c280210b6201ea035c00d005e0e5400b82b9057a0aec34e80f5126a01ac36b886e80d7003400b82b9005e0e5415d80f510b61accaca80350d3a01acbf0862080d7003400b82b910b601acaca803508ce0b1c563861d001a565401a8a7104a503d60069595006a119c163869d2fc2003434e823700f61acc31195490c5103c60069595006a005c15d8ac7064a120c53a963680f701ec0da40ef8b2e003205bd1a1016e5e1c7d240b7840a07fc84040a78afa5352035c00d2b2a00d401d4039a25642fc2fc9128802f003400b9595006a00bc03580ef014e00e4bbb815b2c6d029e00686092b2a00d4323864d01ea02e201cc00d005e03bc05b83950d661824aca803500721f7cbcb87588073003430480a700721dc4b384039801a565401a8ac50a0600e205bc00d0c12565401a80bf2ede02dc326807507a24122077c00d0c12565401a8467058e00bc0da807b072a02fc49680b700ea04b4329982080f7216c8e281ed01e24362035c06b00f603bc07dc591001903be0069595006a197c36b8a8080f7003403580ef2b2a00d4359864714221b5c03d83d1079e0de4314406b801a03bcaca8035002e119c163803b005e1a7409680fb021218fc5638395062604c40358b010e92216449a818b14921b6a035c00d0d66565401a936727960d64c41980300d504c600686b30072053cadf81a2825b06d40f6885b04a9042600695c92b2a00d434e80fb0c7e5d844eb8b01079d03ee006823f0b220272077c00d0b2203ba07ac01b304103be0069595006a005c23382c70076572434e8237013a03bc546857f0d6a15f4175838d072a03d408084c481eb066c0a5808f1fce07dc7f140ef801a565401a8467058e00ec03d850f001a15fcaca80350d3a08dc262825325c6510a04ec00d12c63ca40bd407b801a1b5c00695d71502597a00bc0170476109a00bd637001a12cc192807b2b92005c4c383ed0725005e006807b2b2a2c0c01a846b04761a7404e8f29255a005c29586dd00fe532c2f3823e813b0034aca8035079d01eeb37800d046e565401a9637055e11ac01d81d3002e1b742f082530b2202fa00bc00d0d3a4ab40778237064a12cc97f9595006a0e2c1c48017087a10dc1e382af0a5601ec04e945c81e71e041748778812f0aac04b820b2391036613c8fb32292078c89d40978556082c0398fda804b27d40079492801b0a7c07987d7001a025a008c011001e010c4af400d801a009204bc09701e5034e04781408157084409d4097800202aa041c3952f9d00e62d89048800b001432781d9007206042d494e92ce21a644c785750c3608f401382a30bd60f7a01cc0390106001411980ad08be07642cb80c301a61a6c04b40d3800a0764327808308be0cd406f40978aea186c7a7882e8073001401c80cd010608cc056864f08be3cbc05186b903b2080c312964b087a2bb42bf8eaf0c4e02cc01393030782) (q (ReplayFast.packedGroup 6 0x7c411d910922b6455c0fd805102ae241453892d9005a011c48090f4808300fc06f4031807e037c013803f01a9009e01f80ef0afa15d42bf84f7003e04240788027015a028c2888f47087e4fd437a88b301061a2443280410bde091c2d68211043a4cc4132843d0061010605184f7004e14440418f47312e058c0af8229014e06ec185996f1bbd00fe01584fb1002007ca2c800f2b22047c020872731462194033803f04d211b422f81f2807f4b74ac8945909f6628c2db8143100201b400f88650e4e019c162809d0b56047c01f8a792b6a0ebc8f08fdd03d2475a01fd2dd2b22516427d98a30b6e2004036801f10ca1c9c033809d11660ccc01f8f470eae0584801922903d2487204ed6a901e61d34199803e80db628ca329591049e13ec08f80410e4e51643c8887f10ca019c0da81f1003e00ec22f8009024a216c13480071a7e061c0ba80e9028e070c7384041ab2213ec0c1403f8e6200b408f804103ea44249448405007d01060c1803b08be216c003915d21ea423440983e113cd00fe7d9915d157243d2006c03f005600342bc80f310ca1d2cb54801f021204b4078806d0bd20a7c7828135015e593c076403f801a15e4079874b2d5203c411b809d00da0a7a006c0f310ca04b43a5802b0e9a5aa4179871d13e6007c08480f110fe163c041867d269200fc2f481b50082003426286dd00aa29ec04b400d8b1e4d240a58055001a05462369318829700ec088947b24ee12d4944930b01da34e40c340ed861e0292020c0f3025a02bc0208177012d010609680f3015e5aa407882f30b1e158400f808300da042443285e90e3a27cc30f874d10fe64bc196977d008200346ef8f57031d035606a80e382da055a06ac12d016706940ab4073821204b4b5488b310ca0774039823f0a2200ac00c8f2d019501ce09688650bde01cc0c6929d010f0544c164073ad5200ac09680ca80db01b42d6801f025a21fc17996a90cfa21942f7800d00de01cc022933080db007c096887f04de0bcc01596a901e61bd433e806d0b6a021c155974b001a01ce555830904660d6a036c01302c606540af979701da08a201ac0f3025a00d433e803f01bd00de084812d006d00fe084812d058900d601a80f3003e00fc04c8f47062d00fe0788f050aea21a201acf05003e03c496e8359052600fc2ba829f006a0e4406a403581e604b404c8034807f4b74079812d0401007e015803f076600fc3c080b3025a007c11f857f06ae1e040ab8145014e05b409c814a807f1e04059812d003e00d601a91cd23c201cc7ef401f8326038c059812d25ba628c393803f1e0a01b43d9878d003d01b6a2c800f28ca564408f81830f022a7c192930f2da63a4cc248b78807f1e0479a834b003e00fc74d401fa8b2003cac8811f0306007c0f9806d08c9007e00f93e8832709a40d6810901c609a40598193025a564408f81cf03065b4ca3298a325ba03c4938800b04721e040ed8579053e178c2d58205116621744bf827b0441081695f840108c9076e39384a724ee1d0c3d941cf847215fc1759277116606b43a14193801606d413480f124e208e43c0812d10fe08fc2bf85751e8e51ec14f81c9039e06b4c4b88650bde084c0c98fcb1a8a352c12d8d6c81c702cc096803b03b6038c102802b011e052a071c1db01c602cc084812d2b225164009800f023e08e4097820b8afe4b8c99e42058f02055a0edc03b01661e0409681be81c700ec0598781025a038c0dfcfb522ae08140b69591211d038e01d80b30f0204b4078812f0056052c2ba808f1d36055c14f98a32b2251642e881d908da047a059c02b09f604b405f80e3037e29ec03896bd002602cc0ed86170fca625a0edc78109f609ba059c1bf025a13ec3c080df017e038c07884f70aea009c14f82390916121c7ea80b2837f02fc07184fb0f0204b4114961900ea037a020c26f0e3a27cc0208020826b3c141ca8134834b07540fd823a82db455c039913c82c31e4411f82b3314605840da812f22ae17dc8a5412f83b607540f49148823b45948ad81d51f71046e0c0814312b904460d581f11ce502be40580af0f0102ce0388125017502be057830f01b102be40586e90f020c34187811d045d02ae0a68143026102960988183061a2ada000c027000202d4056811109de3a7410882ae804f000401380a5016a055406f80b50afa0bd4185800502aa00ac06680b3042215fc0658395014e02bc08d81f7225a442c8b280ab218d046e88490c515ca26ac89540afa182449c882914101571024a0f40a7a0be418c0fb9064804f02940008155015615f40578027023618742bf822905f2029cbbe818f1bbd046e0c081550056009c06680b50146001405680b305060be4a73811b0d0a16c400580a7097228a406540b382aa02b41148a31047a01ac9714027801602b40c0812f0d0602bc33b81550056033405981310c2a16c43428026819703fc0548144804f055401580cd015a028c0138211043a02d42be80050a1615fc0b680a706560e3c1778a8b019505b61b784b907f20a6419781a4825f028c05681810aea04bc013806b0c4d04be10881550302188c2ba823d00d6186a057c0b5014605540c085a93246084415193bb047a1d540b640ab814a000405a815501bd0296077800105d202d43bc874b2272000405a82e90ef21d2c04f81ed02aa) (ReplayFast.packedGroup 6 0x18940104015802a01bc015826f039a13bc96e84f115ce06d4a42806f00562b9c0da80230e56048c09a814d2a6202f4114803900b60f6c17182a301463512037c12d002b03ec00a406980d2487a00ac0b5005606d4121806f010a03bc0a6808101ca03440ad822301ea01ec05d804302be03dc0bf8007026e0c9405084b30cae10ec245801482bf03bc42d886f282a597c0318296817700ac0a6806f016a0344111815f10b6029c15c82c30175029e42d84b326da0ce405383fe82bf00ac077814d010202d4068815b00f6088c07281b50486021407b817f000e03c4757843d014104de05480da81cb02d4037814d1e8e026403a87510afe1c64282903f01a21ba437a815b043e088c12e83fb107d03460358130810302d4a3f80ef0056027c55580dc80df00ac072814301de020405a81b501ea01bc2be8055026e03ec0af406f810201bc07280f501de034411480fb2c325dd403a977881cb03940cd41378aa21d240d9877c81cb03bc04081ad016a056c09d8781026e14f40729329027603c209bc0ef010204ec10f815b01a204dc21e82cd30ee1bd437494b7107e097209bc0ef010204ec3c081ad01a202d4a7082c114b646bc06ec0dd036901be0778081035a034405a81372f6651eca70806f03161e048c0885b13b2296c6a5406fa8f601bc04097b301de034405a81b501ea08a4b0c853910b60152040c081016b0554000825509ee1f6a040c0b502c2117c133816101de02d4061808108be08a406f96bb290609e20b0c243036a02140b04081836a090c04280812f66058642d81608103088c0da80b5048602140408289087e05860038009801202862a981b70295020605a816101ea087c0ad80ef0102216c072932901e20ebc13a89eb10dd020611181b5010a001c04082f5087a02820b0c1b501de027c55580dc8143061c00480a12d421abc3588e8a814334840508d2c82bf318c06f40af81de02bc079415781de03ec3c041538a6e0b3a0a5ce31109639c209ac0fb0269051e0978fb522ae079c8a541358286056c0cd800d2fd9049634b8152824358dc0228a7b2f2e51ea08fc1372f2e02e4132801b28f1046e0968fbc823305cc08d410b88a6325a084c4a31add03f65b28bbb02ce2e82078d1152236078488b40eda22e079488c40e7805608bc02496bc81c7112c5d440dd8102001a06dd0272052078481640a790b61d3c42b8821086d007639a8763265e0072052d0c7218207ec7cc4081b2da42f203fc02b061e02fa036c02b036900f619490d0804b1f7414a401388ae2de2007c0251f6e003c8a681e922c5003e01282a7029a003c0128fb7007a550401592dd035e022c1268143014a0ab41b18b8919523672007c00f03ea069a007c9330e423c54b4b8013001e069c04582d7049201b40b981ef08da10a42bc9276807b55048174025804a0b3c01e8fb6806303d403f8081016607d4018403d83f6458a012c0a7007a3c5401585750afe03740568025145a074caae92cb0116489c82790b520f248e409c85bf1775009678a80ad25ba15fc2be8f47111e009415a80d501b50376077803d00e6485206dd19d20f248dc8da9239216a01449358b80814f00f478a8ff3200e1c8427684f10286003cbf489f4807b3c540538ff3007a4034056d24b029a15d42f1403d815a4004015875d1e2a00f48b7857b284e3e8c96e8fc70aea032c7a3888f056a174c0da8f9503e209b2065c575284e28b4965811e807b204c3ae8f1525ba3f1c06585b702865fcc15a803d1f2a03560a685750ba5032e96e8fc7015a4004015875d1e2a557427792cb09da3e140078f950dd216fc1f0803d01de0b4c0fe82b5178639bc70f9561049a32a2056c0ad0c22551416b809c815b1d747a38fd31e2a4b74aa2888f1f8e0ad47ca81430bba172c0a68589201a1a247c58b810b0e23dc08c900a814f3c5489f80ad014e223c0a185cb0167053414d40a7814e1844aa282d6815b44fc0538f15015a15d451692cb024102b678a814d0aea223c2e98120814f07543ae809d0056029c7a380db236215fc2be907500764b74916802923323db4482890b25b200cc457890110fa0ccc07f904a814f075404e8f1503024b748cc82e5014e050c2d4829a814f4b748cc955d209615fc9659075249642c443e8259245d027601d808382b60554447408181ea05ec9d185750d1200ec0ad933280f7152463140738e9603ca036c14302f64e92020c041211d019e3a380f28083422c0f09088807f055c07181fb03aa44ea01bc0dd01ce48ac0fd9212806b45ac7de81fb228d00b68aa802d03c207a47fa402da012078c90b401f80d612a200bc06b10e10036096803f01de003401f80df01de00ac01680cd007e007c2bf857d006e006400d800f00fe01d4040850f023e01044c18073002e042cc1c8034808301ec95681a301fa0d5cab24037805a00ac066803b007e00dc05981be806f2a1494e402d808215fc016403182c6082a016c041005615d4078802d006200ec01f8037053e019c11d806d22ae07ec7d9406d808203bc015857501e200fc01b829f0afa007c084802d006200ec53880750bca004c022820b1dde0514c4b937f142602a4185803480cf044450f80ca806f3c2c78881f71e2500b60208031007603bc015803f003e0b4c2bf857d00e60ccc053803702861a142d497f3036a))) (q (ReplayFast.packedGroup 6 0x83413f84d9020605a465f930d02e6325c6638043092e03e40d880990a2257ec6518c5b00ae00642088c8a80931e6443f80d3117e23844b58f690ada040c65f930d0215003e822800f1556476a022c4531c1500de00a865e802700ac009403390fe066a018c179017100b60a192e303d900760158a0e800700cc00181f5003a2a84892401d83ea00c4015801d000600b40228a7101ed00b601690d0806300ac00190d1006200cc0fa80bf062200b2019c003001200ea018c003006201fc892402da26e07e484c401d8006012400e80ab09dd007600196bb276609e2001c003002a00cc0018015007603bc00e916b00e60a8200ec003003a03d40bd80150c561d7401b802d1d62040201bc1fb048900ceaa2803b003b041c8684003a1a2017401b805300d240149158003246a48ac0f4921f1eea02b496e814d0afa15fc919919b246241dc385881305ca007404093bb15da223200ec73521a246cc296801d1eda0db448482b1132e1edc4274003a00a07a490f8f75005615fc3aa80cb20ee00ec96e8f470a2215f48cd91b3246200cc39c836d000501a6029805d21a201a403d828f03aa079c911407b810600dc065807b015a4b747a380d5019e022c0ea8fc9202209b47cb408ba476467c13690b681073ac40ea8f7a80f7032c447406980a6017401b802b21a201ec2fd81b503024eecaac98a32aba003c925807b0bf600dc965806880f7404c0ea923c80d301a40ea90111f923e5c0a4828a80d348ec8cf9051216e0cec145405380ba00dc86880b72906014c03481ff051e1a1c13c4069806e03bc0159005245607a4047921f17861a1c00787d905b1017602e80ef005601a404181b500f6027c91a408381de0aaa034c05d01de00ac86885f9055606d202ec0ef00560b3c15581b5013e01a2001c27100ba090c0da9921209a04e40628113000622e40dc94a480f717fc2fb90e880df543c53d828080c3220c711405b80b6391a02ac02b02a206d402a80430056026c05f405f80362a82021c0df025a03dc13b802b002a03c4077805f0242047c021806101b5017e015939b027a005432f82db00de017c01d812d002a00ac0fc8041261a0674c13406f825a2a02032c1891a5101860308e6f17860384668406182fe220c09382e680a339bc0928e1e807b06146214039805602fa013d64f28150096229819e8003000400dc21700110006012801b00620054024823509de16ac96e800100720024073831526ea5f62012c01b0062005411a868504c600ac00081b500720aa4110401b80720054100857d0afe000400a8039040202643988f47087e053401581b5006207d40048217004e00f400d91cb23c61c34028401b854a006c0fb802480a31fb48d291e520e234e48f39727038209c43c28843132500f68e691ed20e647bc8d391bf23d6102c138806506da0adc4828907139600f2013c015004e034201ec7130f0a26b442187c4804b47348d191d123a60b74028840b24d200944da91d5322e00348e74001807200c400a800104a213dc10040398056005401a81b5000213dc2a880ec806b3d2400a91190aa217d4a3f80ef006a47242fb809f23a500d62a885f528fe075c88b40318422002200dd1b9237e09cc8514015805604b400d801500d604ec01a815b095209dc03d8030803705540da8015042a58dc035821b006a04ec0ad80ef0f0203cc04f80730e9a04b4438817b31460a5c437965f05225ae41fd94b71e020e54237801b2b0a15840bf8369000e061c0ba80e9031202c40a5401b806a04ec1504015805604ec00d80ef013e001c0aa813b02b6006c0778073011603cc3a6809f01861e0401a80e901ba04b400a401b827600d401e806100f600e40aa802b01ea056c07780b30036001c037802301d101be09d803d006a0184037807b9d363c4c0fd8f0a80df03d4096815502b600f4438886f0e4a15d40bd8035262e02cc17882c9107d018609d8082807b04b401a813b04ee00f403d8fbc807b04ec0ad80608073055401581b5025a00d409d815b2f6651ec42d857f000e00f40308276806b0864037401b9dde006cb044023801203bc01a82d3019a008c0aa815b027606d40fe87811f6a431c789809116ca2d740de8ba92236518c07e4023806a0b4c004822d044e008c1f9953f253e03ec01f4023801208b401a82d3004600e44338625103e055c749842f2f6100e601a82d3001203bc01c93011d2500e601a802305a6502407d80048047002401a81b500723a4c040948500460b947cc8fb10bf23eca040c0fb1e8d00e601a82d302ad00d600480ef006a089c07d8039259600fc03980d8807303ec0048227029a03bc01c4035801207d40ad813b006a01840968fbd034e027403dd16b03d24552030c87f099900d60aa81b502760024077812d01ea00d43c080c301e6027c039874d000e037400ac2a1061a0c0c02d801500c100d60048277014a15f47a38035001206240148093037a016c22f8225063221bc969887080b7220c7244039828606440cd800d001e00e406c812f2b7e524c01181b4807303ec0a685750afa01cc01f811d0ba61f647894029910635b2004c0fb00110086070917f2bc90056206840b2175002600a84f700023d1c21f8021005602140038029001206d2010c0bd087900560778015013e00ac0378020802b01bc01580150043) (q (ReplayFast.packedGroup 6 0x230c4a288bf11c2002401184951442011425d400980020b9c0044005800a03bc007405581de016a028c0ef00a100f6077803c805703bc03240278056009a027c0ef00cd01365708004808f03bc0be404380565e5a01fc091000900d6047800480635cb4002402f81de027a011d70b0009007e015950e8033043c002401381c20012008c0ef1bdd00360a08004801703bc70f400981de3342001c0ef1cdd0006035802b00060024000803b0016004462d800d192e124407d8cd5011232fc02e81ab010100360a680110006002c0068131261a18ac07d801f010232fa006c0ef000a00440018cd10016002462d800100763354bb4804d1916328c25983c1125231a404693db08ae24fc0b5958f01ae32a407d800d005d00460058009000a04240e1400b8056000401d8003001232dc689995b127e250492b88e1021a5ee40da8e6100e639c2000c02b01de000c00480011cde32dc689802332b606a449f92572fde39c2000c0fb00120004077800501c25c2c24a88e511c2230c48b89410016070c570814132b611e45878105012234a466e8a690c0a339a005c0052e1623844a081c332b622b2000c14d01de00ac00280fb002a04c400680030012334462d8023094606a466a86b12ed25bf4bf7807919161ed492b8c7d127e130c2608491192e04d423f8063007e09ac0008c68801300ac00180090022002cbd98135036a004c00c8ca3192e096c66a4019af6609a40028d3f0385004e015800b036a5ecc71887e91ce100460778005029a00ac00480fb04d208e4001803b011e00447378cb71bae125437e893f128a4954461813f020a099493080191ce100460778005029a00ac00480fb0076023c0018269047200446688c8b002624fc4a29255118604fc082826524c2335400cc4b5289a1eec06081b51f7215dc5164013a7b6130c37e923f18d2042cc628ca3052220f400c4011800a023c0db4009800a09a4001801101f60024005803b011e004c016c1b70009004e7308dd70d2a04aa004c14d01de00ac0028269006e04c400680090076023c08891191f660ebc63185e5004e047c023805f00fe051484693c301c204ca004c02b006e06d4004857500ba010c0578035012d00260a6803704721a2400985b5039200240ca4013829a00dc098800d04724c5c1424011800a000c65b82691916128465f801101f6002c01d808f03560204018924b3146071c64b4011829a000c65b8cbf00da03ec01b810303d604c402e823a800703ec002802b03a200ec027802d00de004405c8071098a000c006802b000a07440278011017201c4001812d00560534077800503a2013c00880b900ea048403681f1046e015400981af0ba634a42bb976280df00140e8803b009e00b403681f1011e3ecc00281d10076023c08d402d805603bc00281d1046e05cc5168119005a15d404f8146809f00ac077800503a2013c07d87a700de01ec3048a71017201c4312809f01bd01ee07d806f0f4e00fe06c8153007d01be015804f01f61e9c11b812d00d2000c03782a0809f01ec07d80050056074401d806d006e023c0f88013009e346a03dc005005603bc03681d101f600dc0f5803b0f4e023c009807b1a260a743048a7100a901ee015800503a200ec047804f82423eca009c0050056023c12b81b11f6605448624005805600145dd807b1742004c09a803a802703bc0158013000a2eec03d8ba113062d74bf6823902fe2edc5e189a5171201f45d484b51f820f040ae9785064e013c198407d81de00ac0028bbb00f62e844c18b5d176e1a5c41e817f178a113446a97cd127e05a492a81d9018d01ee077802b002608e45e284a502fe00145dd8bb7079a01ec5d4807d0076077c2248b5d036a28b42bc811480fb03bc015807b17521114248801302fe2f1450180ea80f703bc0158013178a12940bf8bb72f6612d401d82f703be2d72009c0ef005605fc5e28bb717862d94358807b16ba12544d2825f12ea2e245cb8013174252bc2228b7911e62ea2009c0ef00562f145e18b6500f61ac45ae849512ea2e5c5db817f134a2e2412f807d00c623cc009803a80fb03bc0158b6500f62edc0bf8bc316ba26945c48bc504be00145dd80c901c6091c5bc407b81de00ac0bf8bc5000a2eec024803b01062e842f88199177e5dac5d4400580562f14077802b1786220c2db8bb7000a01244b1803b01f6040c03e8244800b03bc0158bc311062d7424a8005007604a4bdc400581de00ac5e1888316ba125425285b7176e005407d805d020644ec0f581b50016001415d80230d6206a403d40838056124404440818206091203ec02b02c901ee12b807c80e705cc294402d805a0252034c0f52a910176035819680b30054115401d81de35a200dc01b0039015e00a820280a703bc3c0404980560332018c45304c100061ca8059000200ac0184021910639c200cc2411f81003e01580ff10fe02a40078e6f19a236d434b8f6911ca238c461897901a6053c0ac8e871cfa169c00c400f805602a443f80fb011e003c6ce8cb70936081c0b781711c164c34730400f805621fc07d808f015203fc0078c7d009216dc165816f00410126c5182871b49006631581f502e2171c41381cb077d003e015862b10fe023c65480ff0fae1e6400788b32d52012406988bf118223844c2896b11b23da408b856d041e) (ReplayFast.packedGroup 4 0x7d8003000200dc0054001800a000443f8016800b002c0a780150006628c006800f002200141ab929d004e001c06d8041001200f2003c00f0016053c00a800331460034008803905ea01dc00086110c1e01a4779843d000e3c0c20a80548023053c00a803b006a3a6c0348276800b005401d8001010e4a74002400f80163c14034800d0006053cc5180f0801b000c005814f002a000443f82cf005e09f4029804f05d25aac37a804b04ba20fc006800f00362b0400f80431425003e005814f002a00ec01a8faa801b000443f95c7072a0042004c0010012220c0098e70801701ac01980008007000443f81a1000221fc006930d00da006401580030012012401d802500c2002a001c001001a21fc07d806d261a000c00c810900561254007803b004600b446f88e1010a00fc92b894127d64fb425d80550352110c02c8191004200a400e40218572029cb14400f806a00b400740198286000443f80fb261a015c129803b001200d40f88495003200c40104019808e0142006c00d000221fc0e280490002004601580010012004400c804d00050046000820900210036000887f01f6050c01d803503364c34540800c801f344c0128e0a801b0024007800d0026000e0108002801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40308 : (runProg 6 (evenMask 217) (s40308,get4 s40308 0) p40308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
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
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have good : Claims4 f s40308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u104 Z2880 104),Z6864,(R u1 Z3 1)⟩,⟨Z575,Z3959,Z7703,Z575⟩,⟨(R Z1358 u94 94),Z4969,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2211,(R (R Z5614 u60 60) u124 124),Z2211,Z2211⟩⟩,⟨⟨(R u65 Z130 65),Z3272,Z7187,(R u65 Z130 65)⟩,⟨Z894,Z4274,Z894,Z894⟩,⟨(R u29 Z1483 29),Z5102,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5853,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3496,(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z298 u102 102)⟩,⟨Z1027,(R (R Z4620 u102 102) u127 127),Z1027,Z1027⟩,⟨(R Z1791 u39 39),Z5252,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,Z3716,Z7490,Z489⟩,⟨Z1182,Z4803,Z1182,Z1182⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5438,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2679 u124 124),(R (R Z6716 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2934 113),(R (R Z6933 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z607,Z4065,Z7782,Z607⟩,⟨Z1388,(R Z5001 u127 127),Z1388,Z1388⟩,⟨Z2237,(R Z5649 u127 127),Z2237,Z2237⟩⟩,⟨⟨Z173,Z3333,Z7209,Z173⟩,⟨Z930,(R (R Z4360 u60 60) u124 124),Z930,Z930⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5133,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2362 109),Z5986,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z334,Z3540,(R (R (R Z7431 u16 16) u24 24) u80 80),Z334⟩,⟨(R u29 Z1044 29),(R (R Z4698 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z5300 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2551 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,Z3760,(R Z7567 u24 24),Z508⟩,⟨Z1239,(R (R Z4835 u60 60) u124 124),Z1239,Z1239⟩,⟨(R u104 Z2076 104),Z5488,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2758 u62 62),Z6772,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,(R Z6975 u24 24),(R u1 Z45 1)⟩,⟨(R Z692 u16 16),(R Z4154 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,(R (R Z5048 u60 60) u124 124),Z1412,Z1412⟩,⟨(R Z2265 u60 60),(R Z5697 u127 127),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z193,Z3394,(R (R Z7297 u16 16) u80 80),Z193⟩,⟨Z971,Z4443,Z971,Z971⟩,⟨(R u32 (R (R Z1630 u16 16) u24 24) 32),(R Z5177 u127 127),(R u32 (R (R Z1630 u16 16) u24 24) 32),(R u32 (R (R Z1630 u16 16) u24 24) 32)⟩,⟨Z2447,Z6074,Z2447,Z2447⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3615,(R (R Z7449 u16 16) u80 80),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1118 u24 24),Z4739,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1855 104),Z5347,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2589 49),Z6422,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z534,Z3810,(R Z7638 u24 24),Z534⟩,⟨(R u93 Z1281 93),(R (R Z4895 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5525,Z2156,Z2156⟩,⟨(R Z2808 u39 39),(R Z6794 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u45 (R u29 Z3121 29) 45),(R (R Z7073 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z767,Z4198,Z767,Z767⟩,⟨Z1453,Z5078,Z1453,Z1453⟩,⟨(R Z2293 u124 124),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z262,Z3452,Z7346,Z262⟩,⟨Z1003,(R (R Z4578 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1730,Z5208,Z1730,Z1730⟩,⟨(R u49 Z2495 49),Z6182,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3651,(R (R Z7473 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R Z1146 u94 94),Z4772,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5405 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2649 u60 60),Z6542,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z555,Z3848,(R Z7667 u24 24),Z555⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨Z2178,(R Z5571 u127 127),Z2178,Z2178⟩,⟨(R Z2862 u24 24),(R Z6828 u24 24),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2884,Z6873,(R u1 Z11 1)⟩,⟨Z585,(R Z4013 u102 102),Z7717,Z585⟩,⟨Z1368,(R Z4978 u127 127),Z1368,Z1368⟩,⟨Z2219,(R Z5621 u102 102),Z2219,Z2219⟩⟩,⟨⟨Z147,(R u126 Z3304 126),(R (R Z7192 u16 16) u80 80),Z147⟩,⟨Z905,Z4294,Z905,Z905⟩,⟨(R u93 Z1493 93),Z5110,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5859 u127 127),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z303,Z3503,(R (R Z7416 u16 16) u80 80),Z303⟩,⟨Z1031,Z4655,Z1031,Z1031⟩,⟨Z1800,(R Z5268 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z496,Z3725,(R Z7501 u24 24),Z496⟩,⟨Z1195,(R (R Z4810 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u103 Z2016 103),Z5447,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2708 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2966,(R (R Z6937 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z614 u80 80),(R (R Z4110 u60 60) u124 124),Z7821,(R Z614 u80 80)⟩,⟨Z1392,(R Z5020 u127 127),Z1392,Z1392⟩,⟨Z2241,(R (R Z5669 u60 60) u124 124),Z2241,Z2241⟩⟩,⟨⟨Z178,Z3351,Z7239,Z178⟩,⟨Z934,(R Z4386 u102 102),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5150,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z6006,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3574,(R (R Z7435 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u93 Z1077 93),(R (R Z4710 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1841 u40 40),(R (R Z5307 u60 60) u124 124),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z3764,(R Z7576 u24 24),Z512⟩,⟨(R Z1248 u96 96),(R (R Z4846 u60 60) u124 124),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u109 Z2110 109),Z5495,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2769 126),(R (R Z6780 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3017,(R Z6979 u24 24),(R u65 Z65 65)⟩,⟨Z696,Z4165,Z696,Z696⟩,⟨Z1416,Z5059,Z1416,Z1416⟩,⟨Z2270,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2270,Z2270⟩⟩,⟨⟨(R u65 Z221 65),Z3412,(R (R Z7302 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z983,(R (R Z4459 u60 60) u124 124),Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5182 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6102,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z385,Z3619,(R (R Z7454 u16 16) u80 80),Z385⟩,⟨Z1124,(R Z4750 u127 127),Z1124,Z1124⟩,⟨Z1859,Z5358,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z539,Z3820,(R Z7643 u24 24),Z539⟩,⟨(R u93 Z1293 93),Z4905,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,(R Z5531 u127 127),Z2161,Z2161⟩,⟨Z2817,Z6805,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z3198 126),(R (R Z7078 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z774 u80 80),(R Z4219 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5085 u60 60) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z5806 u102 102) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z267,Z3458,Z7382,Z267⟩,⟨(R Z1010 u24 24),(R Z4588 u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1737,(R Z5221 u127 127),Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6206,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z3671,(R (R Z7477 u16 16) u80 80),Z459⟩,⟨Z1165,Z4784,Z1165,Z1165⟩,⟨(R Z1945 u40 40),(R (R Z5412 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2653 u60 60),Z6562,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z559,Z3856,(R Z7672 u24 24),Z559⟩,⟨Z1335,(R (R Z4934 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2183,Z5577,Z2183,Z2183⟩,⟨Z2867,Z6833,Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2893,Z6882,(R u65 Z20 65)⟩,⟨Z593,(R (R Z4039 u60 60) u124 124),Z7748,Z593⟩,⟨Z1375,Z4985,Z1375,Z1375⟩,⟨Z2224,Z5638,Z2224,Z2224⟩⟩,⟨⟨Z160,Z3319,(R (R Z7197 u16 16) u80 80),Z160⟩,⟨Z920,Z4314,Z920,Z920⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5118 u102 102),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2333 45),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z314,Z3527,(R (R Z7422 u16 16) u80 80),Z314⟩,⟨Z1035,(R (R Z4664 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1815,(R Z5279 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2527 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z500,Z3733,(R Z7511 u24 24),Z500⟩,⟨Z1199,(R Z4817 u102 102),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5464 u102 102),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2734,Z6753,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2971 u62 62),(R (R Z6942 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z618,(R Z4120 u127 127),Z7829,Z618⟩,⟨Z1396,(R Z5025 u102 102),Z1396,Z1396⟩,⟨Z2246,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2246,Z2246⟩⟩,⟨⟨Z184,Z3359,Z7273,Z184⟩,⟨Z958,(R (R Z4409 u60 60) u124 124),Z958,Z958⟩,⟨(R u29 Z1569 29),(R Z5158 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z6026,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3585,(R (R Z7440 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1091,(R Z4720 u127 127),Z1091,Z1091⟩,⟨Z1847,Z5317,Z1847,Z1847⟩,⟨Z2575,Z6374,Z2575,Z2575⟩⟩,⟨⟨Z519,Z3773,Z7613,Z519⟩,⟨(R Z1252 u96 96),(R (R Z4865 u60 60) u124 124),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R u109 Z2122 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2778 126),(R (R Z6784 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3023 u60 60),Z7026,(R u65 Z69 65)⟩,⟨(R (R Z720 u80 80) u94 94),(R (R Z4178 u60 60) u124 124),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u32 Z1424 32),(R Z5064 u102 102),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2277,Z5770,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z233 65),Z3424,(R (R Z7306 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z988,(R (R Z4501 u60 60) u124 124),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5187 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2469 104),Z6126,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3637,(R (R Z7458 u16 16) u80 80),(R u104 Z392 104)⟩,⟨Z1131,Z4754,Z1131,Z1131⟩,⟨(R u104 Z1863 104),Z5377,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2613 113),(R Z6485 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z544,Z3825,(R Z7648 u24 24),Z544⟩,⟨Z1310,(R Z4912 u102 102),Z1310,Z1310⟩,⟨Z2170,(R Z5552 u102 102),Z2170,Z2170⟩,⟨(R u103 Z2829 103),Z6812,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R Z7111 u24 24),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1470 29),Z5090,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z284,Z3464,(R (R Z7401 u16 16) u80 80),Z284⟩,⟨Z1019,(R Z4603 u102 102),Z1019,Z1019⟩,⟨(R Z1761 u102 102),Z5230,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2510 113),Z6226,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z472,Z3677,(R (R Z7482 u16 16) u80 80),Z472⟩,⟨(R Z1170 u24 24),(R Z4790 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1949,Z5421,Z1949,Z1949⟩,⟨Z2664,Z6638,Z2664,Z2664⟩⟩,⟨⟨Z563,Z3875,(R Z7677 u24 24),Z563⟩,⟨Z1343,(R (R Z4949 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2187,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2187,Z2187⟩,⟨(R u104 Z2872 104),Z6842,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2921 113),(R Z6905 u24 24),(R u65 Z24 65)⟩,⟨Z600,(R Z4048 u127 127),Z7776,Z600⟩,⟨Z1382,(R Z4993 u102 102),Z1382,Z1382⟩,⟨Z2231,Z5643,Z2231,Z2231⟩⟩,⟨⟨Z165,Z3325,(R (R Z7201 u16 16) u80 80),Z165⟩,⟨Z924,Z4345,Z924,Z924⟩,⟨(R u29 Z1506 29),(R Z5126 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z5966,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z329,Z3533,(R (R (R Z7427 u16 16) u24 24) u80 80),Z329⟩,⟨Z1039,(R (R Z4684 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1822,Z5293,Z1822,Z1822⟩,⟨(R u49 Z2531 49),(R (R Z6335 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z504,Z3741,Z7547,Z504⟩,⟨Z1231,(R Z4825 u127 127),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5475 u102 102),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2750,(R (R Z6764 u16 16) u80 80),Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z2989 126),Z6961,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4126,Z7834,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1408,(R (R Z5039 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2253,(R Z5692 u127 127),Z2253,Z2253⟩⟩,⟨⟨Z189,Z3388,(R (R Z7293 u16 16) u80 80),Z189⟩,⟨Z967,(R Z4418 u127 127),Z967,Z967⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5164 u102 102) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6046,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z354,Z3595,(R (R Z7444 u16 16) u80 80),Z354⟩,⟨Z1113,Z4733,Z1113,Z1113⟩,⟨(R u104 Z1851 104),Z5330,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2579 49),Z6398,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z528,Z3795,(R Z7633 u24 24),Z528⟩,⟨(R u29 Z1260 29),(R (R Z4875 u102 102) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2145,(R Z5512 u102 102),Z2145,Z2145⟩,⟨Z2791,(R (R Z6789 u16 16) u80 80),Z2791,Z2791⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3047 u124 124) u127 127),(R (R Z7069 u16 16) u80 80),Z88⟩,⟨Z741,(R Z4187 u127 127),Z741,Z741⟩,⟨(R Z1437 u60 60),Z5069,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2286,(R (R Z5783 u60 60) u124 124),Z2286,Z2286⟩⟩,⟨⟨Z255,Z3434,(R Z7332 u24 24),Z255⟩,⟨Z993,(R Z4510 u127 127),Z993,Z993⟩,⟨Z1712,Z5198,Z1712,Z1712⟩,⟨(R Z2484 u80 80),Z6158,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),Z3644,(R (R Z7469 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1140,Z4761,Z1140,Z1140⟩,⟨(R u45 Z1879 45),(R Z5385 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),Z6518,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z548,Z3830,(R Z7654 u24 24),Z548⟩,⟨Z1321,Z4917,Z1321,Z1321⟩,⟨Z2174,(R (R Z5558 u102 102) u127 127),Z2174,Z2174⟩,⟨Z2841,(R Z6819 u24 24),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3234,Z7158,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4250 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),Z5096,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z294,Z3489,(R (R Z7406 u16 16) u80 80),Z294⟩,⟨Z1023,(R (R (R Z4611 u60 60) u102 102) u124 124),Z1023,Z1023⟩,⟨(R Z1786 u39 39),Z5241,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6266,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z479,Z3710,(R (R Z7486 u16 16) u80 80),Z479⟩,⟨Z1178,(R (R Z4796 u60 60) u124 124),Z1178,Z1178⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5426,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2675 u124 124),Z6666,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z568,Z3883,Z7691,Z568⟩,⟨Z1353,Z4960,Z1353,Z1353⟩,⟨Z2198,(R (R Z5595 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u104 Z2876 104),Z6850,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2881,Z6867,(R u1 Z5 1)⟩,⟨Z579,(R (R Z3962 u60 60) u124 124),Z7704,Z579⟩,⟨(R Z1359 u94 94),(R Z4970 u102 102),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2215,(R Z5618 u102 102),Z2215,Z2215⟩⟩,⟨⟨Z139,(R u32 Z3273 32),(R (R Z7189 u16 16) u80 80),Z139⟩,⟨Z900,Z4275,Z900,Z900⟩,⟨(R u93 Z1489 93),Z5103,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z299 u102 102),Z3498,(R (R Z7412 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1028,Z4649,Z1028,Z1028⟩,⟨(R u103 Z1796 103),Z5253,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z491,Z3719,Z7495,Z491⟩,⟨Z1183,(R Z4804 u102 102),Z1183,Z1183⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5439,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R Z2680 u124 124),(R Z6719 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2939 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u65 Z29 65)⟩,⟨Z611,Z4072,Z7786,Z611⟩,⟨Z1389,Z5014,Z1389,Z1389⟩,⟨Z2238,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2238,Z2238⟩⟩,⟨⟨Z175,Z3335,(R Z7227 u24 24),Z175⟩,⟨Z931,(R Z4366 u127 127),Z931,Z931⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5135 u60 60) u124 124),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5990,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u103 Z335 103),Z3564,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u103 Z335 103)⟩,⟨(R u29 Z1051 29),(R (R Z4699 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,(R Z5302 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R (R Z6345 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z3761,(R Z7568 u24 24),Z509⟩,⟨Z1240,(R Z4837 u127 127),Z1240,Z1240⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5489,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2760 u62 62),Z6774,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3011,(R Z6976 u24 24),(R u65 Z62 65)⟩,⟨(R Z693 u16 16),(R Z4156 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1413,(R (R Z5051 u60 60) u124 124),Z1413,Z1413⟩,⟨(R Z2266 u60 60),(R (R Z5699 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z194,Z3395,(R (R Z7298 u16 16) u80 80),Z194⟩,⟨Z979,Z4450,Z979,Z979⟩,⟨(R u32 (R (R Z1631 u16 16) u24 24) 32),Z5178,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u32 (R (R Z1631 u16 16) u24 24) 32)⟩,⟨(R Z2456 u40 40),Z6078,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z380,Z3616,(R (R Z7450 u16 16) u80 80),Z380⟩,⟨(R Z1119 u24 24),Z4741,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 Z1856 104),Z5348,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z535,Z3811,(R Z7640 u24 24),Z535⟩,⟨(R u93 Z1286 93),(R (R Z4898 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z5526,Z2157,Z2157⟩,⟨(R Z2810 u39 39),Z6795,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7075 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z771 u80 80),Z4202,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1460 u96 96),(R Z5079 u102 102),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R Z2294 u124 124),(R (R Z5801 u102 102) u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z263,Z3454,Z7347,Z263⟩,⟨Z1004,(R (R Z4579 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1731,(R Z5213 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2496 49),(R Z6186 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3654,(R (R Z7474 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R Z1147 u94 94),(R Z4775 u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1930,(R Z5407 u127 127),Z1930,Z1930⟩,⟨(R Z2650 u60 60),Z6546,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z556,Z3853,(R Z7668 u24 24),Z556⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨Z2179,Z5572,Z2179,Z2179⟩,⟨(R (R Z2864 u24 24) u40 40),Z6829,(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u104 Z2885 104),Z6874,(R u1 Z12 1)⟩,⟨(R Z588 u16 16),Z4034,Z7734,(R Z588 u16 16)⟩,⟨Z1369,Z4979,Z1369,Z1369⟩,⟨Z2220,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2220,Z2220⟩⟩,⟨⟨Z148,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z7193 u16 16) u80 80),Z148⟩,⟨Z906,Z4298,Z906,Z906⟩,⟨(R u93 Z1494 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2329,Z2329⟩⟩,⟨⟨Z305,Z3505,(R (R Z7417 u16 16) u80 80),Z305⟩,⟨Z1032,Z4659,Z1032,Z1032⟩,⟨(R u103 Z1808 103),(R (R Z5274 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z497,Z3726,(R Z7503 u24 24),Z497⟩,⟨Z1196,(R Z4812 u127 127),Z1196,Z1196⟩,⟨(R u103 Z2019 103),Z5448,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2713 113),Z6743,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2967 u60 60) u62 62),(R (R Z6939 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z615,(R (R Z4111 u60 60) u124 124),Z7822,Z615⟩,⟨Z1393,(R Z5022 u102 102),Z1393,Z1393⟩,⟨Z2242,(R Z5671 u127 127),Z2242,Z2242⟩⟩,⟨⟨Z179,Z3352,Z7241,Z179⟩,⟨Z936,Z4402,Z936,Z936⟩,⟨(R u29 Z1566 29),Z5153,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z6014,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3575,(R (R Z7437 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u93 Z1082 93),(R (R Z4711 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u40 40),(R Z5309 u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2556 113),Z6358,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z513,Z3765,(R Z7577 u24 24),Z513⟩,⟨(R Z1249 u96 96),(R Z4848 u127 127),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u109 Z2115 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2771 126),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3018,Z7017,(R u65 Z66 65)⟩,⟨Z715,Z4170,Z715,Z715⟩,⟨(R u32 Z1418 32),Z5060,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2272,(R Z5754 u102 102),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z226 65),Z3417,(R (R Z7303 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z984,(R (R Z4460 u60 60) u124 124),Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5183,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6110 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3620,(R (R Z7455 u16 16) u80 80),(R u104 Z386 104)⟩,⟨Z1125,Z4751,Z1125,Z1125⟩,⟨Z1860,(R (R Z5360 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6446,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z541,Z3821,(R Z7645 u24 24),Z541⟩,⟨Z1304,Z4906,Z1304,Z1304⟩,⟨Z2164,Z5546,Z2164,Z2164⟩,⟨(R u103 Z2819 103),(R Z6806 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 (R Z3205 u125 125) 126),(R (R Z7080 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z776,(R Z4220 u102 102),Z776,Z776⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5087 u127 127),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2303 45),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z275,Z3460,(R (R Z7398 u16 16) u80 80),Z275⟩,⟨Z1016,(R Z4595 u102 102),Z1016,Z1016⟩,⟨Z1758,(R Z5226 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2507 113),Z6210,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z466,Z3672,(R (R Z7478 u16 16) u80 80),Z466⟩,⟨Z1166,Z4785,Z1166,Z1166⟩,⟨(R Z1946 u40 40),(R Z5414 u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2654 u60 60),Z6574,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z560,Z3861,(R Z7673 u24 24),Z560⟩,⟨Z1337,(R Z4936 u127 127),Z1337,Z1337⟩,⟨Z2184,(R (R Z5578 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2868,Z6838,Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u49 Z2895 49),Z6883,(R u65 Z21 65)⟩,⟨Z594,(R (R Z4040 u60 60) u124 124),Z7753,Z594⟩,⟨Z1376,Z4987,Z1376,Z1376⟩,⟨Z2225,Z5639,Z2225,Z2225⟩⟩,⟨⟨Z162,Z3320,(R (R Z7198 u16 16) u80 80),Z162⟩,⟨Z921,Z4318,Z921,Z921⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5121,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 Z2334 45),Z5954,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3528,(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z323 u39 39)⟩,⟨Z1036,(R Z4672 u127 127),Z1036,Z1036⟩,⟨Z1818,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z3735,Z7516,Z501⟩,⟨Z1200,Z4819,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5467,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2737,Z6757,Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2972 u60 60) u62 62),(R (R Z6943 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4122,Z7831,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1402,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1402,Z1402⟩,⟨Z2247,(R (R Z5679 u102 102) u127 127),Z2247,Z2247⟩⟩,⟨⟨Z185,Z3382,Z7277,Z185⟩,⟨Z959,(R (R Z4410 u60 60) u124 124),Z959,Z959⟩,⟨(R u93 Z1590 93),(R Z5159 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3589,(R (R Z7441 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1095,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1095,Z1095⟩,⟨Z1848,(R Z5318 u102 102),Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6378,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3774,Z7617,Z522⟩,⟨(R Z1253 u96 96),(R Z4869 u102 102),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u109 Z2128 109),(R Z5502 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2783 u102 102),(R (R Z6786 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3041,(R (R Z7038 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R (R Z721 u80 80) u94 94),(R (R Z4179 u60 60) u124 124),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u32 Z1425 32),Z5066,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2279,(R (R Z5771 u60 60) u124 124),Z2279,Z2279⟩⟩,⟨⟨(R u65 Z239 65),Z3427,(R Z7320 u24 24),(R u65 Z239 65)⟩,⟨Z989,(R (R Z4502 u60 60) u124 124),Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5189 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2472 104),Z6130,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u104 Z395 104),Z3639,(R (R Z7459 u16 16) u80 80),(R u104 Z395 104)⟩,⟨Z1133,Z4755,Z1133,Z1133⟩,⟨Z1864,Z5378,Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6494,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z545,Z3826,(R Z7650 u24 24),Z545⟩,⟨Z1315,Z4914,Z1315,Z1315⟩,⟨Z2171,(R Z5553 u102 102),Z2171,Z2171⟩,⟨(R u103 Z2832 103),Z6813,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7112 u24 24),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4242 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1471 29),Z5092,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z285,Z3465,(R (R Z7402 u16 16) u80 80),Z285⟩,⟨Z1020,(R Z4604 u102 102),Z1020,Z1020⟩,⟨Z1762,(R (R Z5232 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2511 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z475,Z3679,(R (R Z7483 u16 16) u80 80),Z475⟩,⟨(R Z1172 u24 24),Z4792,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1950 u40 40),(R Z5422 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2667,Z6642,Z2667,Z2667⟩⟩,⟨⟨Z564,Z3880,(R Z7684 u24 24),Z564⟩,⟨Z1347,(R Z4951 u127 127),Z1347,Z1347⟩,⟨Z2188,Z5592,Z2188,Z2188⟩,⟨Z2873,Z6843,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u113 Z2927 113),(R (R Z6917 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z601,Z4050,Z7777,Z601⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨Z2232,(R (R Z5644 u60 60) u124 124),Z2232,Z2232⟩⟩,⟨⟨Z166,Z3326,Z7205,Z166⟩,⟨Z926,Z4350,Z926,Z926⟩,⟨(R u29 Z1508 29),(R Z5129 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5970 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3534,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u103 Z330 103)⟩,⟨Z1040,(R Z4689 u127 127),Z1040,Z1040⟩,⟨Z1826,(R (R Z5295 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z505,Z3756,Z7551,Z505⟩,⟨Z1233,Z4831,Z1233,Z1233⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5476 u102 102),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2753,Z6766,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2990 126),(R Z6971 u24 24),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4130,Z7841,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,(R Z5041 u127 127),Z1409,Z1409⟩,⟨Z2255,Z5693,Z2255,Z2255⟩⟩,⟨⟨Z190,Z3390,(R (R Z7294 u16 16) u80 80),Z190⟩,⟨Z968,(R Z4419 u127 127),Z968,Z968⟩,⟨(R u32 (R (R Z1627 u16 16) u24 24) 32),Z5172,(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u32 (R (R Z1627 u16 16) u24 24) 32)⟩,⟨(R u109 Z2421 109),(R Z6054 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3596,(R (R Z7446 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1114,Z4735,Z1114,Z1114⟩,⟨Z1852,Z5335,Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z6406,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z530,Z3797,(R Z7634 u24 24),Z530⟩,⟨(R u29 Z1266 29),(R (R Z4886 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2150,Z5516,Z2150,Z2150⟩,⟨Z2796,(R (R Z6791 u16 16) u80 80),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3048 u124 124) u127 127),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u1 Z89 1)⟩,⟨(R Z746 u16 16),(R Z4188 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1441,(R (R Z5070 u60 60) u124 124),Z1441,Z1441⟩,⟨(R Z2289 u124 124),(R (R (R Z5787 u60 60) u124 124) u127 127),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z256,Z3437,(R Z7341 u24 24),Z256⟩,⟨Z997,(R Z4511 u127 127),Z997,Z997⟩,⟨Z1723,Z5203,Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3645,(R (R Z7470 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R Z1142 u94 94),Z4763,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1880 45),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2626,Z6533,Z2626,Z2626⟩⟩,⟨⟨Z550,Z3832,(R Z7655 u24 24),Z550⟩,⟨Z1322,(R (R Z4918 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2175,Z5566,Z2175,Z2175⟩,⟨Z2842,(R Z6820 u24 24),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3235,(R (R Z7173 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4252 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1475 29),Z5097,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),(R Z5846 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3491,(R (R Z7407 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1024,(R (R (R Z4612 u60 60) u102 102) u124 124),Z1024,Z1024⟩,⟨(R Z1787 u39 39),Z5242,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z6270,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3712,(R (R Z7487 u16 16) u80 80),Z483⟩,⟨Z1179,(R Z4798 u127 127),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5428 u60 60) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2676 u124 124),Z6670,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z569,Z3884,Z7696,Z569⟩,⟨(R Z1354 u94 94),Z4962,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2199,(R Z5597 u127 127),Z2199,Z2199⟩,⟨Z2877,Z6851,Z2877,Z2877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u104 Z2882 104),Z6868,(R u1 Z9 1)⟩,⟨Z580,Z3984,Z7712,Z580⟩,⟨Z1360,Z4974,Z1360,Z1360⟩,⟨Z2217,(R Z5619 u102 102),Z2217,Z2217⟩⟩,⟨⟨Z141,(R u32 Z3274 32),(R (R (R Z7190 u16 16) u24 24) u80 80),Z141⟩,⟨Z901,Z4276,Z901,Z901⟩,⟨(R u93 Z1490 93),(R Z5106 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z5856 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3500,(R (R Z7413 u16 16) u80 80),Z300⟩,⟨Z1029,Z4651,Z1029,Z1029⟩,⟨(R u103 Z1798 103),(R (R Z5255 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z492,Z3722,Z7496,Z492⟩,⟨Z1191,Z4806,Z1191,Z1191⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5440 u60 60) u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u49 Z2682 49),Z6726,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2942 u125 125),(R (R Z6935 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z612 u80 80),(R Z4086 u102 102),Z7796,(R Z612 u80 80)⟩,⟨Z1390,Z5016,Z1390,Z1390⟩,⟨Z2239,Z5667,Z2239,Z2239⟩⟩,⟨⟨Z176,Z3337,(R Z7237 u24 24),Z176⟩,⟨Z932,(R Z4367 u127 127),Z932,Z932⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5137 u127 127),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2382,Z5994,Z2382,Z2382⟩⟩,⟨⟨(R u103 Z336 103),Z3566,(R (R (R Z7433 u16 16) u24 24) u80 80),(R u103 Z336 103)⟩,⟨(R u93 Z1070 93),(R (R Z4700 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5304 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z3762,(R Z7571 u24 24),Z510⟩,⟨Z1243,Z4844,Z1243,Z1243⟩,⟨Z2083,(R (R Z5491 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u126 Z2762 126),Z6778,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3012,(R Z6977 u24 24),(R u65 Z63 65)⟩,⟨(R Z694 u16 16),Z4162,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u32 Z1414 32),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2268 u60 60),(R Z5701 u127 127),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3397,(R (R Z7300 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z980,Z4455,Z980,Z980⟩,⟨(R u32 (R (R Z1632 u16 16) u24 24) 32),Z5179,(R u32 (R (R Z1632 u16 16) u24 24) 32),(R u32 (R (R Z1632 u16 16) u24 24) 32)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6090,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z382,Z3617,(R (R Z7451 u16 16) u80 80),Z382⟩,⟨(R Z1121 u24 24),Z4744,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 Z1857 104),(R (R Z5349 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z536,Z3813,(R Z7641 u24 24),Z536⟩,⟨(R u93 Z1287 93),(R (R (R Z4902 u60 60) u124 124) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z5527,Z2158,Z2158⟩,⟨(R Z2813 u39 39),Z6800,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z3195 126),(R (R Z7076 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z772 u80 80),Z4216,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5081,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2297 45),(R Z5803 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z264,Z3455,Z7351,Z264⟩,⟨Z1005,(R (R Z4580 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1735,Z5217,Z1735,Z1735⟩,⟨(R u49 Z2499 49),Z6190,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3656,(R (R Z7475 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1148,(R (R Z4781 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1931,(R (R Z5409 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2651,Z6554,Z2651,Z2651⟩⟩,⟨⟨Z557,Z3854,(R Z7669 u24 24),Z557⟩,⟨Z1329,(R Z4928 u102 102),Z1329,Z1329⟩,⟨Z2180,(R (R Z5574 u60 60) u124 124),Z2180,Z2180⟩,⟨(R (R Z2865 u24 24) u40 40),Z6830,(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u104 Z2886 104),Z6875,(R u1 Z18 1)⟩,⟨(R Z590 u16 16),(R (R Z4037 u60 60) u124 124),Z7735,(R Z590 u16 16)⟩,⟨Z1370,Z4981,Z1370,Z1370⟩,⟨Z2222,(R (R Z5624 u102 102) u127 127),Z2222,Z2222⟩⟩,⟨⟨Z158,Z3317,(R (R Z7195 u16 16) u80 80),Z158⟩,⟨Z907,(R (R Z4302 u60 60) u124 124),Z907,Z907⟩,⟨(R u93 Z1496 93),(R Z5114 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z306,Z3506,(R (R Z7419 u16 16) u80 80),Z306⟩,⟨Z1033,(R (R Z4662 u60 60) u124 124),Z1033,Z1033⟩,⟨(R u103 Z1809 103),(R Z5276 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z498,Z3729,(R Z7505 u24 24),Z498⟩,⟨Z1197,Z4814,Z1197,Z1197⟩,⟨(R u103 Z2021 103),(R (R Z5451 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2714 113),Z6748,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2969 u60 60) u62 62),(R (R Z6940 u16 16) u80 80),Z35⟩,⟨(R Z616 u80 80),(R (R Z4112 u60 60) u124 124),Z7823,(R Z616 u80 80)⟩,⟨Z1394,(R Z5023 u102 102),Z1394,Z1394⟩,⟨Z2243,(R Z5673 u102 102),Z2243,Z2243⟩⟩,⟨⟨Z181,Z3355,Z7242,Z181⟩,⟨Z941,Z4404,Z941,Z941⟩,⟨(R u29 Z1567 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z6018,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z343,Z3581,(R (R Z7438 u16 16) u80 80),Z343⟩,⟨(R u93 Z1083 93),(R (R Z4712 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1845 104),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z517,Z3767,Z7581,Z517⟩,⟨Z1250,(R Z4859 u102 102),Z1250,Z1250⟩,⟨(R u109 Z2116 109),(R Z5498 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2773,(R (R Z6782 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3020 u60 60),Z7021,(R u65 Z67 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z4171,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u32 Z1419 32),Z5061,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2273,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2273,Z2273⟩⟩,⟨⟨(R u65 Z227 65),Z3418,(R (R Z7304 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z985,Z4487,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5184 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6114,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R u104 Z389 104),Z3632,(R (R Z7456 u16 16) u80 80),(R u104 Z389 104)⟩,⟨Z1127,Z4752,Z1127,Z1127⟩,⟨(R u104 Z1861 104),(R Z5373 u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2605 113),(R Z6458 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z542,Z3823,(R Z7646 u24 24),Z542⟩,⟨Z1307,Z4907,Z1307,Z1307⟩,⟨Z2165,(R (R Z5548 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2820,Z6807,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z7081 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z830,Z4227,Z830,Z830⟩,⟨(R u29 Z1468 29),Z5088,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),(R (R Z5810 u102 102) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z276,Z3462,(R (R (R Z7399 u16 16) u24 24) u80 80),Z276⟩,⟨Z1017,(R Z4596 u102 102),Z1017,Z1017⟩,⟨(R Z1759 u102 102),Z5228,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2508 113),Z6218,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z469,Z3674,(R (R Z7479 u16 16) u80 80),Z469⟩,⟨Z1167,Z4787,Z1167,Z1167⟩,⟨(R Z1947 u40 40),(R (R (R Z5416 u60 60) u124 124) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2660,Z6578,Z2660,Z2660⟩⟩,⟨⟨Z561,Z3866,(R Z7674 u24 24),Z561⟩,⟨Z1341,Z4942,Z1341,Z1341⟩,⟨Z2185,(R Z5580 u127 127),Z2185,Z2185⟩,⟨(R u104 Z2869 104),Z6839,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u49 Z2902 49),(R (R Z6886 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z595,(R Z4046 u127 127),Z7754,Z595⟩,⟨Z1380,(R (R Z4988 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2229,(R (R Z5640 u60 60) u124 124),Z2229,Z2229⟩⟩,⟨⟨Z163,Z3321,(R (R Z7199 u16 16) u80 80),Z163⟩,⟨Z922,(R Z4334 u102 102),Z922,Z922⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5122,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2336 45),Z5958,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z326 u39 39),Z3530,(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z326 u39 39)⟩,⟨Z1037,(R (R Z4681 u60 60) u124 124),Z1037,Z1037⟩,⟨Z1820,(R (R Z5284 u102 102) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z502,Z3738,Z7532,Z502⟩,⟨Z1228,Z4822,Z1228,Z1228⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5470 u60 60) u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2744,Z6759,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z2978 126),(R (R Z6944 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4123,Z7832,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,(R (R Z5028 u102 102) u127 127),Z1406,Z1406⟩,⟨Z2249,Z5687,Z2249,Z2249⟩⟩,⟨⟨Z187,Z3384,Z7278,Z187⟩,⟨Z960,(R (R Z4411 u60 60) u124 124),Z960,Z960⟩,⟨(R u93 Z1591 93),(R Z5160 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6041 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z347,Z3591,(R (R Z7442 u16 16) u80 80),Z347⟩,⟨Z1101,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1101,Z1101⟩,⟨(R u104 Z1849 104),Z5321,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2577 49),Z6386,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z524,Z3793,Z7618,Z524⟩,⟨Z1254,(R Z4871 u102 102),Z1254,Z1254⟩,⟨Z2133,(R (R Z5503 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2787,(R (R Z6787 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3045,(R (R Z7053 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z722 u94 94),(R (R Z4180 u60 60) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1427,Z5067,Z1427,Z1427⟩,⟨Z2281,(R (R Z5776 u60 60) u124 124),Z2281,Z2281⟩⟩,⟨⟨Z244,Z3430,Z7323,Z244⟩,⟨Z991,(R (R Z4503 u60 60) u124 124),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 Z2475 104),Z6142,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u104 Z398 104),Z3641,(R (R Z7460 u16 16) u80 80),(R u104 Z398 104)⟩,⟨Z1134,Z4758,Z1134,Z1134⟩,⟨Z1868,(R (R Z5379 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2615 113),Z6506,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z546,Z3827,(R Z7651 u24 24),Z546⟩,⟨Z1316,Z4915,Z1316,Z1316⟩,⟨Z2172,(R Z5554 u102 102),Z2172,Z2172⟩,⟨(R Z2835 u127 127),Z6817,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3216,Z7153,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4243 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1472 29),(R Z5093 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R Z5842 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z287,Z3467,(R (R Z7404 u16 16) u80 80),Z287⟩,⟨Z1021,(R Z4606 u102 102),Z1021,Z1021⟩,⟨(R Z1763 u102 102),(R Z5234 u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2512 113),Z6238,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z477,Z3707,(R (R Z7484 u16 16) u80 80),Z477⟩,⟨Z1175,Z4794,Z1175,Z1175⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5424,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2670,Z6650,Z2670,Z2670⟩⟩,⟨⟨Z565,Z3881,(R Z7687 u24 24),Z565⟩,⟨Z1348,Z4952,Z1348,Z1348⟩,⟨Z2189,Z5593,Z2189,Z2189⟩,⟨(R u104 Z2874 104),Z6847,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u113 Z2928 113),Z6922,(R u65 Z26 65)⟩,⟨Z605,Z4056,Z7780,Z605⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨Z2235,(R Z5646 u127 127),Z2235,Z2235⟩⟩,⟨⟨Z167,Z3327,Z7206,Z167⟩,⟨Z927,Z4352,Z927,Z927⟩,⟨Z1553,Z5131,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z5974,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z331,Z3536,(R (R (R Z7429 u16 16) u24 24) u80 80),Z331⟩,⟨Z1041,(R Z4692 u127 127),Z1041,Z1041⟩,⟨Z1827,(R Z5297 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,Z3758,Z7552,Z506⟩,⟨Z1234,Z4833,Z1234,Z1234⟩,⟨(R u104 Z2074 104),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2755 u62 62),Z6768,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2991 126),(R Z6972 u24 24),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4134,Z7842,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,(R (R Z5044 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2257,Z5694,Z2257,Z2257⟩⟩,⟨⟨Z191,Z3392,(R (R (R Z7295 u16 16) u24 24) u80 80),Z191⟩,⟨Z969,(R Z4434 u102 102),Z969,Z969⟩,⟨(R u32 (R Z1628 u24 24) 32),Z5173,(R u32 (R Z1628 u24 24) 32),(R u32 (R Z1628 u24 24) 32)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6058,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3613,(R (R Z7447 u16 16) u80 80),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1116 u24 24),Z4737,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1853,(R (R Z5337 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6410,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,Z3799,(R Z7636 u24 24),Z531⟩,⟨(R u29 Z1267 29),(R Z4888 u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2151,(R (R Z5518 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2802,(R (R Z6792 u16 16) u80 80),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3049 u124 124),(R (R Z7071 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z747 u16 16),Z4190,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1442,(R Z5072 u127 127),Z1442,Z1442⟩,⟨(R Z2291 u124 124),(R Z5796 u102 102),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z260,Z3439,(R Z7342 u24 24),Z260⟩,⟨Z998,Z4576,Z998,Z998⟩,⟨Z1724,(R (R Z5205 u60 60) u124 124),Z1724,Z1724⟩,⟨(R u49 Z2491 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3647,(R (R Z7471 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R Z1143 u94 94),(R (R Z4765 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1894 u39 39),Z5398,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨Z551,Z3841,(R Z7658 u24 24),Z551⟩,⟨Z1323,(R Z4920 u127 127),Z1323,Z1323⟩,⟨Z2176,Z5567,Z2176,Z2176⟩,⟨Z2845,(R Z6822 u24 24),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3237,Z7177,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4254,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1476 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z296 u102 102),Z3493,(R (R Z7409 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1025,(R (R Z4618 u102 102) u127 127),Z1025,Z1025⟩,⟨(R Z1788 u39 39),(R (R Z5244 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z6282,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z3713,(R (R Z7488 u16 16) u80 80),Z486⟩,⟨Z1180,Z4799,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5430 u127 127),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2677,Z6690,Z2677,Z2677⟩⟩,⟨⟨Z573,Z3885,Z7698,Z573⟩,⟨(R Z1355 u94 94),(R (R Z4963 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2205,Z5610,Z2205,Z2205⟩,⟨(R u104 Z2878 104),Z6855,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u104 Z2883 104),Z6869,(R u1 Z10 1)⟩,⟨Z581,Z3993,Z7716,Z581⟩,⟨Z1362,(R (R Z4976 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2218,(R Z5620 u102 102),Z2218,Z2218⟩⟩,⟨⟨Z146,(R u32 Z3284 32),(R (R Z7191 u16 16) u80 80),Z146⟩,⟨Z904,(R Z4278 u102 102),Z904,Z904⟩,⟨(R u93 Z1491 93),Z5109,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z302,Z3501,(R (R Z7414 u16 16) u80 80),Z302⟩,⟨Z1030,Z4654,Z1030,Z1030⟩,⟨Z1799,(R Z5257 u127 127),Z1799,Z1799⟩,⟨Z2522,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z495,Z3724,Z7500,Z495⟩,⟨Z1193,Z4808,Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R Z5442 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2693 49),Z6730,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2946,(R (R Z6936 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z613 u80 80),(R Z4087 u102 102),Z7818,(R Z613 u80 80)⟩,⟨Z1391,(R (R Z5018 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2240,Z5668,Z2240,Z2240⟩⟩,⟨⟨Z177,Z3339,Z7238,Z177⟩,⟨Z933,Z4370,Z933,Z933⟩,⟨(R u29 Z1564 29),(R Z5148 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z6002,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z340,Z3572,(R (R Z7434 u16 16) u80 80),Z340⟩,⟨(R u93 Z1076 93),(R Z4707 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z5306 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R (R Z6347 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,Z3763,(R Z7572 u24 24),Z511⟩,⟨Z1246,Z4845,Z1246,Z1246⟩,⟨(R u45 Z2084 45),(R Z5493 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2764,(R (R Z6779 u16 16) u80 80),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3016,(R Z6978 u24 24),(R u65 Z64 65)⟩,⟨(R Z695 u16 16),Z4164,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1415,Z5058,Z1415,Z1415⟩,⟨Z2269,(R (R Z5702 u60 60) u124 124),Z2269,Z2269⟩⟩,⟨⟨(R u1 Z207 1),Z3399,(R (R Z7301 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z982,(R (R Z4458 u60 60) u124 124),Z982,Z982⟩,⟨Z1659,(R (R Z5180 u60 60) u124 124),Z1659,Z1659⟩,⟨(R Z2458 u16 16),Z6094,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u104 Z383 104),Z3618,(R (R Z7452 u16 16) u80 80),(R u104 Z383 104)⟩,⟨Z1122,(R (R Z4748 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1858,(R Z5351 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z537,Z3818,(R Z7642 u24 24),Z537⟩,⟨(R u93 Z1292 93),Z4904,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R (R Z5529 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2816 103),Z6801,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z3196 126),(R (R Z7077 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z773 u80 80),(R Z4218 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5083,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2299 45),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z265,Z3456,Z7369,Z265⟩,⟨Z1009,(R Z4587 u127 127),Z1009,Z1009⟩,⟨Z1736,(R (R Z5219 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6194,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z455,Z3663,(R (R Z7476 u16 16) u80 80),Z455⟩,⟨Z1160,(R Z4783 u127 127),Z1160,Z1160⟩,⟨Z1943,(R Z5411 u127 127),Z1943,Z1943⟩,⟨(R Z2652 u60 60),Z6558,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z558,Z3855,(R Z7671 u24 24),Z558⟩,⟨Z1330,Z4931,Z1330,Z1330⟩,⟨Z2182,(R Z5576 u127 127),Z2182,Z2182⟩,⟨(R (R Z2866 u24 24) u40 40),Z6832,(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2888,Z6877,(R u65 Z19 65)⟩,⟨(R Z591 u16 16),(R (R Z4038 u60 60) u124 124),Z7740,(R Z591 u16 16)⟩,⟨Z1374,(R Z4982 u102 102),Z1374,Z1374⟩,⟨Z2223,(R (R Z5635 u60 60) u124 124),Z2223,Z2223⟩⟩,⟨⟨Z159,Z3318,(R (R Z7196 u16 16) u80 80),Z159⟩,⟨Z908,(R Z4310 u127 127),Z908,Z908⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5117,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2331 45),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z308,Z3512,(R (R Z7421 u16 16) u80 80),Z308⟩,⟨Z1034,(R (R Z4663 u60 60) u124 124),Z1034,Z1034⟩,⟨(R u103 Z1810 103),(R Z5278 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z3732,(R Z7506 u24 24),Z499⟩,⟨Z1198,Z4816,Z1198,Z1198⟩,⟨(R u103 Z2029 103),(R Z5453 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2731 u125 125),(R (R Z6749 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2970 u60 60),(R (R Z6941 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),(R Z4119 u127 127),Z7824,(R Z617 u80 80)⟩,⟨Z1395,(R Z5024 u102 102),Z1395,Z1395⟩,⟨Z2244,(R Z5675 u102 102),Z2244,Z2244⟩⟩,⟨⟨Z182,Z3357,Z7264,Z182⟩,⟨Z957,Z4406,Z957,Z957⟩,⟨(R u29 Z1568 29),(R Z5156 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z6022,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3582,(R (R Z7439 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R u93 Z1088 93),(R Z4718 u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1846,Z5314,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6366,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z3769,Z7582,Z518⟩,⟨(R Z1251 u96 96),Z4861,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u109 Z2121 109),Z5499,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2775 126),(R (R Z6783 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3021 u60 60),Z7022,(R u65 Z68 65)⟩,⟨(R Z719 u80 80),Z4174,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1421,Z5063,Z1421,Z1421⟩,⟨Z2275,(R (R Z5760 u102 102) u127 127),Z2275,Z2275⟩⟩,⟨⟨(R u65 Z232 65),Z3422,(R (R Z7305 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z986,Z4494,Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5186 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2466 104),(R Z6122 u24 24),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z391,Z3633,(R (R Z7457 u16 16) u80 80),Z391⟩,⟨Z1128,Z4753,Z1128,Z1128⟩,⟨(R u104 Z1862 104),Z5376,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2612 113),(R Z6466 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z543,Z3824,(R Z7647 u24 24),Z543⟩,⟨Z1309,Z4911,Z1309,Z1309⟩,⟨Z2166,(R Z5550 u127 127),Z2166,Z2166⟩,⟨(R u103 Z2823 103),Z6809,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R Z7108 u24 24),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4229,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),Z5089,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z281,Z3463,(R (R Z7400 u16 16) u80 80),Z281⟩,⟨Z1018,(R Z4602 u102 102),Z1018,Z1018⟩,⟨(R Z1760 u102 102),Z5229,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2509 113),Z6222,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z471,Z3675,(R (R Z7481 u16 16) u80 80),Z471⟩,⟨(R Z1169 u24 24),Z4789,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1948 u40 40),Z5419,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2661,Z6630,Z2661,Z2661⟩⟩,⟨⟨Z562,Z3868,(R Z7676 u24 24),Z562⟩,⟨Z1342,Z4947,Z1342,Z1342⟩,⟨Z2186,(R (R Z5581 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2871,Z6841,Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2916,(R (R Z6902 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z599,(R Z4047 u127 127),Z7758,Z599⟩,⟨Z1381,(R Z4990 u127 127),Z1381,Z1381⟩,⟨Z2230,(R Z5642 u127 127),Z2230,Z2230⟩⟩,⟨⟨Z164,Z3323,(R (R Z7200 u16 16) u80 80),Z164⟩,⟨Z923,Z4342,Z923,Z923⟩,⟨(R u29 Z1505 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z5962,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z328,Z3531,(R (R (R Z7425 u16 16) u24 24) u80 80),Z328⟩,⟨Z1038,(R (R Z4683 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1821,Z5292,Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R (R Z6333 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z503,Z3739,Z7538,Z503⟩,⟨Z1230,(R (R Z4823 u60 60) u124 124),Z1230,Z1230⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5474 u102 102),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2746,Z6763,Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z2979 126),(R (R Z6945 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4124,Z7833,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,Z5036,Z1407,Z1407⟩,⟨Z2251,(R (R Z5690 u60 60) u124 124),Z2251,Z2251⟩⟩,⟨⟨Z188,Z3385,Z7282,Z188⟩,⟨Z962,(R (R Z4412 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1593 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z353,Z3594,(R (R Z7443 u16 16) u80 80),Z353⟩,⟨Z1102,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1102,Z1102⟩,⟨(R u104 Z1850 104),(R (R Z5324 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2578 49),Z6394,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z525,Z3794,Z7622,Z525⟩,⟨(R u29 Z1255 29),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R (R Z5507 u60 60) u124 124) u127 127),Z2136,Z2136⟩,⟨Z2789,(R (R Z6788 u16 16) u80 80),Z2789,Z2789⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3046 u124 124) u127 127),(R (R Z7068 u16 16) u80 80),Z87⟩,⟨Z724,(R Z4186 u127 127),Z724,Z724⟩,⟨(R u32 Z1430 32),Z5068,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2283,(R (R Z5780 u60 60) u124 124),Z2283,Z2283⟩⟩,⟨⟨Z247,Z3433,Z7331,Z247⟩,⟨Z992,(R (R Z4504 u60 60) u124 124),Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5196,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2478 104),Z6146,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z400 u80 80),Z3642,(R (R Z7468 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1137,(R Z4759 u102 102),Z1137,Z1137⟩,⟨Z1871,(R Z5381 u127 127),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6510,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z547,Z3829,(R Z7653 u24 24),Z547⟩,⟨Z1318,Z4916,Z1318,Z1318⟩,⟨Z2173,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2173,Z2173⟩,⟨Z2840,(R Z6818 u24 24),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3233,Z7157,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4244 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),Z5095,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z5843,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z290,Z3488,(R (R Z7405 u16 16) u80 80),Z290⟩,⟨Z1022,(R (R (R Z4610 u60 60) u102 102) u124 124),Z1022,Z1022⟩,⟨Z1765,Z5237,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6254,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z3708,(R (R Z7485 u16 16) u80 80),Z478⟩,⟨Z1177,Z4795,Z1177,Z1177⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5425,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2673,Z6658,Z2673,Z2673⟩⟩,⟨⟨Z567,Z3882,Z7688,Z567⟩,⟨Z1349,Z4953,Z1349,Z1349⟩,⟨Z2197,Z5594,Z2197,Z2197⟩,⟨Z2875,Z6849,Z2875,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2933 113),(R (R Z6932 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z606,Z4062,Z7781,Z606⟩,⟨Z1385,(R (R Z4999 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2236,(R (R Z5647 u60 60) u124 124),Z2236,Z2236⟩⟩,⟨⟨Z172,Z3328,Z7208,Z172⟩,⟨Z928,(R (R Z4358 u60 60) u124 124),Z928,Z928⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5132,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5978,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z332,Z3538,(R (R (R Z7430 u16 16) u24 24) u80 80),Z332⟩,⟨Z1042,(R (R Z4697 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1828,Z5299,Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z507,Z3759,Z7556,Z507⟩,⟨Z1237,Z4834,Z1237,Z1237⟩,⟨(R u104 Z2075 104),(R (R Z5480 u102 102) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2756 u62 62),Z6770,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2996 u124 124),(R Z6973 u24 24),(R u1 Z44 1)⟩,⟨Z671,Z4143,Z671,Z671⟩,⟨Z1411,(R Z5046 u127 127),Z1411,Z1411⟩,⟨Z2260,(R (R Z5695 u60 60) u124 124),Z2260,Z2260⟩⟩,⟨⟨Z192,Z3393,(R (R Z7296 u16 16) u80 80),Z192⟩,⟨Z970,(R Z4435 u102 102),Z970,Z970⟩,⟨(R u32 (R Z1629 u16 16) 32),(R (R Z5175 u60 60) u124 124),(R u32 (R Z1629 u16 16) 32),(R u32 (R Z1629 u16 16) 32)⟩,⟨Z2435,Z6062,Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3614,(R (R Z7448 u16 16) u80 80),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1117 u24 24),Z4738,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,(R Z5339 u127 127),Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6414,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z533,Z3800,(R Z7637 u24 24),Z533⟩,⟨(R u29 Z1273 29),(R (R Z4891 u60 60) u124 124),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2152,(R Z5520 u127 127),Z2152,Z2152⟩,⟨Z2805,Z6793,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3050 u124 124) u127 127),(R (R Z7072 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z748 u16 16),Z4194,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1447,Z5073,Z1447,Z1447⟩,⟨(R Z2292 u124 124),(R Z5797 u102 102),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z261,Z3451,Z7344,Z261⟩,⟨Z999,(R (R Z4577 u60 60) u124 124),Z999,Z999⟩,⟨Z1729,(R Z5207 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2492 49),Z6178,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3649,(R (R Z7472 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R Z1145 u94 94),(R Z4767 u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5400 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2647,Z6541,Z2647,Z2647⟩⟩,⟨⟨Z554,Z3847,(R Z7659 u24 24),Z554⟩,⟨Z1325,Z4921,Z1325,Z1325⟩,⟨Z2177,(R (R Z5569 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2851,(R Z6823 u24 24),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3264,Z7181,(R u65 Z129 65)⟩,⟨Z883,Z4258,Z883,Z883⟩,⟨(R u29 Z1477 29),(R Z5101 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z297 u102 102),Z3495,(R (R Z7410 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1026,(R (R Z4619 u102 102) u127 127),Z1026,Z1026⟩,⟨Z1789,(R Z5246 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6286,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z3715,(R Z7489 u24 24),Z488⟩,⟨Z1181,Z4800,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5437,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2678 u124 124),Z6694,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z574,Z3886,Z7699,Z574⟩,⟨(R Z1356 u94 94),(R Z4965 u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨Z2879,Z6863,Z2879,Z2879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40308 ok40308)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783983) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 918841537910636588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 131951999172638) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761941) (lf 138005219033176) (lf 761941) (lf 761941))) (node (node (lf 110512261177481) (lf 3326247) (lf 110512261177481) (lf 110512261177481)) (node (lf 15771984011) (lf 109960827043856) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 8265006135112823734324) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 81373390077966) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908618) (lf 3490139) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 74772696489992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 129753378816036) (lf 1925227) (lf 1925227))) (node (node (lf 118209782210711) (lf 10940022812) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 121510330671253) (lf 11141341222) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 8781541999571487998020) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 864791194952532022) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 7527172394363048755240) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 107761266884616) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 6641611572038928285712) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 1008906378532208694) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 135249460641806) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 3211625) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 100067101294636) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523155985) (lf 137998105247756) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 129753513033766) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10478164998020038606868) (lf 13423370312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 1966158) (lf 1466539) (lf 1466539)) (node (lf 65426781003799) (lf 13959913552) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1107999865461997648) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 112163272900684) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 7822203208151649861676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 936823495189987336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 86321394720901) (lf 3162439) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 1080973871395962896) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 131954817744968) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 3211639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178546321) (lf 1130504671472320532) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438291535) (lf 13154058308) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12819095703) (lf 1966147) (lf 12819095703) (lf 12819095703)) (node (lf 499757) (lf 8264898035527627112476) (lf 499757) (lf 499757)) (node (lf 53332287348809) (lf 138001058037816) (lf 53332287348809) (lf 53332287348809)) (lf 16577781943))) (node (node (node (lf 4764852231) (lf 3391773) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 131955623747668) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217785703672605851654) (lf 7822284274044454305838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 9076536751577721241612) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 2056219) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 114359276273686) (lf 16175145191) (lf 16175145191))) (node (node (lf 954848892909928580) (lf 3408255) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 16309182611) (lf 1130533258909286422) (lf 16309182611) (lf 16309182611)) (node (lf 16175194345) (lf 134156257230956) (lf 16175194345) (lf 16175194345))) (node (node (lf 123155906789520) (lf 1144003926154002462) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523341879) (lf 8265096193911231774748) (lf 8523341879) (lf 8523341879)) (node (lf 1827027) (lf 1130517868967493702) (lf 1827027) (lf 1827027)) (lf 16443580601)))) (node (node (node (node (lf 155655) (lf 2089153) (lf 155655) (lf 155655)) (node (lf 99517145063557) (lf 1008913530458210348) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223011896) (lf 6641602578033813061672) (lf 175926223011896) (lf 175926223011896)) (node (lf 761885) (lf 1130537662861443182) (lf 761885) (lf 761885))) (node (node (lf 109962438189188) (lf 3457325) (lf 109962438189188) (lf 109962438189188)) (node (lf 59926403964941) (lf 117657408552976) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 8265042163909842763828) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 6125057700878335901710) (lf 7315693605) (lf 7315693605))) (node (node (lf 95668115988618) (lf 3408225) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025301) (lf 100066832859176) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806791) (lf 1130533257969762312) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 7305793448880598712356) (lf 15906726091) (lf 15906726091))) (node (node (lf 117659959279767) (lf 11275624488) (lf 117659959279767) (lf 117659959279767)) (node (lf 516139) (lf 123158724870216) (lf 516139) (lf 516139)) (node (lf 1098999269653364884) (lf 137999850078246) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679221) (lf 8560226106682844512324) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 1008913531129298998) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 1080973873006575656) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 127552476479496) (lf 8523604047) (lf 8523604047))) (node (node (lf 24740957921293) (lf 3408193) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 6715425569931664982032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455598217) (lf 8265060184905422045248) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 882783598196326414) (lf 7449944167) (lf 7449944167))) (node (node (lf 14026940557) (lf 3195245) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508503) (lf 11543363628) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395921) (lf 1130538755796418572) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 882796792335859750) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12684861589) (lf 639011) (lf 12684861589) (lf 12684861589)) (node (lf 2056363) (lf 16107864148) (lf 2056363) (lf 2056363)) (node (lf 118211661586583) (lf 15570526312) (lf 118211661586583) (lf 118211661586583)) (lf 69826975162423))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 1008918477656555596) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 8265006130714777223212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 1044909887320686600) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780147877691534) (lf 86871887822876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162635) (lf 9371954905720602493000) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 8560181044298291658772) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 139649654702126) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898621072) (lf 1130531059751780372) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192058031) (lf 127556637229126) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 1549291054346977352) (lf 1130538758749208632) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 135805995245751))) (node (node (node (lf 1122313) (lf 3359007) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 131956429054048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117661167575234) (lf 1080973873409228846) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 3293523) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 1130484879457419272) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 130851950936086) (lf 15638257833) (lf 15638257833))) (node (node (lf 954862087519248516) (lf 3539327) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405158271937331240) (lf 117659958689846) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 48933972369429) (lf 11006148635) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 882806687940509752) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 864783498371137576) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 1130533262130511942) (lf 1728715) (lf 1728715)) (lf 2056435)))) (node (node (node (node (lf 286739) (lf 1974497) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 864786796906020910) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581245) (lf 7822203205952626606120) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 7231790284410349322248) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033287691) (lf 3506479) (lf 5033287691) (lf 5033287691)) (node (lf 11068532857727317475340) (lf 7379400270195359711248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 91268994875406) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 11274928168) (lf 134702322458773) (lf 134702322458773)) (node (lf 43435743043599) (lf 1130484879725854732) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 1044925280483475492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253979) (lf 12080930868) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 1761367) (lf 1130538757541249062) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 1107993268392230980) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704162) (lf 1008913531800387648) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 97926681115941660810297348) (lf 1080976072029863976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587351) (lf 7305793433487435923464) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3522881) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049810471) (lf 7822239221555506102288) (lf 61026049810471) (lf 61026049810471)) (node (lf 936859236700815496) (lf 1144019866924728384) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986864231) (lf 82473304375316) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 16107536428) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396644407632502292496) (lf 747682759824424974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080994218402152620) (lf 114361557975096) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14832607389) (lf 14228676692) (lf 14832607389) (lf 14832607389)) (node (lf 4362575925) (lf 139652339056726) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 15973179502) (lf 135804116066455) (lf 135804116066455)) (lf 13798732086115580952630))) (node (node (node (lf 13221798021) (lf 3457297) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 117660831105102) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9371954890327439704108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843421) (lf 6051198665889813790732) (lf 1843421) (lf 1843421))) (node (node (lf 112711552835717) (lf 3244363) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 98966515908636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 90170020102166) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 7718232147) (lf 1130493676490096662) (lf 7718232147) (lf 7718232147)) (node (lf 1144046262788374758) (lf 15570108504) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12953313425) (lf 900827138327379996) (lf 12953313425) (lf 12953313425)) (node (lf 864795044384964764) (lf 7822320292945868685340) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761883) (lf 1130517868833275972) (lf 761883) (lf 761883)) (lf 2023669))) (node (node (node (lf 9740205138888510980100) (lf 3178789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 85771570872336) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1144009971320078382) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 7305793435686459179020) (lf 1990891) (lf 1990891))) (node (node (lf 81605370651179753903570950) (lf 3178841) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323533) (lf 10402988040) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 7231871364596804927524) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47830836371463) (lf 756694357259911184) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719529) (lf 109964048269376) (lf 106115288719529) (lf 106115288719529)) (node (lf 48933972254741) (lf 891802896575283236) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 8560181064089500958776) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 131952670957608) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 9371765731446508404766) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 114359611883600) (lf 1663131) (lf 1663131)) (lf 208914994659388)))) (node (node (node (node (lf 1335429) (lf 139654084690112) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 900818886352863267) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 7379508369780556333096) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 738665111585325064) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 6715371526736136437776) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 7822320307239519846454) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023080250834952) (lf 3260771) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002839869819446395028) (lf 16107503656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100948774286038799349235726) (lf 10403020812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693645) (lf 108862791794726) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 52232775720983) (lf 16845930564) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 1071965570348023878) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 131954817695811) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 1080980470076440616) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 7674737322161552801800) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3227973) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852390) (lf 7822284257551779889168) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249731208) (lf 918844280381472840) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798631) (lf 101165002326036) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 105564793733166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579145) (lf 1130493676355878932) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080994217999302828) (lf 134152767569976) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 6346436651858344083484) (lf 4094074925) (lf 4094074925)) (node (lf 1108003719927611542) (lf 16510050422) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783975))) (node (node (node (lf 2617319431) (lf 3162391) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 139648916504654) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834057990151) (lf 7084369475098456277038) (lf 47834057990151) (lf 47834057990151)) (node (lf 942183) (lf 6125057699778824273932) (lf 942183) (lf 942183))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 112160655638556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 131955623100494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 91269531746326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309199059) (lf 1130511268676403222) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 129757942218856) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15100780689) (lf 819744752982736926) (lf 15100780689) (lf 15100780689)) (node (lf 4362592287) (lf 7822338307344378200092) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 1130533261996294212) (lf 1810643) (lf 1810643)) (lf 2023609))) (node (node (node (lf 9740205152083120300036) (lf 3326245) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11611234443) (lf 95667175669776) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 9371765743541136310324) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 9002947933666353479692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 3342681) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 116558836432926) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 1130511267736879112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145129) (lf 108862657576996) (lf 16175145129) (lf 16175145129))) (node (node (lf 10256777044238822162438) (lf 918841536031588368) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632852) (lf 1130534359360454692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 7674737355146901635140) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 819749701120606252) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 918821190637289502) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 138004279394392) (lf 6510321741) (lf 6510321741)) (lf 1720444884563640414))))) (node (node (node (node (node (lf 155653) (lf 9408965512754617893054) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 94568939372588) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 9371909846634584522782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820701) (lf 1130537662458789992) (lf 6241820701) (lf 6241820701))) (node (node (lf 92368641532036) (lf 3244331) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633859947400709554314) (lf 112159850332176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 9371810779537410097204) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 7674512145478718750734) (lf 7047258149) (lf 7047258149))) (node (node (lf 86871083442314) (lf 3539291) (lf 86871083442314) (lf 86871083442314)) (node (lf 103916265447573) (lf 94569274638376) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 85221278679048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 130852890460196) (lf 7449976939) (lf 7449976939))) (node (node (lf 100066162565266) (lf 10469531676) (lf 100066162565266) (lf 100066162565266)) (node (lf 499755) (lf 13422411848) (lf 499755) (lf 499755)) (node (lf 134704470204565) (lf 16845684774) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 9002902928456405270596) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 900827140072210486) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 900812289685913640) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 108860778528776) (lf 6376054863) (lf 6376054863))) (node (node (lf 42332338626571) (lf 3473723) (lf 42332338626571) (lf 42332338626571)) (node (lf 846771849111306380) (lf 7084333429808762830864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 7674674275065304383502) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026940559) (lf 3260777) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508531) (lf 105564659515436) (lf 65424767508531) (lf 65424767508531)) (node (lf 53331750412361) (lf 1130531059214909452) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 134151559610406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10478164998020038606860) (lf 13690830883) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 17046683726) (lf 1466523) (lf 1466523)) (node (lf 65426780905495) (lf 16846028880) (lf 65426780905495) (lf 65426780905495)) (lf 69826975260759))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 954875276826345507) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 7379508371979579588652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 8560226073697495678984) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105872015) (lf 7822338300747308433424) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 1144024264971239496) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 7674728321559367811092) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 117659421818926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898653896) (lf 1130511268542185492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826438094895) (lf 127556503011396) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14966579351) (lf 1966275) (lf 14966579351) (lf 14966579351)) (node (lf 499741) (lf 1080956280014962716) (lf 499741) (lf 499741)) (node (lf 53332287332425) (lf 1130531062167699512) (lf 53332287332425) (lf 53332287332425)) (lf 16577650871))) (node (node (node (lf 2617434119) (lf 3473693) (lf 2617434119) (lf 2617434119)) (node (lf 828755251310133384) (lf 131955624009812) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 91268860657676) (lf 1990885) (lf 1990885))) (node (node (lf 25839664226315) (lf 3244369) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308953267) (lf 16107405340) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 138004682096667) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 10067050518) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087519248530) (lf 3441023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558569) (lf 112162400469046) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929188018558074372242) (lf 1130537656955863062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 135255768875116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 123158188507292) (lf 774711505823563816) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 9371900838335818137628) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 108862053744710) (lf 1827019) (lf 1827019)) (lf 1908921)))) (node (node (node (node (lf 286727) (lf 17114734817) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 1144008874291871788) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575609) (lf 8264916056523206393896) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 1130538762373087342) (lf 15101305045) (lf 15101305045))) (node (node (lf 109962438246537) (lf 3506477) (lf 109962438246537) (lf 109962438246537)) (node (lf 59926403915789) (lf 123154966773776) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 1080973873811882036) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 90169483231246) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523106831) (lf 1130534357481406472) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 882795692824231972) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870386419851410) (lf 11544059948) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516123) (lf 16107765832) (lf 516123) (lf 516123)) (node (lf 1098995421161226388) (lf 1130531060959739942) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852564533) (lf 1044942872669519940) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 131954483052598) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943860034904130) (lf 9371846801737359360040) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6375989279) (lf 134149546344456) (lf 6375989279) (lf 6375989279))) (node (node (lf 42333143965709) (lf 3440961) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 7084360451406527102992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 954868679756595264) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 891790797451083790) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026940553) (lf 3244397) (lf 14026940553) (lf 14026940553)) (node (lf 65424633258023) (lf 116559775957036) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750363153) (lf 1130484879860072462) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 1044926379995103270) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14832345237) (lf 639043) (lf 14832345237) (lf 14832345237)) (node (lf 2056347) (lf 139652204838996) (lf 2056347) (lf 2056347)) (node (lf 135804116164759) (lf 16846225512) (lf 135804116164759) (lf 135804116164759)) (lf 69826975031351))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 1008918479804039244) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 1144008871808450604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321425) (lf 1071931485487562760) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 92369446043676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 42336231399437) (lf 1144046260170244168) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 936830092259754004) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 100067638165556) (lf 135801968418967) (lf 135801968418967)) (node (lf 8855446076609772716176) (lf 1130533258775068692) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735727) (lf 13959364688) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671595665) (lf 17047249022) (lf 10671595665) (lf 10671595665)) (node (lf 12685058221) (lf 7084369465202851627036) (lf 12685058221) (lf 12685058221)) (node (lf 1549291054346960968) (lf 891820488761327684) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 140204310323415))) (node (node (node (lf 22541129293831) (lf 3408159) (lf 22541129293831) (lf 22541129293831)) (node (lf 1044936279962468488) (lf 131956429316192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126457260597442) (lf 7822338317239982850094) (lf 126457260597442) (lf 126457260597442)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3342675) (lf 43432789794827) (lf 43432789794827)) (node (lf 29140480991253) (lf 95668115193886) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 134150485868566) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 116561319460899) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327135158341) (lf 11007123492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175177937) (lf 8560172056890246201400) (lf 16175177937) (lf 16175177937))) (node (node (lf 319523) (lf 900812295390167080) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 8264898036627138740254) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403)) (lf 2056427)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1974465) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 900815593925050414) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581241) (lf 8264925063722461151272) (lf 1581241) (lf 1581241)) (node (lf 14832803997) (lf 7305577260705321746440) (lf 14832803997) (lf 14832803997))) (node (node (lf 9597722763) (lf 3277107) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 8264843985735028801552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 8265006136212335362102) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 101164599672846) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3162467) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 116559507521576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 61028197556239) (lf 1130485979237498892) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1107975676206186532) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 12214255651) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 48934106587207) (lf 12349300792) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 936857580050448454) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583082487970) (lf 1144019869408149568) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 97926681115943859833552900) (lf 963862685006020648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967038111) (lf 7674728314962298044424) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810447) (lf 7379562399781945344016) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 90169885884436) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 139649520484396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396644407632502259728) (lf 10403037198) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8855504637150434525356) (lf 12348751928) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 16107962464) (lf 4362575917) (lf 4362575917)) (node (lf 1108007568553951430) (lf 16846274670) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114783987))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 123156241842254) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 6715425586424339398702) (lf 1630279) (lf 1630279)) (node (lf 1843409) (lf 81373255860236) (lf 1843409) (lf 1843409))) (node (node (lf 112711552966797) (lf 3293515) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 1080980472492359756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 7231862349700968775702) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 12080234548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151123) (lf 10403102742) (lf 5839151123) (lf 5839151123)) (node (lf 1080995317913796782) (lf 15838576728) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15100797073) (lf 918841536836894748) (lf 15100797073) (lf 15100797073)) (node (lf 1564735) (lf 7896107269240841109532) (lf 1564735) (lf 1564735)) (node (lf 778315) (lf 107762542116932) (lf 778315) (lf 778315)) (lf 16577896681))) (node (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7181033515) (lf 86871082516496) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 9371954891426951331886) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 7674728317161321299980) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723237347941498886) (lf 3211609) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 16845438984) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 747687704002871332) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832447049751) (lf 864780748316999696) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 112163071557696) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610133) (lf 1130512369127571492) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 936849883469054008) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 7896071241543333707806) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 138002668650576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 208914457788476)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7896017203845363302440) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 91268592222216) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3277113) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 7822176171160722800656) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 8265042165009354391606) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 9530179598) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3309923) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 139649252048936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929465358) (lf 16845471756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 114360350015526) (lf 7315693613) (lf 7315693613))) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 14227767374) (lf 1564843) (lf 1564843)) (node (lf 65426915254343) (lf 13288128539) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 1044949469739286608) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 131954818703432) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 1080981569588084776) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 891787498916200456) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293049483) (lf 3260741) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 7527172381168909221904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302231115) (lf 7822338331533634011208) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 9932832788) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 109962840309806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912724066449) (lf 1130494775867523092) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 135252279214136) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 7379454319987958022172) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568553853078) (lf 16846340214) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783959))) (node (node (node (lf 4764803079) (lf 3277079) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 139651063988302) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630151012359) (lf 8264961095818015064110) (lf 56630151012359) (lf 56630151012359)) (node (lf 942187) (lf 90169349013516) (lf 942187) (lf 942187))) (node (node (lf 7527046286980976582794) (lf 3359055) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 10469621788) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 131955757334606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 101165136543766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 16107601972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 1130517865746268182) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15101075613) (lf 864780749256523806) (lf 15101075613) (lf 15101075613)) (node (lf 8523358271) (lf 8265060165114212745244) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 1130534361507938372) (lf 1810635) (lf 1810635)) (lf 16577798329))) (node (node (node (lf 92918464454789) (lf 3162407) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772000427) (lf 98965710602256) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 7379562419573154644020) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 9076734909961325903884) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387275) (lf 3359067) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 117658348077086) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 891797947497889800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 114360215797796) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100615985488019) (lf 954870333050617872) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622761) (lf 123158187999296) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 1130537657895387172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 891820484265033796) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078370853) (lf 864785697394393132) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588483047582) (lf 1080976071358775326) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 794717) (lf 138004547862616) (lf 794717) (lf 794717)) (lf 1720444884563509310))))) (node (node (node (node (node (lf 548869) (lf 2089201) (lf 548869) (lf 548869)) (node (lf 95119098552453) (lf 963864889196724268) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028284) (lf 9371954882630858309662) (lf 175926223028284) (lf 175926223028284)) (node (lf 761933) (lf 1130538761970434152) (lf 761933) (lf 761933))) (node (node (lf 109960827576452) (lf 3326251) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 9664315408) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 7822320306140008218676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 6051207674188580175886) (lf 7852630117) (lf 7852630117))) (node (node (lf 95667176464522) (lf 3318163) (lf 95667176464522) (lf 95667176464522)) (node (lf 101716973625493) (lf 95668786282536) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523139655) (lf 137997836812296) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960523) (lf 134151425392676) (lf 7449960523) (lf 7449960523))) (node (node (lf 117658348609682) (lf 10940039198) (lf 117658348609682) (lf 117658348609682)) (node (lf 499739) (lf 116561655005256) (lf 499739) (lf 499739)) (node (lf 1098999269653364932) (lf 1130504672680280102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 9076689904751377694788) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 918834390481076278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7822320299542938452008) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 114358336749576) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957888523) (lf 3350935) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 783705505234534416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 7305793436785970806798) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731940489) (lf 3309929) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 109962706092076) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412305) (lf 1130533258238197772) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 7305793449980110340134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 85837127663780156267462668) (lf 13691543628) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 117661971955796) (lf 2056371) (lf 2056371)) (node (lf 103367511432038939215151174) (lf 1269848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826975260727))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 954875284275494988) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 7084369473998944649260) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 9002947931467330224136) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112709673787525) (lf 3227975) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 1080976070419251216) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 7896161336625625464904) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 8560172037099036901396) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3277175) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 123156980039726) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008921229187940496) (lf 1130512368053829652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13503516619794991923246) (lf 114362497499206) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12819095695) (lf 17046683683) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 9371702679952213475356) (lf 12953559221) (lf 12953559221)) (node (lf 12691792317210438565960) (lf 1130533261190987832) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204310421719))) (node (node (node (lf 4764917767) (lf 3490077) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279962468516) (lf 131955757965398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023060679) (lf 9371810776238875213870) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 3260753) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 139648446742556) (lf 16308920467) (lf 16308920467)) (node (lf 112713566560397) (lf 138005084799003) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 127553416003606) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954862087049461892) (lf 3473791) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 12214452278) (lf 35737953542185) (lf 35737953542185)) (node (lf 1744981) (lf 747687708499165220) (lf 1744981) (lf 1744981)) (node (lf 16175194321) (lf 7305793459875714990136) (lf 16175194321) (lf 16175194321))) (node (node (lf 123158188507280) (lf 810740302842593320) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 138001997561926) (lf 2056415) (lf 2056415)) (lf 135256306679992)))) (node (node (node (node (lf 548871) (lf 17114734785) (lf 548871) (lf 548871)) (node (lf 99517413499013) (lf 810743593928343587) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 1080958479843557416) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3359023) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 16107307024) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 9371846808334429126708) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 7231862345302922264590) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460773) (lf 109962437656616) (lf 134702859460773) (lf 134702859460773)) (node (lf 61028331806735) (lf 1130537656016338952) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 9076680879959936892964) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269787) (lf 11677319203) (lf 1269787) (lf 1269787)) (node (lf 11584834534455200006170) (lf 139651399532616) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9003002017000365523092) (lf 1130533259983028262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 1062957271447437380) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 1144014371850010678) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926090784102505085681668) (lf 7822338313941447966760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523603999) (lf 7305739390291907379208) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217707533) (lf 3473729) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 7527082309176361648144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 963875879145553984) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 9002947934765865107470) (lf 7047274567) (lf 7047274567))) (node (node (lf 936828446616682632) (lf 3211631) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633258007) (lf 117659287601196) (lf 65424633258007) (lf 65424633258007)) (node (lf 101553310987325458780586000) (lf 1130485979371716622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130307497500845) (lf 107764488110136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12684861581) (lf 1597518) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150015983770) (lf 123159664394326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804653068487) (lf 15838961772) (lf 135804653068487) (lf 135804653068487)) (lf 13798732086116386258998))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 1144026466477916236) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 8265096202707324796972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 1098953083654438920) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3162443) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 94568469331996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551710733) (lf 954875276826361932) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 8560226080294565445652) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 105565196386356) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 1130537656821645332) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 127557308317776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12953313437) (lf 756694358065217564) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 7379517370382741323804) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (lf 140204310192311))) (node (node (node (lf 40133315338247) (lf 3473695) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044936279962452104) (lf 1144037461594194016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035945575462789314) (lf 1080976072432517166) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794823) (lf 3424597) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 882787996242837526) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238650327059) (lf 10939924496) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974313) (lf 16107618358) (lf 101717107974313) (lf 101717107974313)) (node (lf 64327135158293) (lf 16845668388) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175145169) (lf 7674737348549831868472) (lf 16175145169) (lf 16175145169))) (node (node (lf 352291) (lf 900812289283219496) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 1130537660177088582) (lf 1728667) (lf 1728667)) (lf 208914994790492)))) (node (node (node (node (lf 1138821) (lf 1843393) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1008901984982138926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 1080959579355201576) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 7674512142180183867400) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3391797) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 7526983229984559317008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852041) (lf 7527172402059630149686) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 107761669537806) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389073414974177288) (lf 3195235) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759972) (lf 117659019165736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028197523471) (lf 738667307118845964) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742797) (lf 101166210285606) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302683) (lf 12215148598) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 123158993305676) (lf 1548443) (lf 1548443)) (node (lf 65426915254355) (lf 16845832248) (lf 65426915254355) (lf 65426915254355)) (node (lf 134706483601589) (lf 8560226107782356140102) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981128999074) (lf 918844288233209928) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747322053) (lf 1008898681950814248) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 882780299661443080) (lf 17114587295) (lf 17114587295))) (node (node (lf 86321394720907) (lf 3178821) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 7527136352371890192400) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 8265105220901695832128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927719) (lf 9076536755975767752724) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 98967723868206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396644407632368042000) (lf 16845488142) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1080994218401956012) (lf 127555697705016) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 139653010145376) (lf 4362575901) (lf 4362575901)) (node (lf 999917328870719638) (lf 16375832692) (lf 999917328870719638) (lf 999917328870719638)) (lf 16577880279))) (node (node (node (lf 1006706695) (lf 3195157) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 123158389325902) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 7084360467899201519662) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 7674512144379207122956) (lf 843877) (lf 843877))) (node (node (lf 6346382602072256233604) (lf 3391821) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 105563585773596) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 9371954907919625748556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 7305649325995941199894) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 116560312827956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102158438002440724053245970) (lf 16845553686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144046262788374702) (lf 16375513176) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15101075615) (lf 131954482839580) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 8265042150715703230492) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287955020955674) (lf 138001863344196) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 16577896633))) (node (node (node (lf 9740205152082650513412) (lf 3260709) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90068884478223274941366282) (lf 92368640737296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 882782498684698636) (lf 1925283) (lf 1925283))) (node (node (lf 81605370723245044590043146) (lf 3277145) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 93091568025198314593337380) (lf 112160789856286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 1130504670667014152) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241449) (lf 101166076067876) (lf 15638241449) (lf 15638241449))) (node (node (lf 10256632915856606773254) (lf 900809545336029200) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639145) (lf 12885540928) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045637) (lf 137999715860516) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 8560226100085774745656) (lf 7852679251) (lf 7852679251))) (node (node (lf 1400995) (lf 878297596391964716) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1130534362313244752) (lf 1810525) (lf 1810525)) (lf 1711431637323710524)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 131953476263988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 8264961092519480180776) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 747672310840082440) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624500363) (lf 3326265) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 9371702673355143708688) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 9371846809433940754486) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 127552879132686) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956877) (lf 3342691) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 95669054717996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 1130504670935449612) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 11140792358) (lf 7315497005) (lf 7315497005))) (node (node (lf 10478020865789331144716) (lf 13087801408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 14362001486) (lf 1564827) (lf 1564827)) (node (lf 48934106488855) (lf 13288824902) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 1062963868517204048) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1144024267454660680) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 9371954888128416448552) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332555800657) (lf 8560181037701221892104) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 112710479093899) (lf 3293509) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 900799095546380304) (lf 96218744414351) (lf 96218744414351)) (node (lf 99740291179273090748661770) (lf 1080976074177347656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 127553281785876) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 112161863598126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556881) (lf 10403086356) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438324303) (lf 108864805060676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86441664369572064459407374) (lf 1966115) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499765) (lf 756690504540028956) (lf 499765) (lf 499765)) (node (lf 9076798001593970114710) (lf 1130511270958104632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783927))) (node (node (node (lf 1543626759) (lf 3326231) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160357) (lf 963886881576763476) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821735768226848834) (lf 9371765740242601426990) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 7231862344203410636812) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3457359) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 116558702215196) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 1144031961552699470) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059530792) (lf 107762206408726) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117110136283269) (lf 3359103) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309215443) (lf 137998776336406) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 134155988795496) (lf 16175194349) (lf 16175194349))) (node (node (lf 15101075601) (lf 900809546275553310) (lf 15101075601) (lf 15101075601)) (node (lf 4228309039) (lf 9371864809538799108124) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 1130537660042870852) (lf 2056413) (lf 2056413)) (lf 2007273))) (node (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 100065222246416) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7527136372163099492404) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 1062926485121859596) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 3391835) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 123155906297886) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 1130512367248523272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638012073) (lf 11006574628) (lf 15638012073) (lf 15638012073))) (node (node (lf 118208171532435) (lf 1008913528579162128) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526441) (lf 16107700288) (lf 12953526441) (lf 12953526441)) (node (lf 117112149942421) (lf 1130538757407031332) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 8560181070686570725444) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274378863047984037892) (lf 900827139401121836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 963857187447881758) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 138004682096728) (lf 6510321693) (lf 6510321693)) (lf 1720444884026638398))))) (node (node (node (node (node (lf 90119) (lf 2089185) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 1008900885470511148) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028280) (lf 1144046257351671838) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 1130537662727225452) (lf 6241755165) (lf 6241755165))) (node (node (lf 900812294115631236) (lf 3391789) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926403964965) (lf 116557896908816) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 7896107282434980642868) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 82472901722126) (lf 7315693637) (lf 7315693637))) (node (node (lf 95668115996815) (lf 3375457) (lf 95668115996815) (lf 95668115996815)) (node (lf 134702591025317) (lf 98967321215016) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028331806795) (lf 1130531058946473992) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040960235) (lf 135250937036836) (lf 16040960235) (lf 16040960235))) (node (node (lf 117659959222418) (lf 10603749406) (lf 117659959222418) (lf 117659959222418)) (node (lf 516147) (lf 117661166649416) (lf 516147) (lf 516147)) (node (lf 990909030104334484) (lf 1130511269750145062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 936856480538820676) (lf 2007157) (lf 2007157)))) (node (node (node (lf 873787397950750852) (lf 3285391) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 88859811120682653817520134) (lf 1008906383028650038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7896107275837910876200) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 9127526408) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3375425) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 7822203192758487072784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 7674728318260832927758) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3342697) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 1130537656284774412) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 7674728331454972461094) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312397) (lf 13691805772) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 123159530176596) (lf 1400987) (lf 1400987)) (node (lf 135804116164807) (lf 2056280) (lf 135804116164807) (lf 135804116164807)) (lf 69826975162455))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 963882481382768716) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377182341) (lf 7379517379178834346028) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401323098192) (lf 9076734907762302648328) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 131951059648528) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9371909869724328706120) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 7674737328758622568468) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 3342711) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 16107552814) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653840) (lf 137998642118676) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192090799) (lf 13288276038) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966579343) (lf 17046986878) (lf 14966579343) (lf 14966579343)) (node (lf 12953559213) (lf 7822203199355556839452) (lf 12953559213) (lf 12953559213)) (node (lf 1549287205854937160) (lf 1130537659237564472) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140204310421687))) (node (node (node (lf 4765048839) (lf 3522845) (lf 4765048839) (lf 4765048839)) (node (lf 1044928033423917192) (lf 131955758227542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789314) (lf 7896107279136445759534) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876131) (lf 9395961868) (lf 1876131) (lf 1876131))) (node (node (lf 43432789811215) (lf 3293521) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 92369580261406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 129752439291926) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405154423445291048) (lf 116560447045686) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 64327403610195) (lf 1130494776941264932) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175177961) (lf 7674728341350577111096) (lf 16175177961) (lf 16175177961))) (node (node (lf 123158188490896) (lf 819747502097350696) (lf 123158188490896) (lf 123158188490896)) (node (lf 8523341855) (lf 9371954881531346681884) (lf 8523341855) (lf 8523341855)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (lf 2089211)))) (node (node (node (node (lf 155659) (lf 17114603713) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 819750800632234030) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 7379481348182792060968) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 78074452492296) (lf 15101304989) (lf 15101304989))) (node (node (lf 2885804043) (lf 3457327) (lf 2885804043) (lf 2885804043)) (node (lf 11068532865973856059428) (lf 139647641436176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 9371909858729212428340) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 738668410120208398) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3514795) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460757) (lf 112161460944936) (lf 134702859460757) (lf 134702859460757)) (node (lf 61028197556295) (lf 1130538755527983112) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 891802892078989348) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 12080021539) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 13690847308) (lf 1564861) (lf 1564861)) (node (lf 1098999269653250196) (lf 1130534359494672422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724904574675183108148) (lf 1071964470836396100) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8265060171711282511912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 7674674271766769500168) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143932933) (lf 3506497) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 7084369458605781860368) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 1008911876090347584) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274535) (lf 1071934784022446094) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 123156845821996) (lf 65425170161703) (lf 65425170161703)) (node (lf 12396576851988690042896) (lf 1130493675953225742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1080994218402152652) (lf 108863999754296) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14832345229) (lf 14228414548) (lf 14832345229) (lf 14832345229)) (node (lf 1548349) (lf 16107880534) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 16846258284) (lf 122609976533143) (lf 122609976533143)) (lf 13798700558169410289718))) (node (node (node (lf 13221666949) (lf 3408145) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 116561319460942) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9371900847131911159852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 78074720927756) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479093893) (lf 3195211) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 95667980976156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 131955086180428) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 9002947938064399990804) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 109963242962996) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167571) (lf 1130538756333289492) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 129756331606096) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15100797085) (lf 864780749122306076) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 8265006121918684200988) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 936856485035114564) (lf 761931) (lf 761931)) (lf 9372058511608756486326))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 1144037463741677664) (lf 1400875) (lf 1400875)) (node (lf 126458200121538) (lf 9371864819434403758126) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892515) (lf 7674674273965792755724) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3359063) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 100066161770526) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960662733) (lf 1130494775062216712) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 91270471270436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47830836371475) (lf 9664225296) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 139650191573046) (lf 12416639157) (lf 12416639157)) (node (lf 64327403610181) (lf 1130504672546062372) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 891813887195267128) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 417827) (lf 900827139132686376) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 7379517371482252951582) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (lf 208914994790460)))) (node (node (node (node (lf 1204357) (lf 16175079617) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1144009973803499566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 6715425583125804515368) (lf 565315) (lf 565315)) (node (lf 1008927826794610844) (lf 90169080578056) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 711647911196475408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 900819986267308086) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 108861181181966) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023080250851340) (lf 3228003) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424759956) (lf 123156577386536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465414) (lf 1130494775330652172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742765) (lf 107763280150566) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269907) (lf 12885426211) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 16107798604) (lf 2056381) (lf 2056381)) (node (lf 48934106587159) (lf 13154607172) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547861) (lf 1044943972181147718) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 963880284506996808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 131952670261288) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621446814) (lf 8560172030501967134728) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 95117487743115) (lf 3195205) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 864770298527350800) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249747592) (lf 9371954901322555981888) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798663) (lf 91269397528596) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 1130485979774369812) (lf 123709085556937) (lf 123709085556937)) (node (lf 1067481769849749676) (lf 130854232637496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532541) (lf 17047617662) (lf 532541) (lf 532541)) (node (lf 1108007568553951382) (lf 16846323828) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577880247))) (node (node (node (lf 1543577607) (lf 3277077) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160359) (lf 16107724878) (lf 128105521160359) (lf 128105521160359)) (node (lf 56630687948871) (lf 810743595673223214) (lf 56630687948871) (lf 56630687948871)) (node (lf 942181) (lf 6051207673089068548108) (lf 942181) (lf 942181))) (node (node (lf 7526974222789667537028) (lf 3457357) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7717969971) (lf 109961632350236) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 1144046260438679628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760168) (lf 9076536757075279380502) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 99516339626117) (lf 3473789) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 1130504671606538262) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788341934) (lf 16509747288) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12953297041) (lf 774708756708950046) (lf 12953297041) (lf 12953297041)) (node (lf 4362592303) (lf 9371846795140289593372) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 1130531062973005892) (lf 1827037) (lf 1827037)) (lf 2023657))) (node (node (node (lf 9740205152083120300038) (lf 3309861) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468587) (lf 94567664025616) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 819754093462863924) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 936825694213242892) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723245044590043142) (lf 3293529) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101716973740197) (lf 10603839518) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 882790748243132424) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145161) (lf 107763145932836) (lf 16175145161) (lf 16175145161))) (node (node (lf 10256777031044682629126) (lf 900827137522073616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288703145) (lf 116561118134336) (lf 106115288703145) (lf 106115288703145)) (node (lf 64327135043605) (lf 1130533259848810532) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896979) (lf 1044936275599753272) (lf 7986896979) (lf 7986896979))) (node (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 900806792127774750) (lf 17114325167) (lf 17114325167)) (node (lf 6510321749) (lf 1130537660848177232) (lf 6510321749) (lf 6510321749)) (lf 2089087)))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 131954483036212) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 101164197019656) (lf 8523620447) (lf 8523620447))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 774698305979777040) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 9371864823832450269238) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 134149948997646) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956873) (lf 3178857) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 85221547114508) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429720636300764741676) (lf 127554489745446) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10478164980977407000588) (lf 13423108168) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 15033172046) (lf 2056383) (lf 2056383)) (node (lf 65426915254295) (lf 16845946950) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 1098992666073038928) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1144024269602144328) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 1144046258022760488) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517712) (lf 9002902895471056437256) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971431) (lf 8265042144118633463824) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 963880277192065096) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 129752305074196) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 3162487) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 11677581358) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579089) (lf 16845537300) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438324271) (lf 114362363281476) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671546511) (lf 1966243) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 7822176177757792567324) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348821) (lf 1130512370469748792) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975))) (node (node (node (lf 2617368583) (lf 3375389) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 1008922877850550356) (lf 128104447385737) (lf 128104447385737)) (node (lf 98530627489893313900199942) (lf 7527136368864564609070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 738667310608580620) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 3178833) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 1144037459110920270) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621353596925313064) (lf 108861718052886) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 1130531059885998102) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 135255500439656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105563720745104) (lf 918823944785068062) (lf 105563720745104) (lf 105563720745104)) (node (lf 4228309023) (lf 963856087936253980) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 1130538759554515012) (lf 1810587) (lf 1810587)) (lf 2007225))) (node (node (node (lf 110512261111941) (lf 3309863) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772016811) (lf 105562780467216) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 864790089736650804) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 6051198666989325418510) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3473755) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 16107421726) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 1130517864806744072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 127554355527716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782145171) (lf 1144003925214478352) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 139650862661696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134705007206597) (lf 11140382747) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 8707755023276515573828) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414891845003001860) (lf 918828892922937388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1008893184392675358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 138005084799064) (lf 6241820749) (lf 6241820749)) (lf 14093884494345342271550))))))
set_option maxRecDepth 524288 in
private def p38265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c0828099003a005408381c7038a35546a9806904da06dc0d4886d06920eb20dbcee30b2235546a981b706921f341d6875506161d7c0b38ee70aca13547fb486d86ae16dc16d88558aae05920dbc3570b6e0b6c2ab816680d71b3c0f984210016042c02b805900b60154743902f20aa11bc24d8ee50b223b8c76e81b7020e041411980990016015c036806b1dca3a7c75880551d0e07146a988791da2093c42a41b78016015c02a8e8700d601b415e82c30d5235546a981f31fe6003443c800909aa15bc7688eb11dce3bac02683110d32086c10e8229053e0eb409c904a8017044c02d800b036e3d12419c57b0afe17ca0dbc05900b6002c78c800b00b6015474b810b0016044c035806d00ae016c02a8d9d1b3e366c0db43c981320af408041b7837e415c80882bd05860d1c11483ad161a2b9c588862b036e21b441988dd0a3212ec587853703ca0f240f046578f5e195c36d400b822601640058e911e3541060df8185206b00740814e918016016402a90351d2100360068001209d40d6005810b00b206fc7f68103209200740c285af0b52360c2f98f1d037e042c081801d030a1644005806d00b2015432781e103563adc0049060a0270b8c1d650018c2213fa750c79b0fc93a5616d835491eb013c0b24803876e1012005c00b022601ac08580551d32200c47a90569d0300740c248f5837e08a458c881110260792413c82711ea171a401c00b0226015482f44cb83264002234c137030d06c63f388028017042c02a81b11a6a34cc00584691d29002e02a81b10d9e01ac036842108d611bc2d8800b1d4106c63678421021601540df905720924104235846f057a0b0c24d85af0b52132c6cc85f30c9e40441a381b103c1226e498889a89971b3c210846f0b6211ac24d810b20ae41540df9049022601ac03680a100ae016c02a8e8104522c4457381910c5606dc436883311ba14642658b0f202607848219034a0cf107c0f88051004d41962ab85f288d3126c210846b08d2197c33485af0b5241942f984dd098a005422650658c9e13a42a25063893a414a830c4211e2e36047488d83093606fc081904908d611a400a865f0b5e16a4226844f0c2217ca82fc10b20223a6249ec277054520ae415893ca0bb21cc490505b8d4601442265059920a22f20a6c1bf0306007408040098ae20024000814c90e725344395057837e041a0d8c1b107592c1e1b08b06a0ab1284829c6c108d541462b88b8490ab015c77280591db207cc6aa806904da215402685650ade3bac18886a1043a05940b483cf206304e41d64e9f8ae22152740c11300d601b4085805900b601548088e971d221084367846b08de16c47508e9900170034005800109423a6c74e86810d5640c405686db1242208443988b703fa10c474585650ae215bc7408e9f026e40de026831102c940460df903690f31aa4340800b0002404436d80ad124e07f4417c82f10f1027e0cc809e90ab003400086810d522152827c68110ab1b6c7f78430829b171c7fb88f3129a02ac42a814ca09b24c447a504b8efa0b9a824c09b020540062f98397036521a68008868a08f1084234446b884211aa81ac6150326131c21084a108de16bc2d885a90be613040819034a05f3b7c210902ea08b1b1c36782caa07707cc81d502d884240b2821cdab206236ea820cfed1a6540fe17e86a10efa1e7a81ec205004d40ee11a86c30d9e12d2811d02310d140e639d82ce907320e44345037820600740c14fbf9f7e237281ace9d20623a82819c7070ea140c63558ff2a05f3b7c76c902d8d9e11aa815c6cd046940a60f98236a04f04f40c15025826e060a811c95f120d40860ac8153004d407e13b82cea03b18442c3501b8d964066210846ea02f1084367846ea02b07cc3678236a027183429b84faa0231aa47f948db92be236a42bc93110ad24ae4a1892aa01f183427d500d929a22da805c6cf046923be4af88eea0132184484500790662372443c953110d20e641c9005920e190a801cfb7121140064af894e9fff2c045bf81cd15c93ff645e890510ed3fee1e38fd69ff31bf425c4ff7801a000421685c71feb22dc4a688f29fe700340008681085e3fc636d8fef916e25344904fed832a06640814feb8e0e1cc27f4c27705953f9e13b872d040e0a927f2c66b0ce21d427f1c65f0cc21d427f0c83512b13f7e05087131fad3f760ae84430b1d3f6e4ae894e9fb307d40fb83ac9faf09dc1544fd5915221864a988609fa73f142004fd184060f2c1514fcf915222564a9889492ef108c21285f292eb25dc4ba802689c313842f94fcd82861e1c2c44fcb85b63f2613b83cb07593f1e0c7860903413f167db88a89f8718243f84fc18d3e113a43dc8710eaf252c43d47558eaa19a43ab491392d222c62008837906e22c240ec81d122619727decfbd0ff93efe49a89649f7b2594447c935111d22364af888c9f7704dc0134fb98aae16227dbc95312a13ed60c883d9080a06ec7d9c8a71f63257c4344faf92ce21be487886e92bb257c4ae4fad81420aa27d5c3cb05493ea61ed86290ffa3e9e202886592ba257c453484f876a063c20280a9115e068c41ac83510c910260c780a90346045c4308953109d101e30e8642870310241c084069f4b063c2fe83b503413e8e0c8862107b206e2323c4bf09f1191632385cd0c89) (ReplayFast.packedGroup 6 0x1a6c8864fcb87de3f2a8b2c2e902c9458e12a90fe9103229444050a58486429242ec4c109fd0cc63b985a3066221728b0c01502091d7e318875ea2bf1c1c33c510180763fcc7f790dc90bb05e43d7910110b941fe83f86daa05707cc1a8902aa083047c8205157897211aa898d13102f143fe0f990fea1bb105c34090dca23f3f541ff45818832455a2b1c77b0be604fc2b1457d8b0215f232bc6ab0cad10c620b8430a1ef07ac11350a583d61abc88f494783d644fc15a90f6924f07cc1a890a48caf249c4a38656a2bb069c0af515b8cfe42f28aac1f322a945660168074a2af1674231500b83e60d0c80551558682402a87fc6cd21fd454e38388010ea1454638485f2a29f3fbc85e51098e0e1cba2d6c5ad221111b621085b108d944de38189158e8a1974496894d1229250630885888d73090402c86b9226d21e630f887880231ac438187af1282251c4a688a5122a217432e801102f124a64a68928a29b072c39c514b8d1615dc3c7484992962122497c943125d452600e8108a28f01040445145837e061244fc95f113e0e328a1c6f50cf1450628a912b227f1acc28a8460a27b0c9487c513b8082021289cc1f3201544de03c87730f5e440444051358f860d622c7c0410105162e2c585d90b1d43b603390eca2670f1c151513190ba229447c512f8f8616e2227c41f089d44b6230912b81e644a642688c4a24f17a42f185b2a24b0e841645123807e04940415121807e049404248599296216288fc325044d443620f804b2219447628a874486070c0c17c83aca1db43cc876807983d601e245bc8b70ae2253447985caa2371c0c38f5119826205e288bc1bf02054456336866f004d444e20c833121aa43e4876d0ed119144460df9092a21f1084348804b093a443627b844ca21713d427285f2a213169c2f95107855e0412882c94d116e438a881c7b30cf10d3e02d90f286930d241a783aca20322944a348bd929a245432e423583e608d2415c82b117924fe4a5893ea11f07ac02c80798d72423a03bc077000201e287fc343046943f620b80310861420638387528f6309fc1d647ada10222da32cc7b10cb21eb287dc03121c543e60f586bb044d01b6361806ca1ef23248768224a1eb069c02380dea1e7106435b859b08c5436686c8880a1e309a458650efa01a230a876c90510fd43ae2f184f8a1d319f436d50e78d8a1f3c3388758a1cb1b6c834891ea1c7105c345856f086141de0df81888b77108424f90768b7316e42f085baa1c3155c2db50df8ef21a7c33c50dd8ae210c27e0c41f1f81436e02381a72135432e19890caa1b3229449386d682ef1064231817710b6231a86bc59d170d435635b85a308c5210e85e805b124a01d41adc90510850d661ac839906b5434e01f811b21513fde0f48ff6a19707ac86550d183d60c9c121822720fe1b72867c753100a1d62426c9431099433600b8182a1971abc031822688cf1084233485b9262216a18ec20902ba0c6618e8391063143260c8861f07ce1fec7d781b8a18f18cc2db50c583e2012410a50c387b218847754739826e057a39ac7390cc21cd2860c605015a3b7438e8293217f255c444c935111142f635686daa1771a8c10e50b986a20d14132457d8afa17ca85bc09301a942d63ac876e846f0fc41fa8236a167107c351821d02a2056c01380bd08a142c61f78352a15f04dc0c24fbd9f7a0aea0fec1e9006a0a2c0fe50ad826e0592855c15b062d42a604980d8a14f07cc852c6cd046d428e1f5901ea143041413c80930555427e20f860b0c1a114219bc3371293258c44bc949112d427615282ad04f2035a84dc09301ad42660cc819301ad425e2ac8784a12b230c49bc94d126d424e0498102a12307d413c8026a11f0c9c113508d855e1d4a845c6bb08c31064230493b8832019c231487590ea24c449d508985b60eb2843c04f02c142160f986c90cf1420e3ab883aa103253441e507f8eae247a473c90511cd41f683488dea0f701cc460c8c1129620ea83cc27705912af62858abc9b8f14946604d4d9b8e0bb46a648ed929223b283bc045089d1dfe33c87e90efe17ca83ac38d114e257c44f495187ae1002418c951106241ce4848640a0e30ed4201506f876e1fba836c5fb0fd910be20b842ea0d7106422e506992962302830c5df0be213ea82fc1e903f9413e042826c8ef71fa43bd504b882e1a04244842ea0871d4c817c27707591dee3bd85f29fef0bb4341803903fd3fce340848d0db5037e09b816081b7036c00a80de9dd73a7c3204ee98c2210d427d4ee783220f8c07781ba90070f5c4014edd87821c743f94ed9876e17ec30d8eb18c863a7e2028e97921a243c4574e918bee170c31f4169831e19042b981a082c7058c00b81689d0f07c402186a1060e096c10d4d9b809e112a410c01d0c66040a40fc0131042207a46ec70d098921e6321886d8ffa21564ae890688df10842d886cb08dd1d7e1fb81b0836f1a5c12986fe80db07cc1a082570469002e34181fc8013015c02d800b1dbe002c08980571dc2002c02b805900123b62035c7530e0e0aaa004c06b0d9e07cc210800b00da042c02b805900b60154743902f1dd24154237849b058e16447718edd202a08cc08381050012071c00a801d1d6206dc1a1836d10aa16da0dbc00b00ae01b4771859100123ac402a8e870216)) (q (ReplayFast.packedGroup 6 0x3c44268037118a43cc730463b80c2142c75a8d151ca2398431d916c9d6b0184285808d006e03cc8bc884d0ae223148798eb49cbb018472e8f0d011a44ac8794f0b92be43442528ef89da73c2c2ce8ed2a2f302342689178a2d300dc2689168a35319048b7c8cd121145a629788e111be4034834916e92bf3bfc8b48efb0a16434423880610d5a1184834891f0daa19fc78287d112be2e728d3c2db062546963668232a2e30b8c3445169a2d23be207bced31cba01748b840f584fe19e2003c0f7000e03d248dc59f0f5d19661a081888c7b160c228463b8c7618f4030850b0d6e43cc2cd88c5118e213449788fd01ee03cc3d786590122196c3bb83e7119a258448d87fca34719a43975169a02e39fa04ac70f012a0a0a89fcfef0da939fe7458e7f1ddd44f63cd8584a1671f847824e7f9dfa434423891a31df639fc8598ed10a1645a2859d13f118607ac030850b0832448c88e913d1cb606d404690af030a3acc09790b2a3473bbc73f90d11df63be423884a5093e448c77f8ef71cb61abc77f91a1a1aa403449086810da9467e0da919d8c72078a8cdc4cf209545b601d85710b9623cc478900d20d245b421851998ae210b28cbc3f30759465682688c69d1f43cc2cd8e8ea2d316745ce50a58cfa1b52747c8c7209a1722746c6c72031018e03190a49d130c242c248b7916e22ca58ac5bf162939fe86886fd1dfe43441328e7f047211c47468eef1df224147444e8d847211c424f8eef1dee1a048b48e898fb23c1a73fcefb1cfe4342742c7d11e0939fe132823908e239fc7458eef1df244fc834891f0ca939fe03f823908e2127c8ca8e851d123a3c74686af0d02440473f813708d20c7c1b6822702ca1594006519584723bbc77e8ef70d5e017c3409101044e0c7c76884691d65464e194859f16d145e6079917908593b5676a8ed31cae142c030808d09a245fe8bf80f2a32305540a050d5806e43528c7c68b0861463677e859f1e0d208e41180f2a317011434a844ca3130b740a0518785c205024a9c9531de9208e4268822a30b18448c1c587230317a427d48b98a16167465f46df91c622e236ec2590dfd195636f86550db9444e72b859d1cbd3bc62c18fc09daf18d40e44d738982027a6b8cd711ae617ca425c325064e3b5a078c50b00c244f4078902b0d8608cc15780f71096213480688c508c2195435b8f0d1cc23966268842e81e301842858e591de2444c04680f122ff212c426900d118a45be217916d8caa11824a5c94b1df544f6030913f118a2134078808d1cb544760878e5aa22739642688ef0a1bf1ab423048e791ce249286bc6810db141f683e8532a1a33bec82390d11df63be423d8efca1ab134482550d1a08e2e0c77c850b1d15430634d844ca16700cc40f495f92be3bf27eec0b5004d3c3e18f87ce92bf166c78349539dfe090c777494d8d9208ca4a5c94b1e1e11cc785494b890e11ec784485790ae004a4a3c6cf08cd2516360846682d317f40b4456392ee158a0bbc06502ed250e35790d090871214421493583e242ca204c3bf081124c6023916c923b1acc4a3491b8d66447248cc48321ad245e1e090c0921f107c8bf46b9864e1ae2486c41f21bd241603391129207106486a490180ce44f2005c1e9001523fe3088fdc8343063c0d041bb832206ea100c1e9040107fe0f481fe8347063c0d141a5831e06920cec18f0339067e0c7819e8857105c215442d882e10b2219c417086506f60c881bc837306440dc44638832118a112c1eb0449088e0f5822288bf106422f48b3891a45ba433c8b310cd214e4598852919f243c46748d9921e2432452c90f11b120964528824905b2294416489d914a2272422c8a51089228e48288a2910b24144424829920a20a247bc90511ed232648288c891af24d446b4851926a2142466c9531199220e4a9888291ab254c46a48d192be234216cc93105b123f64988944897b250c25e4275928609d2471c94311c522864a688a09127252c449481b9296206a32ec91d0cb923ee48d865c91d7246432e48e9922e19722eac9030ba9234e47f85d491a323ec2ea48cf92021752466c8fd0ba915564758554914723a42aa44bd91a212f2450c8cf0979224e46684bc910b234c25e438d91460e32441c8a107190b6644982d884eb220c13a4825910a09d2009c8250025208e41180129037206c00948299052004a416c82d002544fe35d80670a16118287cc061227d42ee03390f8869f120c1a7423783e608da84bc1f121751a263f4909683fb1a240fe508b80ce422a46ec42311b93b9e3158ee69fef09247fb4d9b883e366a0dbc6c3036d05060cb81408f0b1fa43c2428383ea0a0a119c1f30465131621184c48367064c0d9421d83e2087210dc1f10435085e0f88216843307c410c423183e608c2225c41f0895114620f84508e231fac38842e783ee0b9a10ac1f1042907260ca81c89f870f0c7e1444d883e1132224c41f089111b6365846ca0b7107c82d517f89da11328bec3a107360d5222ec6ad0832439422e517b8aae16ca8bcc8491169415e08f9056a2031234880517784aa4552113c6af03d641fc11342ad85fe0eb2153c2a707260ab28bac7c30fc945ce24f846aa1bb123486e5171811a03ca8b7c03b21b945b60d3815f003a03528b5c6c708d545a6355907f2195459e0da81e4a21b) (q (ReplayFast.packedGroup 6 0x1d5c11282af0212280c0778d328ec707cc6c0866f0cce278c11f8da90ec6470a4bccd6b0516065c0cc89ff09a613546d08d97083e009c0f986671b02113425484a719e2099c11e89e28d0f34646d68395074e0aa42f881970326177c0cc81f120ce4aac01385011b2e08e421084d50d0e00dc6ce8a0113a602a44bc92ad146a10bc04088bf19e221144fa52ad88ee11e46d4825f19e14aae0cb8199043207c43328026a5530f6420149ff832e06644ff8a01004d4a9e235849f093a099a952c121020127d602d807293e7065c0cc89f513e6009a951c10b1fd9479636791e4a54308ac80c529f8162068a390c7210e4e19e294ec69b0d32161291fc5fb247d4a6e31987c3030216da199c3d50666100c455c89711554a663f5870d0be54a5e0fa81f305914a560ae879b0b154a4e0be8026919b187c0c785fd11994a462ab8586a51f09f4167528d883e108c27c528b8bf2136a7dec27101d23ef2944c4b909621b0480c4fbd87ca1d0c7de52878bfa49da942c5fd24ee402432052838a4a1874940c5fd24ee49fe804864290a7045c4298910a4fb1b8c23284aea4f7033c0d952798bd2178c2db438383760a5e811864085230a5c1c18290a4ef0efc05481a2a4eb152427e52739f12390c23c8f94a4bb08a416648dd91ba17ca168c3b324b90b36168839b05993b762fc92271db949c61148358a4df08a4936d17d059549ae200926990ca1fea933c271122d49962af814092ab11b44a383548af315e44aa526387ce18b43fe522b828648aa2ffc3bf0bfe1e34433895b24b5498630287f2a0731e048fc41bd9f5e06f2448c0e120710aee44882ba842f1a7410b489190de224292fc229059549761388292a4b71c7430287f4a4b3181476e44db8976136a476c73b0ff915e64768578a4af1ca43918678a4ab0f6c3fd525386ca2542928c3bd0f1a1fc2925c0c32495493e13b83f7059d49361018312a49702dc013524985b60c5a923c5e309fd49167e287f0a4871a6c22752419fa61fc291fc401247b3f143f9523b8b1248e62f484fe929325243fd44d78976135a91bc55b028148d611e8f1ea4671a7410d52318786182438987f2a45f080c18a522d8aae16d2915c787062d48a625d851aa44f256446c863ea44b1cac06582a8a4470f9c3fd92219f5e06ea90fc7430ff948763fe8fbf0a35486e1d082a4a433233c4b3521787d60b3a46bc7ab0ff5136646b84d88bff0ee42ff80b10296069290ac0fd059d235e46b8862a42722944ac52118d42085a907c95711ae136a906c2a304f61cba10ac04d0429482e0b587a106ad482611482c8a40f1a5c10b52058d2e480e0218218a40312944a251ff807a47147fe90e2a3fb04ec01351fb8d7608928fcc13905cd47ce8f9821ca29306fc8a4818a82cf0f3c0b351f790ee0d6c004c00900e90e3635780591cba43dc16a83dd0576223c1c650dd8126047408247ad805a45643d690dca31f15dc8c751f58d5e3fca8f9c0d302c547c60248218a3df229c20251d58d46475272fc68f1cbd47b6024812ca3d7094c10d51e9875a479e3be82e6a3cb1a8c0288f0ca3c70d0411a51e1809a1a84188821aa3bf2e8428f8bb28897012c22551dd8b5e40628edc6a300a2114246ec09711b947660178074a3af093c8aa4009801201da8eac051089d474e26e85f2a2230474888512d808e069c87a87390aca0ba48968430a3a30ad472e51cf8936243a469c68111a54396354850921c93bc60278ef0921f012c48748d3886210bc2ff854f09b6235c46951178246445a789c2531e2546e634a91b8a39b069c08e90b6a397238c41f51c98b2240628e3c3050435471617791c4a1071a3c21746b58d6a00ac0869082a38b1a340ff4e598d1e39628e1c4a70dfd470625f8710a37f1b0437f51bd85b60d5a841c2b500e6420c11251bb894211aa8dcc49d089946de3678232a36b00ac08691b48d671acc02d802b0a12044c4608460a36b015487c88c1918201c28d9d161010946c6095808aa1cb43942304ff19fe210ba8d7c03b05da07fa8d6c6a10435417601e847703fe417485e51ab85b60fbc1ab51998bae16da8bfc043011145e61e58fd6a2db032c27e51658d2e08628a7c03d0d1e44ac176912d917e20bc0ff512b8ae210c2894c51f1509444e01f8084a20f167423d8462a1a3010c0424f138d861a5c786c2350466086c7e582189e171a8c10d4ed587360aa2769c6a304313ad602182149cff010c0414e61803a059272fc03d086207fc2b291649cbb1abc12282248a070164122915889fb13f42ed85029caf00ec8cc4e518d76019c3ab910704493456395876e92bf1a048a790d4918b1b24814484d858e253231dc3f106ad16063e7845f8ac21e040a040f78d5a248448f900d20d2412c290846081e7465483540f180ca1602003ce8b1cfe3bec4af82592246447473f895f04b2448c3618233055e434425584a508e23bec785850b00c2001c07880f31cbe0234268803722fd03ce12c86c304660abc891850b01e2018411a831f01ee444c72b845f118a231c426885b001f03cc007817881ef0184285808d006e03cc76a884d0b3a231422f40f180c23b4c07b912908bd001e78580611df6142c73f895f04b2448c3618235063e08cc15790d1095611c481580071cbe3c4c04686b72259001e030850b1cba18ec85781b5000e) (ReplayFast.packedGroup 6 0x346436d802912422494806835b12ea002467848c3847e09146b5804319e1209e6a98da911860114020916312ea365c69e8db9117612342b8859f104d230e4618d9d0d9e36a40148d530bce17b467884991232365c4bc89d18b6e40624bcd0ff0472002441e900d21c61f546da491980ae12643b4802900a2013c6b58d3d0496456441e835b10e624940ff82f31b6a1ccc3e88db8918700a46a98da90326179c2f684530d5a12042ce80f100ca16d446188cb201a21144ba8cf112322b7c03884b5087202ac5c94975808a01046cb88b31a791da634086831b2e01446b547338d561b6a36ec20d05451a2e028804f1ad63fdc69e439d89d6113203bc4270be2065c2ef819900ee1a2c013841f073a13ec33986910ece1cba1cecd190332065c03b868b004e107c6cb803708423674339839d084e1a441d383950ed2369423a86dd054635ac399868f098e10bc45a88bf20d221144ba8cf1069e23046dc87db1b2525d60cb8193033212b44e889fd015204ac4ba48c180b6091c03a46dd8842367420f8d971b4a00dc36e84211b3a12b4678805b083e365c6d28475006e06640ca87b300e2042c08681031a651c0612080748dbb11d437f81b70472097c6c08cf100ce1ecc03a468b884e07c41ca83a7054619d4343c69108671d9c398418b83e6360403386bb03e235ac0cb81950eae41a407890f308c6354c6dc859103160d1418f8d93047642ea1cec1970332445203bc4271a320e9c1ce801b003200a403b8d97086608e43438cf11b4a123c34586dd0d7a1b0c36086bf1b020b2c6ce8db900b2275c460834e8dbb33c46cb8da5091e1b743b486910dfe12843978d9d0e0e016c38087b3254601c23d9c48f107a20ec806906921f60d3c6da87d31b711c0602d8d33011a043438046dd8ed21a441d185ed0dba1bfc250853b1b3a3fb402d8d33011a043438087070ea219e43d987dd0f091c0669983a7073a36c4167914104660ad46c046dd874e0e7435e86c30d8236c46c082cb1b3a01644eb89791a66023415a91408d1701dc6cb868719e2369424780290032006c21386911a32368483084d10dba1a2c3ad91088d1736946cb84170d22177c1d185ed1b621f743eb8db50b0a1e146dc868b0ade438c3b986790d62290c45a870110391b7634380770d821b746ce84b114051b761d3839d0332065435e86c305960422343c433047201dc21386871b491ad633487368d0f365c02180411a7a0e541d382a31a32064c2ef85ed0ae2161c3438da120c213442438b2717b232ec054807d15851a1e34885e70bda1da425686ff0d821afc6ce8db90b6611d42cd8cc4886701dc6cb8029084e1a442f883a7072a177c6d286870eb61c1c35e86b519e2010c02082a31ad634f4399868f0ae2131c27d8433095a22fc37f882f04c246bc6c946b58d0e1af421386910032006c38386790eb6369403b8d970052346424786b520aa3674004805b091e20f441d900d20d243ec8798db50ef236e235ac0691b4a365c68c85df0bda368483084d113a61ccc69e80530b0e08142b88c2c8d0f369403b8d97005234643438cf1091e1ad46d084d113a634f436e8e5693a7123c014804d1ad6396436ec8bf108a002235ac0771b2e36943438cf1091e00a42138d19074e0e543b486b5009a0a8c6b5868f001220f4806842f098e1cd235ac4270ed201dc6cb8da50d0e33c42478db100521a4468c83a7073a177c2f68d3d00a6161c2b88009107a403472b84c70dba094c1028d8105961ccc35a86692376367236ec193177e309405584a11536367409191b51a651a1e6d280771b2e109c3488d19074e0e542ef85ed008601041518d3d0b0e15c43438769095a274c36186dc93a736c41d38193073a360416589f31a660ad46088c41178e01ec0548aa68d0f01dc6cb8da5008234f42b885ed0bbe161c0218d191b424184268868718591ad60338199032a11e435a89d28d0f35ac69e83a7072a0e741d18199032a01ec12c82610596364c189810105da34cc0878aac80ef109c68c83a7072a0144022804f054635ac6788d3d0d0e01da501cda119e211fc68c81131a6604b455e49d783320654085810d020234ca4a2c327182d01de0228cf100a235ac03b876909d61cd203bcda500523684089849500ee20f443987dd0fc636d48e28d928d0f179c2f68239048e08f46c98d8121fe01b436182351b72354c18f80571b4a16dc2cf911910b6231c1a78d9d093a2512213c3a7072a0aa43438dad1a32109c6cb804519e236944eb84710906126495249d7808a33c46d280511ad60a2c01485e70bda275c11c824b048e08f46d48d931b0243fc0368db90b6e280c6a949d7a3ee07f2213cd191b5a1a1c2f885df0bda109c26a850113ae0a2c6b5804d1a7a36942c3857117214a969528da893af177c2f884270a0234646d68395074e0aa44eb52a5a0a636728e1c47100ed280e2cf8b2c94030d0486649ff8c420e0a4fac057223127ce0cc81952549275e26a8b268ec71b0c11946878d0e1d8a4bcc199032a04223b1c763072a0e9c15485f1032e0e742ef8199032a36b468c8db11ad625e41458501083e009c0f982cb1b0227cc15a89d3821234ca3b1c395074e0aa42f881970bbe06640ca8dad1a321a1c6b5828b12f213fc280841f004e07cc33789d71b021d8c11c92a703fa367443886bb00ce)))) (q (q (ReplayFast.packedGroup 6 0x34661cd838f0e560aa22bec04f0afa490a678c63903c9331605581a28f731ee48814cbb818e0f3c101837b1fa209b41d0807b062605448484c1187f23b5a553c0490542087254dc4e309e617ca1c3c0310d02210a19dc11d21b50ce619d83870671290e09c91e6946b016472e4a038d0244fc87d49d7a01a21cc72f463d809e18f24b8c4ab20a5247601e868f086111860cb819908c124663638750907b0bcc0ff482f886a12e2112d07f044903de07b8cf1146a2a6c6d6891908e200d484c84f71b5a20f4417491995360212469c0cb0e5d20f60c9819905420352417cd6b1b2e00f441e47b380ce24722efc6bb00ce1d5c8468224831b00f4347905e81ef00d46d680f70bbe063441788d31b3a25c4521910d1b2e20f408587b2907b290c6d681930332035c06a84c7050a0a846b5868f10790636015818d1a3120f62178ffd20bd177e48c88d300d2369425880351b5a20bc4698d9d12e2016c07b8a43032606640c684f701ba426414282a1021635ac03985df107a36e4439905f0d1a1f4c6da49199b5a246427880348f671ecc6d249199b5a20bc4698d9d12e203dc48c8d971486064c0cc8da50f66042c50147b38062016c3d980729233129c48c497188e211e423f89d691a7108441789fd1b02016407b8a431b5a065c0c98199006a009c0c6910f03e2365c6b5868f11a601d441e900d10e6420c82f84c7198920be01a804b1b2e20bc469c48f1b4920be01a80471a7a01246b5804b1b2e03dc52187e31b26453c6d247ad823a424a3b4c72f01a21cc2311ca7b029629c207bcdad006a03dc238910d182103de07b8da888c307c4024802681ef00d407b804b008e290c6cb8d3d08c234cc02a87ad1b49118608e8195212503de3b480f7084200d45218dad13fa20bc230862311a625c403948d3832e066402c802703e23592311c0350ed220bc23080f7084227f40348a4303f2099c553807300aa234a230cdad0326066408580d508c23ff431148d391a601ca553cdad12e320f4806862291a7065c0cc8059004e34c408e8970905f03dc21089fd0ed200d452181930332037484c8285021620bc005887706b601cc02c8055023a34c2417cdad0332064c06e82a11ad51da601a818d1b5903de01a8a431b5a064c0cc8d9d00b603dc0c68073107a0d6c8068873124a118431180dd0ed242f2311c4c709e213dc6d0904b1b2d11865218dad050a0a840058d6a831b064c0cc8cba81ef016c6d681930332042c07b80290062035c27b8d9681ef042c5218dad0326066407b80d7154e035426384f71b420a141508d97209635ac45f882f001503de08586ad0142290c0c68193009601243b48d971ad603dc06d8285001621c443b906920b21184231842f0976188c29088d281ef012c6cb86ad148636b42788da101ee435a662c28501b932ee0148031005e365c6b584f705420372620c681085d30466d484911b2d2f1e24d8bbf89d6416a521cdad04722efc5218bc71b52092c6b54a43948633c25dfc239177e2f1e01a8aad80922ab25dfca4319e235ac12387e31b252af66c08d6b047a33c2415c82b22952ab634e82a104312a9e27890989487290c54dc03f0069290e11c8083146b049401a4a019402020a501c0d7006927f60cb819903e6009a038c47100e127ce31681ba93d719f412286d893c718241e187f293a73ecc20149cd8c121fca42bd0ff0b6d053e42b814e933f13ac15449798f7616ca4bac6530a950e7634d804509520e72461c41303bd209e24f916a8ef3047c164468b832606540f045ed86de0c5a2f3c5e7090611e46e945e79b96123c6f145df80b641ec1a744278ce21cda1a2c75d0d8a454a113c04f0e71002601580088317016c23140778e0e421201ac4271a3201dc6d48da5044e364c01a8cf10056093424c8009107a0d6c8068873124a062c20f84211b2e36743568ff28317062c6cb868121c647d47f987331b6a360435386a91b721a643bc81f322be36c20c5c1970332419c3458d6b004e1a0c0f986db0d5e360201ac0771b5236941138d931a32109c1d383950bce177c0f881f3054635ac6c08265006a1a0c12486af068a27ac36d89e31242247c058900d031610bc6ce849f1b2d177e03b8da91b4a089c6c984270bce17b40cb819303320654013841f0842177c25785f18256194c0f045df883e365c03b8da91b4a089c6c984270bce17b468c85f10bbe209c11c80870256368427d84d11469209e2108d9d083e365c4af8da10caf04ac04245ed808a010c0208d971ad634f4124914e8bcf12344bc89f2868b064c0f889cd047e35aa113cda500ee36a42138197032a209c0c28183063e0d041a28d811b72179c4e988c30ed2089c3998059124233c480689748bcf17b42f385b3084236e43578591032e06640ca89f3004e07c46b58683047e089c32b805900be22046788d3304460abc08f8100904f36940cb8199104e27f420f899f004e07cc6c049fd832e177c2f681991b2e27f469e85870ae226c44d7802693fb065c0c985df0bda0584744815e933f01dc6d4821f084e369441389f31a320e9c0cb83950326066420f9067004e0a8c6b5823f133e262c4c489810152099c040896c93e711c4246849313af365c6d089198d360e72413cda500ee36a468c88271b0224644e9c499091a33c44bcc0451b2d246646186af0ed2) (ReplayFast.packedGroup 6 0x4d3c2f692f107b626ec2029343115207c47db88ec822f4d6c9a98193022e3f2c1b78d94822f4d4c9ad83b70702229c45488ad12ba3edc42892f107b6045a476c2a3054a034c38992d50fe5046606682a2822f09dc1e58b1716d6235c5d69261041e083408c806900de2e2437b8db1174e18043f9871322f248140508451097212d428e9139022e2e7c070862911da0b3208cc3cb04ee49840859109060a4b445ca86050fe61c4c8bc80a1023214845cf526185460a94069871324c22e52884cbad1c3e022c23886f71e6a2e7c7998db10c5217245d387fd11ee180449291090fe54d763e1818106ad4d6e9638b45076e0f6c20288a726b325749aa529f8c264a7a9abc60509a61fca9aad21f173d36c62ab8db0a6a7042c0f3534385b64c6c7e587e926854d461f782770796080c1b68229054a3fa43ad8264a477184491d534f96d60d8c58b487590ea1e3a9a6c2dd026e0c4a9a5c3b70fe14d2612882c8a68f1e8472c53458c521fea9a1c2db1f960fbc3f5915ea6831b143e748a5a4ae1e4c452514b8796452c189533f84060a9a99ec74f0e9a4b5a99dc79904160c6299cc72b054d4cde97e8cc4a66b0824189533387ee1d3c16586cd2545487e314921ea66308a41aa532fa05a16e2996d1390b714cae72c93299f5e06e2905ce59241606e2993c5d90bd21402992c1f725b14c8e1178fe8a62b0f6c98a4891a4c622444f953218fe63f84698531f8e2645e2923c5d7248d4c763f5827b07594c6e1e5820f26331e6418a52bd8c5a4af298bc73b0edd4c564a7895b262736e445852f38796080c97952d181a64b42988c8a908094bce18983191aa61e1c979530f8df2080c132530d81424002169c2d3113d4c2e1f181baa613065c16e8fc890c718241e1886303414c1e92c9213a426136a93dc15724f5222607283e32435218e7f08fc285a30b444448862a60b14e468a5303841a426a95cc729257123760d780d311b94c0630b85f2a5ff05440ab8026a5fb3f5420252fb9f66101297cc43509f94bde769858aa1570f3485552f59f6606ea979c7130fdd4bc64028bb489b7181438e84daa5df0f2c1d082fb05454bb6396918aa5d708841b18f14a5d310dc95852e787420e4c1d380f4a5cb2eb40b98afca5c70e841c98314a5c303fc01352df85be1e1296ec6f325b71e643f2482b905641fa969c315062e013410c4a6994d24b4a5edc6050c122f6a3afc7bb0ebd4b6616e8026a5af0f2c7e48fd905be19e296ac6050c023342969ca6b0cf14746308843523a2161215dcee707c60aea968c61503654b3e9588045203212da966c23505954b2e25f84c1050503d67ec80f507594b260249164a16f012485b52c7976a4b164028bb2a5873b4c18d52c185be0eb295fc41f084212ba95ec0e503754aee1d68fd904f619e2955c3cb25554ae610782a6a56f012c22852b5803a061a959c69b2563406425752af886a13e2956c20d054d4aae15292a585ee0eb2951c63507f206c294fc15b03654a2e1e5861501a606cc18282a6a4b71d3c33c525185ee0aaa26dc0ad0a42136a149c71d052548fe0568116a45f09ec8e0522b87aa3f4a911cfc302861e1c2c5521b8c4e06ea904c3d9037548161e780d3055147ee3a691c0a3ef0f3c0698fd6922f0edc92c891712b60e248fac837080947ce1f883aca3d7222416851dd82e6189c0dc51d18bd213e28ddc3cb02b6034c0d951b582b645a28d7c20b04d9463e3049276a31710dc3525169886a162a8afc67921f608bc1aa5153841619e28a5c3a1055543ee3db87c10cf1229687d83991b510a4e056829291172294445463b85b618ea8a0c20304d944ae1e5820f223309dc15251158e8e1d2433c510f808e47ca886c47322d1280e24c8a02a0a3123c82849eb8d5e27aa872c3b7247d1c0602c87009183120c460505d88fa4392347c68f20b9257e23e895e916f123445b4935809e24d22f6c79b0bd936c63098db0a2131aa485251078cfe1cca41ec68d1079280612a8a00a207147c9454fbd8c523ef287fc62d244543ee1e5922e8a07126428146b388fe1aca86dc065220d435e02c91d0807700ec89548a3883a228a2aac41d0aa90b660f782d8904b07b4412427583da09d225ec41b0979228620d88a0910b106c44248938836224a7f6c3bf1fd939663168e5891af0f8446b4d31878634c2841c03d2105426603391faa12f1804928508d891e43ea83fc03b231d41ee36391dca0c30f0492d505f8d2e47aa481c06512052a9e34e8aa694870bfc521463d8d3e18f24fec42113f93b4e0288ed2a097097c9024ffd8956462a7fbc051212d3fb6303929e9daf181c2018fd5253d3a260ac81b28bdb0b6c0ad85ec9cbf256c72ec837100539661f387fa9caf0f0c30488611f6e06849158fc29bc708a485848d78c4a235a6e9c7b70f821c826e5c3b307fd36e63168fb112ba06e419487fa998b181c6624db58c3e19026d8c15b1b5b1e6c2c44da99b5219e43f482df1f9136a611587491fd136961e58193018e3f2c2ee81b299771be465d4d218c3617f43204d1f9a42347c2f94da187360e3c1524d9d86c60e020a7c08d0066053a6cbc6210c8621e4483873b1f62428c07081ba9b27190442ac8550ff536061f792089acb3a5c3214d5387420e4410182a49a7b0b3c04980269a670f2c1bd8203243648ba698c6090345)) (q (ReplayFast.packedGroup 6 0x40720bbd3cd26e205dc9d983ef05b60f340c98117021642740f28a6f0f0e17343f38635075a09bc76d8a09273a4eda76dc10b03ca0b6c5378edb1f5129be76d82db07de0f340c9831702ae05440d581a714de19949698de3037e070c6c083a912ed29be01392e104fa4dba2e6c2db1db60edc3c3904f14de0f6c9d388a7115225747db87f10b9a18043fe8a5f0e7649749ec504f85b63ea61e683ef03261ec49e54edb87de07cc94b81bf26f905de0bb9371258a20622fac6990e6105de4028176852b0b741d281f7098e49ec9db92e082ef0a549b8938d279a17d40bb8117021607945978b7b13764ecc16e82df074207dc085911514964b8448b935b209e2e52525c1571463084c18c41778bea042c9b881e5052a0b741d283a103ee4e349e693b3022e0b3c0e381bf165e4ecc16780ff036a045c518817725c2245c9db41778596055c18c90670412010c966934f2272387c35386e10d9a3b6c75c8f2d1e5e3cd479d813102ed28c61678c49146232bc970927b260e32a22fad3b3052a4dc416f81f7022e1e642fa873b222a2cbc5188a6f14aa0f047d445f5852a1e1c9d983a102164dc40f282dd074a07dc9c693cd022e0b3c0e385f5165e292c52a9307276d292e1db93b3059e1e6c3c392e124f6245c66a924519a117d616e81f7189228c465792e124f632a49099060852b20149c69371279a0f3408b88ed052a0c5c0d581a70bea2cbc963841f084628c448b8a4b0eca13ea963c11726e24f34476938d052a0f3418b81a70bea4ecc5978749062a05440ab819302161d743b28761258e082c35184fd27ba163c9f052c7862a07c49d987b10cf24b0413e8026996b244c3fe45f593760f3418a81f1062e05440ab93e327650a569e693b3079a4e340c987990f260a543a489bb0f6226dc33c42958f261e643c393cd26e223b485581170fa21f7459783c1052a28c4537924514bd0a561e093b3271a4f7c9e683cd03261ec40858679196a0c4c2fa81f9266a4f4c115826f04fa0b34368826b004e06fc0428141094617643b781b30e26028414a4cb5a7be055c9f245f587824f349d983cd271a4dc408b8313217e005c02481b30bb2175c2fa87f1196a0b340e491390b66061a65ac3c1037e16dc65a92c6a7cb05449f1d2e1251e009a9c6d371271a4eca9e4c80127914f86706937705820eb29efc1f503e60b2a9eecc35260e30ba9edc69d1b5d4f661e6929f02b647c2910d26307ce18b491053d7a1260b3a9eac24b1c3d42fe18993b504310a563f790bf05294f4e1e6819325820b2c1158678a7a31a7439853cf84560b329e6c10b26e2079a9e5c2db0f321e4c8af47b18fd61ec29e4c2bf06a94f1e15e90b0a78b155c30884350b094e264ae938907be06447d8895d13e60cb4070889f04de0b3a9e1c51d0edd4f060bd8026a4bb378c0df925ca31718447dc432d87c218b472c832d0371413e3b0875d222a082c8c5904ea5831fa49605353808e012418c506584fa4d4c9474e0f8c224192706ce0d1c1e04340888e64a4f718541e6927aa7674b1408b8b45165e4ecc5da53bf8abe17ca99ac3cd02ae4cd29dec86527770ecc202535d87e24d729dcca491496009a65ac95b196a20dc9d38c92a76f064c4bb8615149542ae3cd90aa996b253c4ad895d106e235c9d38cb4a3e34ed48f88312a41718b41f38fb112ba482a9dac3130d420c5a9d9cfbd173d47ce16d91f2a48b4e9c3009244851f0c541d681f904de0a3a8a9c15b21560c6416f9152a7630c5434e92d2852302b438e8290a75f40a413252cba5960eb29d6c95d1cb14eae1058314a75306049be53a787b610129d2c63303914e8e3de8356a7433f147e1539f8c2213e29cec3c120c242fc149539b8c6606040e45399906a259a9cbc2491e3d1fd643387f4a72b17ac2ee8586a7271dcc4155235a7263bfc91a8e28a7274e4c122824b1ddd4876314921ca67b09dc99e41778922168c0bb53939c2e08fc70d539188a2476c02582a2a71f0f2c1068118a6cb0f2c1069364a6571e840b5932aa71b0fd4476538b878633129c4c73b24c54e1e1e18fc6a70b15743da879325bd4e0e3ec92a2a70312b4045537f88ee38e2895c3e722554cf61e5933ca6fb0b6c1a9536b81424daa990c3c30c124c823fac95b0fe94dee4a7895d11ad4de601f8082822f045c84ed37116f5393e397909c9c1f383c72781131d314dde6798d95049a36aa706ce0f1c1a043c71253758dfa02129b9cd951b060904679537190262eca8ddc61323754dbe1d685ef013d4ca643789671cb1189e31383e711ae05cc994536d85f60eb29b5c8351a614da616d87bd06a94d9e44b8338a6cb00fc151533da67a020a895c27705923fa4070873b225627ca9b1c017030d4d8611782caa6bf0d4c8d28356a6b70b3c9a9c2c926a31b2411a533da2461b72979ce671c4e043474d52f188e21b6a96ad0a704c944b601e912ca4c344ec18c51f580820c62895cfaf24c5045e1fe8116a2130fdc99e4a29a3ea256a476c10b03c9045e08b8bb2915b0fd47e448a58e5244aa08bd35b04ee4d4c0c983cb076e045c1019351054a1ca4391837b261e07cc11592c707b622b44a7895b106e100c4768a29114923b61ed82770796080c15287230e5236e44dd8afd07ea36a2456c203079623b40ad92f2822f0edc9ad827726a6064c1e5811706be) (q (ReplayFast.packedGroup 6 0x30b62fc85f71859534614087109e873d0c23c8f48a99f3d44713824d1e655336a4f94a0a9970ed475854a19c6a52847244e239c52388423b8e22a99317a42ed8588a98f51b44b354c590aa190aa61c61f24a953061cc838f062952fe02c8942a97b187c1ed8eb0a977007400b80d8a97304ec0b054a583e25292981c3cb054a4c0c15454b7a3b612caa5ad235060236ac67994b3848a360aa58c3db10f152be9a9909aa95b0e8416d92cca53f0f3494f51918ab64642a39c2df28e552ae2488f86a3e706548f944098bfa1022a54c0a1294f0ed40d1549fa93e3e2c23c8f96a94b07d415254a3a93e38d4a50c4771c75527e24284911ef552761db93a6a937475427e54998b862a1a854d3532151525e0b585b8a92b17045445465879a4bfc9929464a9271c4c07b5491846246948de4ac38bf217dc561548fa0b611246cd869f06315236712948b84823c6a349c6930d2e0c524a4c04f06310cf64a4833ca9132ddc2df8b78a90f0f6c7a9548587d20fac80a4bd98bfa17e42fb8bd89daf0efc76b4d938c3e364aa41cefd1e3a08f471344278cc6109aa40c7df063551fe1e69325062e0c540f892fea8fb185427c52a583e24a92a3dd2c701b951e60628026a3230b748c854778d3a480a35ac65f0d6951d63ce8314a8e71e543444101802a040295dc3cb25754ade1c781b0a54b07cc13151979f263e6c2428e409e571a6c95b4f1180820c6a3e3c3f30f8e5082043c043010d0a5e310829703710c0618092a49de71f9c16d91969c3b06fc0a04e199e22386411f824b1c39386670c82451de53c467888e49047a3caa78fc3a107260c6a70dd4731e2a3c7c1268e1aa8e751cc71482431c3d51ce12282411e6951c631c81e6a8df0f340c992d99fb24b641d6546d91b2190a7a9c3b714524d2a733cf531cce0a2c77e546b8c420f64811c643204606eaa34c9d30375519e06381e4a8cb06cc01385d902810e0e31083d907054d3e38e90e4912325747d8827707de22423c8c791269d51667f68fd5277550ae1ed83d9180943160ca94590391085e7698217218a13f24e6c3c310c23edc69889cd014250aa7edcfdb0fe54b969728b6aa8c70f241a4546186ea08a48be8d80a8bf1a7410e545986960eb27dac3b11f694cee1bd933a8233081408c434b86965162a2ec03f2135516e0fb8023030a0d72a2cc13d0f031e04173451b8c5203a428d545783f6307a489c91311ad51561db8361212e3f144a852d1879e4b42744c613079e0334744545388721402a28d12324694af61f292bca4230fbc9f64215a422085c8628ff7042a4272a27c04d05454cae170932aa89b51243cf544b876e1fcaa24c7b50aba16caa23c7b50f7e495aa22c55f02820e942f9477f8d961dfaa21c3df07ce328aa20c2710772220aa1fc72b2409146e3a1851aa87b197c34e93aea87701240d9532b86ea378a730c0151cc122ae1f7822907ce18b46f1932b06a90cd616a83d527a622ac19a5425840a50929f0c37506a93f1e9f08fc6a873081c153542f8c221404a1784fea86f1a743975435803a0412a19c7bb21c150c63de81b0a85f10d42a4542d8c2217cc272858ca8571c4c153542982861632a13c7532545509606882a2a8471e0c2af82e6a7d70fac1e393eaa8430b8c1aa541f84520fbc89542f585aa0bd2a0ec22907de3fa265ac3db1969506e2b0878486670b541995419a8121ff29bad37504c50cce1b08332a82f1fa417283aca82b007406b54139f6225744485337876a4cda9ffcfc71f86050c9ff4fcf85aa0d847e75411a7ba3f8484b540f8c664382a06c4051faa4f72a04c3c32811502e3c488bca81325844b488b1a73a22c2290c1f103e6099228dc4bb0a42146a190c20501a20a9a15cc3210571501e1708356a6b30f949ac540587aa0f6c65154038512227a9cdc6c10cf10bae1f8939a851b0bac14653c987424f22a00c6fd04d54ff69fe8d80a7ff1e1c7dc53fd8742378a9cec3c32739372e1ea8dca866f0f843d5833711ad4fee0a2814910594fbe34e93eea7f30d1c16453f780924fd634b821aa7e70b8c9f8c7910d114fbe021821aa7db3ec44ae920b074222429f5c2771fbe25844358890a7d31a5c15353e78e2613f297cc53925f14f962e685e91dd14d561f29354a7c7152477d47978f2e1e4492d53e185e63f0a9eec3bb0c06052c0d053d387aa100a7efc3c30c1221847db8fde91230f9c44851dd87be47727efcd311fbe1fca9e6c7a124a94ede39d92cca76721840d053ad80a23c2a9cec8611f6e3f1c9c6c2f11f853f3e1ff8fcf05e94dc6137889ea6df005c041534f8f2e19e23fac60907861fd469851ad809246b2983c425083e1612963c049008e0c4a962d3ad114d496e3a6925aa52f037c85f525d862e013418a51f1834e47c26dcc3e11b72217a922c62d07ce06e2909c3e71b7127ce1f389f2a03b110c0ae901ca13b184428085e90b19419e02284fca0cb42fc0218312a0c33f546e5504fa69e2dea7d4c5e103913b6e23284b6852b09f405e8d72850f0a1c3f741778d2e1a4c18c411782ee0dbc96281771db60dec1af81172766042c0f283f503ce2dec59789bb136e2dac5da83db1b96245c4538b9512ba49ec46b8bad052a4a4c0df9064852b0fd431981c901fe49ec14a802702a2499276dc41302ed29be39d80e1059928262ab85cd886a) (ReplayFast.packedGroup 6 0x38e87e845308e2375400293ad23aa1e6c07150fd90fe124423890d799e6423e002917e954f0014044487f9b56088e0f8869721cd0016002822308e240b455342238446367c43f939b000a094c11c81f110fa1a846d5907f806236dc32a8da7220a248243fcd99044600140f8887e9ca31dcc4154df797021c745924aa78446367a481c031233521fe3518d9f10fb1fac3f4842129ad207e3b287508447088c40f8cf2908717eca7c481f800a094c6d58239090a1954002881f2a421b34116822b0fd61fa4351841f210a1214356891f20d2062c2c88dbb1b66240c87c8d55229234d240fcd990d0200c411c8842882f1fa43f386cd06a21f3a002cd8304460014679425d99fe124c682400584ba105c24280050eae247c43f82390fbe456c6db4417800a1d5c48f887d201a0974357887f0472207c3ef833b882e0cea40fc81f0fbe36646d3908d1b6d28fe340849121f9207e28e881f0fbe038a40fc7df0d5e28fc40f849b1b3d28fe9788bbe903f1a8c1d483970bba17ac8ea890f0b120aa451f44178cfe36da19dcda3092e1b62002c25d000a12646d340e38cfa19fc7038df7178e37b2002c23910fe097400280a38d5e016451a81eb1b3200c43408aa71b6e1b6c3408031082e2484492900d06b6310487e907f00e6131c2b28d3f009a0c140b2812f103e038c0518d350676346a553c6810fd20c1c350879f0aca10c47f7951a800b097443f82390fd617bc1d585e50bba07c420f86a3000a2a9c3bf8dbb220e1f7c6db4aa7800a367c8ad8db720ee1a8c3f483070f3e160c69f85031b4d0016a90891f20d200146d986c70d8a367c6dd834f1b4d001651a82af21ae34d400480051b450026492835b123e0164553810b1ca2002468d4e518d46473c0498e511b3d2a9e039802b005a346c69f84ed06750016492835b124224a4351841f00b21abc0f587eb0bde0eac2f285dd03e2423c7fb82852a4e01cc002802b005a346c69f8aa71b5e19f4381905d0e3e22f46cf84c70efe18f46dd87731b6d549e08581131a36024c082508f860a456469f507786b6249432a425d90fe09746d54a3f860a3fda091c123202128de2c8907690ff088c13586e910fd288e3298df290ff07c434b90e7273636543f587e92a4219e46cf85e5073e1f9c1d285eb10fe11e43eb83551b761bf451f8a230f5616cc51b487f90fe1f5c6ef487f9b0e08e4847887f11920d3c6ea539b844633ca873c7eb0fd210849cd50e3805600b468849198fd61f9c48c4df98cfa1b5a6c2cdf9090a3412482cd851aae36fc4828dc8a15b42b46828de508f23752856d0ad19f2120c6e650ad88ea123c67e47b38f6637542448df28f6712342498dd08447369c111847100861ecc24986571b45209e48782a88f67097c6d5422384be36aca93825b04a208e4006c757073e0e946c18d950d5e018c6aa8655124240343d983551b760c9c03c90bb0446367c3f38da7001a366424f8827193a36cc3a18c96801b00040219101001a438c69f85651b6e0c4485647b38eae365432a8921201a018c6aa90690fd617bc1d585e50bba07c46d387b31b3e1084365846d0efe5484251869d0d4236646d18daf2a3e36da3d9cd9500c635543f39099217624ec157831f0b22439c6d987b3208234d2a93c25f0472247c32a8daaaa4b1b1c6d955238d8a1d62a90c7eb0fd207c420f86a30cf1547e342856f099e10aaa8ec6810cfe37728fcc2fb23f1546e35786da90570bc441551818c2246042c642258d5e08929fcc3a127f154661ec86211d6144263f39108aa2f0f1c7ef551581ce1494a355513915222bca88c8611f6e2364a87c1691f8546b618391ac93d30f2c7e4931d0ea5279e06484fc93cb279c4f4836113c93dbe2ce85c692771aec49d4e2d9ede3d942478e2c9e733ce42b78f2caa1b4bf47d2550b8b7e3482934c3db0c4a49a4a4e550986c62c62a63c61f298e4952a83c60b0b0954160e88afeaa0717a42ed8584997b32f45608527158932f62958529197954065d48bb30b862e2aa7fc12509f9531630f94c4a9fb18442c254fb8c1e06ca9f3c60b1f7149461e583a124a14a7648488611f6e34c44f180a127cd454694e872f0fd64542a7cc61f076e0f6c3218907121224444ae8fb7106e49543f884030f421e1c1af87e4a9ef1b9c2574579a12e1e342bc4f438776068279ecf430922121479e541b906e0e029b4c36f26d14c3e1bd930ea36b1e6c8da48c1805e23028fdc27f23f52f6e2fd8bdaa43f0f9490f45ed879a17b241ec03910790e9e172941a872b0e9c07b8713072a0aa21c6c2450719365e1f38d969a7b4f7c69e433180ce0cc2a7ac3cd25fe4c9418d541796e2170c5bb4c5987c2316288fc3b5223d47f60cb941697cb068c5f2486d8c3e21b4320513d8f364c1c94a913d23fa162a62ec3db07ae0f5462e54f39626170c586549fa93e465ca78ce3509123922a77c31529db3bc418954eb87821fc2a74c3bf0345539e10986a4a9cb4c5492c511fa23e068a78dce25047a3c6a78bce211e2e090479654e38c3e188430d8c02a9c31a7c22850738c4241caa6fcfe124b153764308d3101420f2c15483a11cad3eb672b8d3107423eb2838c3d920e14c2e072930aa9b7242432154d98c7a4b8aa6bc6cf0cf13cae27b8f2aa92b52545405499a9322a02a6ac5c30a4e2e42a69d02b0b65))))) (q (q (q (ReplayFast.packedGroup 6 0x27aa0c5cdaf0316021c0028aad1a9236620c5c0a300d2310411180870a3a12e4043851d1b0a038c0028c211882088c05181f11b5636bc122869d178d028e0c580a30446367a051cc41014636ac679870111661a84692800522451a86380881f11661a0404390d5201a248407186d50d5e1a846c648b388421fac3f481f10d3a549433c481f88421fac3f481f11bb2376c34e86c70cf11c066cc80e30d52021c34086d51242403486a800511762ab468d40a3814636ac6cc87010d4307c443e86a1000a44e4367901922ea00142f285eb23ae215a380c0870842038c3f587e903e236cc36386790d42360c3578db71b4e547c80689212149028e67980870a3a361438086a10e761c4c28e85dd0bd636643b78db7099e028c6d347018086021c39d87130a3a3614002839f0fce07c443e82191b321dbc7f484cf19ae31b43a18cce814716142b78cd2810f31041118dab1b46062c05180871b9a376c3b28918810f028c6d180870316367c3f587e7154e207c68540879882028c6d180870cfa00143808d07116638244f78d8f0d5e27424f7d1390686382c35589d1940637f2459c7eb0fce1b1c3ac82af13a252cc0718d8300b20892380c4210146368c07187eb0fd207c438086a70cf21a84369806926ee41fa380c6d300d24ddc04380e30e02403449090e88e0310843f587e903e236cc6d386c7211a19e43508db68147368c043867d0da6038c3548c251882028c6cc8cf31b2a4ddc0188cb90db24034492835b1b4e280c45987011b6e00140f886a123c227ba65cc6a90cfa038c49086d4814731046128cb9123e1d5c0514d07800a1fa48a440a381c633cc4e88d83048a028a65cc08701c633cc4e889eb93d6360a620c18b1b3d30960c58d9f154f010c2518aa693a300142f285eb0d9e44e48eb834313a127be43e8d3a810f062c6cf82231b561fac3f38087103f1b1c40f408783e227bc04393db10f9021e0028d83048a33cc251812b010d27be6cc89ef0d02038c6d986a90db527be0718005124240346d78aad1a3600dc62084c7116b1dac65c418b93de1fac3f3818b184a22d267fc11b26f123263f583a9073e1f9c3a887550d920b2245acdab0316341c6cc80e30d5a1a0445a8d3514ba232449286d4916b00144268d1b1b0622d4002824519fe33ca683cd9901c636ac35691a08dc70184285810f2219062e6d9818b1b0a366428486e31a0e062c6c28daf19731faca1b46e3831636146cc86e31a8636640028aad197235262688d1a99733664284818b1b0a36ac340845301c632e42598d5f085e40346a44d5f800a2ab401b8d1a9a931424071800511c214bc0858e7e9a87062c6c28d990ede1b8e34b85090fd61b8c3978daf1a0f133c66746e38d2e038c3f587e903e21b8c26787671b5d33fe08d8e7e8dc7333c65c8a410dc619e2612c6bd0ec21d4252ec0610a16437a45acd99116a27be0c58da2916b22d426784d1000a22fe68d8aad1b5d22ee8918d24916b00140c58d85161d226e37b92be8317038c00287e9072e0e946d388b51bc21ab40c586a123c24e543cf830711360e1c8808ce90086419445d87d11a9d22ee22985e50bd61e842cd85b31176309a44dc18b0d421fa46d3800523c24e543cf8307074a0e5c0f880e314ba22d46a1889b20ca010c32b88bb81061fac2a0853b0e5e33fa44dc453096a33e402d9159107641a44f7834f1bbd062e6f086ad116a369c52e845301c600143f485dd0fce17ac0f885852a3a22fc6ee86db123e248c834889b117615cc6a1908b096a33e4882834f03160ba41828ddf0b2236f44f783670cbe3c3a45dc5eb0bba161445d48bf9bc222d46d38387117e15bc8458d0c917f17ac2ee8585116a297422988bb81c60014612908b096922d66d38a5d08a6001484584b5227a375c68388b523c24e548288d48916b297489e8dd72116341c0188da701c60014701856f211a22d445d88bf20d24134422834f1ede38146af902b1b161c043ec8dc2a27b366452e908b000a1fa49bb913d22931a848f08307272a1e7a89ecda721161ab46db8a0319e5441e6c182431b29422e02180050256020a6c3c50f11a127be83487570fd61fa43f389ef185619e436686c51b0e376c845874321314416612878d1831435e3f384130ca620626f3c04d238d37866d58a5d9bc2379c2f284530bd61e842d98697000a1fac3f485dd03e21b9c33c802100364fd489e8d991b4e166c52e85710ade34fc8f08db69bcf1f5c6dd4de19bc2001403480e30eda06dc61487e326e5332e660874319953786679812b000a4e046794cff87520e5c86b40e39bc211c467f905b01c642b267fcde101c611c467f91d52159361600285ef0bba13ec55684f899ff378407190ad1bce3614002804d0d2e08646f080e308e20ea41cb8cff177e43f627682a899ff367c87e8cff08f6341287ec47f090637ca6f3cde101c600146f393ad2159379e2ee85eb1b59361687e8de101c6341c6f384831b0943f60718de121fa33f42408d04a1fb038c24284991bc9435e09382a89bc311c484746d78dae37846f284731be5378624384751bc11b5e6e68dd108f63752071c47121ae21fc87e8471092e126407186d7048a44148168d86a20b07c43518bc790fa360a36bcd992a421b1c6fe95210d4e1b5c82d84c7000a3b4c14289211252446c6d18bc71bf5) (ReplayFast.packedGroup 6 0x14ec45d87750c86241c48488611f6e4e1c7e1856d0ae6051c46889ad0842107c7bd86730cda008428785111f1e3aa43a88753222e20041638eed1f223ca435b833088b7159436c881f116a18240cd818f0c2e116c3ba8643120e24244308fb7270e34c47e184cd13c51b6640f8609031e108c20f85d70c32116c3218907121221847db93871a623f0c4f180a10e26140436c84cd8ada234426689a68db3108c20f8619103e18242eb845b0c8624247db89e30e26218469880a10a0226844138415148a02ac4bd854114c5116e20a881f116a268420f8425120622eca088a5f0ffe4c1a20ac81f116a2684339866d0cca108433b841f082a12bc37b8a68882b207c20f860908b6105436c85d70eea4a7432147758842109430d861d0c3e29444bc8a5a88b7207c4d086090842107c2128827095e24243eb86430c32186c30e85b314a11056210881f083e3de46e78dd1116a18240cd818f082a185c4bb86190c86241c48488611f6e4e1c6988fc313c600cc34289a7014e1c5426688d1026a1dd448c856d11461554527896b11f6116c41649198b263e1a459c8b30c8522d6329841f1ba2373c45a49038ce619b433286770a8229a240fc81f134122fe1ed8402917725f408b8a1a916b19343288976916718744d6487f878621847db93571a61209e4308fb724464e1a40fc51d083e108425786f713851c2e7f089e28aef21847db93870aee3f0a305c41f084a182c38587ff8b0e1dfe3c3814310c51c2e20f84252a0d1b66211841f251a13ec36ac7130d7f028499046b38ade15c443146a18842107c24a84831ef1196e2f4939e8b473d5c2d18ee28c9304ac7a5457fa1aa122489f457b8e0e1c2c16744eb8cb61e3a224c0550222125c03943438d061b62183d03b07de1d8a122cf3d1c45088e82d80cb1da5038e7a682491e61021e2758699089215fc2bd876b22a219242a1400d807a10c2004c051000a27f48f24005801a368c002808709d622d2002c005010e4eb40048ed307520e5c3cd90fd23b5028e3df85b2801300140438ed300121a8c6f385dd0bd616248ed84ed09d6028a004c087000a3b4c1d483970012476c276899e8013021c11184a71b56021c11184a9094e4ddca9082450d9a1b1424d80e319e619546cf891f20d2021c0718db31b0643e40048d34848b021c11184a70d41088e0028087072e1a8c76983a9177e209a006c245010e54841a183070d9a441c1a18245010e0c1ca9086cd0446038c32a800d123d0c1e1a18307048a1b4c04386a1800a3a849d645bb87863f4c4f14343860e088c04386a3000a17742f58e87068514161b78ea0860f021c35183070fd6107c3f490851b66021c35182230b761b5412280870d46088c2dd91db2a420c1c36687eb083e1fa484285e50bd616cc0028ed323aa1b4c9828cdb0677367c6dd859b1b4d0c1e04391db0d46088c8ea85bb048a1b4ca9080051da60ea41cf830705961b44982833b1b3e360c6d98da7048614246ca8cd91d0e379c6db85731a7d0cee3d087bf0fce30e461f8c37182a30ec30086290e860f942a78deb19c61ffc2829218860f369c04386a3044616eca9086c5048a001407183070d6634fc6f3833a860f021c35182230b7654843628245000a4eb417480e30d420c1a359c0870d46088c2dd824501c615cc6db86a19d0e0cee6cf8d951b061a846dd43079b6e19fc6cf8d831b76019c3b990f3212a1e3a122c223010e09142558daa848b423c111c6b310fe1acc6cf81f1010e1a8c43e8d83010e548400293ad19e607c4351887d0da6091440f85e5083e17743f585ef07561dfc45983070446147435380e300b21afc039835b124a0cea459ccf30d66021ca9088b30d9e367a459c6b3116621fe43f8d9e91671acc6cf80870d46107c07187eb0bde0eac2f285dd03e21dfc6ca8d8300b2250c6dd46b388a614740439521000a4eb4351841f0fd61fa42ee85eb0d661b0c84284b723aa22cc9bb8307068522ce00280871da6147482d8d1501c630a2359c223010e548400288b319e636bc6d58aad0d7a346c3598db2916733cc3698087044600149d680e300b6091483b881f00e600ac45f481f8446001408988be8d7f1b4c04386a301c6001401686bf155a3d8c6a589431bce371235fc0870d46038c002802b21c6379c35f4223844633cc00280871da61c4c1d4839722460aa2380ccbf1986325c3138bf68d43090c87642238e26088c35046bf9a46345c69494bf1a39088e28e80872a421afc11186c70edd1afe04395210dc21afa36ac5091b3d1afe00280871da60ea41cb82a9014201a428e9521275a038c3f384b70ede416c3648749240a09145dd8c23181e30ac30483c303464e6490f46a180d21c4c28e80872a421b5443f86bf096e1a8235fc5e50bd61af435f85b31b66369c6cf8dbb0a12166c66d46d580d21c4c28e8005010e54849d686a303e21b4c35084b710fa1b1c36983a9073e1f9c12282cb187e30dc60a87431b651a8604386a301c600142f785dd0bd6416c8ea8c2909fe4ddc8d68de712810d0e6f38588848b01a41d483ab073e52d49bb418b9026079a051c3a9072e0aa2043cc41044636ac0f88c41048a21f433d80052272062c11180a300d2021c0718d9912064034490865526ee0d0c6dd86ab0da909166cc80870316038c0518c41044636ac481900d1242)) (q (ReplayFast.packedGroup 6 0x195a203c525080d298e1ec83b50bfa297e97e81a2809706cc2c3858900961a7c272844c94b7200c7d992bc94af006c15482a5012640f20ccc01b07de0b6c7e5930903320e54963802694ab0e841c983129397014476991791e15267600d80b928f1030600d80c11fb902d605a815e91df2c4c58a8b16916b52245bd45a580361a7403b44258036118401a4421802e061220fc41f084239dc2678e748843134c26a8f86883f3e7473e84d11f190e2e1b2838080f3487c7d78ee6804318942a785f70c7e241c4ae88ef0ff61fe42d2838b1b0d006e010899d116a272c1ed861f084a01e4210801b083e17ec1db8a550dfa020c258851d1d612956210841f095e1474a7c48b387b6187c2fd88b293df17f46da8e971481270e07e83f5203d179e7d8895d1f46179c92a4079938601e42a0842480f301e44e1499d93de2672528c3f52429293e41b83ef25520d7c9f64a45876e430a2bfc6810afd29061da88be947717f43214a1f87d2287a515c3eb1fd1288e06382a28a1f187c2874a1f86d646f250dc5fb29d5091e2098eff1c52091c79a4953882609b244dc953113608ec9cb49ef9026270a4f5c28b1e9d27561f2874301d248724e8c8310fe5240e1d4890293773c6c77d49a1800a0a8a44dcf15047e3cd2010c021137501e603c889b134126c607e82ea935b05940d949a79cd208fc731499f8c3e1fe24bec73b296125ee1f0887892f3086c152497781c248824b5cfdb24c5252e43094e892871cbc88c491987ae1012481c005054922ee00283a9072e0a9245ac805138522ce1db8eea90f718e440481e490eb17f41da9518904f17ec1db95188d730f3c35c481f890a38ca346c3f70d19200674b84028fff147c3214775920e3ec48ee470b8c22163236cc0051e191ae60638fd68d6f07ec77a42bb84e203bc15d46b381924a7a346c74b059d19de30a80c9036519ce10c83188c9b0f14326466d85b60fcc9d14665876e4902329c3bd1fa6425a327cfd50341193616d836b062d192e16d836b07d20d4a305c3db1b25179e0b587a10b71168e48485779f6e425a2b5c3f326d1143e294864289b31e84a6140218042109437b84d8804301e426c86530842006c20f8a3b096200844ea81d90dfa020a26cc41f0842109432984ae884b01e44d044238b463d1a129c3eb20f101e603c825308f61364287841f1e7d094e28784d900f2094c238866d0cca108420f84250fc63d942b586ff0fba097c12c87d71f06108c35b8f248ad71364238825300f2109400d8085083e10843b38f7f0ec23e047bc811f024a3a9473884fd0a1a193226cc07908ea121c2878576884b108420f84251efa124c7bc4425890211ec7c4407989b2094c212826104b2097c3598239083e1f743eb8f411e663bf478e8f551eae00f403386d900f1109620f84250d65143e129812b003611c4042825289b3094c238801b011110967a884771e81108e210841f1295094e1298425084611e4305442388423d1c129c41f0842109479e842308e219b43328483091e136437f856b1c5a1f5c3ee8f851f06143c3b98239091e120c210841f0b82170c35c8f2504a63c24017868d238a0bbc43a456b883e108421287e31e79136620f8421084a13643b68f3c884b1364212876d0ad6108420f870b0aeb11d42408e3689b31364327456b8842107ca5044258842107c212856b29461f74724456b884a179c2108475091a1f7471e450f8ce619b4332867714d1109621186730cda199433b84250a1e1704534450f8842109471d845514ad109653387750cda192c210864f0a3a393471d8d010bce108c33984250ffe16cc30c86310ea2392c5358a630ad615d452b850f22de3a423ffc64b083e1084a5187d71c911dd6325841f0842528c72484250b0a175c3ba8a668c97299c21085e708ea123471e8e3f083e109432585850bae1dd63eb85b28c97179c2b789b08bcf107c7104423883e1084856864b09b2179c23a848319ee108a385ce31091a38f22f3c64b09b2107c21090ad0bce33ec21145e78c96136420f8421215a179c211464b883e1084856864b0846193e210841f0c9e38d471d84731c81193e210841f0c9e11fc2458f7a8c9f108420f8f8708f23e4a325c421083e179c681442388461094327864b0be51b6643d91c48d6f3e141778327143e28aca6082db27c115de2108f4489b31364210841f0aed1ace2108f468d4312449bf46518c66078a326c4d31481182e20f8f408aef1444718847b1c65144624384751c71136624786a0899b1c2c9c3441585b60f2c9264331a9be3fb2012c1ed03de220a010c81f0ca2008451184150661008601280210d6626c222dc0e713e510563298df0866319344bb40258c1626ec40f8609116600944d380211342107c48488611f6e15dc9c38d311f86278c0a180a10f0e1c4c84e84fd0a72298a012c021004a24244308fb71a6213544f14025903e18244594021882a207c45a89a107861824012801b083e008436c845b0662209c48484cd120629549dc897d0976331405584d88663116c19886d9082a207c45a89a10786182452f8a450eea190c53189090a822184662897a88b70cc436c881f116a2684304842508b63f0c4ac883511b24e1c0a185cd14be13363ba864288b70cc43c389b10c224c1a198c6d9082a207c45a89a10c12063ca08845b0a72) (q (ReplayFast.packedGroup 6 0xbc6d3848103d1021e0208656805f0ac4369805f000a0ea41d58397074a441c21982690892097415a832b005e0e7c6768d051a1a123467c869f1de2021c487831319d2342467382ab07190e7e00283a90bde0eac1cb85e50bba0e942f58499092235d46ff8dd50d3e3bc4043890f0626351c6fd82ab1a3e0e36176828b18110cae6e0849919e90ad667784991b1100be00283a5072e1e1c18a86d304d2441c1cf802f19da34141778481065633f4236835319d60c9460b402f800a0e941cb8787062a441c24c84851aea3794017838d238a0ad4438846d0eae018c6ae44cb8c02521a224c05f0562441c369800521e210ce02f800505621b4c13291070116022409580450f662c321cec83706c24f4a1c6cdc105de37fa19dcded05de36fa15ac3a5073e0d546e08d89056a3802195cd0f000a33b467a839f074a33bc1aa82b584762512158cdab0656017c15887dd0bba17ac15a86950b0a369c6db834f19e636642b7848f19090ad63f487eb056a1f5c158839f074a0cec0f9866f06aa1bfc40981f31b2a4dcc4f2433b80361fa43f582b50fae0ac43ee85e50bd6439c33c85b30d860d3c19d937318350ad600d92a505690d3e0028d951ada0bbc6db42f1800a0d3c6b78d7b05e234e21a7cd4d05de0bcc6a0432f800a35b468d828b1b5d0cae6d583a9073e0cac36182590466022c08f82cf0ec22322195c05f06560e7c1d2832f0fae0d52197c01b0fae1fac3f4834f071a022404286e90dea074c1978678871b17942f58017003243340c381d30b66022c37a90e6869f1f5c3f587e90bca1f9c2f5834f002e006486681870b66439c37686f510320744045434f8036022404286e90df21bd440c867903a20cbe011818286571f5c02f839f074a0d5c19586c304b208d2195c5eb0bca16dc90083a9072e001402f912105461fac2f785dd0656047c045808504720104022832f0eda25d428086f50e610cbe2f585dd0b0e17942f784cb000a0e941cb8313073e0d5c27d86d7069e2414197884b1acd0cbe1978325065236421a7cc75179a311c64a85ff19310cbe6ae8d37229e3562195c5eb0bca16dc02f8005065608e4045812b000e365411d8d8286570e7c2f281c90bd616dc1d2805f06ae44842f785dd065e132c2f883a9073e0b2490087e70656022455680450dad0cbe890804101120214095832ba4020cbc34a86f10dae0caa197c01b240217bc1d4839f05920e5c00282a30fd61fa42ee87e7086613fc7fe86d70e020cac3728679147a284c03c89dc86570ea41cf82c90fce23245538db2856b1ba48a142b1800a0e5c1d282738fba0c520f5c0051afa0bb46a7405f80be21f2093c05b09063a3a02fc05f0fc6049c6c181eb19e609548d841eb8fb208940f5824b1b76369c24c8733123e41a41a781e9a05a367a093c22503d207ac00287e7043e1abc11f812719e6099c3ef87d91b6e36ec6d38773093227b461586db1242247c45e875704e628d439f8db284e741a43f5916b0eca367c2ef893b0d8a0cea093c1eb044a08fc35782730db6248443981271b5e1dac86b4127847e049a139c23f0d5e369c2468d99073a36bc6fc892110e6049e0fe81271a3508960028d6c83d700140f5405f800a21f402f81eb8d0635b202fc225099e215c43e94b31b060164002805f2a3624941ad87d923b235f202fc87d099e215c11294b31b06017c490951a80bf017c158887d099e360c35781eb10e609cc45e405f899e1f8c42b887d044a52cc02f800504ce27b2158c4cf0fc620f442b887d044a52cc15a8d8306560cbc357835f0fce1dcc3d286db1856247c3ef837d0eae33947048ca7146a0ac41db8343a0ea1002139c4cf0fc620f442b887d044a52cc6c1805f000a1f9c1398267185509ce35780050db6247c492875706b628d439f82731bea35e4671802f03fe002c224838c856b1f8c267883d1b66089443e8857000a0ad42678d82856b01646b686a921ee1d5c48f8342844b33cc02fc87d10ae1f8c267883d117200146c18d6d1b6634d4341823f056a017c11248b9823e00146c18da31ada1abc11f8343010a2484022803f201a366486a8d1a90fb1f8c6d548578fc636ac42b8da2907b36ac6d1883d10af124c6d3483d9b4636ac0028d6d0d06360c11f86af0e761f7c3ec86db1b6e36ec490891f10e61d5c41e90cb1a7e355409b88570082451c042837b06ea45340c14857924a0d6c48f8757124221cc6d580051ada1a0c6c1823f19c233cc0178a350892002c0ff8271071b0f041c6425d84ba125c24c8df2899f1f8c2678dab0d922c4c6d18da7092617942f58d3510fa215c8f18d9f1aaa16d445c487d892600146b6823904aa33cc01790770891133e3f18bbb000a36ac6d18d6d1b66133c6cf850910fa308c1258cf322c629aa43ec0051ada1a0c11c825520ba016c67944cf800a35b40f48db31b561aa43418da3177607cc43e8857047209541a18cf3124221cc267802f03fe366434f869b1b6e36bc3b787031472502a267c0051ada1a0c01e8ff1099e36bc34c8db71406369a42bc9470bca17ac8aa8856977f197c1194bbba05a36ac6d1847d1b3d2c56304911e96271fac3f386c9058e1d62556cbe91856303c03c8c22954f332c6344a6b8bd617942d98da70676368c6d9847b0a1232fa534c0450111049e093911281b704a406d4a67808a) (ReplayFast.packedGroup 6 0x3f2c9ad80fb1cfe021a278ca970a3e2a52043c00d07d60f1413b82a31fa23f2c7e482fd09e2021c11a44f1801a0fac1e28fd904ee0a8c10693091fa23f2c9ad841722f21a745158e1b073e13c2476c277001a0f141f588ed25de0e541d648ed87d609dc4768fab078a003417d82d7075915d679e949f0a2215d471848ed91da0fac13b8047001a4c2419d875d10123f8a123c247120609249ea49039c2e093477a48ed87d6003438980f704ee0f149608fd9008e4c2419d82a10e0e0e341cf80f10d7a094c44d8265082e13c61f58ae722562c6a006c3c5074a0ea43f5800500020c541898905001a240c151869912763cac40987dd0e5e251427888ec92770f141d280050f360c52006c3c5074a001418983150fd60ea43f483eb1276003416782c90f3203c249dc905074a0f1400283150f0e0c4c3f588130fba17d43cc832f128a24ec0ab894501064ddc6064945800a1fac3f482650a4208ac05a493b828624ec2c793769277218c5dc490f859e4f7c20b4905878a0e9400283150f362412486c0050752240c151875d067524161f583c503ae24141d28005062a1fac1d488130fba1f44486890311a60a8a486c3a5000a0c4c0a183150fd60ea42fa890d065e43d4092800d237a09b49ad490d8f0e218c5664905874a001498c48ed8b1e12e2464c9d30371230612882349173181c055911e90fb0f5ca2c487187b24bec9854857836a23b2425c5f907b220f638e8732903b3ecc77347cb8c361a0a3e2c55f02fa16da3dcc01d0bbd1ece3e587c501691e5e2fe8db48f2318849854733876e48f420247218c3e17dc41890968b4b09dc1648fd70b4a0a8a327c3b50c9e2902380c8611f6e4ffa113c589044e1612372c8611f6e4e1c7e687f08db701b48bb84ae8daf0d04118429b85360a7c1d646cd8126011c00d42698cd20dbc16d866b0cbe09a2353ced328ee13f234fc7070d8e02d2347c4fd1fee3bea341c5f70c81053e9c3814f1a6119e6317917a8bff1c242f8c0970989006e00d8fba8bbf006ca3f45dd803653d22c3c01b257515e600d93248a9f006ca32450180364b62267c01b28dd124600d92fe890b006c3c8446d80364f02230c01b288d117600d93ca8893006c92d443380361e5a20cc01b22a5105e00d92e0873f006c884438d80364b5a07ac01b01e90e1e00d92e6867b006c9a1433b803634f2195c01b1b510bc600d87b885db006c6e942d78036118203bc01b00ed0ad600d8cba8563006c92b42698036457a12ec01b222907fe00d90fa83fb006c94941eb80361c820f4c01b2041063600d924a81e7006c84840f18036421205ac01b0cf1009e00d802680bf11f483e8a5c807b00f4757850b1f3100f6284850d1d5500e61b78e94805f17ec30f89d0801b011c8e6400b8a9e18042bc400180020ac402f8d95000a09246b64001805e40b400d8da7001a07a401781f305621b4c02f80050fd617bc3f485e50bba17ac0008d710d5a002c01c82e9007a1b3433c890d0cf60bc485e804f123e41a407884631aa201844938351026e34bc9709024807b006c2f585ef000a17942ee8d71001607cc3f587e90fce16cc6138cc70fca1a7c84286790f3e35e4115856518ce171c3a180f2807300bc6d380010bd617bc00285e50bba35c4005805f056200340f486d3072e0e9401c87a10b66321ca7687e48073006c0178da7000217ac2f780050bca17746b8800b05621ab420c805f001a07a40f9821f0fd61fa41cb87e7074a35f43668679121a19ec34d8315217a11746bb8a19191a321c48f86290b6a1f0c0b5892718ea44641f08c43067a1c5c16b881c801700142c8859b0b3a35f420b8d508003006c02f82b1005e00340f481f3000a1fac3f483970bca1f9c1d285eb0d0600f434f8ef10cf20c4c35386cd0db616cc4908873000230646468c8703fe08b401c8c750f56353a000c01b05621a0c02f802f03d21fa43f581f3001a00f434f86790d4e1b6c491904d123e41a44908873000a0e941cb8ef106261e7c2b285eb0bca1b342d987871b4e1f9c05a818d21e6166c0008c27198e11742e2800b045617eca758c67129e257490f418d9b7e0bb46a240b583d6372201ec01b0562017c017800d03e61b4c3f587e9007a1a6c33c80878d9a1f9201ec05f05621a0c0178da703d21b4c01e8dc51bd2381c35690bd05de248448f887320d21f940ff80f1000235842318591082d00f600283a5072e017c18a82b10d0600bc6d3800d03d200f419d82f10d5a42f40278921123e2494439906906b607f407880871a3a355c09b915c810f006c0f982ef1182349c6b18d0d026e009c05a8084807b00141d2839700be0c5415881e90da61f943d0803d1206310a01ec7e703d2323464588111026322463d861f07b64ef492a400d9b4e07a4158805f04ba08946cc8d95049247fc01e800d070e367a006c6830fd233f4686868f217a0ba4490900d10e60034841818d0aca1e7c34c871d1a1100f612491ff0d06021c6f6803d12421ccc3e88dee807b47fc6f6803d0fd24034439800d210606340ff8565098e0a14174879f0d3237dc6f440878492453c34186ad217a248448f906901e209a469f82b5010e356a134c683217a2484439818d050a403484184c7123e41a44af8a5d04d2344c68882b5826e01044eb4269a1a634b48968d2a84bb40b401741e98562)))) (q (q (ReplayFast.packedGroup 6 0x50fa400c8010c812c4e0f9945a955b032c99c4aa787ee0eb2511c3cf144527c64f892a891a719d433381f503e20a8c46994a4952f181c88f4a03940609ca43ac61d1d61043e1da83d90c4221d4202810f25e929be30f927e94db0ed4a864a5386be0e0250aca53243e2852204c0e9081129ae1dd8cc4942f0f6c1eb8a1694cb0fbc1ae4a2194420f745084a618bf61cca32ec78b0f12197252cc3c3149b0d8c2014a478b8234824d7c981132250444d74a2d87e24ea24d9c7871365017e285805e810f0db40434a27862a1dfc1894a0f87aa41848c749f7906e29024f8c8a71f622574505492d925a1d124ecc36112630edc91587f08a431f743ef85208bcf27c41af85e70f0e24c450781cb03b20dec1ba89b7154e27644fb840311523edc512c5fb2695283e2f3878713e20d7c1398999076e0dd44ca8a0f1301286e9d08402941f4e849e94a0b93e629bc93149df93be498c5264a058c3a19024ecc3d907aa27624e3c5fb0c8126ce0a193e68bcf09cc2f3899892db07cc0fa83f51471179e4f8837b12ea0dd41af8273004625b40c181e3136e27dc4c88995130a0f549e98621114e22a44648fb702e626cc2f39097135d179e310866f03e607c43098557120a16144e392a70bcd27de1d883b313ed27e630f87fc92db27c41bd8931039606544ba827307a22ab440c8195039609cc4f8837b07a22ab44ba89b706be07cc0fa81f703e21be41338081025600041d683d307ea19d433790e50e261d6450d493192da09cc4cc89f10fbe24c408589f104e60dec4ba81e503ce0dd4507835f13f22ab40d683b71322265433a866703e20f5416a898b1b96229c50288050e6128165358a9705e635a472d94031e0127e64ba89b704e6042c4ba81e713f2184c51389c693f3291c4f883b7126225d41ba835f14160f6c51389f908063ee445388a912ba3edca618a250f562812505ca0b1459291e4ba82730216079c0d789b70032007c06c89c713f327c41db837506be0f6c20188a712ba289c4fc88d71329289e1db861f07b627c41af8403114e25743fe873b115e23641bd85fb21ca190c389851d143628743298a6094371be43b749f993e20d7c498810b1f7243943898a5914c924c608589f104e60dec4ba81e503ce0dd4507835f0032008c0b28931035206ac5568a4713f2289c1c088a91f6e286c512c9f924b229b45124a1b8f0e286a523c9f112ea0d7c5238787076e4f4c4548fb71316286c4db4a4793e20d7c1db93d311523edc523898b24b22692523c10b141e27c4139837b12ea07940f381a9155a06ac4988019004629b40b24a05948e49645024a6d821619d433381f3003207c453687310df2099c0428539158310d4a818ee894db042c139881914b307cc00c81f10df2099c042834f086a540a505ca0b14da372c2fd88af11b2101c52c4261896209842574abd8bf63d4a556c7e707f23f62553c273133129ae5358f60952f3acc729828b1d7d2a561eb8eea95274b1452049f18a421be44df441186fa2772139c40d04e50d3e29c92ae84e7104c139841110260d3c52e852113e10d3e3ee834f143909ce208839703ee07c4549837904e52a4e2088a5d1526204c4f84a9386ee148252ec1f303e236ac6b6823f1b0528f600c80890a82020a208ca3d082207d40fb83ad0326297401a4a6b9cda0a2c7824a5d8032007c09280d49433286470b4a3d83ea07dc20883ad082607c40f98abd254a262211ecf051e4608f47154a3981fa0b2250cc2411ddd284e77a8e1f047a3c52507c019003e064c06a8034940707d40fb83c7294a524c1d64951a43e21944a849ed8e5e52924f2c361070127861ea83d7141d27760f9801903e24dd429049d787b20f6c4f049d383e607dc1f881810f860d724e8c3750dfa1f924bac811137d257e4af89751d8e122c760497588f211fc761495f9c2638442398e14928f1be429049458c121992482c631286523b64f08fa314d91fd6310862d0c56337a3b4c3ef04ee0b3c0c983cf075a0b8417185a50176033401343a38e9606c219dcac105af14ac2918ac6810f08a474a400d878a23b400683a3072a0b5c189400d801a0fac13b83c5010e1da47d58049120a0cea1cfca8d0a4a2e8219dc00d07d60f147ec82770ed23eac10792c1010e4c24024833b04ba1fd41cf89038c72477c5cb439f84ee00347e5808707d63f243b48d531f56012448183c51fb2083c9609309067609741cf873b0fea2bfc49dcbb707ce17ec43c490387d607440e689028ed31fd431c808707d600347e48277078a4b04476930905420c6434c80770ed20cec06893650d320fac40987dd0e5e450433494ac8ed3047415083190d323f6498487070eba1da4397841701a6078203bc2cf00ee0b223fac7f5010e00341f59309078a3f6449d818d022e2a2a49dc08704ee3eac02483eb001a3f246a98fcb078a07740ed8903120b02fc2804903a1364d6a3fac08707d609dc1e2800d0fea02fc06885008feb23b404382a106321a643fa83eb001a3f2413b93090e5e19a438394ad06764d943ee91408feb021c05083eb04ee0f14960800d1fb24c2440b88a504ba045c851833b023a0334068935326062a4c3c387130fe90e36a8b8908810f0f1413b82a3001a45e4043820d0d3a0fac7898a2b0e0e1af41c6408787d60f1413b82a31fa208340068fc90af2) (q (ReplayFast.packedGroup 6 0x1a7a20bc0190f65104600c876884d30064134419980320662205c01914ad030600c80c086ab00644ce401b8032006a19ec0190bb90cae00c854e85e3006424842ef80321212176c01908d90ac600c84608517006422e427380321122133c0190865097600c8418847b006420b423b80320cf20ffc019065507f600c82f083eb006417641f380320ac20f8c01904b907ae00c81fe83d300640fe41b1803207aa0c6c01903d102d600c818c806b006405a40278032009a00fc29b0431006611d8267047207c40f98019003e020c3f192348047079c1e691f2803f08ec3f1897504ce00640f881f3246a007c11d840b004600d408f812b0362078c17580070fbe179c1b7815f0a420bcc50e41b1806a0a2c0e5823b0816206411d87d9003e19d433783f3162618c486781b0806b08ec20580350fbe179c00f836f04ce08e40f881f3246a28f400c81f50046047c4c58a231322057c0f1852113a60bcc00341f78e264c5a01ac01f04760dbc142826703e207cc91a8a5d081608e4891803503ee0fc40e589a483ef099c0f881f3246a08ec11c9123100a1f7c1428a3d0516006404486750cce07dc64282730edd07de145823b0816042c402897303ee0e3c0f1801f06de00640118165130907de11d81f104ce07cc91a8239100a007c3ec8a3d06be19d433781f706ba05ac3ac876f0e2608f41c088a71f62257447690e514290a2e13381f103e648d400f81f507de1de200fc23b04ce08e40f9801903e21f8c00f80832469007e11d840b04ce08e44df8805021625cc3f1837f0cea19bc0f981f503e248d451e811f003e0e3c1e682c9216a08ec2058713133208ec4c0835f0b75007e13381f1047608e420587e303e648d489189bf147a00640448805021625cc17787df06fe19d4333802303ee0c6c0a1828b02c2007c139cac10e6d007e177823b0816099c11c89bf13020f0c00c81f10fc607cc91a8089102209cc97c8a072a1a007a145c26703e208ec11c840b0fc607cc91a9123006a29747ec81f70fbe0dfc18d811f137e28f400c808905de20143ec835f0046072c0d58183047a0fec1c082cd1316229c454873b0eba25747db827306aa13fc6439127000e0a2c4d34355937e201492c89de85df099c11c823b08161f8c1bf81f303ea07c41e59451054509ce13381f303e23d64780823f1e4108f611d840b133108ee1778267047207cc00c81f7047a0d5411d841104e6280c40983c726e6234c041423d83e6099c0f8889b0fba08e400c94c10476103420883f3121a1bdc044823d132124364ba8818847707cc13381f111361f7417782390032284c7998ef51e2a3cec04484ab094a3ce42388f2d0476247403390ef21e50bbe0f9826703e21f5c44d423d84ce07cc0f88a13047a0bbc50c440b84ce102c3f18a5c8bcf099c0f981f11e0a3c8c11f8f5c8817102c501434f869e17a42e642bb8e860aea290c26703e607c47598eb7047e3af2208c267132a266211dc26703e607c477c8f1904763cba00fc6750cce006400f873701ba273c4fd8a2f1cd5099e48689751312179c33a866703e600640fa802303ee07c4208897f03c626dc7e882a70546057c1c7826704ca098c4a386fd023e1cbc29087d7103226bc9f08c11089e13cc7dc818684cf26242f389b7082207c400c82a70cce07cc3f18267010225b4395844d135f26240fa85e7136e3f4448680190046057c290858b135d25b6208897f121a25d40f1896d0cea19bc3ec9427103126de208898903e607c409282630fc6099a4bfc98903e607c4524837d024a098a208c90d12ea262420881e6921b26242f381f103ea0f3c15189db144610444ee8375294a1c4c00c8023136e27b41e9897f121a32524dbc975136d28461d894bc93db29844cc49e18c5e40624edc6750cce0f3c06989ec93af1eec951497f93c228824b9c97307b6275c50b896d12fd25ce4b98a3307ce0f944ed896d142129260fa81f1226609ca4c2c677130928be38e8a2e940f281c38e8a48903b20744014ca786ca3b5a168c0b105a23fb24e7c9fb139e02c451749a587a23f624c2c9b7130a26644c5884b1349326638e86050e65325e2928eb0932b0d8c4ca4c9583260f3c7ec4c8d8a5252f2438c62110e1322e2fd8406990f19bc80c849f24f251f2642c6750cde1d6263dc5fb244e425a63ac5bf1dd5284e0f981f1142531b62428c698c2607a47dc4c67a272534a623c20d0af1310e07f802708da4caa620c6f9187709ac021826498730d341a383ac904701740468822986f0b849324c2b8b0640da49cc92b127130a63db82e306ad0d2614e82990691309e098832902f130960cb818d0729308e1ed861f283130869d684fc81c7038c77d4c1b876a3baa4f5c9eb1cc9279e29f89e6866b0ec419a4c0f8762303a60cc3f3279111761b7845c88131494204434f8c220d3a14dc005053522b60ca88ac8a23123c28846a189121a821ccc39927f11f160028f128f7318cc3e243a387ee0e8a336c0170f7117fe1b7866c870f0e6c1c344e789ce17fa60bc725245d30561e193fe8657229419548dd8326237219ac3610669303e1ea8fce981b0eec7e34c09879a47c222ec3ef08b92fde1cc94ac86670ec41994be98d2250f2149c3c105250cf61b7833c86030014180438787520e1a5e6c2e30f092f1e2958c28977748444534bb984ee) (ReplayFast.packedGroup 6 0x72467c8017019a23f613b83cf032624747eb82a303660a6c2ec85b70f861e0208cc2770231143e6558911106e24247db890712ba187c2878ccd07b6530c63087fd0d620c7c1db87f3144a200c34287030ee6283447e4cf98c7207940e2861f047a33e413b87b90f421f0c3df93b70ff133e631c81e5047a157c30f863308ba33e42db87a10ff60f845af4cf9a9861e843dc4cab8cea101c5c74c7da05a45ac7f44c6ba2c20592287c50f18fa173c84b8caa98c331ac67c4c5f8aba1e1208cc3cf0231216e05d885a98ab17ec5cc8b5d175614a467e401192ba39647d88fa3144a512c4c087730d0a484c008450f8bf63154630850f18bd340e2948b8e99f72d245d5945516dd33e667d8b50991b0edca5e497392e62442635c5fb18d6323467c8b62999b17ec6814c6b991a31ac2e78ccc9a073234680cb8f0d9a2cf2646c3b1191933f62d1864299f70edc646450fa12e400c2874cf986c21e344984cf78a4e3a4267ac74b0ebd31fe3cf8699214131f663e8c550a3631fa532c22f14c9297e1da8a5e99e7305c01a428d910e0ec41eb8271051a510242dc0cd004d004e0bc885b002517362ad85cc99df304414a82ec99db04fc0c3439d87620e72675c3ef24bd33a61db939d2551339e3898ce5a62a512a4fbc90912224e744fb4ce3a716402433a4ce1a6ce258a66fc3bb03453366389932699af10e427e4829905223ea669c5fb0c86400c92c4ccb90c23eb2662c8691dcd09d613a88e89073188441c8790997332e41c64cbf8c5a0f6430283b70e663d4c20287190e2a229c7d8895d08b6495493186b10ee624ba65dc81d173932e64088bae925f1d1449788e8992b1fa48094c8784063eaa47ec7af11fa23aa495c71f125623a2411d25113d1106e20d88228cbb106c32e414f8836053a642c41b27f5004e20d8012905b106c416481b8836206a008c41b002123a620d88e891f7106c47d48bd883622f2475c41b11d520a620d882898db09e41764c6987ea065439583cb04ee22948bc92c1117603440f89309121d310e25786cb25610e361c68bac871310d41c44c258e564be21c6c38d151217ec5bc83b7175e2e742928805297a2ec25d2c5c317492c4e13b83cf07ea065445292c1271e07c4167890f02a24c2416e85eb1c392b0693d83cd06de492433682f1152f08f414a4a6381a64ce252bc90912224e74a0d4a498df23a821c6c38d1759146e28d8fbf243d24e630e8b9c871b292449c8a8914ae2e749418c8b071a2cb2524c80915122d0c5248bb094af073456f4a498bf6295a2e7c5250b9d24e652481e48f1f446c49c878e930b26143f8491588360f041f385fb0c8621e448389091f6225747db845b1cb253ac3f987730d621a1438b891490e30edc438410f821e298a535cfdf1211297616d8e5694070dac5014a578d9a2e72524c813175d28f64ae9346946707cc4694a278796080c16d8a26945f04f40c34a2187b60ecc50ecfa7243d281e2fd8a06943717ec01781f710d928661eb8eb0942f07c41674a158a3e1d0ca584a13878652f2503d25920061ffa196c3e703223ec44ae832d113d280e1e282db1cae261a4fdc7870fc922ae16d836d115527b631c91669383106c31683e707621014453895d0ffa1fec3588fb113e62af453088270f121e2c4e045cd82a617324e4c41b0776101445488610c123d4c3998d31270e1c0c04693fb0cb9270628691369337181c1f38a971b72529a4c3c86b12c2396492287a102d6287a4bac0a1223d106e4c3841a8bab217c483894f1a624d5c321441b9392106c40989c0883b1e6c9e2441b933625d42ea841d0836233445483b5274d277e3cd864c93bb1efc3da803493b709f417649d586d600323e6c7cd0745274e1eb9336939f0f3c06381b28bab17544ba49838c6607a40e445d58baa260a4d5c4350a76540c27d49918c2607a40c689908bab17544e48987900a27024b7c6f71085175630f85fb083a106c4e789ab12de072c0eb8987133606442ea49ab8a4a26aa4e7c61f0bf6107420d8643120e244446888370322261c0e6949d133526e61ea880092eb25d44dc49bf8d8e0bbc2608460936f157c0be8151231103e607c8026936719dc0f249afa4c614344f949a7897e00d24d2cfb710c24e1c4d98fc2933b18bc870499987b247ba4cac6010e65167e2cf8e58931318244c44991887a4a423b4c2db26b91afe21a87690f0e4744a8187130d7e3ba24c5c0a127c926261ed83b70c9e26cc50d49858f0e1fcc38991d0819f02f4067802693030edc954497f914e52724bac811138117562ea8973906e52724b6c6332459251e1e29088923b069ca278164923708f40e4490da53e056c1e693d905320c4a476c19b1ffd0d0e1ed827107660d0a469c27707220b841528fd70092009a2e7c6cd0b9e2752445c67507bb402453542b787ba088415b47b384064b523bcc3ef24dd1da630888631f86050c4ac936b23050e2637b853909710a261c4828914bd1b361f285250d3f1d0c43c46898e563fea33ac5f90a1d19be209800c89b70ecca5e429384e2136c44582928ccf4d8c04445e7a75a1e6c8ea45dd809a4fd22a7c0fd059914863d5860a85e70bcc9c944918ee6246a242c7850d1217642f484ff23b511b6128917e803300646364461803231a222ec0191885112600c8c248867006436644198032))) (q (ReplayFast.packedGroup 6 0x215630f8ab5155e2adc1f088550ffd0d2e12d8639151e0d2c0f247b3a2522a0a1a5c633079e1ecc1a587c305d60fc494d81810f72216c4d688fd22c10d2e3d9825b14fe17ec31c8c6b0696206437b88430a3a23741ed861f114e22a44ae8fb70ffa07dca2548dd9086147431c88190f720f6c30f8633076e096c2fd83cf0326100c1af87e50f0e479c9a5894f12ba1ff439d876f0e521e7c3358a0d18c2070414d893d20524ebc44d8a7486971ecc12d8a7f07b6187c10785fb0c721e843fd896112ce3edc46c944b0c861c4c28e88190fae1dbc45d87bf11ba0d2c0e08cfa91bb1dbc45d8633079e07241cd82a9054a23748ed85a7095d31ae3d98c6b0f66096c53f83db0c3e17ec31c87a10f7e1fec4b089671f6e2364a2586430e26147440c87d70ede22ec31983cf038a33ec1d087810552157c46e4cfb879e064c1d6931d04ee1d623d9c25b14fe18e468682eb0f6633ea686c6391a6e1f0c6864d3784b629fc31c8d0d0f670f6c30f83b70c721e843fd8969106e20643ec87d708062c4c3d98d3594fa0d8c53a4d2b9572425c5554cfb9a6a070469a8c610f7218cc1e78cfb036617642ed85b31a5633f269ac7b90c660f3c0e492791a5a0e6c42d81b3013e0bc2635c7b90c660f3c0c981c5037e34b42db85eb0aba216c17381b3075a09dc6354d0d936e0f3c0e281bf0b7234b442d81b31a1a2062696c5d92331343e38880349a1731840f2420f8c72083c0f24cab8e5a1c9401a42fb9956009a107c0d3041e4b4431c82fb026e342c67c4d07a63a347a17dc6331a1d083e31c81e505f618e49688587041e341c40c8bb908d631ac3df940e9a0f4b44069881917721cac97c8c6a9a0b081c01a87252409298e260818c85f718e417d81e486574fd49d684b485f718e49688587041e0f3c0c981c506560bec0028139075a09dca1a432b8c720cac2c3c1bf03c90cae107863903ca034c17d9435079e24f217dd2d105f63a24682916085f725b40b2420f8c72079431981c5041e0aae968815124f60f3c0c982aa841f18e40f281bf038a083c31c8d0685570aac07992c084b718e40f286330656034c12d89b724f633e496882fb03920e6c6b982f085f7096c19593850c7207944db8633038a0bec155d27b25a2034c30a83cf03260bc407984c1103e0aac395872d0e4a00d423280010a9215f217dc63903ca096c4db832b24f607140698cf90b0e083e96883cf0326083c17d931d13ba16e22c3c63903ca096c4db832b24f607149c2863301a633e42dc85b50f7e17a42f58a631a5a0f3c0c9931d0b0e347c3cc92ec94c74b440698615032618e4531857d89f615f427f4d2da5a2034c977432b84b60cac31c81e5136e216a667c5250a52333a686c157079e064c23280f32582207c0f982aa87a711448ed869b21410cae1e7832b0366176431c81e504b60f4c69686330b6a16dc3df88191a1a1f5c69782b1267e476c1d08e7f1a6a455a697c7d10fb20c5a195c63903ca096c4db8157065607141e7819301e60a8c40fc00526d90cae12d81571a5a18e40f2863303920e6c1e7881f1a5e0caa69ac76b055134be04f92790986277240fc39b041e0a8a350d2730d42207c7bc4d2d8c720f3c12d81e518c226dc0e081bf19f606cc2ed8cfd041a343262cc3e518b134ae9c284651a561e6401a827b271d34ae10683cf063634a61d0938e9a1b0a8c1d0948114a933f60f480f3013d33ee9c289b718c206041e7819302ae0bc4079809f0bde130c18183ad05f6290c1558cfb0562206267dd1270fca347c8294c61817631821e9cdb104b7066c31c81e5036a0f4c67e825b1ffe4b440698cfb07ea341409c8d0c99f731ac1758cfa9a4f2dbc1b08b5c99fb33f412d4d25a12e2eaa67dccfb16b926b62ec855f1359348e47a80410969347e37386f30069343613b83cf0326343248dc3f51235096e1e9825b18ab315468ec61d1745096e31c825b03c933361e782a884b7184c2ab8633079e206412d8d1b281e25b43e88589034e3f5c6668ed50391346e74483cf02fa07a407980bb0551096e2ab929b1d1218cc1e781930ed61d9c15890e10f7207040df81e901e602ec1518e0d24660a6c12d91e70fc9345e173931c9a2722bc46c8d11880e2e8a686c9a10759341613b92d1079e24721e9cd0d07a64b44682863903ca34446358bb9103131aea1a8c6a9a2318cc31c8d0f83920e6ca1f88189a1b341431c83d325a207940be81651a1701346834a6394c61522684c4df1c19341e53188189a0b0f4c67ec1930c72079431986150aae34040698e8925a2054c67c86cba81e25b43658cfc9a034a6460b4cfd8aae0bbc4ee844129f933e60df81e9195703cc6b9450f8c661ee42db88f5264d0f4e2fd850f1d12184c31c81e50c660f3c0c983d3030205f40e081bf03d203cc05d809f0bde43141d682e723ce19ac2ab85b30b0a11ac8b9849b1c190f4e31c81e50c6632ac0e483f507a6143c2ab861f0b6e1e843fd896711b219d46804cab8c7207942878633195625b4666c6130aae0f3c0c98105013617cc3f480050002428423281f322a132ae2ab863301fe11843e885b68a1f17ec2874c61819a07a2506c55d0b6d143e31c81e50b22143c1fa8277141a06048088c6102324d6a630c17d079e07a40b280bb0366176c04f4a0d8b22143c31c81e507ea32ac483895d0c66) (q (ReplayFast.packedGroup 6 0x237664a8caa905747f46554411805223741f582771056064c40483c7082629243098e8912761f0c64a89ad2146094c2088fe30fd603c249dcccf14861cec49d8c070bf62412521c3eb04ee064c1e38a2b27ae0a8c15481b320be0a6c52190390fc92a8e30f8b009493333c01488090bf631546cb8afe935b09dc0819093002a0a8c15492330d3a1cbc383926e932317aca1183ac920b25ec5b648dd805220ac40486390a8e03960838b47199e21dc0728e9890ef30042e78c0690eb12842d947818aba508c98e8034820327743c0931c819b03340808e0c90b71f0c8be9135054605fc42d4873a89a1f9242ac6c3205120ae0e68028904712642468e3289df114c277467b878619ea3e6d00927151dc607782f28d4b1dac93e81f28cf72584a8889668c7b12bc02284b68c470edc0e045dd82fe06aa2edc37b1491162601a8755182d161e370876e8afb0f6c1ea8bf08a330f6c1eb8c708a1f219440144ef8c3a12ec28f851889bf4f143bf8a0889ab155c94d44798c621f32218c44301a213f220cc3b710e90b5e29282d719810c0e4848911106e33a217fc197277d0bee2ae8caa85f313bc2f94029805251c2155c3b51431096e10886a483570bec05f8026821b188c543406b958e147c562404b8fce09dc55340298c72012c12d863903ca00a402586390f7601ac086403b85520a9c02680f28053012c402863903ca012c3dd92a302fa0fe431887e7032600ec01482ab03561b1c47a849d13d20bfc100c2f90fc906ae02587bb254618c41fc803b00520aac36385a90c72137c0c08c6102fa1f9c1e781930606177437e86151a02319c2c390790ea500a601485fb00964a8c630817d0c621f9c0c9863929320cec2a4913b22d639043228e771f26161c0d59127121233f42be8fb702ae013c6958f87289611e426a8aba8077012c3dd92a30c6218e420c85d90b661b1c0be85db18c206048088cfd07f21f9c0c9803b1a5227a201dc04b0f764a8c3188639083217642d986c722d605f42ed8c6103020f3c8088cfd25a2151c1fc87e70326080401d86fd093a1294633850f20f22642100c6630cc20b9c821403b879e064c01d82010fc900a602586390052096e48286310aae064c3f386130be63a241e7841902a60634079885b0982026c0f2825b22a20aa220cc3cf1a1606ca179c621204500a631c81e500961eec31883cf25462014014810d18c245ac2d985d9036606fc31c854910a904362c485b88053012c40287bb0f724a8c1fc86310fce0f3c0c9863900d631840c084df055618f496881b3199e176c0df8cfd0052476c21f849d00761f9408682018f3e479c8178990821b4e1420c914a80771b1c1e7819300760dfc08c89911a2e433a01dc6c7270a106441140298f764a8c36385a9030211c440287b907f218c43f380290fc61f74252850f0ee220ac46e88fd021a39e473d8e731ca23952014c02908e20a1425c804300fe3bec63382a70e0e420439782770cf6198c34c83ad05ce0ba4100887710e6416449089ad08620bcc767803b1f3d0bce2b782f2935b3c9c7c4823f2a350bce7d08f8705e63b2a31ec04b0f764a8c31883f90c7201ac15586c709be318440287b90fce0f3c0c989ad0bba18f447a804f23721f9417c89e88bbb20143dd87b925460fe43f383030dfa1bcc252850f0ce24e1439785dd054d0c0e25c804101e6059418183ad05fe1f924d6c639009601ac26f8c610f761ee467c81bf00823832155c18118c21ee41e781930b66449c2ec81b3037e33f40ab82aa89bf060463088050f761ee495183f90c621f9c1e781930a8e18549688cf924f60aac2d486c71a0217cc86784df23ed0aaea248d2305ce341a035c8050f761ee495183f90c620f3c69685b70b7230442ae86c710b606cc155854700d6143c027891b07a5143e25c86f31a3e106413d82a880d7216c1e7858f008226b4079891b040601aa155c3cf1a5a06cc2db855d0b720aac655850e941b14ac6e349918cd619c486748fd9c8a38cc7238e511c292376717810d1cdd20ae7418ead1d4620ac7534855a27638322c4d16b2545105e172926484b7096c1fc83cf1822260c630827905510d2e0bf802684b71c8c39484170eba4a8a107c50d0c85012e12d8a8f0c72012c0f241c187b6241c9898910809723f41a58001041e096c1e781930c6616242ab86131d124a6c2f9885500961e840a9940f0b660704079846b075a19ac17345898b1223f41a5825b079e0edc46e87c325361ee4a4c85d9005e216c38989ad054e01340d948dd84b617ec47e858906960edc1ed861f2932200446e8ab10e422aa246ec36114f5162631c81e504b623f430f820f0bf62ad41a58ab30a4e190c4848fb71a56155c3098aab077a1fc43c385890fe61c4c1e7929b034e3f5c46e48fd84b62a3c678834b1b62096c3b488fd0bf652646da8911106e24247db83db076e4d2ca2584030f0e1c4c6998d3491fb187c1a5820f1b62096c31c8ab915662ad467b890712ba23f23b4c36f0ed123f655b921f10322c4c55142758566023c13a434b84b62a3c31c81e506963a242ab825b041e17ec31c8633253621543d0940f0f7216cc6308991037e0704232881919fa130c37b8d1b05de1c4c3ae901f0fca0d7c46e83db21c9237655a8ab718b22a8c28f869e90ab187c2fd88552986259c46c87b30c85) (ReplayFast.packedGroup 6 0x1a403f823d0f7247f43df8cab1ff602841cf811510a2242c32184070c3e2e8a079cfe704ee09ac13682c7045608144878c1723fa00d206bc0291026005c40480f2819b18cc0ca802900920fac337881310120f1c851825305d60724364817d1fca0b9c3a840498092041c02480cd22c2020c02491610052204c4048755002e02fc2fd83ed019a18e406b8c17082621cc17c81010fae290c68f41019c36091c8db94910655035e0249161286a005c01480bf0bf60334238881310120f1c31c8547199e104c06b87dd0fae1d8c39c83d302c20be4798948b11f9035e0148809096e46dc2064049819a18e401483c7002e04e4118881310121d5406b8c17009202fc20991231cfe0a9c39689dd0202226c58c41018fba1b9c2ee40d78092033405f80291026005c31c854703c2204c1e3863307da104c0e48083224639fc0228877054e1bcc34c84af0b621f92024c0290092033405f80170c7204e420881e10462204c4048755182e0f1c0ca863307da104c0e4817d0bf606ac21c80d101ae0a841068211081a040443a440d9c360be65828b1b0d9a2c42150c2a3054e0ea468482f881af15742d48d1f0969012601488130c72151c20684131c1a20243aa80cd017e005c09c81e10462162414c82a10092260c04b87110cd6386c06b466ba7ee4e1468f4589999e14464dd8b1881e72e5c5db8ce315c50336014837d017e005c1e38639019a21cc28880f30f860fa450f89d1226a30a439c825118fd03ce31c80290a2201fc1e3837d10e61bf43f682650406081c2128107286a18cc1f680f3020226442db451186fa21cc37e914104d609b410387ed0f860fa44e88c290e721e7a066c0bf0dfa00a41be8813002e0f1c31c8139019a01fc28890a704a240a43f687e50cd6197c3348e4f03564d3409b8a090f3d144601480bf0c72005c066807f02721bf41be8265000a080c103842503c20f1c31983ed039205f408080f323d21f92066c1390dfa0df41359015019904e617581e0819b1bf440984b5096e151c21a8138817f00a428883eb0cde02fc0008017078e18e42c48277078e094c34587b5187203322dac86b1f6221847db89072a1d144601488130c72152405f808b0a2200a440980170c7216d43c08873141a1a5a439c1bf03c11e063c080bf0a2200a44098bc7002e00a4404863903c206fc3aa8c170d9653cc7a54781817e022c28880291026005c40486390a9632f42da81e1037e035c34bc697046246dc89746979c3626ec3eb8697237e16e22dac4130051144605f80291026005c31c808b0f0202fc04580291026005c31c854b197a104c0f082eb04622c6470d89bb20a6416c78b8f4b0a222e2a06bcbc31862338c61f40bf8052005c1e38639017e19bc1f5858901ad0b9e17387b08b1309dc34581e10c6606fc63e85b481af094c13b8d8106fa0fac337800110260f1c34581e10f6a0eb44c88633218a05f417391e70b66198c33887e520aa09640db8411128502fe2c491b30b12035c01483c7017e1f743eb86e904be177406880848bbb0a9c1518cab0742317a05fc58901ae00a400b8639017e17743dac1e1081a4e922eec37d078e44ec042820506420994151872d124e29540f08633205a1ed42ab88728b13035c01480170c7224ec40988090bba1f5c37a86e90b12290e2ae81e1037e431a2eec5dd03c125b60cb90309277035c0148813002e18e43c0c5490823383405fc0d1017e07842068982827304e40f040d78052204c00b83c708221bd406b825f0f02517443bd20d054d1e0620880d71ffa097c37486f50fba00a44098639002e0df400083c70d160784206863305d644ec042858b063200fc30b8781054e17cc384872e90b7080c9718fd08e7307840df940e81af18e4014801706fa204c2a584110fba1bd437480d70fae07840df8263a0a616e206bc001078e383434581e1081a18cc17581c92052098c101820520b61ce43c080d70b16025c9804411805218e400b84108fdb405485385b8882307841be83ed0822155c94d885b037e25b4a07901525aa1fb4135485b8c6607243da826b04ca1fb610280848f6b18cc493902d0b65104620891b30bbb0f1c1be83ed037e18cc0ca914104d6041481682790b6b16d4897899088230df440982eb0272021401f8205054e4ebc5f491a282730fb431981c905d60df48a0895304d6081c80a892710e5005e0148813002d03965a085c3167503361f5827726b5005e01480170cde03340e692d124f6041c0a881aa819b18e42a38017005219bc40481cd01c900ee154869d0545005e0c9802910120f1c20881cd01a61854968840d0826005c13b8ffb05461c4c392872d000a013414d923313ba04e448e85570076360464a926f209234142f986bd0c321f943c3858309f614742fd864312123edc3f6403b809a290c7f291f8802f00a42088413081a4b440e683c70c72041c00b803b0f86041c96885dd009a0104027885b019a15243da86fd0ec51ed625a826d236d17760b285dd280d005e2088029039a041c20992d10c2a034c00b803b9d12054c0d54017873e00a44048755182e21dc49d8029078e1f5c3df87b5214e2774655803b054e005c10380831c3617ec41c8b0492774094083863924f216e480a893b0a921284251826b135b386c58c493b89f613fc706804f093e490a43bc87715d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174085899716be05b40598b74815f241c7d8924512123edc43086b10bf233dc56a899716be05b40574cf7922220dc4848fb70022241a646c6211122484409a83b71919333e9c48906999714a46694cc18e924f3a65ec95d1f624914505816b265932361af88be98ff0fbc8444c7d8b1e419263dc3cf018e3f5c39783cf04ee031c01d4a2384ee288a637c3ef03260f3c13b80c71fae00ec64a81f303e24c8a635c1591037054c26bc0fb004d02ce2fc80eb2206135c01b881b016531861ba82290102500262cc3ef079e09dc622912b144603ec206c005081931564a79258988b0fbc0c983cf04ee031c35c8c95007601da61fc3ef251e063261bcda50616288a08ac3ef0c26504c1c9827d031a04540d94c3186de46aa0ccc36f0331301e1ea93ba8bab0f0c2fc85d497d310ec2c54a598b8631ea406c61d189500a652c8b3d0bf620343458a59005227345c78a83164e20e42048be8901b296459e85fb101a29640148c0703a22bd2603c3e31206301a5f4caf5039a2b62406ca59167a2fa40148a59101a2e62603c2f301de2e3a5f4c02903a229645f44c018e86148c43c4be992762bd25e3c5290f65028e23280a29577147c59f4a599576240c5e38a59083302b42fc841894b32f1c52c8be900512f1e5e38a590d162c725e3c02914b22aec5e3926717e31a2c5984bc7978e2fa61988cd30c4229cc0e68a70978f1a2c53b4bc396520cc456d4ac5a4b22ca255dc813005129660148a591573204c5a34a598052202440995050bf206d43108643120e3ec452c8a2c956f1e849974ab5a05a525a559d25915d12ac64ae8aafa43e2bda518c79d02ba28c2555c07b02592a9e92c8b309287149c4a14aa5971a170c5d54a9f8c72540252cc3e510f229263a18ba094872b6c7f68b2894672ccc9418ba2945b2e8c5a48ee71601287e30e8588942b14a454649ab832e511240fc5f914291ffe30889aa803f1a7400f4349800a0d222c4c5f90ffd091e20982468677147c2c442d785ae0cea035cccf00d50c2e185881e8f9716fc3e5490d874224324a3c3e9128d15f61ec857c802f042c00b4a1d8d1632e250dc2771b011f164fe87c48daf095436b408787de021a134c3ef04d11c061e1870091930f6446440218b7e0082509c3c32a2528361ea8a58921f0fd448741998796066243ac3d516d900a650680290a4e21d44a1c51f170521d643a8b8f128600a443a8903100a284a43fc5fb10fd284e59e80791731250e43a894315e921fe1db880090eb21d44a180290a3e17e4294851d12062cfc57b87b3055618841db8b290dee20145d18e5f28964d2c38987870ede1cec9318cb512c20d7c43f87e515b6031c1e7823e9287250c506c87500522e3c50689bb167a2e641db8a1c941b201448149cd971e149454149bb87ae0f6c63749918bfa0ed440049438052147c294887512861a2c55282ab153d250e01488750396250a4bcc3b71435250e28f8b3f15b60f5c1db887f262123f692c8b2290eb00a434fcb730a3e2dd2014c0290b2221d447e869f0bf62d2457583db0c3e52c4a358643120e24244888fb11f6e20dc0dc805d002102be7e18773014f34c44f180af014e1c5438c8828822b0454060493b80f22e3a47ec02910ea1a7c4138af5160221de2fc8a1515ed21d634f88270052201457f42ab87ae0aaa423d259188902ce42380b28ee304b406381e28d3f2ce40148b7316ea2bc42fc85d387c61dc22b6cb97166221f4571441999a6496438e85d3241d04d65b98cd3164500a60148b3d00521a7c1eb8b8f0bf61062014c029026a2c743da8b3e826b00a434f83d7026a2ca4155c71d14c104d62fc861d0ffe047672e891080531a7c01482ab0b2221d42fc8acf131a2cfc5a4818f0c3a12eca5894c70ffe1cf43a08907121223444308fb70eee3e94a25934b026a1c642b6811c90eb17e443b83d70bf21062155c2ab100a2e82155c61d100a2d1c2fc82ab10e91a5e1af869691f70f5c9dd48a3963a3fb4567487795b6284c5d1411d914623ea05bc3f9018602dc08e89828053072c014469f96ea2dcc2fc8b3916fa20145bf83e50d3d21d64028ae290e717ec64647ed89b62e8a3dac61d19a51e7e9c2879900691e0626194d08eab1f642dc473984ca4344135440d84ee1032396c9090d2f3edc34b4725945a0604a48471180861c42345c02910261a2a388c04114aa4d92366c04508a11a5e9188cca8d230bbc3f2468b802e2a32335c8bb2555177674d81111c4d162630e9228884b0fa464a440d881a10941d6441184ee509413b8fe704e647f40d5440d85c608bc51943d38d224fa2195c5d721d50be62c78e7f06310b9e2ae8a9a8543476ca6c42538a562e0a11fc2a90ede09eca91421196362b2c6718b0e841b173c57b41398f9200d2083c55d020d04560bf8c36820f1f245e640cda19a0332080cefd1e3a08fc7a840f39c4e3ccc1208f1c81af523479840d19e663d441218f1c819b50540c140a38bb2175c05140bf97522d6ca088ae2809327345714017802e18e402481e080d300144a94049805201241f5866f04ee02fc4098809078e18cc06680d7037e01a407980d1047a157c3dc91fd25361efc9668cab1fc625e2079c277078e3fec01d872513ba16e42db846505f501a60148049019a035c20980e1017e17ec1f58277102620241e386fd01e6) (ReplayFast.packedGroup 6 0x3f5c45d80bb11a60eb2102c2a9054e0e8413c820505da0d5a158d2c103e104d637c86e1046500a630d861d19b900460088b97005233d40088b99002204d45b983ab00222e5c008813516e617ec1588b63076e187c0148479172210fc56c81cb15ea070498a86830c86512c84b94d50a3a1c4c5a88b81270a1bdc3b7873b03e232d41af8363161e02048d7443f802211e45c8843f164e00a41588b63026a2dcc1db85fb07b6187c0c78a130cf613ac1448a4129861ff457a83230e764dc45284479802204d45b989a300520abc2778ad9039636c423c44ef802204d45b985fb0aae10fc593802905622d8c1ed861f09d62574a6187fd0f421cec1448af50c66503c2a7816b043e319c19985db16a10a261ed84eb076e4c54196828913c513ae45393ba887f004409a8b730bf60ac45b183b70c3e00a421f8b9109d62b640e586b919ce2bd2275c02904ee004409a8b73142650445068b51161e4e149878c87045607ca21fc011026a2dcc1588b6307b600a421f8ad91b621ae45a8871306c2439221fc011026a2dcc2ab802904ee0a14158843f15ea0fd431980fd14a24e94164873b02fa319c61180b51fa22d4221fc011026a2dcc2fd8b8f0aca0ac45b183b70c3e16440e093151b6a190c4f187f10a3a148c38986851702171c37b88f30ede24a449b873b0e3e308c27542b1802204d45b982b10757273443942b180222e5c008813516e6268c01482af07562c9c1588b9109de2b640e5843f08f311e457a45439702318458744ef802204d45b983db0c3e284c9dd42b1802200a409a8b730bf61f0c1db861f13460abc2ab929b171e2bd415886430a462e0437b850508f327045a843ab805200446378ad908f22e44a088b51033308ec1d5819888f300a413b83ef002204d45b9855725362bd4a09941f161e229c520844906ca08ec5a8445387b60f5464f443f8f860fbc0c983cd06de09a416d938518621ec401a817f05164ed45258419804e0c5413e830a870b09f41c98613031a06ca158c907149e244209ac81300222e5a024cb2715064a0456c401180922f1c00840b7980e29f2008c0110f6a00440248419150900460248bf1100a0e142fc8011016e0ecc3f6861d09b623545b740b780220e14024868b14ee2c845998675122220dc6ce8b030df2210a008c0490d160044158813480230044024868b016e073453740b796462ca40e680b6870b012400885f900520bac23c80e1087e0e143f6861d0b12242c42884db247e2a3a1c2c1810d160fd42fc8a7716662ca433a861f298e12ec48387a111b613bc2a688d1070a52f221fc01105d60384014847900921a2c21f8a7f16fe2c8c33a80ad10a510fe008802908f2012434581cd1486187466980b78c3a1624484886114ee4e2c56640498092147c28e801100520fd407e93a502fa072c1758943178609dc05a80b326b501264bd8011039601246658ba0809300a400883f501fa0bac0e881cb274a05ac0be897b187e18e413b80b7249e4d6c16493330e763f4410f8cb119d2187425d8589120e242446d851708a610fc09688c1009110fe3dd83f501fa4e94175827726b6493c05b817d0c6604ac2a186fd224e512425a8cfd087e09ca674cb6506662d4a658c01103a225ec5be4c3f8bf230fc6588a43199718742c4890910c232324bdc01100520fd407e93a502fa072c0e882eb100a05ac2fc8c3f196225ec537c7b5148717e45d18a6f148525ee2fc8acd16422ccc594818f076a0f544bd861f298e162439d890912220b3c41b826f117e0c8c4414cb184ee407c05a935b05921cec7e8821f29622d741998b6e987f17e45bf8b5f15aa2dd4158897b0b121cec484901f10c23fb459148d587aa3ac2277c633039216f407084ee90371534468464b928e0af4325469f841209b2158c61d0c3e32c2059c081025900460088aff016633d401440b380220ac45808af1016621ca158c80900222c0430f82b10d1629cc6658ae8856300a400880b31602187c2fc864319a6242457481d7078e3f7c56440b38a3e2bda057c159103630fa008c0af0c7207944048010815f02bc48188d50052004405780b30c721d7c3a68c7b03c502ce48186210d3e00a448181d70bf218843218909078e3f7c57140af805233d4008c639056207940088bb7002202cc15880af19d133de1af9211164133a6488883707ce2cc49dd8b7c991b2cc47f68ae2815f004415880b3120e3ec44f980e100522574931873b203e0e3c4488e59248a01744848fb70bf2164405780c71fae1c4c62cd44b16f90ac600882b091ab188434fc5f90c8624247db8aa685632edc0598907005224247db83eb282609dc55340b38c4217e448186428023204c6788813005200445bf80b30a3e2e8a059c6210bf2190c669890912222ccc7db883728962604389835f0d722b9467494dd16b90046008851f05622ca492c83c1129e1a7c059931516c90ac601480110a3a17e413b88d5233a031c35c8a230e260ac462c894f28961a7a62ccfb112ba504c50582c3025a094465e48d598b24672059c0290022147c1f3921106be1a7c9a78b2880230f9c01486210bf21644321887905e6241c48489111f623edc41b924500ba32340598011026902ce2c885f90c42190c1f38879298a0bcc4838fb1248a0174057819b122220dc4848fb711aa0a1435c87130022)) (q (ReplayFast.packedGroup 6 0x227c42a8d7e954317ec5478d13100522561ea83b70bf618e487293d312621c4c45388af0f0e257446c88950c3e1ff446b86430e760e3450e851d00224e143b786ed0dc21be401a91c107420e4c3f192d2912b17ec6888a8e802f17ec00b8aa918a6200c45788d9080e31da00bc7c70c722a846938b3514f6200c453895d11ae225400b838c95430edc9e988a7115e257446c85fb1842287444a8aa1080e315a610c8d716b922565ae8b1f14422d4a3e3c80516b50ee629f80cb0e56308455642f596d62ed43d58bac827b08a41f783750f7a1f1ca3092710ef24f8413980fb027a1bd4013807b04d50b4e169920a850f0b541dc88a9050e225417a4cbf8c263ee4635829508c132f61c382ca9963182427585bb2806447a143c8a71152227c7db8286993f14fc10b4c99a102197c7f54c6d886a3ba425f84fd0bea1ffa62cc7132619269e27e90010882269a603cc071047316441189a098b3121c24984951c6d30fe74081088903390c8cb84811c71301ea788e4097e34b3ca704bc780fa009a5e1c137210d2e5606192ac94df29bc65b4b0981f64a3a583cff704d906761aa819c94df01e4657428d810214ec096419d89fa13fc22184c1004d051e430828d0339004e0a3801294bf0eb415f835c94bb44941ae4a5b9776100a489c3db1225181e3038a5e947b28f465e4a4f87e650c2434c86923b907be0f681ef113d290e1e183c1159925ae302896a92af1c7492c91eb12ad283659b87ab168527a65b287ab1739273656987ab15bd27261f7822906ea07aca1048b995960d94568485b90b60d8c583485b96120d945a546d58daa321a41ec7431496487a412c9c916fd1dfe4e68b7e8dcb0f0c372451b903a2a1219ac79301e10b46567807915b50a4e1018fd110b61dfc52a419987b64bf205fcb9914422e3a047c0bf102202fc4098b95017e2dec149819916d60b444028277176a023c57e819507ea2e7c314833516b222941e5811725822a2c0f889c2866b023c57e83f5076e181413b83d506c227944ec878d196a229c3c38ba70e7625744e182cf11ae2a2c07f8bad11721184570408f876e181414289b5262a512c9a587130e2a023c5ac811722f22a2c05080c713362b82047c3b7055e0d844f289f1114e087c7d8832d066a27cc04787a9104a1972168c19916d62dec5ca8b2f05a2146c5ac811715160cc4506451ba4b23f144f24291876653920ccc29316f62e5405f8805176a06641ed819507562c5c14880bb04762e7c5708b59076e18a41b28cb511721cec4e18a8a852320145da83db165e0a445ac81171516072ca2c8ae085230eac58b83b3100a2ed41ed836503f63b5c1ff8ae11152072c44382911515066605f8293100a2ed41f78b7b15fa0b4413b8199076e2d64a0f9413162e229c1b292a885a32bf45bd8b95165e0f6464c429396f62e5405f8b45076e27a428d8b6b05262cbc4028bb505a22d641e581171516072c5278ae085a3290c4f242938e3a0b445708b9f0526072c545451b8c0a2dec4028bb5107a2cbc28d8b5908f21e1ca43451b900a2ed452d8a8b0a362e7a52dcb7b100a2ed41eb81cb15c250249aa483d8c0a20f24f4cafd168a20144f48bb486870d8416a8342949f2e7c3a1921f0c52292e65a869712c1290e9ac88a6941b072c57049e980f22e7a4edc36115a5274e1d8940c939b2ce44e4c07916e926867c48f9b091e390a4c4cad516ee052c5a6480f8d8e40b416641db88ca12d205fcbb3172e02fc40781da815b2ccc1988ae48157262405680ab1599076e598833103b62b8a4c4ca71016229da407cb9703ba076c5468ae32716217c7d8880f03aa2bfa407ca8d101e2edc9f592bd168d02fe05f8bb2826304c40a7483d87ae20f205fc807017d012e0c983cf009525ee0e78ae291d720745d040bf976e02fc5cb8bb303b22a3447581cf15fd23ae5be89bd14b632fa05fc0bf176d20a60e98af0817f20a45cb8b7d17662b8c1ed80bf266e2a3205fc0bf03a62bfa05fcae306622cc45be83db017e2ebc4bd88eb16b525ee1ed89bd2812396493187a7293a229c7d8924513e605c44e4493786ca260205fcae306622cc405f819912532d1c485c079174123ae1e583b70fda4c4205fcae3017e269443587c3248a23560b5899c90532e5c5db882916fa2a345718b6d07b6274c48b80ab11722d1c59893212a120d8413b8713190e2d6a414c82903a62eca414cb9715fe20a457f8b6d176e189c5d7482990522db45db860516fa2b8c5d083b70662266c03c9315166202845a3931f18b120a65db8b6d17662df45718b5b017e0d844c444598bf6512a22bc45708b220a2469c7bd254615ac36482db032a0fcc3f389e890a70c2c428c27d004d1fb61b78a5c8f6b0bc40d940bb87e20f3c0ca8277017511e61e5819507e20dbc16d924924ba0c5498e931b061607ac23c471fa8ce4a7a1d1c63507461d2c07e854f06a23042346ca2f1821174e1fc81950fce4c2407e8fcb030e3042053c0a70a2d16263a589c288931f9c1fb930904ee0f2c34680fb089202d436e85008aa3147c2e9454d879609dc4d088ac814f116422b8551014d13be1d08393062d0b6616c88ea88f331b431d443f85b60db499a82ed1bc50eae1ba8229188211746c089db27f9046608c845d143502ee05d8c950e5207cc0f89360817709dc1f883cf0326) (q (ReplayFast.packedGroup 6 0x17be0e884098c722062203c98517150fb62f792ca86d7235c5af42b781d2005c0e88b7482d33edc4c240e9802e1e5c074816911462a3a0b4c5fd0b9e101c3e68b9881d317f40748a8f07ca1d0c90f896112ce21847db88d907861fc41e1861d0bfa05a443c8a870a3a148c35f8a8081d317f420480e90b9e101c4838909111a24ac0ca8b3316fe1cac1f694dd06d60ddc3358b6f163609bc15b492b8b9e2eda451c8a31256204c53f492b99c6234e4098b7291472e5c6718a8c8f2f005c5d0856990262dd223cc79b08f109e62df8baa83ef170435f8b8c81471a144954017802e028c59a401781461f1c0fb80a3002e072c56841f7814607dc5ae8b51103e2d4a0fbc0a303ee2d4c5ae85fd0e8652c428e85230d7e2d3a0fbcb5316ba187490f867b16a904d6065872b29362ab2051c0a3002e04d40fb81cb159d07de0088b3d03ee2d244028b4683ef2d0c2fe819b03ee0d8c690860b1212283443088a307961fb20fbc79b0c360cc42ea8b1d12ba11e446b8b36826b005c0e580a3159e028c00b8135168e20145a3853f03ee09e41b188b3169109e62b4879712123edc406861108b21c4c0ce41f7876a317446983630f2e09e40fb890691a731741da85691d3e1e5a2b4cb430d7e170459d4363968216fc5a14135814604d45a342798bfa24245028b3e826b005c40281350e5609e209ac769002e028c29f85fd031e31744698797167e18741b18643028604d458e8b49168213ac2b4867b11a2141c4fc48d398ba0ed4483890903ef24444ae8fb7106e07da3cbc5fd0f2e190430e8c708e67148ca6d436398ba0ed47d2885f10c2219c4ae88a912b607de2018b3706c62d24582845913f21be40fb46079fda2cb205fccdd0a46331a051c017014602fa2b6c6170ac5028e40280a303962b8c08ec01107ae2ebc3038b968147028c402811d03962b8a08ec8d3019615b408e83d716da2ebc58c95090c3636744a28a1310fe29b43c38ba90b82050c8b48b8a823b18d43f381950f76275c4f4811d175115b61bd8292823b200c5248a128147201405181cb0ad9028e0e58ae30146292c399811c9497186c30e8cda8e671e6c1da85fd07ae1ccc53684051d621c4c0a188a90a3a532443094a9200115ce29d86be823b0ed42fe83d71ea629b477585731751028e31a87e7032a1eec4eb89e91932028c08e8a498c3a2e82051c9d70f7614ec3dc8a1518220d5427e843903d213046b9828109fe028c3a94a158a7603e41aa8cd6823b0f5c54f811c93d3383c20e8939a2d6449a43ec61b127120360bd919087370f5c08e40bf802e203405f81cb15c909e69c280cb0796489495c83a104f609e44ee803510fa1b1c1cd40bf901a0f5c05f801117322ec4303c61b0b7b0ed42fe86070e66134c75840bf901a02fc1eb801713d22eda1cdc63307960aa45ca839b0b7927a606583cb0e5614fc912933f248e2e5495c83a1073609ec13c887d0eb21b1436386c90b7a00e4498889517562c6c5b78ba3176216fc1b1861d10fd24c607c8187039122563cd88558ab605544a045bd930607a42de855f01f1203605f8017101a072c42a8ad9103e2b6a42ac3d715c620f606583b70c3e0f2c91292b9074209ec43e873b0eb227e465a86c50d7a25841af8fb713f62892406c61f017e0f2c1da8895101a20f442a4895802e02fc30f83b507960f5c4988a49112925ce3088c149263032c1da861f0796489495c83a104f621f439d8895949627e243ec0cb0a7e1cac27e8aad1a2a1b843eb87dd090a00d242ac0110c3e0f2c5c785d512ba530c4f484790fda1e6c484950b173520360088b93103e2e7233ac5fb0b7e170456e898515ad02fe00b81cb002e02fc5668ae514422b6a05fc0bf16622edc5108ba0817f19d405f8b271652207c59940bf90fa02fa33ac5fd07ae14fc406867516522ccc90f87430cf621e459585230d7e2c92406c5fd07ae23ec53688a902862184a5380a1101a2e8c30e8f530e66284c3c3871324762eaa406c5fd11522184a5380a1114e25741eb8a6d0286187c90f94870e66284c3c3871324762e6a3d4c59511a11e3e5a985cf16b919d630f880c871b0f6c2fd88b310e616fc294838c89b31edc9f9438d876e186c2028f5314c2229c4ae868524d21ff43d1878e826b1e6c8c5411d8bfa306a00bc017076e17ec31c811d16b62a345a3876910060f5c1c68ed9115222bc28e8a150a563edc46c8b9717161f2c4c28ba8823b18e4402811d166a29e45a48769071a25cc30f85fb0cea36d432187cb167a170428e8b41167617b435f8ace823b04d453d811d0c721da41c6836f100a2a3c2fd8db50f96525454386f70f361f943d09268826b0f5c2fd8803114e22a4457895d1f6e23642038b5314c21c4c40283f1076e17ec31c836f0ed20e3430d87cb1db21474295852909b21ff4a61873b0f421dbc09a8e9489b32eac5c689851731005e00b8a8d168e200c457832791b217ec2038ba0802f201400b8b3714fa2dbc2e78b64802f201400b832707aa0edc74f432794f217ec2038b3e8647187c1ea83b70bf643949e98931196a1a1445388af0e06257446c94c3080e1dcc3d4892e802f0f5400b889506be0d8c55084d9157a1e1c191832689b328743d59268864f2c0c40186f9114e1f944ae84d886470d7c1ea83b711f609c4453895d29861e8419383230fca) (ReplayFast.packedGroup 6 0x39fc9ad858f14a92abe17890be899f49ec2674aa995962c3c7f68b028423084453a4a99873e2a6432244e18c2a11a40c381b3027e1382550c36d27f9224e80b889305992a762fd8903108f190c4848861108d2a665718a4b92122184698468d85b61a32524d27b03cd29162bc9296945b2a6446b8a9c8dd708ac375826a86ef4d8c517929680d30ddc1e280691365277e13992a2936f13044c149b381fe0fd40ca826d04d60af4104850091270b247f28fe30d8e0e1a2d2c0fd07ea065413b83cb1386032c96085a491133a342a745f58af617d236ec27707961b723f6cb930fda2b7a269c12d008a13ea1fdc27d1ae50c462ab901c823b0fd44db927b047a0a544c140e981d2204c08e41698cc6197c3e7411d802e039418880e9101204740b481d7078a2bfc5db83fb15c505a630d81d70bf6134c57f816915c617043968573132217547d88871a3ba2db2396cb8d0c4e2d82269c2010b7e05a457f411d90120de457f811d07d20b6c269885f120e1f2c5d489df0bda050c9c38ae2823b2bfc30d811d1f6217ec483839f0c851ace5438c8b17351a5e48389091f62482c43081b924362714572817102de053a269cfb12416222454742ab954e2e5a100c89315f105a61f1829702e62db208ed1dd0f2229f2074c72d023a0c4407280170c7205a451680e9033317b40f140e98622039439681691366005c08e8a2d01d2170443883b70bf6186c31c82010e3e0aac5b78a7d16c22b4c72f81990dee15cca2594a71086134c4c842ab87960edc31391dd02e62b9443586971191080607283110e5a05a400b811d145a26cc2fd82ab0d66189c4c98b2104022b4a359c5fb138a2ccc1008ae4855717ec31c86b3132215441558b28945b201407485bf04f2284e03c8b9a82d3039439683d7023a0c4430d80170c7226cc5808a1315f222cc2e08af30dee210c28e816915d21c7c56486bf0b7a2bd20b4c3b70bf623ec15588a902d22bd2509c5bf116526ce402811c8e5b039400b8af107c6265c08e83110c36164431c85fb0e5a16fc2e088b516e21bdc4028b7f0c4e2d7c28285ed0f422b543fd90c921fe0f0c9cc81308e5b0f8c2fd872c92af2d7c3138b7e87db0f344d9411d8622186c072801712ae2df41eb8a1315fe2b8c08783ed151a16fc2e08ba9171615cc08e4a1396fa18e438f8a13077e2ea2509c3d70c3617ec57c83b718e9266e57891dd16bd255e18880e5002e467457f863916fa0efc5d486b3253e02845988957172d26465b186271731224e5b38627175516d60658c2486230c4440985b48fdb0cc459645b5975e0c442da87ed102603940eb8809112617ec00889910aae1844571883d0dca25824c8c62115c62e6c33d883c912701e45db483d8f9a2e8a3f6c31101ca204c40485fb0fda242c54747ed873e20e22dac311002e204c57f451b8dc206c2100c3b50c420f5c47d84eb1152284c7d8886104023e8a188c51b01ca005c1888afb0bf215445ce43118a360c445c94567878618844ff82970c82402409843ed93220d7c1f6451b80220c46072883d062232ec5bc4383878616d2188c8eb0fda0c446d8899b107a131c0728805070620745cd43838a36042c2fd838307c618840c885c3076e20745948ba311f652f4a4388a7115e298429785671f62233c38b88df03760244449451b90e2146a188cdb1062228721c1c621070619040778911106e23ec4598c4a93371fb4072883d100a20924c3c093004d20f63f680e5002e20f45f98803114e25745fe921f100a300a41ec0170c7220f46d881e2907b1fb400b883d01c923ae00b919c907b46745788cf10622201457488fb114e3ec44ae8aaf14590c4606483cd0cee14fc3959225257204d4153827b25161bdc18889dd0fc91fb600b80e516fa23ac57f478f8d261f92396c9ff01de2dd21fdc7ed130d0fb61e5872d138d0efe1db85fb0b7e430a1b1c0b1133508060dd813180ba04c40d0416d8c423ec44ae92131f4606ec931911f0c9e05b4286820080270efca7480a5034200cc00940e5966a2ae400b863901ca078a100c0330835039600b8aeb16722d1c522880516921e3c59c8a4515d60f6431c86b306c6039437b820106de1f0c3f287871579080659c8a450c721acc1b180e5100a2d2457583d90bf62cfca8a8a79107a0f3433b80c90a721bdc30a83b703260fec59b931508b22894389878713ce13fc21b84bf07da27741004a45876e17ec8618aea8f1f00445a183630c4e17b459b46b38d660792074c5fb1489005e00b80e9168d005e40980e9002e2ce2074c78f03a203a400b8b4c8f1f03a400b878f10122d3251dd28316a52836350902d04d5115622a8f92940b099461d945e8f1f03a43c78a7a93d3406c74692a2928b15e485f46ef8dde4ba2495c12b20cd228e10594748f2f34c44f180a119b103a607488090f2d211e6468b968f2f005c074880516f9164e483890912ba3edc46b8847192103a600b80e90b2607443cb488d958a2e3a3e6d21f17411e5e0e58ad48b2703a400b85928c7f06fc8c845938b262dfc53f85cf16e9164e0e682b790262b8a074c2b70c3a03a42fe801703a22dfc3a1921f12c225944b3900711b21e5c0088b7316f2147c25d863f119a164c28b4797802e03a415b85ef03a22dfc29f83c30bfa487c4b08fb712ce236430e8a3b0a462dc44c2867b16ed)))) (q (q (ReplayFast.packedGroup 6 0xb043b745dd8bba3d2a276c53909da411c3734739879a06cc979815104790b7e17480e90a021bd408e8cb924f601a439c82df0eda1bfc37a8e1b227212da3b6c53901ae1db216fc2e901d201a428086f50e7249ec634857b023a32e430d880507ea18e42fd88ef0c820b7c3cfca2d120d1ce693d8c690af60fd455c42df8e72383460483a105be0b3c0f8934125b51ce63b282cf25e60e8460447318bb248e237fc0d7299d1406034881328e10b061fa819501fe0b0428046f585b60fd40ca83cd15821ec414546c380863c4235ed41729622a9234fc641120e24244ae88610ff22f92349c26b04ca04ac092808129351a1e07e83f5274a05f44c1867386aa0fea03dc07b0d3d192e0b492d307420b7c9a082ce8bff0b3416486bd070d15ee1e680ff05e225122b5c3a107260dda232c3a1072649721bbc69325a505de06f867282031e643c987d113bd01a60ca82e901d218e403480fd039607442d281010ed20dbc13488190c6a17fc2b587bd149e05ec114874d18320d541458ef31ae60ebc1768177025a1a9c8fa41778bf6147429d87e50dfe05dc0a1887d0c86242443081a115c504061bb82e901d201a407e864b182216940e583f50bea15ec39893d10d0e197c34d86c326b60e841c992e306364e0c8f180df21ea0104096853b22d6119408086e7a99a2c32232d23529e50dde17480e90c9647ec03480fd1822072c1bb86e70fba1ba437a8465006a4e140c346e786f603f460886c303fa4a8c13987930fc91b0e1bd933b235e010406f437785d203a403480fd0c9630442d281cb07ea4d6c1c9837707421f8c3ee8445a4ba4a5a1bbc2e901d20fd403480fd0c9630449ad839303961694222936313d24ad434680df0d860ddc3ef808906363b4c37341db83b63aea373c4cf17151b0e29d84b7024a4d6c5e386a7072652049a64445a3f630441fa93850ebe05f43a7827310a21e7c22294e68d431a84341c5231741193e34186410bfa2f42325c63900d2191e0e888188bd7035c5c345e7809e0c6a2d5d36301be086418d44e9916a13865d88adf0bfa193a267d4cd0b822e92010cb8717062e140108b8c88cb1f5c37483a700690dae56b8b7113de2e320edcf411eaa4e4c7ab406985d203a431c806903b620242ff81e7037e49ec67741db83b60dbc3b482db032a08ec1fa81e7078a1ec4145864d062a497406f8161000a4f44618864b1542007444987d726de3b4c06a84b524e90b5e59088d71665098e1b58b7e80d30ba4074863900d21f9c40481e7023a0b5c34688ad04c50b5e93d83cd0fce0fd407f82f1099e15e469782c12545098e17480e90c7201a440481e7023a32e493d82950d1a27a41cf8b7d05ae098c2a482fd81ae3d2a16bc2e901d20fd41e681950fce0eb40418aaf06be1f8c9c182bf163248d41c08ed3115e12d412288d90f962e12131c11d182227a41e681950fce185431a86fd030e11a4270813f0366442c25740d78b7e17045c2406980d218e406b81b7073e15247a54247841247d2034c63900d2076e0e6881881e703fc2ef833d06f60862034c0d70c360ba4074863903ce0f141bc81b7138e2a6448480a103b60b74123823d073e03cc37e807f00d103ce0df863903ce0de458c8f4b01e60be425187d1084503cea6780f30dce08d2123c3a103ce19bc2c883f507f628bc16781c91fc63fac2eb85e328a615e20edce5715c506de2df8ba881af0ba40748639143a32e408e81e706f206dc0df839f03b6152406b82470fa21f5c39c806904a24982123c37904c64cbc39c40d78c72079c58c808b01ae08d4361865f0cd2091c39890b71da649d20edc1bf01fe18e408e81e706f20f141fa819503b61efc3e887d705ae01a403f85790f6216aa16bcb19046a0be470d41dba70a18cc1fa92dd0b6e16e469687b90bd6119411e8387006a10e40ed86fd00fe26ca0edcb1922724b347f593270c8e4de482a8e1a836f18e417480e9197204740f383790c6628741fa8195274a076c2748001036e1f445f9863905d203a450e8cb903b60fd49d284e9023a079c0ca8633000206dc3eb8a9f05ad06de1bc938505fa1f9437486f5070e0b2403b81b7205a0c642d98bc321ea4c9a274c63905d203a450e8cb903b60fd49d2817d023a079c1bc8633032a1bf42748cb9073e18e417480e9143a076c37e83f5023a079c2fd8379078a4e1496e87e5114a01fc4c1928f0e7624145db41db87ea4e940be811d03ce0de41e28b950bce1f440ed42d785d203a408e863903ce17ec1bc83f512a608248ea898307f6152416b80a10c8a28344848ad712962c9217ec379078a4e143cc87dd0bea1ce4115879f070e03d48e082fd22d6254c2d980852226011499345e7a6b621445ca83a10bea4b1c93a85e717860c4a5f9c085008647d25cad35b10a20e8492e45aba7562772274c7d10b6216ac274807f1306058413e9349063113a64a984b5096e001427491d2914b0fd40ca89530dd60014451d03f01e9076e3dc92dd270a0fd49ad8851074209fc1c3843918fa347c0ed479d86560722158c3f5032a09dc45283cb0562270a12eccc1079a228c16482cf0e8e03c43ce825c887f10fc16d8aaf879a2aba582c04323d92b169c38ad890a321449ad47b38f662b146814acb84fe0b3a562c5250f651db63b68083299d28b64ae8a2c91470e8445183869573) (q (ReplayFast.packedGroup 6 0x2fe05f807f0fc612da05fd28907260e848ed85e6816f00341b78379007a004417480e907ea18e42a387df017e4d6c0088cb90c3601ac13b827d01b238345618a7f14ee359405b40bf87ea4d8c9ad81c907420e4c2eb81e702ae50ec18d400d807a01ac0088639001a152c034c2fd1971010e008808b1972035c2ee8f8715062a1c2148a80801b00f4035801105d203a431c804301fe151c43e800d010615e403485df2136153402480ab1cc901a6a709288801b00f402186390a8e01ac0068cff1cfe1c4477d873513d62cc2006c03d0c72151c008800d00d24a2203fd045203101a68ed8948801b00f400882e901d2010c43e863900d61e4c2fd864312123edc03482ab001a4e3c0f3406984fe0af468f89ac808701a4041803d00220ba407483f50e22010c0208a5510fa4d6c03f91a680d300f4035801105d203a41fa863900d2151c05f81770592405c0c586f308a212c20c5c6390a8e01ac25991db01c62c620bbc27704fa15ac97180d923b638342598a75202e386a05fc7990f26538405f82c9202e12c205fc27704fa09fc10c80d91a3e38340718a7480d300f431c854700d24d4c7068a8c80d300f4008863905d203a443e854700d60fd40ca85fb1972190c483895d00d208ec16d828b0f6201fe1e68a9c80d31e4c1fa936326b630441d0839304ee09fc44982d7258e17d468f84b313d6476c77d403d85d203a4034880500fe03f429f803d07561be41bd8cc100f61a1c04280bf023a1f940b4844f02ee29443ae94fe82ef03f49718251059a1d74349411d8f321e4c1c381f114a102fe17480e900fe00f41bd80690df201ec34380fd010a33042338001039617ec29f880507ea06548d7826d025a113c08e80a1017215d43f285790f4202fc52883ad0e760ebc2f58b870c36193c483890912ba21843fc81a317ad02fe01e837b05d203a4034807f0df201ec29f80fd025a09ac3438085235e3304233844f0aea02840e582bf0ede1c4c9908ad6810b0dec37c853f010209ac95084b6807b01fc03482e901d203f41fa80bf007a02141b787df26b60e841c986c30111021604480c500860104495831914aa1c9c3c98076807b02fc034807f039617ec29f82e901d203f46348813100a0fd40ca86390dee01f4343808506be0dbc3ef935b10a20e841c983a902ee0b343b790170e2651dc257831b09e6138c0a194b90be6186401e88b509c243941ed8278807b1904483895d0c9200f45ce8b6511ae2e8a0bbc2e901d21f7c3a486ef070e1f641d3408585d203a403f80bf00fa1a1c03486f7039614fc07e8c6907ea05dc04287e514a24d6c3e087470dde07aa0bbc2e901d201a403f80bf00fa1a1c37b81cb0a7e03f463483f50f0e1e643c9821903e22944584876f072629543898a450286072430c817705be16fc4318adc82ef218c56f40bf82ee1f8c17480e900d201fc29f81770fbe0dbc07e812d018a1a1c0c59047039631a43ec80bf14a21dbc1d083930e4e490c2d5857503b62e1a05fc2e901d201a43a4873b02ee0d7c03f853f01fa04b406286870316411c0e58813100a0fd43ae87d9033e478c0e48619017e076e06b8422834b11fc7cb40bf8c722e1c05f88b517620edc65a40bfa32e148c05f8cad13de2f7a0cfc2e901d201a403f853f02ee1f7c1af80fd025a0314343818b208e02840e585fb18d2204c40283f505920e841c981a51da60c6c0a180df039218640ed80d71c3219045868909232e2184291819f1779076e31c8b8709d238648cb8523186506962ba832b0392037c5c380d703b505de17480e900d201fc0c5853f01fa04b406281cb18d20fd4104808514a20694376875b089e05dc3ce41a585d203a4034807f07ea31a407e853f039608240428a510e760b2431c812d018a1a1c0c58001014217ec40988050fca1d743d0902b039218641958ed30632050c0b0896d075e111437f88ef0c82241c484895d10c2267c0d28bc4888b1a7c35e8b9d0a462e1a104c2e901d201fc034853f01fa04b406286870316411c05081cb0f321e4c7e081f10fba15d43b7871304121bfc5864209a6422f4a0c5c53f01fa04b406286870dee12e425b84f71d1a1dba05ed017096d02161d0839325c611149d88ed30f3901fe03482e901d202f437c807f0002140493d808524f60dec1fa8195235e09b4135822b041204763c9830d114501fe17480e900d202f41bd86f9102618e429c818b00fe140408e8cb904121e1c3cc879303e21dbc38984ed0c7222d42df845920061aca276c61b05bf17ec418906c841319b454b85de83170dec37c83f5032a46bc375826d000a08240c583cd13660a542bc85df0f2603d2160c639116a09e42df83b712262d9a05ec501079a0ba4074806918d202f437686e10fc61d843ee8bf725a502f617480e90a02047465c927b00d2204c402863905be0d7c3ef8083017a13b416088b504f216fc4218a870a4a2e6a160c2e901d21bd408e8c690c8a000482382c10bba2a048cb852315090b0693d83cd18d203cc16087270edd191625b84b922723b4ca4144ed85d203a408e8cb900d214e406b82e901d20474034851d0dea32e440988050c8a0e06483891112ba20dc1c08262817b0ba4074811d1972186c37a8069100a18e42fd88ef0c821e7c17480e924f6185408e83cd18d21ce405e84ed0bba03cc19e8727000a) (ReplayFast.packedGroup 6 0x4ad41fa879b01fa012444a8026845703f440682198ce6009a024c611088605745188465009216342ac8076816f0c443434021816e00440358cb90c36008405b806b0bf6004465c861b0c86244441b81cd16fa294c105c00d253e004465c861b0bf61e6c17480e907ea42ac85493530bbe1a34947897d008502de00682e901d202dc93d820b042318fc11e420b8c720ba4074800d016e46d42a4820b06f636c4000815b253e07341e686110f360654204863527061a34a16874d063617a49e88ed309f1082e93d8db1039a1e6c33690ab047a04763468818816f18e40f3800d0f360ba40748379112a02dc00683c505d203a41bc88950c7204741048cb90c362024308879b041608441d085e10bc6243c7f18feb285e02841cf85fb1532190c2e08585086a292c56b4211823a082c517891a841704743cd83f5032a106418b42098f360fd40ca8633083a2154000823d136e383a08ec79b11fd02de1e283f5032a0b6c326831524ba214a024c44302ba4d4c84e403d80222eba010c5fb108d003617480e9001a01241588805007a0084528873b0e92047405b85fb06f608243d0818b0396076c04342098df21f9205bc2e901d20fd40248021001a294401e80fd0e760ac440281cb17b2021c9ad81db0ec2062c1b780b703ff1e84618418b802221f40c580f483b71f2c5c88add06622caa0c5c907121225747db899f111a147c5cc40f58c86241c4ae899f0087010c59940b785d203a4006802107ea01245288749023a03f4164902b0fc9008600681cb007a0ba4074800d00920ac405b837b01fa330408e92e3041609fc1fa83a107261cdc1d4819501ea0c5c0a191db0df201ec13e801110fa2014043947b02c20e9c80c87a1031604b428e85410042035ca66418b8bf6020409580d70c82107c4848861158902de00681cb007a0ba40748011001a012415885fb10fa204c4028087016e0d7c1b782c1070219020abc27f0e6e1f6496f81f10b0e0e1a080c643120e24244ae886105ae067c55440b7807a003402482e901d209fc00882b1010e02dc1c983a1100a03f41fa856b08ca4b8c94b92d32762476c32f901901e60d4c61882bf0f421dbc28e85410256133c01040f380220ba407483f5017f192c3f240b785d203a415880fd0f321e4c08e80bf0e6e07c437093c2810f00443f6404985d203a4006803d009200442e9866f081101a6460812c8093003401e8023802221f40e58a9c801b0ba407483f5032a0034011804904ee321c39181fe809300f400882e901d2008c4098cb90c3600341d588050f6617ec321890712ba098c16b84db0087334c5cc4023807a00341bd801105d203a431c85470046010c13b82031fa23eac8898f2b0dfa099411592b08087008c01e801110fa18e4035800d06f60ba407480690092091c0218809010e03fc2ef81e6810f0fd41648d811822094423483188093003417480e90f0e17ec321890712ba01241bd8d810452021c22e87d3187501a6011803d002221f431c806b001a0dec17480e907420e4c13e8069048e4b8c18b820b01e602dc40482f103cd03ce0798a8d16622e849418ae2816f0ba4074827f007a00341bd806b002221f403492e30046094412f82cd0ea21b143f2406985d203a413f8787051617ec321890712ba0126080803d002232e40ab82d6804700f4008800d00d618e42a380230dfa01a2011c2e901d200341bd8023007a004480c86390a8e09b48ed86a109662e2a021c03d002218e443e8819007a01ac00881cd197201240db80ab1531008e11586e904d5003601182e901d20034402803d0f6602dc1b7933d008502de00680b705f2008e01e82e901d2003440988050c72008c1b787b3008601fe58981e6808700441748813197208442fd819f01b1008e01e801105d203a40068813197220141fa804301fe1ecc05b81db0046062c03f821104121bdc17e4211985a2c0c58d84db1615082607194b70dfd062e2b5818a80470ba407481db01fe201431c854500461bdc0c541db81fe0f2c58994af127a311c2a64023a1520ba43d98011102632e430d88050c721dac2fd80d9065e05dc011819f8c36190c4888837120e25741318d9d09b62dba0c5c2bd08ca386c2ef8210816f00f400882e901d2204c65c861b100a06543c385fb0c86241c484895d1f6e055c06c823b016d055e0088cb90c3617ec32189091f6e53aa06cca7716460e345994043807a1ecc01e800d02ae036400882e901d232e430d83f503160b3c16487610eba405c02191db01c63eac0bb8b02808712cc021418b88ca062a0abc01119721ecc05f40d9807a004417480e9001a32e41fa851d017e055c06c818b807a004417480e9102632e430d880507ea065431c83a107260ea413b827d03ce10fc2fd8643120e2424488895d110e20dc16b826307661014147871d08a505de6698b0e82af004417480e91972147405f83f508ca03663b282ce817f186c17480e9102620141fa87870f321e4c2fd81f10c860b3c483890904fe25747db828b016f2894131400d807a004431c806b197200342a582fc801b00f4008800d05d203a41fa8639016e151c0418e7f008202fc78f807f0fc618f205fc7df001902de01e8011001a0de417480e907ea065431c80b701fe151c3ef80bf01b20c0419e81e681b318e4008806b0a8e0af494491db0a21))) (q (ReplayFast.packedGroup 6 0x17b404380f30b820034104819106de0b6c17480e907de17ec00894e30aca0f9c905869710be253c3218a430fe637dc37b85050f42432472c90ff02e2165c0b7896112ce233c01284c9029e2b62079c00d01ea054401082010bda08242fd82e910261594079817684132bd45748331159108060a8881301ea0044006820104121704115811d02021cb411d8b3316de21a492c423b82a21bdc42186270a3e2d92115c0db16024dec577420980222bec5c98bb104562de2100c0f50bf6004400694e301e619045808bb10eea2dba010c151100a00820edc01110fa2e4c5968a071739008607a815100220034409802104122c02010c15105d203a440980f500220034a7185fb0c7203cc45a818b03b6064c1e6820107de0b6c1b788ab0f62482c1458907129e492401083770c86116415087e50a3a53546218df6840300440c5811d040208ae596829116d1076e006815101ea00442fd80f303160ba407488130c7222d411583ef05b60dbc9058087120e076a115c011031604741008adf165a0d8c5b440f382a20ba4074881301ea004400694e30c82241c484895d1f6e036c1f382971cb205ac3d08c310202188c079421995f617045794213870e4702108c7010e65082e13c8bb0840316fc100418b95f216fc57d40f582a20ba40748639001a03d4409818b03c903d607a815084132eac5bf83bf1761067e0c88641120e3ec448483e710da364c4f99245004a1c0c35887a30b4223a48d48513012212f20c5c0bd05e20fb20bbc5fb16fe271457283d90acd03d640980f482bb00340f1415b8d623edc7e187731f6e0f0c4f18fc3004a227c342870305b10546006815102b600f45cb8aff16fa2cc45538331077e253c5718ba91f6217b4438415b82a200340ad8b9715fe2cc431081d700d6334a0adc151172e05565718331166105460aa8639001a05741f6815102b649ec17480e90bf62df40bb8a8d017a009a0bbd515174105760aa81d702b6188417480e9055e202454689bd16622edc1cf891480930f9c024415b801a2bfa0aac00d0c72078c00682e901d220242fd8aff16622b8c5db86210782280c5b68627175e05543cd8611278a1c045c5890902af1a0c3214155976e2bfc3108ae307d62ea41c1867b13e6498c5d0850d199e190a08ec01113222e4a080c95716f103d6006919c81e72d8c92c8b2081b72acc57a40d987b20f7c5af40bf80222e4c3038ade817b09f407d84c10172027a05bc53b1dd101fe1aa84fc80930f7c5b740238bc6175c06284d280430b6c63f80050629003601082e901d2003401180110c7201242e982b10cde2062024c66f032a09dc3cd83f50c72012407f807f0602079c744833c80ff03fc0f38e890bbd0126337819504ee0fd431c82c9059e1b24024837b0cd6478c03f8c1120650126008866f0c72079c589811d2155008e17480e9004219bc0068639237616940f3402180920dec1b7800d0042008c2fd801105d203a440988050f360fd405b80fd0396021c30d935b0202147405e9191039217840ab885102ba084c78f40bd84fa072c07e837b06de1e6c1fa936303860374498812d0ab605543338be902ad0126006802100460ba407488130f36012407e90a9253e51c2024c00d0042008c2fd801105d203a4402879b07ea03640e580870c3602f4134880d009230c461481c920321e842f180bf004e09f4584809f0e7607c406d8125031603d437684b70c82250c2e08b80817f28c42328a16809302f417480e90042003440680d90f360fd4024802704fa2c2416483510ec23a82024ca3108ca0b241678351009102f60118021001a036400882e901d220143cd83f501e60c7437c80bf039217842eb85db0b0a05a42268541010202f4a0040bf85d203a401080f3198200343cd831d004603640e580870c3617ec008880507ea4ad451780bf01ba0b24167873b0e8e061c0aa83192676094401a812d27e214743d080f481e7008c010800d05d203a4402879b07ea4d6c1c9856b01e503660068021102618e416080211026008c0088cb90c3617ec40286390f66079c02186430416164a05bc0111972186c2fd87b301b2067c0bb4049a8e607c2011c02105d203a4006879b07ea008c1b7837b009203f405b824702b64644428415b832a0fd43cd837b06de03f405b82470a7e097c9ad84691e3d021630894fd2a0608ec27c4049801a0ba4074802110261e6c31c80491492215411e404985d203a40108813001a1e6c011836f06f60fd49ad947102b64bdc78f402380420ba4074800d0f36008c18e8209009203f404280010422464410c421181fa0eac3cd83f5145e02fc16481870ab6055429f81950632094409681c3285902fe3cd839308d20c5a024c2e901d200343cd8023063a084401182e901d20084409800d07ea065431c81e7079a42ac12e83a12581008e17480e9001a18e4010802307ea1e6c07e80490456201405b935b072615ac05f40239026008c160c5ed03cd08ee2ac81b080470fd40f3927b121a15ec9ad40218476008c010428fa766242211dc00d00420ba407480fd051e304405b823b06de1e6c42a8186851f17bc010425f8c220bdc182801f1da6196c2c642478c22110c0ae93631f521632014c61f0051067e321890712ba067c16b423b85d203a40068021016e03f43cd83f50c72012411586471822) (q (ReplayFast.packedGroup 6 0x102406d8033076200f413481db154e0b644a742698c4e2db20edc3b10066507c44888a7255204061b28b18814f102406d800d006600440808b570c4e0edc5a580a70676315458f41018812036c13481db006600440808adf18de1ae45b4871308a9040615780330c42004408083010ba909a613480da8677091c908835f060909a61d882af006609a428f82c193522702053c40901b600cc05386b90e260b04a25430191222da216cc627048e0c140878cf684d3189c2fc83e70c42064432194c5120e3ec41238fa3060a16841af91a9242212ec5b240db806609a419d803301b61dfa105cb2305b2021a06dc03301b600cc180801106a601e45ce803306020d4c03c800d16a61024019830106a60cac00683b12a32430c28e8527048e229c4a792a908b20d7c22b8b2516061bdc040820a88af102405380c7079e14744a187f30fe21bdc3898787085308fc3f24353881200cc0088b430c4206442678b3f0c86531425d890711a23ec42d08fa284d32e645a4826917450cee494803281b724ec59e40a7a33e00ce0538aff102600ca053c1d10067029c57f80a70852029c19d8aeb001a2bb4578801115f62bd4019817315de31bc57480db12b60d4c41b8af307163184573433b814e2bfc053833b08532014580433b814e2bd443b8af0814f072c019408d86222dda019c63903c600340198b5b16fa17ec0088ae310fa104452b864280870ec450c40338bf600342338033169a2b445a8804306622c7a021c00d138616245a9873b16ba147ca58403381fa0234019874b074630442a784b102d6087c1998b2115a60cc45b14033811a0ef425880110fda186c2fd80a70066063c021833b17322e3c59383db0a0e13aca04845d0ff623442ca89c68087010c4fb8642867710a428f8ba3165205cc1ed8b65194e0eac58840a78bf62b3457284c909b5023600889c30b1221f439d83bd00662dcc4cb844515aa2dfc5ba851f143e12ec2ea8909119a236c4308fb70aa6029a019c5fb09d200cc046851f18462e62046cc23174500ce008887d0c8652c4483890917322ec44e28ba311b621847db84bb0676068c0d087f31f86145c0468033028a1c5438c878908ad13a62fd8ae5099252c2233c467097912c65b98b2306622b52233c8050bf6004443e819f0c86132426784b117322dcc4dd8467171d12c650f8b750a3216f20cfc907121224444ae883709c2067c5bf84b115c9067e1de921f15b6067c5ba44e1922220dc48483bd16722b3c0cf8b4889a718d4527442980222e7428f8428899f2aec59e44c995b2147c56d44bd81d2005c57644b187ae1172233d409243d119639d8c2288bb0eec48488b11221106e20d851301da03ac468882d0b421ddc2aa431786be0c5a22cc3b124a511561db8ce488a71cac556841f019645e2224ccc5212d097e2e0825e8607187418143538c360d4a0aec7ab02b911160088b78833b18440ce443f87de49b2035c06b011d10a60088b92884700fc49541358a7e04d220fc3b9193d107633189c888331ecc04744119206023a180c3d90601030e06186dc881317ec04740e985d203a21f6c62d122908fe7eb823e87bb0f6c4bc43c5858e10421c0c91d02c50de628e8643121221847db87970dc90dde29182f686c70eec2fb814b051f188414786408017052c00543538a4e170476e433d8c4220e448a4337a27248d2182c61f06090cbe2928bf886570ecc47d90c3048e229a18ec7050e8a2214499431587b20ecc9dd9519052e229a188c5a30f950c3e3c69486860b0f6c40043038a462962180c3e707c631920f6c52903d908ee4b0886b121208ec32042fd8606287a17cc3d503150bde1f385fd031e21e432182f3120e2424289881b0dc90bc642f8861052e536a16fc5fd09b50b6638e82c1929e091c01742ad8e022422150c3e518010a5e7d8895d135d0a462e0815084d317e42a84267935e190a12fc52308a909761f180ef0a460bca123cfb112ba08ee2cf924482030ed44f28101114d08ae1b286b683170ed416a818a815b0d84056400f87b218847d181bb00ba14bc46f884910b2003a105cb071ff108263e882672545080616a8361066d07b61ee8642833f4e7445f418b86c232c20bbc3b7152905ce46b886513c9002e2df800a82e317045bc416fa2aa01b425a416d898a4c020aecce111ad0546017871b033d053e29186428263253c4ac8fb1106a06e47d88191037607bc098410f8766430a080c6210bfa0704321810f07b205b40f6832c81e739649228a0b0f422ad2073c57d0809036629280e705e502b60b988c8809718845514021861e0ab2006c02105d203a407a800d0c72012c4ea81e307de09dc0c98c36809703d401083cb05d203a413b800d0c7203cc0259225089200442fd94e302ba1c7c35c8713015a036408090e5076e1fcc4a789591f62257446c8fa30c82464c72c820a815b004457d8af10316053a025c02105d203a407a83cb04ee00340b780ad002217ec481887d0c86241c4848fb102a2031c63d804b1fa219a43a68bf682a300440a8887115fd05be31c80f31031057631c80f302b905467ef8ade829f2c042908aee81eb003431c81e501e70084174866f01d102b63f383f72612032c05e86dd004d00860a888050041021e47e8b728043008407a82010bda021c0568b98810f054407a80210402) (ReplayFast.packedGroup 6 0x17ec1d886390c362cc448b8b9702ee2d1c104839f1db2190c1ea890916da3edc3de84d322e21fcc139871308820daa0bbcb31122e2e5c30d85fb10060f5c0bb88a91db217047db851d080d07f65468ba9212e0c9c4ac4119900a0ecc50e861b10f60e041d886390bf60464069839f0c8624244888fb7106e1fc43f989190f0e1c4ca178219097e110421a84dd03fa4a8c8fb8b3f0ea62cec363825e823328742fd861b076201ac3218911106e279448c8b4716da04641c58b188767201450e832f86222ea20c6c529065d00663dd863103261f9c2ab8e0f0b6612fc2608019031a1b1c95b8676873714ec6364381900a20245be436b841208640d3870b22d217a42a4947c865709dc4b68380816f02dc260832a86a72c8c9428ad4865706345044301939e31ac62242fd901251c2169c80923390ace13b83c71ff60e5446e40f581ea29ea148c22d0f820d620a3c5390b9a033c0a3425ba4ee4f74627422b90c2337a10cd503285d082e2948bfa840f13dc6b941db82962e6a0c5d03f0549056e29f80c9028f10d47748a63230904ce099800d014a2d6a099c1cb02660474052803d028e0c445718ba9031e056c59881db16da21d40c541db8412184407e8c11017a04f41768b1908860e2c45488611f6e4e1c3cb942882b7082407e8c1102d602f41fc80cb203e09dc3a782c9043e0ccc5b687bd05da45c4221827319560f4c12d41478bf6029430d803d17422b8c5a3941100862ea429180da823b072c08e8133814a07445be411d814a2b8c18880a5007a2edc5d483db08ba291c06dc5731715029e5718bb707b650243e68b46814b204c052800d014e20145ae40a7801a02945a6803d0a7e186c26380a701b62ee458f83b303962bb43138b4b0bf60a4419d83bf169e253c4c28b5481b7003425e80e500f22d4a053c00d014a2d341ed803d15a217f41da80a701b62bb43138b4b02aa0cec2758b1e81b70294006803d169a0f6c56880a7076a063c30d8069163e13ac4ae92550ffa235c39d8a5104de227ca4e8a6d0266056c45440a791d6029640280a5001a00f429f861b098e036c5bf8af10c4e17ec1de831116be2ddc053811d16460a440a88b71048e253c4c240a781b60c445bb80a515e22dfc3138b5f077a17ec30d803d098e2b540a3815516460a440534155a83e114a0a3c0db014a03c63bf8af081b70294006861b007a0ec406d80f1177205545808b33015a2dbc0a3841f163607ec11583650fb24634464415586220ec401e8591098e05cc0aa81db02a2091c4bf41518bf6186c0a841db82e617ec01e8bb907620034590814706762c0c453893682ab00f45dc80c9001a2be45778ae9028e107c573822b11661f7c3ff8218828f2ee437c822906ea09945028ff713cd03c60788b01169220745d1411d819214fc39583b922da4b441e786f906ea160c21440f18622164408e80f114262d02078c1730bf60ec401e853f01e2051c72f90c3065626142e08b24828f26344e040f1807a0324006853f0e562ab41dc916d25a20f3ca1f85b5040e346437c8583074209ec68a83dd047e121407885c127c22d8208ecaeb15f204745748a2115ed0476006803d0a7e0ee42da86f904320f7206dc63903c60296402803d014a01a40e5853f0c3617ec1de80db15aa2c8c5bf8b7506222ddc08e85c1014d0476006803d0c8200bc484871310c23edc9ce94e9181a26141b580a10a461a3a06dc03d0bf614fc30d80db023a0c445d581f714ae190208ec18f007a01a430d83db028e170408e85bf170a2cac5cd86f709d6308ca0488430a0e1ea4a61411d8c3600f40a385c107b6063c034811d05be13ac61194090ae6530c5c185950a0e23420a3c3db08ba190208ec03d08ba291c2b98b2481b700f42fd800d0a7e186c57283db02e62b4c1d588b90806200406d88a880d303f41fa853f138609dc0658aad08a6286c3a480690591029640281cb007a029456a831116ee067c52380a78ae62dc2052c1cb014e00f429f861b076204740aa80a506220e6c0fb8baa814b063c1eb83b10c3600f4263810b03b623ec510839b05be229c45481470b82257405241db98461d0c594415587ae17ec30d8acd11f622a477580db9f6e036a08ec03d159e13843e58a47168215cc59d40a7801a00f429f859107721be42fd83bd1a2a1cec0538b3916fe0f9443685c1291216d45b840a78bf600f429f861b014e0f5c08e8ae5062211745d581f70c8104762fd803d0a7e21b44fc89611f6e308c06dc6750079029e5a48c23159d029629794c30ffa029447085950e7e2284466403d806620240534033814e00cc409803c8067036c5db80a7023a036c0eb80a700662e5c0aa93eb15c5047606d800d16b6036c5db80a701b62d1c08e81d715c504760198627014e0eec5cb83e30c4206445b685d507d20dcc7d8895d05a606ec159926281b7204c053c0a701b62df2053c0a7023a00343e3411d881200cc1d880db0822546206dc805014f036c0538b7f176e00cc5cc811d10962cca08ec0330c4200445d8800d16ba0ec40568b6f173231bc57282fd1745029e0538b7d001a029c5a6844516e600cc1de820b014e00cc222862716be2dcc06d8621112231bc2ea8ad4814f036c00680330c42004420480a716a22e4c08e83b10676229c48392a90c820d942e08542814f00340538b5b014e))))) (q (q (q (ReplayFast.packedGroup 6 0x236006808d1699039600b80e51b69043e1f38b2b021e091c2754151802e1f2c072c2d9120d02b6014800d007a075c00c8b5d16fe02b45d881cb16022e8c072878d175602dc5c68523104d0396014801903ae2dfc0e58b0107b22af2056c0190052029e0528bb68053010c01440338a464012014c019151e29fc0148a8900222a345428033028e2a042918872806717ec00c8a8f01ea0c3c543402980322a3c53f83db0c3e03d400b859102e600a453e8a87006629dc54680a714e60eac53a836510fe4394a4a871d028e2a0a053ca7f0bf60064547803314ee2a340148a870b2203d41d8823b1f6e4964541825d02a100ce53f8019151e03d40b98a7d002e00cc53980bb151900ce00c8a8f01ea05cc53e85fb0762005ca0f8a7506ca0cec45388be8053006454780f502e629f41ed83b1002e17dc2df83050c1621b41af83650f421cec3bc8a74802f00a40728017003202b45a48b3f1686187c0088033039a2b3c2fe94111682184426f8211167500ce05680291686004400c8b49167e2ce40c68acf00662c7416f85231676029c26f8b40814f00a40c68acf01ca504400b4033805202b45a180110066063459c80191692029c01480e5002e063456794111681063607281cb006502b6056881300522d1a056c0e5026600ce014801916922cfc53c8b390a4a21ca014c029006602b42e78813174102b601980e503a2010e4098a8c8067010c01483e50c3e039400b80330b9e2dd456d8ba10bfa222c42794cb14da2e3c594852b0286076c395834f170500ce021802901ca005c00c818d006607b40cd811d014e02b40c78c230e862e74594855725360d0c5b240ad95b6288456640a781ca005c00c811d0bf6187c0cf86430a3a029c174819501961cac1dc9247200222ec25f86f90ede1cec3ac8c230d8a02b456f419b950a066c53841ed8bf600a430f80190086039400b818d033e190c28e80a700660ba40b181ed065e04d4065872b07721bec0408321051a06fc3b784b701f23a343dc9265072208fa0f6c04301ca005c01481ed14e2002c543419b8e86308a0c6c3e505d22dd453f8ad50e86487c01e85fd10f22584150851d10c22dc47a18cdf0286262c4c4403387ca187c00c8033150629c42de8a7e808703940e68029031a173c072801700862dd41d8820911523edc84b8b9b0bf61fc43f988730f0e1c4c28e852b23a22e0a021c029031a173c085861f01ca005c5ba8419171e17e4021418d831a03940e5819a865f0c9c90f8a2112c215dc5954327861e2e6a0cdc5fb0052039400b8a8d033607b4188832701a61cac5428a8725f20a845404327805229fc542881f150509760a3949483db28740cdca7714fe2884542418d839a03920adca1d146500a600c802916fe03a640981fc8053056c00c80e5002e03a45729411175618442fd83d708ba06345d880291a42190c28e81f6831b039400b83bd05d200642ab870111524a6c693840282b703a407280170233046400c803300222b945cc8a8f005207b208cc0190bfa17e45ee40e981ca005c1de80e9039617ec00c8a8f174618741eb8c9681d3066c0da80191ffd03960728aeb023203940c680e9007a09742fd815b15920cac26f832686572bec0528afe82b70634072811901d209742fd803d15fe056c193caf305422bda12ecaed15f2425c558894e82330864072c18d04ba039408c42d3852e51b2072c5fb0c4200f40728acf05a6184459f82f1168e4e1c0528143168628241bb8b3a81cb263407281d713822ce217ec29712dd0b4e2fe80e50c422d049ee82f1167d046608c825d831a0974169807901d200f400c8b5328222e6c308890b014a2e7438088a9293a204c41242d384ba063403c85fb01d200f400c8adb16a6075c30a83bd104a397c5d087f10fe6425c29f80a50f0e1c4c5cd8b9d1f72054c0ce425d831a03a40fe80a505a617ec01e801916ba2ec4a088bab09be2e3412e8ba285a706340fe80e90bf600f400c8ae516ba2e8c773825d10d62e347db815b1a4909ce00c8ae4816f032405b423b8c4208ea12fc3bd0c420644483890912ba091c0f78fb70ffa1fec01787f10f4e1e8c381878b125d021e4098086831b06344098cf0841b00642fe85f717c50636546818d04be0834575425f831a086600c8b0084130ec448c418d831a2d1a012c86107763d0c0128c84831b06340fe879110de259c2e78019107907f600c8bb6831b29e409e8079158d04f600c8a8e82332d2400cc805001a00645ad40ad9c1e12fc89386c7219d006640280ad0c6a06543f38119007a04cc00c941117522ebc3dd89d71c1e137c49c401980322b8a08cc01905f904060c684f081b700f406d8ba8815b0b4c00cc8050232072c08c803d015a040400c8bae820302b42fd8119007a185406483810fce040405e8aff175e18841ec86310f761d7c5d4874f212e253c4ac8fb111b206e4904864302d6038428e92790b7204b417f8bc708d5040657f8ba1175211245a340ad823200f4064838107620ba430d832f03fa08241cd8aff07b202b45c58b6d0b8204f4080887e84130fdc30a80c9079e273c7448a2304ee3f5c635923305920f1492741fd87022bfc5d0881d168d05de1e7832b139d0466402887b0c6a064c3f381fd0c26046465c87bb0022155c70789d7253226fc2d9411983fa21ec08c8381151a) (ReplayFast.packedGroup 6 0x2eac5d8836313622c02017c04d008602ac30f802f0bfa1904483890912ba218405b80e5017e32e401986110e0102fe00c88d705ae4a1c53e40b78c3e17f43208909122220dc483895d001e006405f939d13de0d4c1318a1c805f02ac30f804d001e17ec1de802f0c821c4c48488611f6e1fc43c380b7143a32e401985570c223ee4a7e8ff7009e057c00e80d5001e399c56640b7808602ac2fd861f0c82241c4ae800f016d02ee00789db117d02ae0268019010e00ec2fe80e5017632e400885570c221b944848d1d0c81010e026800f0c72021c06c85fd077603a430f8641121221847db8cdf1e8602840a180e5005e30347e180ab0e261e1c0219285164e42748b48ff7164a14ac40993e281d3013404380d90bfa039405d8cb90022155c308929b0dca41cc10c40e5802e28741e38a6b1a410366043800f056d02fe53f89e514f902360468ad48177006430d8a8f250a2cca026c00f0bf6005c026861f0c8224244888861106e02ec1dd8cdf1e864f74050810d005e4e748c7871314822cac7fd89888177003c026872115b9013601d800b009a219c4ad80191a4902de46b8ad2815b003c538408d87b60ec400780170c160c1443687a106be22e439d8778801700640054087801e51c2026ca1d001e083400c825b151d00ee00782728017002c5d54033801e287405f4029801e046200ac0ad1235003e00b800f001a00a401980150bf600ec5a6808717722c7c02684da810f00a4006801500762d34007810b00222d4465c8917071901362928b52802b00cc014800f002e005402685fb010e2ee40468525002e0abc5b289a906c20c8a046c61f0c86136c488839d1641021e014804d002a003c0858011197205cc5b1852910e501360078033009a14942b4404d877a17ec01980290c3e003c08580170c8624247db87f1212e1e1c0268a1d1972004403b88130c2a064c5bb8af1278a3ee4319800102a60564707891b098207a203bc5fb0c3e190c4838017055e06441f380d903de0fb4594404d920e25742fd80150052003c00b82af0032235c13181cd15de0f9c06c825e8077204c01940158052003c085803b0bf62844292801519721f0c0268af70c6606048708326809b0ff408589ec802b003c0148015007617ec508852b0a4a14a40198311009a2e6c0a38b82809b17ec1ed861f002e0abc4d18b272776521c5309269114e1e2c3c487170f4e257445e892d0ff900ee0198813001e00ec2928b74807700545918997001e042c01d8cb9077a17ec014861f002e0abc32183ed12122bc47db82eb0fe2425c07f878708c22dda01dc033001e00ec294852b11a6204c019808d028e2dc201dc033102600542fd80290c3e190c4848fb7007600cc006800f0216005c1578997164602341f6814715e22dc41d58b0b042a022c0fd806f1c2d00ee0438032802b005c1f780330052187c007810b04ee2ee405d84090832190c4839413002a204c57840338052003c00b82af007600cc0358b6d06c226f41914033801e042c1cf8033166226f40078029009a2df2019c00f0216287401d802916fa2db4313803280d700345ad403b801e042c1cf803b10e600a201dc00f02160e7c007802900762df44de8b31009b17ec19e8032807701ac006800f0216005c3458b7d07de0f3c0c98277192a4b440698ffb05660a8c01d822f000a013403b821b145625b48a28371068a49c2035c029001a003c085840900d602dc5088b5a816f1024014861f001e042c035864312123edc155801704ee1024014861f001e042c0358643120e0fbc5be9413006502b611e829503d100ce0e68afe80530034007801700322d740148b010bf60ef40198bb7174618742928c8b1d6224441ea883716de0e2c1d58b1a806700644768029801e042c31c81b501d2079200ac3db002e09dc1e7810b03260fbc019810110f21ceca0e8fe900524f5c1178015127a00ec36c403384162842014c27707de32547f4822f081a07cc152400f8bf6005c01480e5001e00f408780ad001a072c5768afb290e1e1c3c68cbf15f1003e2fd8029001a043c01e80b7076e003c0a380ad0c3e045401981c102ee190c2918b4e8067045408780ad062a04540078029007a02dc0a3801717720394056861f165a2c940198b20822b005c00680ad021e0abc1608b52816f17ec007810f01ca02b430f8029001a00f400b8b5b175e2e841d88177016e2db45c58033822a00ca007c0ad021e0394014803d098e003400b85fb02662ee41db800f02a20c5458f4151805200f426380ad01ca043c00b85fb02662ee41db800f062a05420bbc3db0c3e0d840e08cb5041e51a20a8cb2b212e0c0c4a782fd1649003e2fd861f001a005c1578b9b16a61c8484b85c3129e256498a8fb111b2003c32141338bf6187c0068b5b17522e8484b894f05a62562087c0e5015a187c014803d0192075c00b8b790bf6072c57883e7021e02dc5b88b750a462df4179864310f214fc07089070e7614540968115147a0b3412a8b5f205a484c7b6410f8bf600345a6861f16ee425c4a789591f62257446c826716e903960148133014a2bfc01480a5015a00f430a80c9002e043c0a8826906020edc1cd8b8b0b8217ec0724151805202940eb8b7c821f00a405280ad007a185400681d7002e17ec046826907de05dc1db8151021d05de511800502ed)) (q (ReplayFast.packedGroup 6 0x304a099c001181504c60008bea823b000460e41198002307a08bc001179d04560008be6821f00045ea410d80022f22080c00117c103d60008c3c81e700045e040e9800230ba072c0010a61036e0008ca081b3000465740d7800230d206ac001151503160008c62817f00045cf40bb80022ffa05bc001196d02b60008c048157000466a40a7800231ca052c00118a102460008cc8811f000455f408d80023222043c3e70c5a26944b0886b1cb206e43d088d480ef3b0c76684771d8d01d6394943880d70f6c58a405d83e20e1c167404f8fd21fac01a404d8002023a025c38f1da9010e78a91391e5d00f631283db031e182427583311f62257492289f31cb2498c3d385a111a20244289831c80774ca4922402f8fea4822014cc07104600a44d0848b1f1500a624b94aa8033000462494571901005e0008c6314de2fd2009c7b7179900461ea83bd080219942e88286801f000408b400d88e201d2005c7c326610006006802900320744005861f001e0f0c0148011014a17f401e800115da2d5c1f38b5305e2004c5aa813112e5004e014800115da002c30f800f0bfa005c008803d014a2d4c1788019005e2c7c4c783c307d619ec1c189af13e64914321805d120e4e240094033836200d4376876e803300640148017009603f401e80110a7e02940008b4d16ae0f6c34389b1018a2aac096885b006500660148017009603f401e80110a7e02940008019191e320c34389b1018a31e4693812d07aa00ce8728713084500be06586888053003c014802f000228ec58f402f810e000450e861b001e002c07285bf0b8203d45aa8b4f19c600cc5a84029800203d2008c00100d5003e000800f15a1002e00c8b5d0003002c0008011005e00a401d861f007a15cc30880170bfa010c2ab86e512c221ac45489090c8603cc026852315e626c40e88b6113ca2dc2026c01715ee26c40e88b6513ca2dd2021c61f007a15cc30880a5077617f45c38b9d0a46190c17b890912222bec9ce883703a222fc0b8403b800200f400880290ae600bc01e8611014a17f400c8b8d17621c045d189090c3a053a014c02f000200f4008941100322eac5cd8029026a2e14595852305be204c5bb40298002006400894111756187c00b802f007a002c5cd80a50bfa063c007863908e200ec5bb83db18465024a61845d0b8e1d04321802911e2141c595893f09d60be43d7877711a100ee409802f802250442fe8001007a002c01786110ae600ec2ab86e51212036c0fe861f02ad00ee5c585c1175d00be0089411175100a6409806903c5004600083bd0bf600f4007801700322b9430f8ae3014a2b7c56d80110fe2425c3c38add278a18442ab8ad71f7253f41138523009e190c343890715923ec44ae8a0b156e3962008c019001e2b9430f8017129e25644ad88d9106e190c14b804315922b544d880ba8003002c014861f002200042fe802f007632e4026861109be1c044848c8b04a6190a026c03b143a504403b403ba822187c2e0803b009a01dc0198b2525062e0a03bcb2b25062e6a026c5c10c3e0134019807719162e0a03bc3bb002e2424488939d1fbe20dc45f83c716e101362c8863901ae1bdc409930508ca22d201dc5c10c3e06dc5c580338c2217f421a83790d7d00be000800b00520044a08861f005e32e42fe8a870c22137c3808a810e662a12017c5fd0b22525454386bf0c2210d41bc4001802200a400583bd015a00cc50e8cb9007600bc00085fb0c3e003c56b85c30a562b7432180770c22155c4848ac91f6e065431987f11c1e1e1c25f82270d9500be37b800f15b61494017403b801e2b8a019c3bd001e170456b8ae30a7219d44ac88d919162b6a008c0290016004465c85c1006600ec4458b81009a1bdc4698419108501364458b96807700a40058011292a2a3437b88130832210c53f4033801e29c456c8ad70a522b8c37b802f9086204c56a402980160064014803b027a056c00c85c104f207dc5c68539176d002e00b802f001600cc026861f011a063c2fe83bb0c82241c484886127ba029c05583e105aa21b444f873b04de294405b40a78c3e17f4320890910c24f747db803d0032029c9ce811d13de2ddc4b98b7881570744577408d806600bc021800b009a187c05583e1001e023456a40ab8c3e003c5e583db011b276c43f404d805e002c019803b077617f400c8b6f16022e8c0e8861d16fe349c4dc4033801600bc019810b009a0f9c310800f002e2b4c2fd864110da27fc1de890703821cec070832d15aa09bc90b404d8c42064400b82af0bfa0eec1b1828f0c8205240a289071212023411540338c4200bc01e800f003209cc2fe83630c8224245d580330c221c045d8400b805e042c00b82af0016187c026818f0bfa0eec32089071212218466f8f4327ba05240a2808d0156074405bc61f0bfa19044848fb710c200f457c8611182a0caa055c017055e042c30f818f0bfa0eec483890910c2337c9ee8f43029205140468019014e04744d889f716f1029e4fb8af0811b25747d883e713e649149318e5903de106a026c02f009a0234021c00f0085023600b804d0016187c1b99211120e271a026c00b001e17ec046404b801e4672021c1d11591002e017803b001600f430885fd002e00640198bb11362012c156864080670064053400b807600bc00b800b0032) (q (ReplayFast.packedGroup 6 0x1ec40b6935b0752023a0b6c36f05164922047c19507ea0eb413e81c303961ec40a882b101fa094c9b190bf02da054407e83f526b60ea41c99363145e4ad415890470cce075429f808f02a214fc0a481950396070c0f4831b20b6459412241e98f3615b20eac149025a075418d87e10349075611192c9037105b619581d501ba2f6c143825b030e100c09f88a902da3edc3cd944b0636162c38989ca83ab15040ea812d0d4e52020eac6f70a8204943ef92c3097106e62598575029106be1228148835b487c05f41a3879a1ed20c9c6110c120f0c4308fb70dca068c4f185e918b1062e36a8fd0830722ec0c583ac82bb0db45134091898e013203bc09100ed052e0a7818d0296076a087cbf1256103360c4842106ea0222048c0911d9211cc762409188fa1224760408d8dc21f043a4822f0da10096012865c80db143c90f403b84ce01b41a2803b09720234156804e811b0d040368267007612dc048815d0b5216bc25c8345046a40a40cb808d021e43348139025030603340ec81dd003a093c1bd8193025a442c06e81ad1b422044047901f05fe3f8c84f41ad9e56139c41993e683270b0c3d682bd10220eb41e882a715361a6c397909f0e120bfa066c341021e060c046806d04ce00ec25b815d0b6216bc25c8345019a183421b82ff097e00d43ef83a6819b01b4133803b096e05740878341030640d4812808d0b5e0d1411a824f20520334461801d0c1e53ec17f838f011d033606681af297606b417f84e72231043e1a0815d0076099c03684b9096e16bc2d48091011a013421c860d22162a6c42e81e8811b0d040368267007612dc048815d0b5216bc25c83452052013421c8437221602340be81e9047a0fea046c341012216c42d782352052409c0c1808d0c2a0bfc25f80350fbe317a046c08d206a383406a408d811a0a32048c195219a27f2047c4c50e1a2b2a046c2bd03c6103ca4283ac8077099c03681fd205a0d141a082352052099c0cb821f02d6043c01d81b901220d7c1be808d0326023c07e812d014201aa0dcc15d0076043c1a08267032e0d7c0e981b90cf206fc0ea8b61171a2a045c28b7107c2383430189748373065c10f816b06be1e840dc8339112e258c5c683e1268a2e0a0dcc34116c100ee1a0819702ba087c0b582790f4206e45f7803b193906e61af8339113221bc57983df248a06e43158cc2821f0d040ae810f0fb209e2087c33d069e043c0e5808e869f073c0e98a90867b0d0410f816b067a0d3c046c00f01190d3e0e78ad6867b073419e434584ce05740368edb0d9e0d0e0d28148867b07540874149829220445c54279830604fc2d9862f0291099e0ae834104aa478c32f826718ce175c31786331402433481280890db60cf42098dad04f2114219ec41306fd099e1a0825526a245dc0ae9163224e478c36b806d0bb204fc0c1826701160cf40e8837e84cf0d0409f818302ba155c12a91e30cbe1b5c8bb806d0c7a1b6c0f48267017a114219ec089011600fc02280c303a613ec35a83338ede0542156c437009907f681681a4832f20144038150811b07f40c983330119057680b8659067a01b40cb84b706860d0410f816b06be2d845c682ad02ba32e21a1c06d032e12dc19e88070291065e036834104aa061c11a86d703124dbc9a88667032e04fc4e181d3095e0544528876f07521ad40e18a9a867b01b41a08471034a0954333424380c6090c86c433b8a7e0132115ccc100b902ce2a080b2815b02ec115921f01590cbe0e582a486570edc1e08146821b0cac0bb83b502190cae1d883bb022d0bde90f80d885eb0e849e342f1901e11aa0d2c2f105ea069417b8e3a864f204c0ee8150816302c4055405f9e6a3cbc02f8e928647317c1d3818481e704cc079833101d10c8605e804c863b0fbc52e431589a2435436f8210814f029c06283e5016d029e1ed83d7014d0c4e085814d1c1907060bb811728220702188c3111ece3da42498f6a86230c447b984891eed0c4624684871ee90c3e1b68414860b06341b2813c86070f6c0ab43018396053a17ecbb705f32d1c5d0807915fd0bde17a847d1c910bd617881a5092611ec71e41a5892e12540d242f3a48e0132178c481232e12642418f9484f309e40f1421b88fe086a16fd4c100710b66044857485af108404442d587aa2932169cae303b20542160c3db24d50ade9c69070856720545be42ad83a60522155cbbb29390a9600780d485430c2c8874295874a0014189428f844e02fc0ab8fbd047503be11380ef047d0a1e0cd81470662045a13cc3cd0ced086e285821a80ff06c403f427386aa0132110c0c5044207da134c4ab008a113a133c2550105000600082f4824f0004093405f8002017a131c00125c9097e000942a84bb0004a21425b80025012129c001209d091e00088b6847f000457e423b80022cba115c00117d9089e0008b4484370004296421980021722108c0010a69083e0008532841b00042e2420b8002172a104c00118b507f60008c9a83ef000464941ed8002328a0f2c00119a1076e0008ba68383000465941b780022fd20cfc00116f5066e0008ca883270004652418d80022d620bbc001190105c600089b482bf00045d6415b80022daa0abc001176905460008bb2829f0004570414980022e220a3c001189105160008c4c827b000458b41358002) (ReplayFast.packedGroup 6 0x3f47fb800f021620540ef40fd800a01444fe902d0d461b3c8b9849b001201f4706810b017a007404c809b01fa1cc4655829f0f060eb4a42823703bd03f624d8e0d021603f40e380b103c103f654d85f3081618341e381e6817b1b3c8b9849b1c1a042c0139019020604143dc82c7182e277203ec10b00a227f436786a3000a01f40498027009a02f485b80fd2216208480c40fd8abe15847468cf2817b014403e804d09ca13dc049802702161b3c35180d3126a3fdc2bc9111001e49940a081cf1d1a15841e48d0e80fb002402886cf22e640b424d85dd0f8a02f4238823900f902f674e8e2902223d32058c6cf13c1023e3b78151203218bc17f40859356406203fd02d086a013203ec655124641348e48218805300a425c814880ef06241318ee480d30b9c0d8405d9da653ba000c3f501fa074c0a881d100020bac31993a502fa013429f806906aa1a1c096807715560bc48a3804508460524393815126b60e4c1d0812d00fa4e14832805d03e20d14166407d84a605441bf944906221b8402e40778a8202cc096807d10a100060e9815106760002035c19f02ae01ac0a74023860a067a000c07f0fc600040928201022d000603f87e306be074c01183f501fa01dc0e486191822072c0e8815100020ac41bd832b010a153c39d875d017a491c304828704b632d488f80b1014900061af81d307ea03f40e486191822072c0e8800080ff074c01181d1011e01fc079c19f02b60d840c6407f87ea03f40e9815100ee0724608802301e601fc80b810d024a330446086f9021e01743c992e314a21d74179410f82d24b6a086c6f9022d023e03f80f303a6054437c8077202e008c1fa80fd0392186460881cb03a2023c39d8747057e1d74087800100f604343318115022f12dc1a14115824a02049238149089a0c42086c6f919821f3c3f24001821a067c0ab80010581043e0e981510df203f466083f5039218642f28c11039607440ca878705de043c1d681830efa0cac11580bd0f32052c431410f8f0e0ebc05e88630286052c0ea830d04d9023e37c8cc10bc2407c167876f074209fc08782ef0d32017439b8793011e058c0a0410f8df21dbc38982cf0742407c1958cc10c32178408784270f0a023c3d085810286133408b82c10229043e167827f198200cc02640f387ea03f403b81c90bc2074c0a880f30dc21bb43b087dd0fae017416783a10f0903ce011808500fd02f608b8cb5022902160e983f501fa01dc0e485e102a208d49ad8749074209dc3b787130d6a023c0a08143099a0c0203fc1d307ea03f403b81c902a2153c3b0875d00fe0494179407f9c3609ac09e402380ee03f41fa802314720c741d087d92161008e0e9815107560fd407e8077039208bc80b807f010a1edc02e804d00461bbc0a48089034902161fa80fd00ee07242f081cb186202140b19187009a023e05e8023004d021603b8c3107ea03f40e98151045e405c1d581c90bca175c2f081cb03a2065404283d1009a02f4011802705c24fc43d88a5f0065021603f901f0e8e0bbc009805d0b0a10ec534834280ff1bb43f18c2900b901de0e9815101fa0fd403b808502f60e64047904706420bb404680f306a24fc402e844700fe0132079c1d302a205ec2a7875d033a0132047c08503a6054403b80fd07ea023c584827d0e8e1d24164834106a21bdc348408f810a05ec03b82ed178e10f4944408580ee074c0a880fd07ea021480b808f01e64d6c11a935104ee1b84a7b876f086a1ad2079c1d302a2020437d84b6811f02140c3813f202e4d8c03b81c303a6054407e83f5032a023c16783a901e6043c37c876f15364302087c149046a022437081a481e709fc0a48187027e04dc9b180f305de1b8466082d881e71c2c026408f829202140c38137202e074c0a880770e8e1d249a882ef0df206940928255021e074c0a88805030e04fc09b93630fca25040b4844c810b4d8c1fa81d302a203f495a80770386072c0e881950a9e28e43a38749075209dc0478149208e0bbc0798089025a03740d286ed0bfe1564885808481e71d243a382ef04ee1be4079826b04ca11a409284ef1fee043e8c0804c81e71d2c0b5837b03d1037e0d8804c811f074c0a883f5147209dc9b192b500ee072c07e808f010202cc1c480dc811f074c0a883f514720ea41c9854f0e9628bc03b81d101be0dfc234808e81bf074c0a883f5147209dc2a7874903961bdc95884351da6226c079407781be05ec0e981510746043c82381490396074407e83ab00ee04b487a835502da112c0fe407783a6054406f83ab0746043c8238149039607448a3808902da01140a580770ece108c02640df821e074c0a8816b0396074407e83f526c6037c1118089100a07a41bd81d484474d8c0879047029206940e580df03a60544823814903a2201437c86ed02da113c0fec14b12bd043e0e98151100a1bdc08781fd024a12dc100d017111107f69b181cb01be07440e9815101fa02cc129816d02960dfc75c410f83a6054437b81fd045e4b3c0e981510dee07f41a083510fca08bc17680bd021d07f60e9815107ea153c51c874904fa4b3c17641e9831a067c0ab815b0402057a0eaccc1267601743c9831909de4d220b6c3f501fa05440ea816d072629449ad874706de0a2c18c8b0506420bb20eac2db145d05b607e83f5032a)))) (q (q (ReplayFast.packedGroup 6 0x12a002c04d019614f40ec80eb000a012e4088ae2800b0edc98a8627072a013430689e30e261cc4923804b054e13f468086a303062d4c5ab807913ba16cc59a80052255060e1db931513c61c4c7e1878707960aa413783a1065a217c45393871302050c18b40eb809a2d2c1e58b6500f22cdc13b922516d900969318e5907b6013429e81d9004a22a44f2881116d9009635881911f6e425c0c18b9b15ba03ac39e8609004a3f0a0c1c7a1009a064c4ce89cc82ff20a40ec8ad5036a013429e941116ee064c403896110d62dfc93189f3010e1cec07080f116f2407c1f7899a82fb07ec11d406f80de04f2055c2f7016d02960528331015505b67a680bd1e9101ce238807282d311c410c416788e208420a5c471041d0526238842a828311c4216413988e210ba08ac4710419043e238820a821b11c4231410388e241aa080c4710ca903fe247814881fb12340a4406f80de052206ec48b0291033e24a81488183120c0a440bd88f6052205cc475029102d624c81488163125c0a4409d8926052204dc6af0485025e159815080170fbc005409589120c52049c4990415023e088821a810b19c420e407f872e0a5203ec69504d101a61f38a5a80a30fc410240358c120a2200ec4870291006e3008609020100263cc878e800b014435180050d9e27f4004902d22e6093c24d801b00d2405403e812d003a114401a82990692031c14e80b518720b841ab9485046e078c4ce9018806b007401a800500a227f4816849b00361b3c8b9807d025a01a480a8ff700fe075c4a3828101b901fe0348ff70d46014400e801b000a40b403e8451093627f43679173025a405480b855705d6021401380c1012e01fc0f1909f0be502160bf9190803b001402889fd205a126c00d86cf22e601f40968069202a1f1406480cb06aa13dc27a8ff7003a02544a380850abe4062042c6cf011e442a01ac00500a227f4816849b00361a8c367917300fa04b40349015006a021402680c9019602e41aa84f51fee0a0c2b085f3128e023e058865120310216367902d0936006c8b9807d025a13942f8407d8d9e1a8c02887c513fa0014816849b00fa021404d801b01aa427c0588069202a023c22880930e1200d480c84c5020e1f2404e879524f203f410e4093812617ca04dc76f1519023e84f9019011e00d425f82ff004e0a041038780811f041c3e4877b24f213041a5408580d21b3c04787530d9e023c03e80d500d20212047c08f00fa035405886a300a2427c00289fd205a126c034901500361b3c25f87070e1e4a6427f90190abe0bac0d580cf1fee251c0ef408f80fa035405886a300a2427c4fe80690d9e114404792990127155c80c408f8ea60216405875880ff02c40f1406980fa0144002902d0936006c034804d0d9e45cc27b84e309e604b41fd80d50126009a034c0050d4601443e289fd205a01f400d8069058a0afc24d86cf22e6023c03f812d01aa2a3484f80b1102e07240ef80ff199a087203fc04d011e001435180510f8a27f4816807d003601a416282bf0d9e10d4150807f010a1784058814102a20b9450b408589ca13d4042407f86aa01fa047c0050d4601443e289fd205a002403e801b045201a483d804d011e442c2d48cec811f40b403e801b09361b3c8b9812d00ff03544088a8c80d3126c36791730ede0544546909f025a09cc026801d89ca023a00dc07d00a240b424d87c500360b1c034876f02a22a3426b801b0d4601443e28009000a27f4816849b058e08a4034876f057a01fc8ed91c10d9e00d480c801d058647f4172855d03f202c40ec81dd2216026c2428787061a2d6c5be8c0f16d9026e2d8845f017a058a00ec01d020627743dc40698d9e406403f91db09e6006c15e82c300fa001402889fd0d461b3c08280690bc2026c05e821d053e20aa05ec2dd06164992034c4f309c6014400282ff00d2135c5464093a03202c417f401b80fe476c004824f000a01444fe86cf0d46405400d8093017a138c80b85ad021a18cc31d85f305f60872086c00500a227f480b807f23b602f4271801b0126405436781090132043414f8cab0e563254212855d07e617cc0588818821b0024002805113fa476c27185ad202a093c7fb91bd07e60bf43679385036102f6351902d00fe476c00d809309361b3c80c90150d9e4374398924709fe16dc25f81388127405436790190f8634b200dd0150d9e006c0bf9018803701444fe807f202a02f400d8347124e476c03e8005205a126c004824f0f8a009c04c8c3901263fdc18687e4820b16a42d78a9a8127024c968829b078e217430680d5142a078a00dc0510d46001409b801b013230e418581670439026e4fe802709ae026c06a80b10be501f603e804c81fb0a7c61c40bd85860d3480a407d800a01444fe86cf22e640b424d807d1c1a042c00480fd0c2a02f40d183cd001e007404c81b3039e03fc61582c3202a518c4e840bd81fa014481684350d4601f410e80bd1cc24b4207fc3cd061606ca07ec0050d4601444fe86cf22e640b424d807d1c1a042c07e8ff7001e427c05880ff0be6406425f84c1209200d40138105038a06fc20b82bd061503fe00280510d461b3c07e8ff7001e427c05885e901fe0bfc80c40ff81fa3fdc02886cf22e640b424d807d1c1a00241278027021a07140df80ff203240542d391bc821b) (q (ReplayFast.packedGroup 6 0x15c77e816911e223e442c884513ea0124006403780423be40038e17003e3b4477e80371dfe02d401f849b1dee00c43408055231a05a4479900d012204e202ac0371dfe3bf40038e1700423be405a803f09363bdc06187d51e0900fe77d87d9007d014e11c80f0807f00fc2b280071c2e3bf401b8eff016a008477c801f1da2015c8c6816911f221140298f050612058c0d38e5b0056044c0384053800e385c77e8eff016a007c768918d02d223dc49288f1127e3c1c355867f09224bc4024c31f04720cda01fc0071c2e3bf401b8eff016a043c4798eff000e385c77e80b5009a403451f8ef7086a076c4088ba8806f008477c8efd000e385c01b80ff20c63bda01bc0211df2001c70b8efd093a3bdc06190b28043001c70b801f1da2015c77e80c10b3a049c0b48f0711e241a408686ad0fb63bfa00fc0071c2e008477c8efd003e3bfc09387d71e0d008677e80071c2e00dc77b80ff003e3bfc2508efb006200fc72d8113004201240384021844a016c11c80071c2e0154745801f1dfe1b0402c8eef046a35ac3b182bd187200dc77e8ef701fe0c1c2508efb007e396c08984d10062018407d90170b220d2c03280530aca15bc0d48f050042058a030c1bf01aa0134824900e807f3bf40038e17006e3bdc07f8031007e043c479900d0122050201fc03f1df9016e77e80071c2e00dc77b80ff003e3bfc2508efb00b6396c944859102d223e442291c30222020a02dc0ff0226470c024c841209a05a42c89288806f007c77f80071c2e3bf40258037000e385c00f8eff094e3bec08981110106396a01bc0071c2e007c77f849d1df2129c77d80371dfa013409391c3098e3c1c41d883f10821d5c471904d0092023c0b48a371d1500de00f8eff000e385c77e8037009703048298ef8806f08e400f8eff000e385c24e8ef9006e3bbc1208ef500961f6c783404b800e385c0938efc806f007c77f849d1df2001c70b8efd2056012a00fc0071c2e3bf4369801f047248d4126902b1dea3c1c8aa81271df1007e01b8061009a019c48f89250eae007c02d4067800e385c77e8101016901860038e171dfa02d436986ad0d5e1aac77c8eef1e0e126c01d826d2055007e0038e171dfa02d421a802d0056007c759405b91ee0d6c01b804d000e385c77e80b500c23bbc0b4800d0b22405c02d8ef880c3001c70b8efd016a10d402c8503146a43dc0398eb3055e0c7c09b8bc311ea069c0078537062500de02684c7000e385c77e80b51dee00dc03080310d023fcc7f7813880c3001c70b8efd016a1b4c11c9235049a05bc77a40378da6001c70b8efd016a12d4355846f1e0d007e87a8e5a800f007c01b849f1df212ac77f86ad000e3bf40308ed102d223c4834806680c3007c01b849f1df212ac77f86ad000e018477d8efd01da436a033c00700c23bec00f8103021a142c28480671d163c0c77782c720ad00fe2b2857121ea3aca01bcef7000e007c77e80371cb6025477c803f014203b607688c68143001c0308efb003e3bf486d81031da2142c041d1111d1500fe00f80611dee00dc72d8095095e3be401f80fd0d763bbc12c8082812b001c00f8efd094a3bfc34080950d563c1c0268169098e23cc80681490ade3a1204ac01f224608e42528eff000e3bf47f980ed124500de77b80fd000e018477d801f1dfa00dc26880650ae23acc2c78239012a129477f90d5201a248408040959dee03f404a8e8b1dfa007c003803700c23bec26880650ae23acc2c782391df212bc13082591dea3bbc03386bb021a232c44090bb2132240418f82af029a3b42032c065022902560308efb0142447404a40fd8216047c0928e8b1cb602560308efb003e1b8c04a8ef9094a3bfa076d04d02d101967fa8140800f01842c880071df6007c77e80651df2129424f8e8d1dfe3bdc78182470d5215fc7598e5b08663b44621918c80cb01842c8800701da3bf2030c01f1dfa12b425184a91dfe3be477b82471d6604ac030859b0b3a05547838ed12172163a030cefd003e12b477f84a91dee128c77c86ad00c23fcc11c824701f9018600f84a91dee3bf42568eff048e3acc02084a31df21ab448f9069021a019403380611da23bbc74581210106415c114812282ab3bf42c8859d08d23b4207ec58f1d65007e77e801f1df202e477b8045017a195c77d401fa0a63bfc0aa8efb1dfa03f400f41559dfa007404e8ef712e23bfa078d00b246903b62ce90411da103ae35680ea80930c7c1a8804881d705a48ca810c818715bc8468ff5021d012e0938f06809342ec77740258a72013200fca671ded001602681b5000a0ba4012801f03ba05fc02483b905f2224442f88a7129e0adc9c34049800a00940da87f7283e012a00fc005004a076456d804d00f22b3c0aa8ae2800b076402480eb03b20124568804d01960014168941f003d01260268049000a030c5a98079166a05545ad40c3836a057402680cb003e1fdc025c81105f9007e16d83cb072a09dc061917907de007c151404983ba06d43fb804d01e22d3413b83cb244a2df2012c62d0fee01240da804d0a7a0764025899315a650445b38b6503ba064c043817f12c221ac0c481bb01da0092025c3bd0c5a0644142804b0c1207740bf89e5262a0d844ec88a713c632d454987890f163ec40f7832d0e061ac413a81ba81d7077456a404b83b2) (ReplayFast.packedGroup 6 0x1ba01ec00f01aa00040038231007a003c06a800700c6053c1e181d1032e000402381f703da08244a880da808f003c06a804703a2001c000804904423c52024c00f01aa00049758226808f003c06a800700c6053c1e181d1032e000408e8135023203d49e988a712ba487c06b403d801e03540e8800704a5007600780d503a2001c01e8253008e00747994047801e03540a8833b1e6100760a886f7017a033c00e8e1f001e03540a8833b006a00f437b87670fae1b84023947300923ff409289a680934a5404440478da611ac023403d8df2054201ac00f01aa072c0a7815103a2000440280a7033e089c018818d281206b2010c3b900990056402830280230e1c010400f806a012411f8007032e055c0ad804d0216067c0328611001e08ec152818d01e600440b98a0f0f0e32e40a78fb90c66054c0ac8015051d003e024823f000e065c0ab819f02b60134263817100ce003c0a7818d017e00f44f24049806a215a023cf7100fa3d9201cc6a902ce239c978402b84f607ac8be402584ba097c0db401f816e03643a180c4800f065c02380071032007c00083ab01aa0a940318023029e08ec054806a803f02fc0cf80070476089c5108030800f2064003801f01aa013423c84d90a7e184439580cb077210c442e89a706ea0bb4148401f9032042c02681e70e56018c1e780d300ea00aa003c151000e01c40254007832e01240328001014e01c40a783c3000e0d7c037819e800f065c02480650002029c00f8071029e0f0c1f8805900e606fc00380390fae00942028050804b00944534051823222d40684007a36e1d8c4a6800702560ccc389803793c6253c012c95d017e01b401b4007800e009429f8050800f001c0dc8f2b066501ce024801f00ca000416d83f126bd01661f88724803f1da400f4051a91e06ba00fc06507e201fc1b6937d0df201ec80b801f004a04ac29f805108a206ba00fc19700ca0fc403f836d237a4df480b86f9010601ec038814f0786006c08b87d1023e02041288293039201642eb85e30c32050c03984fb050e007c05240838252049408b407f80ca0db403883f1032a06040bd86f900f603e40e1836d0df201ec0b0933b004e01fc094812506aa1144014407fa6760c3c1b686f900f60b6c0598955089e06bc32b807f1ae613f452a81f508da3a5203fc61700fe130c0f587370fca3a5419a833280ff01fc2b184ef013d01c60e6807080e7490c9238d9a80e3072c032406f8806229c4ae8157017e01b690f822680cb0a940c6819f03b6065c0ab878d0995018e0e7832f0396073c026806d00c6085c0018065027901b60e7804d00cf07340cf8197006220645dc822700da02fa032c17d0319018e0e780d500c6022c0378065009a073c0e6819f027a063405f819706ca00c41ed805b0ca6089c0ed8bb9042a08ec0fd8e1680cb073c2a48063839e07340128197103101867968f2f01723cca02dc3b712a101661b6831880af3b94770809d1dc500360068f411e96037471340558f8600e2029cfb112ba00bc05640518de246ba025c14f03b650440c6404983a20a92023c813000900d64098150800b00dc01a8a8d008e2db40248b7d07b605440028ba1137a0134263804b16624eec01e897a80972e8401a8a8d00922df40368b47008e2db400289bd02a2013426381cf04ee2b8c01e89e500962d6a01ec62907b6229c454895d10c23edc92a87fd0f4a1ac439e803c809701245be83b705aa062c58c404780922df41ed800502a2011c3b484d5039e2d6c5d489d315c5011e0028ba10c5201245be83db02a226f402684c7175e00d4546949d24d2229c45487a70f4625744308fb70ffa1cf44bd803d9f86278c8c780a2806b011c002c03517422bfc01e80370fee18ac0248b7d076e0bf40028a8d08b63ec44cc400582a2001459882d300922df41ec8151010e13ac5d48fb112ba5044922925516b605ac0ff403597422bfc01b815100922df45b6804b151a07640028ae3006a2cc2025c04916fa0edc3fb8aff08b63ec445380e6807b00dc5d78aff174201245be8079007a2a3422d8fb112fd00f60248b7d02a207645718005007a2cc2024c3fd012d011e0e98150807f194c0ed4037832e00c60ab8811176d00b60fd800280570aa413d837503d60142010c1f119d5007e0d0886310be1e1c4ae93cd0fc9003600680cf003a3882006ce2501fe3cfa003ce0d025a0352001c0071c2e3bf400f8ed100ae008477a802d1dfe09b405a8003063e0c9477791391df216740754003800e385c0108ef5005a3bfc1268efd016a007c76880570006003441d88410eae413403181691dde16442ce90171df1000e0038e1700423bd40168eff1dfa02d400f8ed100ae000c01580311cb63bdc01b85910b3a3be424d8efb007e024c2b28f2b1e0219f404d90171ddd00fe02b80b5006e166412688f111f22164422889d02ea470c1b4836702223ed201bd13102d100b60108ef5000e385c00f8ed100ae3bf43eb8f07231a049c1948ef9005a05a424e84a111e223e477b8efb10b221140188c2702f201c4759812f0226044472d8e8b008e261a016cefd000e012c70b4021800e385c77e8021016a1f8c77f40218fc6001c70b80371d6600b40108ef9003e3b4402b8eff007e4634029800d06b62494080403f800e385c01b8eb3005a008477c801f1da2))) (q (ReplayFast.packedGroup 6 0xcec0018019003600dc70d401b9da61bdc825800c80333b4c8db80190ec606e200ccbbf2405000e00f801310260044402800706de002c00780d50676000c00c8249004646dc00d80e31e9208cc8d286c91ebe0ccc7ad86b50a12131c07288e5209a3d440b6859b02d1008e409801f00262014003836f0036226a00fc011100a002c00080350261006e00588130022004c40280070dc208cc1b787d70fba0b7a00cc8130006004c402800706de006400d8e1f003e1bdc900807d00c1007e009881300222014003836f0016003c06a80030036387c19d8f31027a226c8db811f00bd006e009881300222014003836f001e035419d800b1e62000400d8f350162092c0988135026603d415d801e8037004c4098805000e0dbc00780d506763cc437b80cf1e6500660098813100a001c00081988027065c00980251026002c00780d50676051c0bb802d1fee3ad490380288027204c005802306560044053800f01aa0cec00081570802089c453805b1f6202ec01780e100650046409800f01aa0cec40280110e7600e2008c805000e003c06a833b00220ccc3eb87e300260fbc000804d008200c2009c00f01aa0cec3ee833280230124008822f0032201401d815700261c4c021801b004e512a00dc00f01aa180400d8c6f0289010e402803b02ae004c008822f07de1c4c0008027289641bc92c86010f0e07940fa81b100830b8c1918c28804f00044a79211047d004e3f180128033136406f4013801e035419d80270052047c1b7800b001e035419d802700524fbc1f7875d064e2014000901f002600cc00c81b7016e03640a3819b1df60a5c62a401387de1d7400780d5059e1f7c1b78011045e0c9c19d80130039009e008822f0d36013c013800f01aa0fbc3ae8b090682201438980f700160cec00080410eaa045c31b8a690d9a2f1c0d8856115350106008822f0fbe405c08380de804f003c06a83ef0eba2c243ef801106820cfc1178713067601042c59237004e011421e846b022d010600780d5028602bc266814e804b002c09e40118eba004200ac0010645004600887d9002a003c06a82cd07de0b2c1d0801106760d7402080430fbe041c1c3869b0049010e1f787e1020e0142020c2cb0742000480c8185027e01043f0878500a101061d0800f01aa0cec00087df022e1e1402580cc802b003c06a82cd07de0b2c1d4839307423fa4008836f06be0c9c38980010f82023435a8a650fbe010482390af22d219dc0e0814f002a16ea020c00f01aa0cec370871301ee0414012401180221f043a4843e80230fbc0218051008200443e1843e80a31bb43ad8cbc80230fbc021800f01aa0cec02082cb0022012e959838680871edca1040418e76003c06a8327100a1c4c005800103e606c40f8832b0d3a226c09880f512d603a2008c00f01aa411c1f7800b0676000416582cd05ea0b5c08b400b801e035437c804100920dd40218c61010a08a4005904704ca023434e80108087010c402804906ea01443e0822d06b205ac025815680a3010c024801500821c4c02681b109b226540ed404b800252744538fb112ba4914056404980860ff40cb8006808f201400340439026067a005c7c306ea002c114946105c2310426b4041801e035419d88130df20ccc39d88050073067c01c815712ee00ca01fcc3f007b000400b80338066055a01dc00f01aa0c9c0cf4033800208fc019822700f202fa019c01d000e00e401d83ef06060edc20188a728261fd40a883b7001e0354034836f13e208bc65a873b009a1f7c009c27f0726032433b8033025a0e1402081650276004a01dc00706be0aaa01cc001047d00de90194770cbe19843ac8332806b04cc09a80f50576035a018c6ed0dc2146c0f882130065001e05f800f01aa001c19d8818800f00c400780d51032001c1db83bd06560f0c0bb82b5029d001e0cf81570c5200d401888190df2055c0038037114e22a44ae8fb70ffa1fec39d87a106661c4c4fd87ee806f00040734035806208e4003835f006a1f8c3ef819f02ae0edc20088a91f6e229c4ae800f01aa18a402d87fd044e1cec166833301f61c4c3f987ef13c61814300814f006e11840ed40378002003c131818900ee015c770867f007100d6018825504ae0d7c003837b022e40b40cf804d031a20bc01f4031800e000412980352272067c11f815b006202fc1db80371226057c01d816b0ea900ee314803d0076142428581bd24c500ee01d8ee0807b00043ec803b0b72098c76f4037843e3cc402185090a163cdc4268e92806b067c12983b7000e00041ff88a7047e3ec41db8001005e00c405f89f101dd009608f8028803f052c8e591c2803b00040f14007804a000600780d503a2003c06a8007003a065c00080a7003e00d400780d500c6053c003835f0786011a01ac00f01aa000405580c4803f003c06a8007003a018c0a783c3032e0004053835f12d220dc201819e803b0dec01a4007801e03540a8833b000e000400e801f118a1dbc38981cb006e053a00fc03d003a003c06a803503a209941018049000e065c0ab800f01aa0cac00080a70396053c0c7804b018a07dc0a380d9003e09c490f896112ca220c44782b88097003c06a8001044e02fc510823a809300f400780d5003a00d4132820303a2003c06a832b032e0004053819f001e0354023c1970002) (q (ReplayFast.packedGroup 3 0x3c06a836f10260cec3e0803f06b100360018813001e03540f982a9018e0072004c0090dee0044001800b129a4c14026400980060dbc388800b0111001e001836f0e22002c04493850f86000c1b782db263620141e586f70a0a204c008800f01aa0cec01e800f01aa000c00880010212046c04c82a9244a4e44352400390260044005800f01aa0cec0008013100a001c053836f0656007c00187c3001200343b182330d920ccc38987e50f0e1fbc5148016801b0dbc16d889b00aa1bdc1c791a700ba451c00640098f860dbc16d80190036015470d838f0012480a001c01f0026204c0088805000e0dbc005800f01aa) (ReplayFast.packedGroup 2 0x144088151100a001c0ab897f00060384008800100a5001e40980010022005a001c0070006204c00780d5067600043b840078016000c00780d50042204c023800307960b6c1b7931b000e00240158013001a1e4c3db801506b1004e00888050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38265 : (runProg 6 (evenMask 217) (s38265,get4 s38265 0) p38265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h62 h64 h67 h76 h80 h88 h103 h108 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3242 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z4336,Z908,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5288 u56 56) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6648 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z186,Z3506,Z186,Z186⟩,⟨(R u93 Z1088 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨(R u49 Z2525 49),(R (R Z7041 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z347 u67 67),Z3739,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1344,(R (R Z4936 u12 12) u76 76),Z1344,Z1344⟩,⟨Z1975,(R Z6001 u108 108),Z1975,Z1975⟩,⟨Z2681,(R (R Z7507 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z557,(R (R Z4050 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2180,(R (R Z6402 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z7737,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z4470,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5373,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,⟨Z1140,Z4813,Z1140,Z1140⟩,⟨Z1850,(R Z5682 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,Z3794,Z386,Z386⟩,⟨Z1362,(R (R Z4954 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2034,(R Z6076 u108 108),Z2034,Z2034⟩,⟨Z2763,(R (R Z7573 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4084 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5032 u12 12) u56 56) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2205,(R (R Z6462 u24 24) u88 88),Z2205,Z2205⟩,⟨Z2999,(R Z7801 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R Z4592 u103 103),Z997,Z997⟩,⟨Z1755,Z5424,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6856 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z284,Z3642,Z284,Z284⟩,⟨Z1190,(R Z4864 u56 56),Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R (R Z5764 u56 56) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z7248,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3852,Z455,Z455⟩,⟨Z1394,(R (R Z4972 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2075,Z6192,Z2075,Z2075⟩,⟨Z2804,(R (R (R Z7645 u24 24) u88 88) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4107 u12 12) u56 56) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5083,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2247,(R Z6508 u108 108),Z2247,Z2247⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1035,(R Z4658 u56 56),Z1035,Z1035⟩,⟨Z1788,Z5535,Z1788,Z1788⟩,⟨(R u113 Z2507 113),Z6957,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3690,Z300,Z300⟩,⟨(R u93 Z1292 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,(R (R Z5906 u24 24) u88 88),Z1954,Z1954⟩,⟨(R u124 Z2659 124),(R (R Z7335 u24 24) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3882,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1414,(R (R Z4992 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u109 Z2128 109),Z6276,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 Z2871 128),(R (R Z7679 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4250,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5173,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2318 109),Z6572,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3297 124) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z923,Z4352,Z923,Z923⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5314,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6692,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z3531,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,⟨Z1105,(R (R Z4745 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1830,Z5612,Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z7082,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3759,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨Z1349,(R (R Z4940 u12 12) u76 76),Z1349,Z1349⟩,⟨Z1983,Z6012,Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z7522,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R Z4058 u12 12) u76 76),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2185 u108 108),(R Z6424 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z2953 62),Z7742,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z967,Z4496,Z967,Z967⟩,⟨Z1723,(R Z5378 u56 56),Z1723,Z1723⟩,⟨(R u45 Z2396 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z261,Z3615,Z261,Z261⟩,⟨(R Z1145 u88 88),Z4826,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1857,Z5720,Z1857,Z1857⟩,⟨(R u49 Z2576 49),(R Z7130 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3811,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1370,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1370,Z1370⟩,⟨Z2045,Z6096,Z2045,Z2045⟩,⟨Z2773,(R Z7590 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5038 u12 12) u56 56) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2230,(R (R Z6470 u24 24) u88 88),Z2230,Z2230⟩,Z3017⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4602,Z1004,Z1004⟩,⟨Z1759,Z5459,Z1759,Z1759⟩,⟨(R u128 Z2469 128),(R Z6863 u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,⟨(R Z1195 u88 88),(R (R Z4904 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1927,Z5782,Z1927,Z1927⟩,⟨(R u113 Z2614 113),Z7259,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨Z1401,(R (R Z4978 u12 12) u76 76),Z1401,Z1401⟩,⟨(R Z2081 u103 103),Z6212,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2820,(R (R Z7654 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z776,(R (R Z4119 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6528,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3041⟩⟩,⟨⟨⟨Z141,Z3460,Z141,Z141⟩,⟨Z1039,(R Z4694 u56 56),Z1039,Z1039⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5547 u56 56),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u113 Z2511 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z3704,Z310,Z310⟩,⟨Z1307,(R (R Z4922 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1961,Z5964,Z1961,Z1961⟩,⟨(R u124 Z2663 124),(R (R Z7339 u24 24) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3886,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4996 u12 12) u76 76),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2140,(R (R Z6353 u24 24) u88 88),Z2140,Z2140⟩,⟨Z2878,(R Z7690 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4270,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z6584,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u124 Z3307 124) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z4378,Z928,Z928⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5333,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2360 109),Z6754,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3542,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1118 u24 24),Z4758,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,Z5654,Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨Z1353,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1353,Z1353⟩,⟨Z1990,Z6036,Z1990,Z1990⟩,⟨Z2731,(R Z7546 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4070 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R Z7752 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u67 67),Z4536,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1736,(R Z5386 u56 56),Z1736,Z1736⟩,⟨(R u109 Z2420 109),Z6839,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z267,Z3619,Z267,Z267⟩,⟨Z1161,Z4842,Z1161,Z1161⟩,⟨(R Z1866 u108 108),(R Z5731 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2586 49),(R (R Z7176 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R (R Z4962 u12 12) u56 56) u76 76),Z1380,Z1380⟩,⟨(R Z2054 u56 56),Z6118,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2782 u126 126),(R (R Z7635 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4096 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1501 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,(R (R Z6478 u24 24) u88 88),Z2235,Z2235⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R Z4628 u103 103),Z1018,Z1018⟩,⟨Z1763,Z5502,Z1763,Z1763⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6903,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z292,Z3665,Z292,Z292⟩,⟨(R Z1199 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨Z2626,(R (R Z7308 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨Z1406,(R (R Z4982 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u45 Z2095 45),Z6240,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2834 u103 103),(R (R (R Z7667 u24 24) u88 88) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z811 80),Z4152,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1552 u126 126),Z5150,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2301 45),Z6540,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3488,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1044 29),(R (R Z4733 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R Z5565 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6992,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z322,Z3725,Z322,Z322⟩,⟨Z1323,(R (R Z4926 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1966,(R (R Z5982 u24 24) u88 88),Z1966,Z1966⟩,⟨Z2667,Z7491,Z2667,Z2667⟩⟩,⟨⟨Z530,Z3986,Z530,Z530⟩,⟨Z1444,(R (R Z5002 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨Z2893,Z7699,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4298 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5257,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),(R Z6602 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R Z3314 u126 126) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4429,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5342,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,(R Z6799 u108 108),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z4787,Z1127,Z1127⟩,⟨Z1838,Z5665,Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3771,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1357,(R (R (R Z4948 u12 12) u56 56) u76 76),Z1357,Z1357⟩,⟨Z1999,(R (R Z6054 u24 24) u88 88),Z1999,Z1999⟩,⟨(R u62 Z2751 62),(R (R Z7569 u24 24) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4078 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2196,(R (R Z6456 u24 24) u88 88),Z2196,Z2196⟩,⟨(R u124 Z2987 124),(R Z7778 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z4575 u56 56),Z989,Z989⟩,⟨Z1751,(R Z5399 u56 56),Z1751,Z1751⟩,⟨Z2435,Z6848,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨(R Z1170 u24 24),Z4852,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5753 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2590 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R (R Z4968 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2068,Z6180,Z2068,Z2068⟩,⟨(R Z2786 u126 126),(R (R Z7640 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4103 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z5073,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2239 u108 108),(R (R Z6486 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z4646 u103 103),Z1025,Z1025⟩,⟨Z1783,Z5521,Z1783,Z1783⟩,⟨(R u49 Z2496 49),Z6946,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z296,Z3677,Z296,Z296⟩,⟨Z1278,(R (R Z4912 u12 12) u76 76),Z1278,Z1278⟩,⟨Z1946,(R (R Z5819 u56 56) u103 103),Z1946,Z1946⟩,⟨(R Z2651 u56 56),(R (R Z7320 u24 24) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨Z1410,(R (R Z4986 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 Z2115 109),Z6256,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2839 u103 103),(R (R Z7673 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z818 80),Z4206,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1556 29),Z5158,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z6552,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3496,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1076 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5597,Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z7013,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z3732,Z328,Z328⟩,⟨Z1336,(R (R Z4930 u12 12) u76 76),Z1336,Z1336⟩,⟨Z1971,Z5992,Z1971,Z1971⟩,⟨(R u124 Z2672 124),(R (R Z7503 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4016,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1452 124),(R (R Z5006 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2159,Z6388,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z7733,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4322,Z883,Z883⟩,⟨(R u93 Z1595 93),(R Z5277 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2331 45),(R Z6632 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,(R Z4338 u103 103),Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),Z5302,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6664,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z3521,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1091,(R (R Z4742 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1827,Z5607,Z1827,Z1827⟩,⟨(R u49 Z2526 49),Z7045,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z3741,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨Z1345,(R (R Z4937 u12 12) u76 76),Z1345,Z1345⟩,⟨Z1976,(R Z6002 u108 108),Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R Z4051 u12 12) u76 76),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1470 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2182,(R (R Z6404 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z7738,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z4476,Z958,Z958⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5374 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2393 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z251,Z3594,Z251,Z251⟩,⟨(R Z1142 u88 88),Z4815,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1851,Z5701,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z7120,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3797,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1364,(R (R Z4955 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2035,Z6080,Z2035,Z2035⟩,⟨Z2764,(R (R Z7575 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4085 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2209,(R (R Z6464 u24 24) u88 88),Z2209,Z2209⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z4593,Z998,Z998⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),Z6857,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3644,Z285,Z285⟩,⟨Z1191,Z4869,Z1191,Z1191⟩,⟨(R u109 Z1917 109),(R Z5767 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2605 113),Z7249,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1395,(R (R Z4973 u12 12) u76 76),Z1395,Z1395⟩,⟨(R Z2077 u103 103),Z6196,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2807,(R (R Z7646 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4108 u12 12) u56 56) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5084 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2253,Z6512,Z2253,Z2253⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),(R Z4660 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z303,Z3691,Z303,Z303⟩,⟨(R u93 Z1293 93),(R (R (R Z4917 u12 12) u56 56) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z5938,Z1956,Z1956⟩,⟨Z2660,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R Z508 u76 76),Z3883,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1418,(R (R Z4993 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2133,Z6284,Z2133,Z2133⟩,⟨Z2872,(R (R Z7680 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4254,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5177,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),(R Z6574 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3298 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z4366,Z924,Z924⟩,⟨(R u128 Z1639 128),Z5322,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2356 109),Z6696,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),Z3533,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨Z1114,(R (R Z4746 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1831,(R Z5613 u56 56),Z1831,Z1831⟩,⟨(R u49 Z2530 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨Z1350,(R (R Z4941 u12 12) u76 76),Z1350,Z1350⟩,⟨Z1984,Z6016,Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z7524 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z564 u67 67),(R (R Z4062 u12 12) u76 76),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u29 Z1475 29),(R (R (R Z5017 u12 12) u56 56) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2186 u108 108),Z6428,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z2964 62),(R Z7748 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z4500 u56 56),Z969,Z969⟩,⟨Z1733,Z5381,Z1733,Z1733⟩,⟨(R u45 Z2397 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z262,Z3616,Z262,Z262⟩,⟨Z1146,Z4827,Z1146,Z1146⟩,⟨Z1860,(R Z5725 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2577 49),(R Z7138 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3813,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1375,(R (R Z4959 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2048,Z6104,Z2048,Z2048⟩,⟨Z2776,(R Z7612 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2231,(R (R Z6472 u24 24) u88 88),Z2231,Z2231⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4604,Z1005,Z1005⟩,⟨Z1760,(R Z5487 u103 103),Z1760,Z1760⟩,⟨(R u80 Z2470 80),(R Z6865 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨(R Z1196 u88 88),(R (R Z4905 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1931,(R Z5785 u56 56),Z1931,Z1931⟩,⟨(R u113 Z2615 113),(R Z7265 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨Z1402,(R (R Z4979 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2082,Z6216,Z2082,Z2082⟩,⟨Z2822,(R (R (R Z7660 u24 24) u88 88) u108 108),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4120 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1531 93),Z5127,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6534,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3042⟩⟩,⟨⟨⟨Z147,Z3462,Z147,Z147⟩,⟨(R Z1040 u88 88),(R Z4696 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5552,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u113 Z2512 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3706,Z315,Z315⟩,⟨Z1315,(R (R Z4923 u12 12) u76 76),Z1315,Z1315⟩,⟨Z1962,Z5968,Z1962,Z1962⟩,⟨Z2664,(R (R Z7340 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z512,Z3946,Z512,Z512⟩,⟨Z1440,(R (R Z4997 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2144,(R (R Z6354 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u128 Z2880 128),Z7691,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4274,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5203,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),Z6588,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u124 Z3308 124) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,Z4382,Z929,Z929⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5335,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2362 109),Z6755,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z4763,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1835,Z5658,Z1835,Z1835⟩,⟨(R u113 Z2550 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3765,Z366,Z366⟩,⟨Z1354,(R (R Z4945 u12 12) u76 76),Z1354,Z1354⟩,⟨Z1993,Z6040,Z1993,Z1993⟩,⟨Z2734,(R Z7550 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4073 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2191,(R (R Z6450 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u124 Z2976 124),(R Z7769 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z985 u67 67),Z4550,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1737,(R Z5391 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2421 109),Z6840,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z268,Z3620,Z268,Z268⟩,⟨Z1164,Z4849,Z1164,Z1164⟩,⟨Z1867,Z5733,Z1867,Z1867⟩,⟨(R u49 Z2587 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3824,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z4965 u12 12) u76 76),Z1381,Z1381⟩,⟨(R Z2055 u56 56),(R (R Z6122 u24 24) u88 88),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2783,(R (R (R Z7636 u24 24) u88 88) u108 108),Z2783,Z2783⟩⟩,⟨⟨Z722,(R (R Z4098 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R (R Z5047 u12 12) u56 56) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2236 u108 108),(R (R Z6480 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨Z87,Z3399,Z87,Z87⟩,⟨Z1019,(R Z4630 u103 103),Z1019,Z1019⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6905 u24 24) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z293,Z3668,Z293,Z293⟩,⟨Z1254,(R (R Z4909 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1940,(R Z5798 u56 56),Z1940,Z1940⟩,⟨Z2628,Z7310,Z2628,Z2628⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨Z1407,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2096 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2836 u103 103),(R (R (R Z7668 u24 24) u88 88) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z812 80),Z4156,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1553,Z5151,Z1553,Z1553⟩,⟨(R u45 Z2303 45),(R Z6542 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨Z164,Z3489,Z164,Z164⟩,⟨(R u29 Z1057 29),(R (R Z4734 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,Z5580,Z1819,Z1819⟩,⟨(R u113 Z2516 113),Z6993,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z323,Z3726,Z323,Z323⟩,⟨Z1327,(R (R Z4927 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1967,(R (R Z5984 u24 24) u88 88),Z1967,Z1967⟩,⟨(R u124 Z2668 124),(R Z7494 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,⟨(R u124 Z1446 124),(R (R Z5003 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2152,Z6368,Z2152,Z2152⟩,⟨(R u49 Z2895 49),(R Z7705 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5262,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2328 109),(R Z6604 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4452,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5346,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z4792,Z1128,Z1128⟩,⟨Z1845,Z5667,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3773,Z380,Z380⟩,⟨Z1358,(R (R Z4951 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2001,(R (R Z6056 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u62 Z2752 62),(R (R Z7570 u24 24) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z671,(R (R Z4079 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1490 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2197,(R (R Z6457 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u124 Z2988 124),(R Z7797 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R Z4576 u56 56),Z991,Z991⟩,⟨Z1752,(R Z5404 u56 56),Z1752,Z1752⟩,⟨Z2440,(R Z6849 u108 108),Z2440,Z2440⟩⟩,⟨⟨Z281,Z3637,Z281,Z281⟩,⟨(R Z1172 u24 24),Z4859,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z1873 45),Z5754,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R (R Z4969 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2069,Z6184,Z2069,Z2069⟩,⟨Z2787,(R (R Z7641 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4104 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z5078,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2240 u108 108),(R (R Z6488 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3427,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,(R Z4648 u103 103),Z1029,Z1029⟩,⟨Z1784,Z5527,Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z297,Z3680,Z297,Z297⟩,⟨(R u93 Z1281 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,(R (R Z5824 u56 56) u103 103),Z1948,Z1948⟩,⟨(R Z2652 u60 60),(R (R Z7332 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1411,(R (R (R Z4987 u12 12) u56 56) u76 76),Z1411,Z1411⟩,⟨(R u109 Z2116 109),Z6264,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R (R Z7674 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z819 80),Z4210,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1557 29),Z5160,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨Z179,Z3498,Z179,Z179⟩,⟨(R u93 Z1077 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨Z2522,Z7014,Z2522,Z2522⟩⟩,⟨⟨Z329,Z3733,Z329,Z329⟩,⟨Z1341,(R (R Z4931 u12 12) u76 76),Z1341,Z1341⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨Z2673,(R (R Z7504 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z550,Z4024,Z550,Z550⟩,⟨(R u124 Z1454 124),(R (R Z5007 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2170,Z6392,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z7734 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z894,Z4326,Z894,Z894⟩,⟨Z1604,(R Z5281 u56 56),Z1604,Z1604⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6636 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u124 Z3295 124) 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,Z4346,Z921,Z921⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5306,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6668,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z3525,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1095,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1095,Z1095⟩,⟨Z1828,Z5610,Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z7054,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z3756,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨Z1347,(R (R Z4938 u12 12) u76 76),Z1347,Z1347⟩,⟨Z1978,(R Z6004 u108 108),Z1978,Z1978⟩,⟨(R u49 Z2693 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R (R Z4054 u12 12) u76 76),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2183 u108 108),Z6408,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,Z7739,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,Z4478,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5375,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2394 45),(R (R Z6821 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z255,Z3613,Z255,Z255⟩,⟨(R Z1143 u88 88),(R Z4818 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨Z2574,Z7128,Z2574,Z2574⟩⟩,⟨⟨(R u80 Z390 80),Z3799,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1368,(R (R Z4956 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2039,Z6084,Z2039,Z2039⟩,⟨Z2770,Z7588,Z2770,Z2770⟩⟩,⟨⟨Z696,(R (R Z4086 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2210,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2210,Z2210⟩,Z3012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z4596,Z999,Z999⟩,⟨Z1757,Z5443,Z1757,Z1757⟩,⟨(R (R Z2460 u16 16) u64 64),Z6860,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3645,Z286,Z286⟩,⟨Z1192,(R Z4872 u56 56),Z1192,Z1192⟩,⟨(R Z1920 u103 103),Z5768,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),Z7251,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3855,Z465,Z465⟩,⟨Z1396,(R (R Z4974 u12 12) u76 76),Z1396,Z1396⟩,⟨(R Z2078 u103 103),Z6200,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2810 u56 56),(R (R Z7652 u24 24) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4117 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),Z5087,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2263 u60 60),Z6516,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3037⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),(R Z4678 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3692,Z308,Z308⟩,⟨(R u93 Z1299 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1957,Z5942,Z1957,Z1957⟩,⟨Z2661,(R (R Z7337 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z509 u76 76),Z3884,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1424,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1424,Z1424⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨(R u128 Z2874 128),Z7688,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4262,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5182,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),(R Z6576 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3299 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z4369,Z926,Z926⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5323 u56 56),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2357 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4747 u12 12) u56 56) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1832,Z5616,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z7085,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨Z1351,(R (R Z4942 u12 12) u76 76),Z1351,Z1351⟩,⟨Z1987,Z6020,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z7529,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z618,(R (R Z4065 u12 12) u76 76),Z618,Z618⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5020 u12 12) u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2187,Z6432,Z2187,Z2187⟩,⟨(R u62 Z2965 62),(R Z7749 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z4510,Z971,Z971⟩,⟨Z1734,Z5383,Z1734,Z1734⟩,⟨(R u45 Z2398 45),Z6830,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z263,Z3617,Z263,Z263⟩,⟨(R Z1147 u88 88),Z4829,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,(R Z5726 u103 103),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z7149,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3820,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1376,(R (R Z4960 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2052,Z6108,Z2052,Z2052⟩,⟨Z2779,(R (R Z7633 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1499 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2232,(R (R Z6474 u24 24) u88 88),Z2232,Z2232⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z4618,Z1009,Z1009⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6866 u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z290,Z3661,Z290,Z290⟩,⟨(R Z1197 u88 88),(R (R Z4906 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1934,(R Z5789 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2616 113),Z7266,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3868,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1403,(R (R Z4980 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨Z2828,(R (R Z7661 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z806 80),Z4126,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),Z5128,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3044⟩⟩,⟨⟨⟨Z148,Z3464,Z148,Z148⟩,⟨(R Z1041 u88 88),Z4706,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1815 u67 67),(R Z5555 u56 56),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2513 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z318,Z3710,Z318,Z318⟩,⟨Z1321,(R (R Z4924 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨(R u124 Z2665 124),(R Z7355 u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z524,(R (R Z3974 u12 12) u76 76),Z524,Z524⟩,⟨Z1441,(R (R (R Z4998 u12 12) u56 56) u76 76),Z1441,Z1441⟩,⟨Z2146,(R (R Z6356 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u128 Z2883 128),Z7697,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4275,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),Z6592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u124 Z3309 124) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,Z4402,Z930,Z930⟩,⟨Z1659,(R Z5336 u56 56),Z1659,Z1659⟩,⟨(R u109 Z2364 109),Z6756,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,Z4775,Z1120,Z1120⟩,⟨Z1836,Z5663,Z1836,Z1836⟩,⟨(R u113 Z2551 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3767,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1355,(R (R Z4946 u12 12) u76 76),Z1355,Z1355⟩,⟨Z1996,Z6045,Z1996,Z1996⟩,⟨(R u62 Z2742 62),(R (R Z7567 u24 24) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4074 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2192,(R (R Z6452 u24 24) u88 88),Z2192,Z2192⟩,⟨Z2982,Z7770,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u67 67),Z4556,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1749,(R Z5392 u103 103),Z1749,Z1749⟩,⟨(R u109 Z2424 109),(R Z6841 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z275,Z3632,Z275,Z275⟩,⟨Z1167,Z4850,Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5738,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2588 49),Z7213,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z4966 u12 12) u76 76),Z1382,Z1382⟩,⟨(R Z2056 u56 56),(R (R Z6124 u24 24) u88 88),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2784 u126 126),(R (R Z7637 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z724,(R (R Z4101 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1503 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2237 u108 108),(R (R Z6482 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R Z4632 u103 103),Z1023,Z1023⟩,⟨Z1770,Z5510,Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z6909,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z294,Z3672,Z294,Z294⟩,⟨(R u29 Z1255 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R (R Z2649 u56 56) u60 60),Z7311,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z495,Z3876,Z495,Z495⟩,⟨Z1408,(R (R Z4984 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2107,(R (R Z6248 u24 24) u88 88),Z2107,Z2107⟩,⟨(R Z2837 u103 103),(R (R (R Z7670 u24 24) u88 88) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4176 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),Z5152,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6544 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3493,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1065,(R (R Z4735 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R Z6994 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z324,Z3729,Z324,Z324⟩,⟨Z1329,(R (R Z4928 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1968,Z5988,Z1968,Z1968⟩,⟨(R u124 Z2669 124),(R (R Z7501 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4010,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u124 Z1448 124),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2153,(R Z6376 u108 108),Z2153,Z2153⟩,⟨(R u49 Z2901 49),Z7706,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4316,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5263,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z6616,Z2329,Z2329⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R Z4454 u56 56),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5358,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),(R Z6811 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3587,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,Z4798,Z1138,Z1138⟩,⟨Z1847,Z5671,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3774,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1359,(R (R Z4952 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨(R u62 Z2754 62),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4080 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2198,(R (R Z6458 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2992,(R Z7798 u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4586,Z992,Z992⟩,⟨Z1753,Z5411,Z1753,Z1753⟩,⟨Z2446,Z6850,Z2446,Z2446⟩⟩,⟨⟨Z282,Z3639,Z282,Z282⟩,⟨Z1186,(R Z4860 u103 103),Z1186,Z1186⟩,⟨Z1894,(R Z5757 u56 56),Z1894,Z1894⟩,⟨(R u113 Z2602 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,(R (R Z4970 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2071,(R (R Z6186 u24 24) u88 88),Z2071,Z2071⟩,⟨Z2801,(R (R Z7643 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z750,(R (R (R Z4105 u12 12) u56 56) u76 76),Z750,Z750⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5080 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2241,Z6496,Z2241,Z2241⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3430,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨Z1786,Z5531,Z1786,Z1786⟩,⟨(R u49 Z2505 49),Z6949,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3684,Z298,Z298⟩,⟨(R u93 Z1286 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,(R Z5827 u103 103),Z1951,Z1951⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7333 u24 24) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,⟨Z1412,(R (R Z4990 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u109 Z2121 109),(R Z6268 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2868 128),(R (R Z7675 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z823 80),Z4214,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1564 29),Z5164,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z6560,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨Z180,Z3500,Z180,Z180⟩,⟨(R u93 Z1082 93),(R (R Z4739 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5599,Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R Z7017 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1342,(R (R Z4932 u12 12) u76 76),Z1342,Z1342⟩,⟨Z1973,Z5996,Z1973,Z1973⟩,⟨(R u124 Z2674 124),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,⟨(R u124 Z1457 124),(R (R (R Z5008 u12 12) u56 56) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2171,Z6396,Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z7735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z906,Z4332,Z906,Z906⟩,⟨Z1606,(R Z5286 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2333 45),(R Z6640 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u124 Z3296 124) 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z4350,Z922,Z922⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5309 u56 56),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2338 45),Z6680,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z190 u67 67),Z3528,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1102,(R (R Z4744 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1829,Z5611,Z1829,Z1829⟩,⟨(R u49 Z2528 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z3758,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨Z1348,(R (R Z4939 u12 12) u76 76),Z1348,Z1348⟩,⟨Z1980,Z6008,Z1980,Z1980⟩,⟨(R u113 Z2708 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R (R Z4055 u12 12) u76 76),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2184 u108 108),Z6412,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,(R Z7741 u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3324,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z960,Z4494,Z960,Z960⟩,⟨Z1712,Z5376,Z1712,Z1712⟩,⟨(R u45 Z2395 45),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3614,Z256,Z256⟩,⟨(R Z1144 u88 88),Z4819,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨Z2575,Z7129,Z2575,Z2575⟩⟩,⟨⟨Z392,Z3800,Z392,Z392⟩,⟨Z1369,(R (R Z4957 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2041,Z6092,Z2041,Z2041⟩,⟨Z2772,Z7589,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4088 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2229,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2229,Z2229⟩,Z3016⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z4598,Z1003,Z1003⟩,⟨Z1758,Z5444,Z1758,Z1758⟩,⟨(R (R Z2461 u16 16) u64 64),Z6861,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3647,Z287,Z287⟩,⟨Z1193,(R (R Z4879 u56 56) u103 103),Z1193,Z1193⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z7257,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z3857,Z466,Z466⟩,⟨Z1400,(R (R (R Z4975 u12 12) u56 56) u76 76),Z1400,Z1400⟩,⟨(R Z2080 u103 103),(R Z6208 u108 108),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2817,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4118 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1528 93),Z5108,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6524,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),(R Z4680 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1812 u103 103),Z5545,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2510 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z309,Z3694,Z309,Z309⟩,⟨Z1304,(R (R Z4921 u12 12) u76 76),Z1304,Z1304⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R u124 Z2662 124),(R (R Z7338 u24 24) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4995 u12 12) u76 76),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2139,Z6352,Z2139,Z2139⟩,⟨(R u128 Z2877 128),Z7689,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4266,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1569 29),Z5186,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3300 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,Z4374,Z927,Z927⟩,⟨(R u80 Z1644 80),Z5330,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2359 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3540,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1117 u24 24),(R (R Z4750 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1833,Z5642,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z7088 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3763,Z357,Z357⟩,⟨Z1352,(R (R Z4943 u12 12) u76 76),Z1352,Z1352⟩,⟨Z1989,Z6024,Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z7532 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4069 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2188 u108 108),Z6436,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2970 u60 60),(R Z7750 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z4518,Z980,Z980⟩,⟨Z1735,Z5385,Z1735,Z1735⟩,⟨(R u109 Z2409 109),Z6831,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z265,Z3618,Z265,Z265⟩,⟨Z1148,Z4838,Z1148,Z1148⟩,⟨(R Z1865 u108 108),(R Z5727 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2579 49),(R Z7154 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨Z1378,(R (R Z4961 u12 12) u76 76),Z1378,Z1378⟩,⟨(R Z2053 u56 56),Z6116,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2781 u126 126),(R (R Z7634 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4094 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1500,(R (R (R Z5043 u12 12) u56 56) u76 76),Z1500,Z1500⟩,⟨Z2233,(R (R Z6476 u24 24) u88 88),Z2233,Z2233⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,(R Z4624 u103 103),Z1017,Z1017⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨(R u80 Z2476 80),(R (R Z6889 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z291,Z3663,Z291,Z291⟩,⟨(R Z1198 u88 88),(R (R Z4907 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,(R (R Z5792 u56 56) u103 103),Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z7269,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3873,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1404,(R (R Z4981 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u45 Z2084 45),Z6228,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R (R Z7662 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z807 80),Z4146,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),Z5143,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),Z6538,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3051⟩⟩,⟨⟨⟨Z160,Z3465,Z160,Z160⟩,⟨Z1042,Z4708,Z1042,Z1042⟩,⟨(R (R Z1817 u67 67) u103 103),Z5558,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2514 113),Z6984,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3716,Z320,Z320⟩,⟨Z1322,(R (R Z4925 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1964,Z5980,Z1964,Z1964⟩,⟨Z2666,(R (R Z7489 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z525,(R (R Z3975 u12 12) u76 76),Z525,Z525⟩,⟨(R u124 Z1443 124),(R (R Z5001 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2150,Z6360,Z2150,Z2150⟩,⟨(R Z2889 u88 88),(R Z7698 u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5248,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3310 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4418,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5340,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2381 u126 126),(R (R Z6794 u24 24) u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1121 u24 24),(R Z4776 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,(R Z5664 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3769,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1356,(R (R Z4947 u12 12) u76 76),Z1356,Z1356⟩,⟨Z1998,Z6052,Z1998,Z1998⟩,⟨(R u62 Z2743 62),(R (R Z7568 u24 24) u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4077 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R (R (R Z5025 u12 12) u56 56) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2193,(R (R Z6454 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u124 Z2986 124),(R Z7776 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z988 u67 67),Z4568,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1750,(R (R Z5393 u56 56) u103 103),Z1750,Z1750⟩,⟨(R Z2433 u103 103),Z6842,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z276,Z3633,Z276,Z276⟩,⟨(R Z1169 u24 24),(R Z4851 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u108 108),Z5746,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2589 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z4967 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2067,Z6172,Z2067,Z2067⟩,⟨(R Z2785 u126 126),(R (R Z7639 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4102 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5053 u12 12) u56 56) u76 76),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2238 u108 108),(R (R Z6484 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1024,(R (R Z4636 u56 56) u103 103),Z1024,Z1024⟩,⟨Z1782,(R Z5513 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2492 49),Z6918,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z295,Z3675,Z295,Z295⟩,⟨(R u29 Z1267 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,(R Z5813 u56 56),Z1945,Z1945⟩,⟨(R (R Z2650 u56 56) u60 60),Z7318,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z502,Z3877,Z502,Z502⟩,⟨Z1409,(R (R Z4985 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 Z2110 109),Z6252,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2838 u103 103),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z817 80),Z4194,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1555 29),Z5156,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z6548,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3495,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1070 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5590 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R Z7009 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z325,Z3730,Z325,Z325⟩,⟨Z1335,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1335,Z1335⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u124 Z2671 124),(R (R Z7502 u24 24) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4012,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1450,(R (R Z5005 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2156,Z6384,Z2156,Z2156⟩,⟨(R u49 Z2907 49),(R Z7712 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5269 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2330 45),Z6620,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R Z4456 u56 56),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z244,Z3589,Z244,Z244⟩,⟨Z1139,(R Z4805 u103 103),Z1139,Z1139⟩,⟨Z1848,Z5679,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3793,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1360,(R (R Z4953 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2032,(R Z6074 u108 108),Z2032,Z2032⟩,⟨(R Z2757 u56 56),(R (R Z7572 u24 24) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4082 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2199,(R (R Z6460 u24 24) u88 88),Z2199,Z2199⟩,⟨(R Z2997 u126 126),(R Z7800 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z4588,Z993,Z993⟩,⟨Z1754,(R Z5414 u56 56),Z1754,Z1754⟩,⟨(R Z2456 u64 64),Z6853,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,⟨Z1187,Z4863,Z1187,Z1187⟩,⟨(R u109 Z1905 109),(R Z5762 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3850,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1388,Z1388⟩,⟨Z2072,(R (R Z6188 u24 24) u88 88),Z2072,Z2072⟩,⟨Z2802,(R (R Z7644 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4106 u12 12) u56 56) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5081,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2243,Z6500,Z2243,Z2243⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨Z1787,Z5533,Z1787,Z1787⟩,⟨(R u113 Z2506 113),(R Z6952 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z3689,Z299,Z299⟩,⟨(R u93 Z1287 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,(R Z5831 u103 103),Z1953,Z1953⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7334 u24 24) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,(R (R Z4991 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z6272,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R (R Z7676 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4218,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5166 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),Z6564,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨⟨Z183,Z3505,Z183,Z183⟩,⟨(R u93 Z1083 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R Z5600 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z7039,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3738,Z340,Z340⟩,⟨Z1343,(R (R (R Z4933 u12 12) u56 56) u76 76),Z1343,Z1343⟩,⟨Z1974,Z6000,Z1974,Z1974⟩,⟨Z2677,(R (R Z7506 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,⟨(R Z1460 u76 76),(R (R Z5011 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2179,(R (R Z6401 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z7736,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z907,Z4334,Z907,Z907⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5287 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2334 45),(R Z6644 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3237 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38265 ok38265)

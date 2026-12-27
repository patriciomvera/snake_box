import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22216 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 7379562407478526738462) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 93091568025198314593337364) (lf 1044942876092203076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810643) (lf 66528440393833)) (node (node (lf 1155085) (lf 7822320306140008218676) (lf 1155085) (lf 1155085)) (node (lf 2056371) (lf 7305577260705321746440) (lf 2056371) (lf 2056371)) (lf 15906676901) (lf 3326217)) (node (node (lf 3825393673) (lf 1130531059214909452) (lf 3825393673) (lf 3825393673)) (node (lf 1035945575462789254) (lf 91268994875406) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104127639757) (lf 3391829)) (node (node (lf 103915728511141) (lf 891802896575283236) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 130853024677926) (lf 1712209) (lf 1712209)) (lf 1085498367919587504) (lf 1753174))) (node (node (node (lf 2483200005) (lf 138550143057966) (lf 2483200005) (lf 2483200005)) (node (lf 31339772698647) (lf 1071965573368102982) (lf 31339772698647) (lf 31339772698647)) (lf 794717) (lf 1121531563521933496)) (node (node (lf 783713206178758790) (lf 9150666047623862812768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980091061) (lf 130851011411976) (lf 16980091061) (lf 16980091061)) (lf 15638257863) (lf 3408159)) (node (node (lf 10671546511) (lf 882790748645785614) (lf 10671546511) (lf 10671546511)) (node (lf 128107132035271) (lf 8559964871516177481748) (lf 128107132035271) (lf 128107132035271)) (lf 9298226494919463764140) (lf 3514795)) (node (node (lf 25841409253391) (lf 1130517866820010022) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 129754720993336) (lf 5839167571) (lf 5839167571)) (lf 66528305913909) (lf 98967723868206))) (node (node (node (lf 1543577607) (lf 131954818023496) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925158) (lf 1130538760359821392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 210014640652350)) (node (node (lf 5704687637) (lf 1130512367248523272) (lf 5704687637) (lf 5704687637)) (node (lf 1581121) (lf 8781316788803793485836) (lf 1581121) (lf 1581121)) (lf 13282196226605860044872) (lf 3457325)) (node (node (lf 98967590576260) (lf 882790749048438804) (lf 98967590576260) (lf 98967590576260)) (node (lf 15772246155) (lf 108861583835156) (lf 15772246155) (lf 15772246155)) (lf 62129856946281) (lf 3309941)) (node (node (lf 8781505959783715618958) (lf 891809493645049904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117112149942421) (lf 129755660517446) (lf 117112149942421) (lf 117112149942421)) (lf 136905641074869) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (node (lf 136351858475188) (lf 1130534364192292972) (lf 136351858475188) (lf 136351858475188)) (lf 1876069) (lf 3162371)) (node (node (lf 47830836371475) (lf 738675560435449868) (lf 47830836371475) (lf 47830836371475)) (node (lf 125907840344261) (lf 101164465455116) (lf 125907840344261) (lf 125907840344261)) (lf 13355938164705535279146) (lf 3408193)) (node (node (lf 1035927981531652230) (lf 828747553654112278) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 127553416003606) (lf 114912724033677) (lf 114912724033677)) (lf 7584161873) (lf 95668115193886)) (node (node (lf 131954281685166) (lf 936849887965347896) (lf 131954281685166) (lf 131954281685166)) (node (lf 135804116164807) (lf 8781713156148537688168) (lf 135804116164807) (lf 135804116164807)) (lf 113038991888536552793096246) (lf 131955086458956)))) (node (node (node (node (lf 1138823) (lf 9298059819944828796958) (lf 1138823) (lf 1138823)) (node (lf 103916265447573) (lf 1130534361507938372) (lf 103916265447573) (lf 103916265447573)) (lf 1827027) (lf 66528440295481)) (node (node (lf 112711552835717) (lf 7896107289032050409536) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227824150015983770) (lf 82472499068936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892455) (lf 3211535)) (node (node (lf 153935386148872) (lf 1098963530625744908) (lf 153935386148872) (lf 153935386148872)) (node (lf 57729259987013) (lf 108861181181966) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823949) (lf 3408215)) (node (node (lf 130303739076749) (lf 1062939682415673380) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965257) (lf 8707746005082144538672) (lf 7583965257) (lf 7583965257)) (lf 1085497268139327664) (lf 2064508))) (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 1107994370387132486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369933) (lf 2056435)) (node (node (lf 95668115988614) (lf 1130480481410842632) (lf 95668115988614) (lf 95668115988614)) (node (lf 4228309039) (lf 5460875833932270125068) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 3522847)) (node (node (lf 1573022) (lf 936833944174329870) (lf 1573022) (lf 1573022)) (node (lf 114912455598217) (lf 96766955749396) (lf 114912455598217) (lf 114912455598217)) (lf 7584210991) (lf 3211625)) (node (node (lf 91277957943850287122169870) (lf 1130531060959739942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 108864805060676) (lf 14430134419) (lf 14430134419)) (lf 112434528969722038816768052) (lf 112161863598126))) (node (node (node (lf 4764852231) (lf 123158993305676) (lf 4764852231) (lf 4764852231)) (node (lf 9076653868811560468630) (lf 16846258284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958095056) (lf 1024065)) (node (node (lf 116558232961156) (lf 1044920334828765192) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575601) (lf 6493929530858903093260) (lf 12953575601) (lf 12953575601)) (lf 136904835915977) (lf 3178801)) (node (node (lf 1026919682631049348) (lf 936833944576983060) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 42336231399437) (lf 129752305074196) (lf 42336231399437) (lf 42336231399437)) (lf 7584211049) (lf 3187075)) (node (node (lf 62125695688749) (lf 11812429872) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470204565) (lf 127557308317776) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513076) (lf 136351656640566))) (node (node (node (lf 4899020807) (lf 9150395803058917769260) (lf 4899020807) (lf 4899020807)) (node (lf 1414164371881738282) (lf 1108016360619688046) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7047258149) (lf 3293443)) (node (node (lf 118209782145171) (lf 1130500272888872972) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284611965060) (lf 8707745985290935238668) (lf 954875284611965060) (lf 954875284611965060)) (lf 9224444023324234301610) (lf 3227973)) (node (node (lf 15772000427) (lf 936833944711200790) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 8781695096670051434518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111225344864161882050265136) (lf 112160789856286)) (node (node (lf 12282405043) (lf 1130531062167699512) (lf 12282405043) (lf 12282405043)) (lf 122609976533143) (lf 136905775440055) (lf 136353669906516)))) (node (node (node (node (lf 1089541) (lf 116559775957036) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 1130538759554515012) (lf 134702322458773) (lf 134702322458773)) (lf 1728715) (lf 8121032761)) (node (node (lf 112161729912970) (lf 9298276011418640646208) (lf 112161729912970) (lf 112161729912970)) (node (lf 8389107765) (lf 101164197019656) (lf 8389107765) (lf 8389107765)) (lf 7047274535) (lf 3424537)) (node (node (lf 156136825323532) (lf 698139315632504846) (lf 156136825323532) (lf 156136825323532)) (node (lf 57729259986953) (lf 129751902421006) (lf 57729259986953) (lf 57729259986953)) (lf 132507057627309) (lf 3359067)) (node (node (lf 8707709976289488486540) (lf 792724804284579878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078755400) (lf 129754184122416) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443662515) (lf 105564659515436))) (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 1044949473161969744) (lf 101717107859607) (lf 101717107859607)) (lf 15101305037) (lf 14020088509751603462204)) (node (node (lf 14161191059) (lf 1130485978969063432) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 8707502790911056789516) (lf 516143) (lf 516143)) (lf 9076870068535266164902) (lf 3260709)) (node (node (lf 1351717) (lf 1044920335231418382) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 101165002326036) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192058031) (lf 3457387)) (node (node (lf 105015240155279) (lf 1098969578946330662) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327135158293) (lf 129755526299716) (lf 64327135158293) (lf 64327135158293)) (lf 136905641320629) (lf 136351119769646))) (node (node (node (lf 9597689991) (lf 131955623329876) (lf 9597689991) (lf 9597689991)) (node (lf 66524816023607) (lf 16510050422) (lf 66524816023607) (lf 66524816023607)) (lf 1594336947366314084) (lf 925793)) (node (node (lf 116560313360516) (lf 1130534357481406472) (lf 116560313360516) (lf 116560313360516)) (node (lf 869299194305118384) (lf 7305649320498383061004) (lf 869299194305118384) (lf 869299194305118384)) (lf 136905372803273) (lf 3391797)) (node (node (lf 1324114369164140550) (lf 1130533258775068692) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59928551661581) (lf 96767089967126) (lf 59928551661581) (lf 59928551661581)) (lf 7584210993) (lf 3539325)) (node (node (lf 1369155863667154990) (lf 1130533260654116912) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098995421161226388) (lf 130857453863016) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298276040562678857908) (lf 138551351017536))) (node (node (node (lf 109960357789828) (lf 7822320301741961707564) (lf 109960357789828) (lf 109960357789828)) (node (lf 1548443) (lf 6493884492663606050824) (lf 1548443) (lf 1548443)) (lf 7852564517) (lf 3482023)) (node (node (lf 118209782145159) (lf 1130511268005314572) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 3293511)) (node (node (lf 1417261) (lf 1130533258909286422) (lf 1417261) (lf 1417261)) (node (lf 5436432455) (lf 8560181053094384680996) (lf 5436432455) (lf 5436432455)) (lf 132507192074449) (lf 1409068)) (node (node (lf 16308953267) (lf 1130537659237564472) (lf 16308953267) (lf 16308953267)) (lf 1108007568553951382) (lf 1117028513516142806) (lf 138554572243056)))) (node (node (node (node (lf 4630585349) (lf 109962840309806) (lf 4630585349) (lf 4630585349)) (node (lf 9002839869819446395028) (lf 16845946950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1663131) (lf 136905641238713)) (node (node (lf 3154370575) (lf 9150666034429723279432) (lf 3154370575) (lf 3154370575)) (node (lf 12953559221) (lf 114358336749576) (lf 12953559221) (lf 12953559221)) (lf 7986798631) (lf 3473693)) (node (node (lf 1302559) (lf 1130494775464869902) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 6051207677487115059220) (lf 57729796874249) (lf 57729796874249)) (lf 9298240007368016167116) (lf 3539291)) (node (node (lf 26941189349415) (lf 1130511269750145062) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 8781713125362212110384) (lf 132506252353737) (lf 132506252353737)) (lf 9224480056519836713138) (lf 123156845821996))) (node (node (node (lf 13221798021) (lf 112163608428616) (lf 13221798021) (lf 13221798021)) (node (lf 135801968418967) (lf 1130534362313244752) (lf 135801968418967) (lf 135801968418967)) (lf 16980353229) (lf 1139548161054572732)) (node (node (lf 5704425491) (lf 1130504670667014152) (lf 5704425491) (lf 5704425491)) (node (lf 12953575583) (lf 6789068428839538032652) (lf 12953575583) (lf 12953575583)) (lf 108807751488355205487820872) (lf 3227943)) (node (node (lf 1315106070263537668) (lf 738675560972320788) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1044949476249731208) (lf 107762072190996) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131957436268718) (lf 3457393)) (node (node (lf 7010555477762724118670) (lf 828759098861748272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879316) (lf 8781713136357328388164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104933028053) (lf 112162266251316))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (node (lf 136901614297269) (lf 1130534363923857512) (lf 136901614297269) (lf 136901614297269)) (lf 1925351) (lf 8389599329)) (node (node (lf 3691241495) (lf 698136016963354636) (lf 3691241495) (lf 3691241495)) (node (lf 11953868503918762827780) (lf 7305658327697637818380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1117020816129425608) (lf 3424567)) (node (node (lf 100067236438150) (lf 738675561106538518) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912724082885) (lf 107762206408726) (lf 114912724082885) (lf 114912724082885)) (lf 62129722695729) (lf 3473791)) (node (node (lf 132504104607919) (lf 882806692436803640) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426781003799) (lf 134156257230956) (lf 65426781003799) (lf 65426781003799)) (lf 66528440148023) (lf 131954818023496))) (node (node (node (lf 1006739467) (lf 8855337970971087274030) (lf 1006739467) (lf 1006739467)) (node (lf 1564827) (lf 8781289765007005958152) (lf 1564827) (lf 1564827)) (lf 15638241477) (lf 3178761)) (node (node (lf 963870385950048390) (lf 1130517865075179532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023044231) (lf 9003074034455920082956) (lf 127008023044231) (lf 127008023044231)) (lf 110016824868412175078228012) (lf 3457359)) (node (node (lf 59926403915789) (lf 747687708499165220) (lf 59926403915789) (lf 59926403915789)) (node (lf 5033746447) (lf 135250937036836) (lf 5033746447) (lf 5033746447)) (lf 132507057856689) (lf 1572928)) (node (node (lf 31339638579221) (lf 936856485035114564) (lf 31339638579221) (lf 31339638579221)) (lf 761931) (lf 1117028512710705334) (lf 116558836432926))))) (node (node (node (node (node (lf 1106053) (lf 7822320294045380313118) (lf 1106053) (lf 1106053)) (node (lf 101716973740197) (lf 1130531062973005892) (lf 101716973740197) (lf 101716973740197)) (lf 1810635) (lf 66528440393785)) (node (node (lf 3020005387) (lf 7896107283534492270646) (lf 3020005387) (lf 3020005387)) (node (lf 1400987) (lf 7674512142180183867400) (lf 1400987) (lf 1400987)) (lf 16443547845) (lf 3195149)) (node (node (lf 3825377289) (lf 1062934733606715404) (lf 3825377289) (lf 3825377289)) (node (lf 126458200121478) (lf 96766553096206) (lf 126458200121478) (lf 126458200121478)) (lf 139104127639725) (lf 3424597)) (node (node (lf 97318390243469) (lf 1130512369127571492) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448841) (lf 135251071254566) (lf 5436448841) (lf 5436448841)) (lf 8892402629997261095088) (lf 1835104))) (node (node (node (lf 4630683653) (lf 109963242962996) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508519) (lf 1130534361642156102) (lf 65424767508519) (lf 65424767508519)) (lf 6241820749) (lf 136905708339384)) (node (node (lf 86871016292486) (lf 9298240000213807661152) (lf 86871016292486) (lf 86871016292486)) (node (lf 16980091053) (lf 134149546344456) (lf 16980091053) (lf 16980091053)) (lf 15638257831) (lf 3440927)) (node (node (lf 12819095703) (lf 1130511268139532302) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614601) (lf 6493992585651732906004) (lf 114912455614601) (lf 114912455614601)) (lf 9298240007367613317292) (lf 3162467)) (node (node (lf 34637770711055) (lf 11141341222) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 130854232637496) (lf 14430150867) (lf 14430150867)) (lf 68727329169461) (lf 100067235512366))) (node (node (node (lf 2617319431) (lf 136352864600136) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925142) (lf 15570526312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556802128) (lf 1024121)) (node (node (lf 117110136283283) (lf 1130517864806744072) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543153) (lf 9002677717688710758412) (lf 4362543153) (lf 4362543153)) (lf 13282196226605860028488) (lf 3457327)) (node (node (lf 125356406571173) (lf 1130511268542185492) (lf 125356406571173) (lf 125356406571173)) (node (lf 128656552321162) (lf 114359142055956) (lf 128656552321162) (lf 128656552321162)) (lf 7584211053) (lf 3252619)) (node (node (lf 8781505959233624260750) (lf 1130512369932877872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 130855172161606) (lf 134704470319253) (lf 134704470319253)) (lf 139104664461525) (lf 109963377180726))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (node (lf 136352328261814) (lf 1130537662727225452) (lf 136352328261814) (lf 136352328261814)) (lf 7315726437) (lf 3187075)) (node (node (lf 47832447049751) (lf 747682759690207244) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713432342661) (lf 8781478918390379118604) (lf 112713432342661) (lf 112713432342661)) (lf 16040960235) (lf 3547567)) (node (node (lf 3154485291) (lf 882790749182656534) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 129752439291926) (lf 130306155323533) (lf 130306155323533)) (lf 7584161841) (lf 98966650126366)) (node (node (lf 131954281685164) (lf 12349300792) (lf 131954281685164) (lf 131954281685164)) (lf 118211661586583) (lf 136905775538391) (lf 136353133035596)))) (node (node (node (node (lf 1204359) (lf 95669054717996) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 1098986071620747332) (lf 101716973625493) (lf 101716973625493)) (lf 1827019) (lf 8121131113)) (node (node (lf 94567463469188) (lf 8855337980866691924032) (lf 94567463469188) (lf 94567463469188)) (node (lf 532541) (lf 90169080578056) (lf 532541) (lf 532541)) (lf 7449944167) (lf 3244303)) (node (node (lf 1302683) (lf 1130537656284774412) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 114358739402766) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823917) (lf 3424599)) (node (node (lf 6936768500368374268044) (lf 1071946881670430756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096337) (lf 108863462883376) (lf 7584096337) (lf 7584096337)) (lf 7986913395) (lf 95669054717996))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 1130538759688732742) (lf 101717107957927) (lf 101717107957927)) (lf 761933) (lf 2056427)) (node (node (lf 783713206178758790) (lf 1130481580922486792) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309023) (lf 5534662810227242549260) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 3178789)) (node (node (lf 1835166) (lf 1130517865209397262) (lf 1835166) (lf 1835166)) (node (lf 128106595131529) (lf 8560081965106489327636) (lf 128106595131529) (lf 128106595131529)) (lf 7584210991) (lf 3228009)) (node (node (lf 97318524510375) (lf 1130533259983028262) (lf 97318524510375) (lf 97318524510375)) (node (lf 1089988771796639890) (lf 114362363281476) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 112434676557187076642734132) (lf 116559910174766))) (node (node (node (lf 2617434119) (lf 131955086458956) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 15973179502) (lf 1515577) (lf 1515577)) (lf 843877) (lf 991345)) (node (node (lf 116560313360530) (lf 1130531058946473992) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953559225) (lf 82472767504396) (lf 12953559225) (lf 12953559225)) (lf 136905372803301) (lf 3211569)) (node (node (lf 1368103) (lf 10403086356) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 130851816718356) (lf 59928820162629) (lf 59928820162629)) (lf 62129856913489) (lf 3219847)) (node (node (lf 62126769446959) (lf 16845766704) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364932) (lf 129756331606096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298276040563618382004) (lf 138550679928886))) (node (node (node (lf 4899020805) (lf 9297969755648862617644) (lf 4899020805) (lf 4899020805)) (node (lf 1564861) (lf 1130538762373087342) (lf 1564861) (lf 1564861)) (lf 7315693637) (lf 3318163)) (node (node (lf 100615985488007) (lf 828747552983023628) (lf 100615985488007) (lf 100615985488007)) (node (lf 1026932878649892996) (lf 108861046964236) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941613) (lf 3293509)) (node (node (lf 11745452171) (lf 10403102742) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 96768029491236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192107241) (lf 116558836432926)) (node (node (lf 12148170899) (lf 1130533261190987832) (lf 12148170899) (lf 12148170899)) (lf 135804116066455) (lf 136905775308983) (lf 138552693194836)))) (node (node (node (node (lf 872488965) (lf 131952938975276) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 936857584546742342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056403) (lf 136905775554793)) (node (node (lf 918828891447050372) (lf 7822338331533634011208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499757) (lf 107761266884616) (lf 499757) (lf 499757)) (lf 7449927751) (lf 3375389)) (node (node (lf 156136825651220) (lf 698140415144149006) (lf 156136825651220) (lf 156136825651220)) (node (lf 57729796874309) (lf 130851414065166) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590605) (lf 3391835)) (node (node (lf 8707709974640019669132) (lf 1130500274633703462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 130853695766576) (lf 123709085556937) (lf 123709085556937)) (lf 16577880275) (lf 109962706092076))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 1130531063778312272) (lf 135802102669479) (lf 135802102669479)) (lf 16980386013) (lf 139104664527037)) (node (node (lf 14161207443) (lf 738675560167014408) (lf 14161207443) (lf 14161207443)) (node (lf 516127) (lf 5534689831825006821388) (lf 516127) (lf 516127)) (lf 1908841) (lf 3326245)) (node (node (lf 1315079681447600132) (lf 1071941932995690510) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8560226109437932765320) (lf 8560117993903508357140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131957436268774) (lf 3195245)) (node (node (lf 131403519221903) (lf 1130537658029604902) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 130855037943876) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213) (lf 138550143057966))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (node (lf 8120639543) (lf 16846340214) (lf 8120639543) (lf 8120639543)) (lf 1892581) (lf 925761)) (node (node (lf 1237015) (lf 1098963530357309448) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 90169349013516) (lf 1613893) (lf 1613893)) (lf 9150666052579048063176) (lf 3424565)) (node (node (lf 10847144912193109417990) (lf 1071941933398343700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 100344237589254090412032012) (lf 8560081966206000955414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856716849) (lf 3359103)) (node (node (lf 1369155863667154988) (lf 1071953478740197424) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9003002017000365523092) (lf 134155988795496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543) (lf 112163608428616))) (node (node (node (lf 109960357789828) (lf 7896107278036934131756) (lf 109960357789828) (lf 109960357789828)) (node (lf 2056381) (lf 76974940848136) (lf 2056381) (lf 2056381)) (lf 6778560549) (lf 3514795)) (node (node (lf 819742003734659206) (lf 891797947766325260) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5839069255) (lf 129751768203276) (lf 5839069255) (lf 5839069255)) (lf 62129722466349) (lf 3457357)) (node (node (lf 26941055082509) (lf 1071941933532561430) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747527) (lf 114360215797796) (lf 7449747527) (lf 7449747527)) (lf 132507192074417) (lf 1425454)) (node (node (lf 1089971177462849682) (lf 1130538758749208632) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1108003719927611542) (lf 1117028513516142774) (lf 138555109113976)))) (node (node (node (node (lf 1409392645) (lf 112161863598126) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 1044943975603830854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9224371956932425629850) (lf 136905708437736)) (node (node (lf 9961448981879698046982) (lf 9298239987019668127816) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953559213) (lf 8707800026287440527368) (lf 12953559213) (lf 12953559213)) (lf 6912794663) (lf 3490077)) (node (node (lf 157234323775510) (lf 792718756098211854) (lf 157234323775510) (lf 157234323775510)) (node (lf 114912455614661) (lf 7305586274501646270484) (lf 114912455614661) (lf 114912455614661)) (lf 9298240007368016167084) (lf 3318163)) (node (node (lf 26941189316623) (lf 891803996086911014) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329734856) (lf 8707746009480191049784) (lf 123159329734856) (lf 123159329734856)) (lf 2007157) (lf 131952938975276))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642742935) (lf 1098992668690514000) (lf 105015642742935) (lf 105015642742935)) (lf 15101321431) (lf 1139548160517701820)) (node (node (lf 434197) (lf 882790748243132424) (lf 434197) (lf 434197)) (node (lf 12819292335) (lf 7305577262904345001996) (lf 12819292335) (lf 12819292335)) (lf 13282196226605860044900) (lf 3309863)) (node (node (lf 99517413499013) (lf 747682760227078164) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 8560172037099036901396) (lf 1663051) (lf 1663051)) (lf 131957436235950) (lf 3482023)) (node (node (lf 8781505959783715651750) (lf 1130504673351368752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308434414017740820) (lf 114362497499206) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139104933028021) (lf 116560312827956))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (node (lf 136902151184567) (lf 1130537662458789992) (lf 136902151184567) (lf 136902151184567)) (lf 1990887) (lf 8389599297)) (node (node (lf 5838725143) (lf 698139315498287116) (lf 5838725143) (lf 5838725143)) (node (lf 11953940561512800755716) (lf 91268860657676) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1117024664621465800) (lf 3359035)) (node (node (lf 126456052433063) (lf 747682760361295894) (lf 126456052433063) (lf 126456052433063)) (node (lf 130306155323595) (lf 8707745990788493377558) (lf 130306155323595) (lf 130306155323595)) (lf 7584194641) (lf 3506559)) (node (node (lf 132504104607917) (lf 1130511270958104632) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 135255768875116) (lf 65426780905495) (lf 65426780905495)) (lf 7986896983) (lf 136352864600136))) (node (node (node (lf 9597722763) (lf 7822239241346715402292) (lf 9597722763) (lf 9597722763)) (node (lf 2056383) (lf 6493920521460625080328) (lf 2056383) (lf 2056383)) (lf 15638241445) (lf 3211529)) (node (node (lf 963870386419851398) (lf 10403020812) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 126458200129735) (lf 5534689832924518449166) (lf 126458200129735) (lf 126458200129735)) (lf 139104396091627) (lf 3539279)) (node (node (lf 90671650296583557193433100) (lf 792723704772952100) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449665551) (lf 96768163708966) (lf 7449665551) (lf 7449665551)) (lf 132507057660081) (lf 1638472)) (node (node (lf 31339638464533) (lf 1130517868833275972) (lf 31339638464533) (lf 31339638464533)) (lf 680011) (lf 1112522164304265398) (lf 131951999451166))))) (node (node (node (node (node (lf 1138821) (lf 7896107270340352737310) (lf 1138821) (lf 1138821)) (node (lf 134702591025331) (lf 1130533261996294212) (lf 134702591025331) (lf 134702591025331)) (lf 2056413) (lf 8121147497)) (node (node (lf 5167751181) (lf 7527172407557188288576) (lf 5167751181) (lf 5167751181)) (node (lf 2056363) (lf 81372987424776) (lf 2056363) (lf 2056363)) (lf 16443547813) (lf 3244301)) (node (node (lf 153933104447496) (lf 1071941932861472780) (lf 153933104447496) (lf 153933104447496)) (node (lf 1646665) (lf 107761669537806) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 3539285)) (node (node (lf 130304007577765) (lf 11007123492) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 101166881374256) (lf 6510223437) (lf 6510223437)) (lf 1085498367919390896) (lf 1966192))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258007) (lf 1098987171132375110) (lf 65424633258007) (lf 65424633258007)) (lf 8389369941) (lf 136905574121656)) (node (node (lf 95667109314694) (lf 9298276037806919712880) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592311) (lf 135249057988616) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 3473695)) (node (node (lf 8191210140077751713934) (lf 891797947900542990) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 90169885884436) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 3195235)) (node (node (lf 61026049777679) (lf 16845684774) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 134152767569976) (lf 16309199059) (lf 16309199059)) (lf 112434676557187077582389300) (lf 105564793733166))) (node (node (node (lf 4764803079) (lf 138551887888456) (lf 4764803079) (lf 4764803079)) (node (lf 9076626847213796245654) (lf 16846225512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321425) (lf 1024113)) (node (node (lf 117110136283269) (lf 10402988040) (lf 117110136283269) (lf 117110136283269)) (node (lf 11806208975238779568176) (lf 9076464693983683182604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 136905372803303) (lf 3506479)) (node (node (lf 125355869642884) (lf 891797948303196180) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 8560226080294565445652) (lf 1679437) (lf 1679437)) (lf 62129856946257) (lf 3342711)) (node (node (lf 1450033) (lf 936845489918836784) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 134153707094086) (lf 134705007206597) (lf 134705007206597)) (lf 139104664330421) (lf 112162400469046))) (node (node (node (lf 7305658333200028598407) (lf 7822203208151649861676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516147) (lf 1099009161364930670) (lf 516147) (lf 516147)) (lf 7852597349) (lf 3195139)) (node (node (lf 100615985488019) (lf 1130494775330652172) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377247941) (lf 7305793435686459179020) (lf 125908377247941) (lf 125908377247941)) (lf 15906726091) (lf 3178821)) (node (node (lf 11745468587) (lf 891797948437413910) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 130851950936086) (lf 130306960629957) (lf 130306960629957)) (lf 62129454063665) (lf 100066161770526)) (node (node (lf 1466419) (lf 16845832248) (lf 1466419) (lf 1466419)) (lf 135804116164759) (lf 136905775538359) (lf 138552156323916)))) (node (node (node (node (lf 1204363) (lf 109962706092076) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 1130537660042870852) (lf 134702591025317) (lf 134702591025317)) (lf 2056415) (lf 8121131065)) (node (node (lf 112159649513604) (lf 9298059838636526469184) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094074925) (lf 91268592222216) (lf 4094074925) (lf 4094074925)) (lf 7986815079) (lf 3375385)) (node (node (lf 1269907) (lf 1107970729880502284) (lf 1269907) (lf 1269907)) (node (lf 57729796874311) (lf 8781587005880947834894) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091597) (lf 3490135)) (node (node (lf 8707709976289488486564) (lf 1098968479434702884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 114361021104176) (lf 53331750395977) (lf 53331750395977)) (lf 16577896691) (lf 98967589650476))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669491) (lf 13959913552) (lf 135802102669491) (lf 135802102669491)) (lf 1024093) (lf 2072701)) (node (node (lf 1204243) (lf 698139315229851656) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 7305550241306580729868) (lf 516151) (lf 516151)) (lf 16577781927) (lf 3195173)) (node (node (lf 15033958558) (lf 10403037198) (lf 15033958558) (lf 15033958558)) (node (lf 128107132035209) (lf 8707655917696434176020) (lf 128107132035209) (lf 128107132035209)) (lf 909359) (lf 3309929)) (node (node (lf 97318524477583) (lf 1071947981182058534) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 8707800059272789360708) (lf 1744981) (lf 1744981)) (lf 139104933028083) (lf 117659421818926))) (node (node (node (lf 4764917767) (lf 136353133035596) (lf 4764917767) (lf 4764917767)) (node (lf 3825655861) (lf 16846274670) (lf 3825655861) (lf 3825655861)) (lf 942181) (lf 991329)) (node (node (lf 954862087049461892) (lf 1130533257969762312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559217) (lf 8559964867118130970636) (lf 12953559217) (lf 12953559217)) (lf 132506789388489) (lf 3244337)) (node (node (lf 1324087980348203014) (lf 16845537300) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535388872717) (lf 134150351650836) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913457) (lf 3416479)) (node (node (lf 11216124835161333678124) (lf 1044931880975925296) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 990909030104334484) (lf 135253889826896) (lf 990909030104334484) (lf 990909030104334484)) (lf 9150688575524852891828) (lf 112163071557696))) (node (node (node (lf 1188989884648439812) (lf 7379562415175108132908) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548467) (lf 1130538762775740532) (lf 1548467) (lf 1548467)) (lf 7315693605) (lf 3350935)) (node (node (lf 118208171532423) (lf 1130504670935449612) (lf 118208171532423) (lf 118208171532423)) (node (lf 1026937276696404100) (lf 8707754992490189996044) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 68727060930667) (lf 3342661)) (node (node (lf 15772016811) (lf 16845553686) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 8707745998485074772004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107217) (lf 136350046027806)) (node (node (lf 16308936883) (lf 1071957876786708536) (lf 16308936883) (lf 16308936883)) (lf 1108007568553951430) (lf 135805995245751) (lf 131956428636256)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 1130517868967493702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728667) (lf 136905775554745)) (node (node (lf 112161729912964) (lf 8855392028460266979400) (lf 112161729912964) (lf 112161729912964)) (node (lf 8389107757) (lf 8707745983091911983112) (lf 8389107757) (lf 8389107757)) (lf 7449927719) (lf 3391773)) (node (node (lf 156136825651212) (lf 738675560569667598) (lf 156136825651212) (lf 156136825651212)) (node (lf 44535120437257) (lf 135249460641806) (lf 44535120437257) (lf 44535120437257)) (lf 139104127590573) (lf 3440987)) (node (node (lf 8707709976289488437388) (lf 1130504672680280102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 8707908134668730171440) (lf 132505178579145) (lf 132505178579145)) (lf 16577880243) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669463) (lf 1130533262801600592) (lf 135802102669463) (lf 135802102669463)) (lf 14832804045) (lf 1139548161054703836)) (node (node (lf 7748434236364146507923) (lf 1130494775062216712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 6051198665889813790732) (lf 12953575607) (lf 12953575607)) (lf 66527500738633) (lf 3162407)) (node (node (lf 1315106070263595045) (lf 1130534357884059662) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1044945627757707400) (lf 7305793440084505690132) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080995317913796782) (lf 3244397)) (node (node (lf 131403384971431) (lf 1107976778201088038) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879364) (lf 135253084520516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104664576181) (lf 100067638165556))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (node (lf 8120639541) (lf 1130533264412213352) (lf 8120639541) (lf 8120639541)) (lf 1925349) (lf 794689)) (node (node (lf 2080563219) (lf 1130537656016338952) (lf 2080563219) (lf 2080563219)) (node (lf 46734412161093) (lf 8707601870102859120652) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621465828) (lf 3359031)) (node (node (lf 100617059360903) (lf 1098963531162615828) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947084) (lf 8781442895090918227990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194665) (lf 3383707)) (node (node (lf 106114751783085) (lf 1130534360165761072) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653250196) (lf 135255500439656) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147507) (lf 116561655005256))) (node (node (node (lf 13422895238) (lf 9298276000423524368428) (lf 13422895238) (lf 13422895238)) (node (lf 1564851) (lf 8559919828922833928200) (lf 1564851) (lf 1564851)) (lf 15906709733) (lf 3547567)) (node (node (lf 963857191810515078) (lf 1130512367516958732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12027736550504451858438) (lf 134149814779916) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 68726792233005) (lf 3359055)) (node (node (lf 59926672416805) (lf 1098963531296833558) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436399631) (lf 127554355527716) (lf 5436399631) (lf 5436399631)) (lf 132507191877809) (lf 1474612)) (node (node (lf 1482805) (lf 891820488761327684) (lf 1482805) (lf 1482805)) (lf 1108007568553853078) (lf 1117028513516011702) (lf 94568603549726)))) (node (node (node (node (lf 2483134469) (lf 131953073193006) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424645268) (lf 1130531063107223622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810525) (lf 1121531563521933496)) (node (node (lf 96217938911371) (lf 9298276015816687157320) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980123837) (lf 127552476479496) (lf 16980123837) (lf 16980123837)) (lf 16040927463) (lf 3522845)) (node (node (lf 157234323775502) (lf 1130500273023090702) (lf 157234323775502) (lf 157234323775502)) (node (lf 128106595147973) (lf 7674521155976508391444) (lf 128106595147973) (lf 128106595147973)) (lf 8855504637150434525356) (lf 3375457)) (node (node (lf 61026184060967) (lf 1130512369261789222) (lf 61026184060967) (lf 61026184060967)) (node (lf 131955422757064) (lf 108863999754296) (lf 131955422757064) (lf 131955422757064)) (lf 68727597867093) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (node (lf 135801968320663) (lf 1130537660848177232) (lf 135801968320663) (lf 135801968320663)) (lf 15101321375) (lf 9335178535360133824700)) (node (node (lf 696341) (lf 1130511267736879112) (lf 696341) (lf 696341)) (node (lf 12819292319) (lf 81373255860236) (lf 12819292319) (lf 12819292319)) (lf 13282160193960349040712) (lf 3326247)) (node (node (lf 125906229502117) (lf 1130494775867523092) (lf 125906229502117) (lf 125906229502117)) (node (lf 630859) (lf 8707745989688981749780) (lf 630859) (lf 630859)) (lf 131407344877742) (lf 3195253)) (node (node (lf 8781442908838841073806) (lf 882802294390292528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262509764628) (lf 8707800060372300988486) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905641205973) (lf 136351522422836))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (node (lf 136902151184565) (lf 1108013062084804712) (lf 136902151184565) (lf 136902151184565)) (lf 1990891) (lf 8121098305)) (node (node (lf 5838921751) (lf 1130484879725854732) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910847266820) (lf 8707610877302113878028) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1117024664621449416) (lf 3473723)) (node (node (lf 126455515504774) (lf 792718756635082774) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886871749) (lf 108861718052886) (lf 130305886871749) (lf 130305886871749)) (lf 7584194609) (lf 1294366)) (node (node (lf 105564995961004) (lf 891813891691561016) (lf 105564995961004) (lf 105564995961004)) (node (lf 1540278906820018198) (lf 135255903092846) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 7986896951) (lf 138551887888456))) (node (node (node (lf 13624270987) (lf 7822284277342989189172) (lf 13624270987) (lf 13624270987)) (node (lf 1466539) (lf 6789068426640514777096) (lf 1466539) (lf 1466539)) (lf 16443613413) (lf 3227913)) (node (node (lf 1543675913) (lf 16845471756) (lf 1543675913) (lf 1543675913)) (node (lf 117661167575174) (lf 81373390077966) (lf 117661167575174) (lf 117661167575174)) (lf 132507057873101) (lf 3244369)) (node (node (lf 90673421238059478307651596) (lf 828752501791981604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1504262754050588742) (lf 8707745999584586399782) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 132506789224625) (lf 1671244)) (node (node (lf 64325255864357) (lf 13154607172) (lf 64325255864357) (lf 64325255864357)) (lf 190221686292554) (lf 2039929) (lf 138549069316126))))) (node (node (node (node (node (lf 1204357) (lf 8855337962174994251806) (lf 1204357) (lf 1204357)) (node (lf 103916265447589) (lf 1071964473856475204) (lf 103916265447589) (lf 103916265447589)) (lf 1810587) (lf 8121147449)) (node (node (lf 9887797121270128132100) (lf 7822320312737077985344) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056347) (lf 8559955857719852957704) (lf 2056347) (lf 2056347)) (lf 15369543845) (lf 3162383)) (node (node (lf 153935386165268) (lf 1130534357749841932) (lf 153935386165268) (lf 153935386165268)) (node (lf 44535120453701) (lf 8781532962685419290638) (lf 44535120453701) (lf 44535120453701)) (lf 139104396091621) (lf 3359063)) (node (node (lf 130304007577741) (lf 1044925283906158628) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965261) (lf 107763951239216) (lf 7583965261) (lf 7583965261)) (lf 1085498367650955440) (lf 2031736))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 1130537660177088582) (lf 65424633159703) (lf 65424633159703)) (lf 761941) (lf 2072827)) (node (node (lf 95668115988618) (lf 698134917183275016) (lf 95668115988618) (lf 95668115988618)) (node (lf 532543) (lf 8707908112678497615880) (lf 532543) (lf 532543)) (lf 16040911047) (lf 3490079)) (node (node (lf 15101075615) (lf 1130512367651176462) (lf 15101075615) (lf 15101075615)) (node (lf 128107132035269) (lf 7231916391796985692180) (lf 128107132035269) (lf 128107132035269)) (lf 925807) (lf 3178857)) (node (node (lf 91277957943850287122169894) (lf 1044926383417786406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 135252279214136) (lf 16309215443) (lf 16309215443)) (lf 112434676557187077582258228) (lf 109962840309806))) (node (node (node (lf 2617368583) (lf 116561923440716) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651826838) (lf 15838961772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305041) (lf 1024097)) (node (node (lf 98966046916740) (lf 16845438984) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575609) (lf 6124994649384040972300) (lf 12953575609) (lf 12953575609)) (lf 132506789404873) (lf 3522863)) (node (node (lf 125356406513796) (lf 1130512368053829652) (lf 125356406513796) (lf 125356406513796)) (node (lf 44535388921925) (lf 127553281785876) (lf 44535388921925) (lf 44535388921925)) (lf 62129856946225) (lf 3449251)) (node (node (lf 35737416622125) (lf 1130517867491098672) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 135253218738246) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618513108) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 7379508371979579588652) (lf 1122313) (lf 1122313)) (node (lf 417835) (lf 1130537662861443182) (lf 417835) (lf 417835)) (lf 7047258181) (lf 3219847)) (node (node (lf 118208171532435) (lf 792718755963994124) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276964864197) (lf 107761535320076) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040943819) (lf 3195205)) (node (node (lf 11611234443) (lf 1130512368188047382) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 135249997512726) (lf 130305886822541) (lf 130305886822541)) (lf 7583965233) (lf 109961766567966)) (node (node (lf 3691421747) (lf 1044936279022436408) (lf 3691421747) (lf 3691421747)) (lf 135804653068487) (lf 136905775440087) (lf 131955623329876)))) (node (node (node (node (lf 80273610948740) (lf 112161729380396) (lf 80273610948740) (lf 80273610948740)) (node (lf 134702591025301) (lf 1107993270875504708) (lf 134702591025301) (lf 134702591025301)) (lf 1826971) (lf 66528306077753)) (node (node (lf 918828891447050372) (lf 9150666030031676768320) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499765) (lf 96766150443016) (lf 499765) (lf 499765)) (lf 7047274567) (lf 3408153)) (node (node (lf 1269899) (lf 1130538755796418572) (lf 1269899) (lf 1269899)) (node (lf 44535120453641) (lf 127552879132686) (lf 44535120453641) (lf 44535120453641)) (lf 139104396091565) (lf 3539287)) (node (node (lf 8707655931444491223180) (lf 1107975678689460260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 127555160834096) (lf 62127843418185) (lf 62127843418185)) (lf 16443662547) (lf 100067101294636))) (node (node (node (lf 10000375941) (lf 136351656640566) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091751) (lf 16846028880) (lf 105015777091751) (lf 105015777091751)) (lf 15101305045) (lf 8389566573)) (node (node (lf 10134659219) (lf 1130484879457419272) (lf 10134659219) (lf 10134659219)) (node (lf 4228243487) (lf 78074720927756) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 3227941)) (node (node (lf 1835200) (lf 16845488142) (lf 1835200) (lf 1835200)) (node (lf 1044949476249747652) (lf 7231952420594004721684) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507192090799) (lf 3342697)) (node (node (lf 131403519221927) (lf 1130534359494672422) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135158341) (lf 127556503011396) (lf 64327135158341) (lf 64327135158341)) (lf 136905641320661) (lf 131953073193006))) (node (node (node (lf 4765048839) (lf 138552156323916) (lf 4765048839) (lf 4765048839)) (node (lf 4362543159) (lf 16846323828) (lf 4362543159) (lf 4362543159)) (lf 942187) (lf 991297)) (node (node (lf 954862087049461892) (lf 1071941932593037320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526449) (lf 6125057699778824273932) (lf 12953526449) (lf 12953526449)) (lf 136904835899593) (lf 3309873)) (node (node (lf 1324114368627269638) (lf 1044920335634071572) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 59928820162573) (lf 135249863294996) (lf 59928820162573) (lf 59928820162573)) (lf 7584211025) (lf 3506557)) (node (node (lf 1369155862660497452) (lf 1130531061630828592) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1098999269653364884) (lf 129757942218856) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9298262528114529304756) (lf 116561118134336))) (node (node (node (lf 9195012228) (lf 7527172396562072010796) (lf 9195012228) (lf 9195012228)) (node (lf 1548459) (lf 5460866824533992112136) (lf 1548459) (lf 1548459)) (lf 7852564549) (lf 3449251)) (node (node (lf 118209782210711) (lf 882790748511567884) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026937276964839556) (lf 114358605185036) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 68727060930637) (lf 3162439)) (node (node (lf 15771984011) (lf 1044920335768289302) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 108862657576996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107185) (lf 138549069316126)) (node (node (lf 12282388627) (lf 1130534360702631992) (lf 12282388627) (lf 12282388627)) (lf 999917328870719638) (lf 135805189939383) (lf 136355548954736)))) (node (node (node (node (lf 2483101701) (lf 100067235512366) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 13288824902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056395) (lf 136905775456441)) (node (node (lf 1171471) (lf 9150593976835685220424) (lf 1171471) (lf 1171471)) (node (lf 1024061) (lf 108860778528776) (lf 1024061) (lf 1024061)) (lf 7986798663) (lf 3440925)) (node (node (lf 1279072875734794252) (lf 747682759824424974) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57729259970569) (lf 8781695092272004923406) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 3473755)) (node (node (lf 1433647) (lf 882796796832153638) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 8781695110963702595632) (lf 132506252353741) (lf 132506252353741)) (lf 16309182643) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (node (lf 100617327796375) (lf 1071971070926241872) (lf 100617327796375) (lf 100617327796375)) (lf 16980353237) (lf 1139548161054703804)) (node (node (lf 1220629) (lf 1130500272620437512) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 6493920523659648335884) (lf 12953575599) (lf 12953575599)) (lf 66528037642313) (lf 3211559)) (node (node (lf 1315106069726666756) (lf 1107970730014720014) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1044949476249747592) (lf 7674728321559367811092) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1080995317913796782) (lf 3285391)) (node (node (lf 131403384938639) (lf 1130538757541249062) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200348022960848916) (lf 8707908145663846449220) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104933028069) (lf 109963242962996))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (node (lf 106115288719541) (lf 1071984265065775208) (lf 106115288719541) (lf 106115288719541)) (lf 1990885) (lf 8389599345)) (node (node (lf 3691175955) (lf 1130538755527983112) (lf 3691175955) (lf 3691175955)) (node (lf 46734412128261) (lf 9002749775282748817420) (lf 46734412128261) (lf 46734412128261)) (lf 1080992019110461640) (lf 3408183)) (node (node (lf 127005875364007) (lf 1107970730417373204) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939107644646129676) (lf 101165136543766) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722695761) (lf 3441023)) (node (node (lf 132503030849709) (lf 1130538758212337712) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 130857722298476) (lf 1761367) (lf 1761367)) (lf 8121147479) (lf 123158724870216))) (node (node (node (lf 13422895236) (lf 7379562416274619760686) (lf 13422895236) (lf 13422895236)) (node (lf 1564843) (lf 6493893499862860808200) (lf 1564843) (lf 1564843)) (lf 16443580645) (lf 3383707)) (node (node (lf 963870386419851410) (lf 936833944040112140) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 127008023060679) (lf 135249326424076) (lf 127008023060679) (lf 127008023060679)) (lf 110016382146554406048989228) (lf 3408207)) (node (node (lf 59926672416781) (lf 1107970730551590934) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747471) (lf 129753378816036) (lf 7449747471) (lf 7449747471)) (lf 132507057856721) (lf 1490998)) (node (node (lf 31339638579237) (lf 1130512371275055172) (lf 31339638579237) (lf 31339638579237)) (lf 761939) (lf 9150697582724241866934) (lf 109961766567966)))) (node (node (node (node (lf 4630618117) (lf 136351119769646) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 1130533262130511942) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 136905708437688)) (node (node (lf 96217938911367) (lf 9150666036628746534988) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058221) (lf 129751499767816) (lf 12685058221) (lf 12685058221)) (lf 16577798375) (lf 3359007)) (node (node (lf 1288063580368977934) (lf 828747553117241358) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 110514274869385) (lf 82473304375316) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007368015970476) (lf 3408225)) (node (node (lf 61026184060943) (lf 936839992360697894) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 127555697705016) (lf 1728595) (lf 1728595)) (lf 68727597867061) (lf 138550008840236))) (node (node (node (lf 1006706695) (lf 123158724870216) (lf 1006706695) (lf 1006706695)) (node (lf 7010591510958326464662) (lf 1107999867945271376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038111) (lf 974959)) (node (node (lf 5704687637) (lf 891797947497889800) (lf 5704687637) (lf 5704687637)) (node (lf 12819226783) (lf 8559955859918876213260) (lf 12819226783) (lf 12819226783)) (lf 13282196222757368004680) (lf 3375405)) (node (node (lf 125905692565637) (lf 792718756500865044) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772262603) (lf 7674737328758622568468) (lf 15772262603) (lf 15772262603)) (lf 1974385) (lf 3277173)) (node (node (lf 8781505959783715651726) (lf 1130511270421233712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470319301) (lf 127556637229126) (lf 134704470319301) (lf 134704470319301)) (lf 136905641205941) (lf 138550545711156))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (node (lf 105565532897460) (lf 1130538761970434152) (lf 105565532897460) (lf 105565532897460)) (lf 133056612319460) (lf 7584096321)) (node (node (lf 30238650327059) (lf 698140415009931276) (lf 30238650327059) (lf 30238650327059)) (node (lf 117111747322053) (lf 96766418878476) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3350935)) (node (node (lf 126456052375686) (lf 1130500273559961622) (lf 126456052375686) (lf 126456052375686)) (node (lf 130306155323589) (lf 114359276273686) (lf 130306155323589) (lf 130306155323589)) (lf 62129722499121) (lf 94568603549726)) (node (node (lf 131953275027628) (lf 1130512370469748792) (lf 131953275027628) (lf 131953275027628)) (node (lf 1540295949585891350) (lf 135256305746036) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 7986667575) (lf 116561923440716))) (node (node (node (lf 13624500363) (lf 7527172400960118521908) (lf 13624500363) (lf 13624500363)) (node (lf 1466523) (lf 7231790284410349322248) (lf 1466523) (lf 1466523)) (lf 15906676933) (lf 3293449)) (node (node (lf 3825393685) (lf 1044920335097200652) (lf 3825393685) (lf 3825393685)) (node (lf 126457260597382) (lf 8781316789903305113614) (lf 126457260597382) (lf 126457260597382)) (lf 132507057873069) (lf 3375445)) (node (node (lf 97318390292645) (lf 882795697320525860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1504262754050588686) (lf 129753513033766) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 1085498367919587536) (lf 1736788)) (node (node (lf 64324987297813) (lf 16845930564) (lf 64324987297813) (lf 64324987297813)) (lf 1827037) (lf 8121147509) (lf 7379517371482252951582))))))
set_option maxRecDepth 524288 in
private def p22216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b40ad4cad8a9212ea380c74d0e012fae30a8ce88e2b2fac16243c7895a08cc65643c1878e0f02110c4910441098e118826282c3017c11e81608e171c2c3a387149a5308c46004d278922333a692c05d0605348e233848b0a9a12f2690c5630981347e232860b195533a62c6848319d1337e2568cde9a3b018c6084d1b8c5e229268ccbfb1955328e3408ca3097933c665186808d9f118c2ac84bc87cf0f9c678467f8cfe073c38d86ce9a2712846894d1780c20fac1804d15886a0f3a689c30505fd344616081289a1f0c1403a47338e961cca343c7490d0d343663981ce9a1702ac0cb81ce9a13048407a4d07805a01c236dc7550db609a2375c2cf03c51af623a84e30ad614722f0c62f11390c96250832505fd0f562f086eb0d7909162f5824487a30f4420083d49a0b00a40384d038bd60fca680c49f09a933fe208840b07d933f6014806e99f7009c03741d1829e0744639cc730d6933e60138070844308840a84cf3806633ca67bc121014533261138cb919a633243784cf588ea00cc18e8cf386ce0baa678c3e1083533be0cb80a499db00bc0464ceb8b220a223a2c56b0a691c9618e84d68dd71b7c3a244518e961c94228466b8cd61baa674c3c9041e1732673c07b01493396006809299c711d426a4c8d808612646464ce189c6147266fc23302bd337600c82dc99b70f5c10f80f899b315ac60e4cd78d2a1a8263ec16d05111b9e63e86e699ab1264113815099a7126c0a84cd189460f12667c19b029d17de24d815105ea087c1eb85f6999b065c0554ccb805e025265dccbb0d79332638d86ba998f102c1b44cc5894a17ec661c45d0a7931be0ce814e8fdf149c3f743f5863e31ba1f9c3f308120fd260dc063183533061d183f0997f1634241845e997b00bc64b4caf844e32ba65dc6df0e5e12ea65cc49707b60bd2123c71b0cfd09161228275048d32de0cb80a8996b088c0a88c7509811a2e04d86b90e861a2a659c007000603ca658c00301e932be248804b02a132b62c686150bed087602e82fe8433087413682189803018c600485d8caa192442e40fb804e01bc004808e81ef03ec00580f68ba300c40a045cb815e031a291c5d108ae172a28fc52308aa147a360c73b0d8132ae24784be9953121c0a443c18782106a29ac4e30a69329e15d823e994b02bc07a4ca38dbe1cba650c01d02f204da64fc07b011d17e62c685cc8beb17d422d85f882c312b40b04c55856e315264ec42f08620bba3abc2290eae1b663a386d882cf06340ca81670119326e2f985f1047a0fba64cc23507dd325e03d808c992b043c0464c93874a166239ec74b0e79324603d80a2991f059c0074c8d844605425d3cbdf0c1e2e9a645c04f05e91cfe35887378e6e1cfa644c1e905112e7e3018b9e990f09c4141818a990b00dc0644c838952117a640c5390cf131ae1878c6a98ff31fc3df859d0f7531fe2cf85a10fd51ab603686ad18fb1d2c33d4c7b8e561b363a186cc98f312f463bc14f18eb14e43934c738e921b22635cc6b00da1d2433c4c4180163102638c16503711c0e3a3870298df00b41764c6d88be18a42c9841a98d71ad437781510bb20bd2634c49d09a9319e3a486ee98cb101c20c836a98c7014c038458f8c52163a630c46706260b6a2c7c58f0835317e0fd8469004204e22e2c5c50c71025605780c881230244002809498bb10d416f836a98b70aac06c811a98b30abc04c811c98af13441ca85888b87170c2d9845e98ab05940ea81be98a70f7c33786a29143191432188a08c7710e431d40d18c4e18e431d858d08fa117a065c0cb000e0342628c02b189f121403bc20d028d01d603b800300e9199e01b82e88ccb00043338664989b139c1a14c1380c2304a348c7470d21304e1f58c12989711e41734c4988f6135a623c54d09161302622c469026d0f16118815e877f0efc1e2841a9887128c0ae4c41801a028a61fc1f1051118862e08620987b07a41204c3b806e033261cc7490e4d30de05780f8986b00e40074c338746106a618c47f06ca0b9a3a0c31d183d19ae3358740985f0f8c20d4933926a24cc20d4c2d890e00e41754c2b824203cc00680a098531d2c3564c278642307e25082fe8d67048460f466d8cda1aca612c4af0375308e15b82d0984319c43524c1f81462f9e00680f28df32f9c37c4c1d89c614ca60dc4af05fd3066256815e982f02bc0794c15886a0f32609c4ab060530462578302981f10c41c9836a8d0b1d0c34246f58eaa1bd239ac7430e6930362c685c6981710c41b54c098866301e1508c058c4e18ea601c74b0dcd3006257815e8e431a5438f46718ce21be2386c7210e1919be337870a97ff0a6c5f74bfd8da61d1c34b4bfb8dce1d2c3944bf98216043c0514bf789c6146a26ec4a50a65136e26d845309b92fd622d845d0a651d3e22984550a6519ce339874e8e7319c439c4bf384922fc613e81c297df05940c84bed80b2028a5f5c6e10d2b1d3434a46d18e9a1b425f4c3a107bd1c8e101870782ca0a7c14446c7885a044a33bc6770e0e0f7a29dc48305d914e63a486b4815314e422c853a814f029c00480a88ceb19d436346638cc61c8c2284be78e761d625f2c1a90eb21b0e39d86c2913f0e8c1e7469f8eaa1a7a3a9c75b0d4f1c84353469b8eaa1d4a339c6730d350e2e1c58385113d2f8e27482830835) (ReplayFast.packedGroup 6 0x9dc0de41a9813214b40d44e55886630125f2c52d17ca1902729c3a90169394614e8c049c9f10041f8411f8566177c08f4e4d80b60562725cd17060209023a9c481028919d60d4867506fd1afe23e86bf0a39047e07186410ea6047a724ce450351391e24081429c8b1a9c3624e439c8619cc08b4e4389ea10a43184e41867a0d52653c5bb0c7105560aa8ca69c7f142c27f845e9c6b0a8c71a4e3d85e20fb271dc1e9042d38e6205836c9c6f0a8c21986388db31b643514e3588661bea719c48305d538c602d81be9c5f1a743824e2d8132047a715c18b1c5312040a34e2787460fba712c33d06fd388e05b82189c43016c00746fb8a1e3012361c061182d09a6610837e834f09a436181a68d5312ac17d43d9813214b41bf86f70df619c433086a90eb2047c1ec86408df31be41be4e1f8176044a70ec3a30795386e13b818c8df31be43204e19856e06fa70bce0f022d38563a78e13893a135a33ac6750df538461aa8e0f8de61a62386c70d0eb5383624281429c170d0c20d4e09879e0f2c703c03718ed381604c881c9c07018417e472588f21c92700c49b029d0076356801c9bff03746504dfd8162031a6fdc0170d5a37aa6fcc491008634840a881e7055237de0d486c304d137d624884690aca12f26f9c05d1a6d220e1d9888297c7016c5f146bf88ba17320d1c079029a026c0d0c0df0cc905f62348017092200fc33d8679185214e462281390e2e34840a881e7051a06840d186db0d7e05f26eac4871ba9370e01a8dc29be30a242c8c59103e5033e01780ce9bdf01b4123872d1bdb158c66743e987d20c0a6f5c469003937a6243803905dd379e0b987709bcb07cc22b81469bc71b340e74de1891e0c4400b8ca388d2328a6efc45d08aa17326eec469091615346ca801c9bb7004c01f806c9bb302bc10580cc9baf00d41088d9c9bab00e41764ca3994601b26e9c2cf025d37460d28d209b9f0c6c6a14dcd8416031a6e5c05919ed372623c83271a85353601b8d4c9a8700cc6a14dc785ba0b6c6e2c42307420d54379871098df12546374dc388f6370610581469b7307f46dc4dbf80c2307a6dec3451b7711cc16d4dab894236aa6d8c495002636c26dcc471027136de19f84e89b6b128426b4db383d2090a377c0590ddd36c60d28daf80da32040a74dad8afa078a6d5c321043936a618e82ea9b4f12bc0ae4da582fe0a226d1c441025d34c669880709b43159418684bc9b3f00ac0a2401d803a05cc09b4d9d890a051a6bfc0551afd31ee63d84c09b370ffc1f84d99853e2fba6cbc47b028936566148d938e5212f26c8c02b1a69363e023819b092207426c6c0270e31362e01580709b13121c0a34d8784ee0642039c02d065201ca6c2c4870289360e0c18144864b015c1924d8180a235fa6a2c4911a8935fe015806e99df126c027853919de053a6bec5110b0534662338d1919912f8e0db8be29a8f351c6644d7b8b5a117a6bcc2b505a135de36082689aeb07a41094cdb865e00b466d4d738c0a12e26b8c16d08bd35be1e482ee9adb116428c4d6b97f612e2635c4a518d535a62e083ca89ab127423a856b09a9359e1a58c609acb11040954d63886618d26b0c4a70605088602582209abf10bc1e64d5d885e106a6a2cd270aca35126adc43106d13566232860f097d332600f8cc8910711bc16e47ff8ffe201406c88828fff037406d87fe9aaf09ac1244d55805a354e23c82ea96e3124424d8b709aa3127c30b84d89a7b00b469e4d4f80aa01ca37ec4090891130e37e86e88983130c22584c09a9b0f2429d4d4b80ae0bf23a4c6090e91260e4c0898308352fce15d8bf29a9315ac26b4d4797f6333a6a2cc75199d34be667846700461ca460182dc9a4f011c6934d218922053a667c467097933261a68c60996b18942c686229937119430784c298ef11fc1754c6b97ea17c2615c49d183906be0d78be3895205725cfc21f01ed0c0625783008eab128418045f7809e17da3a6c49918d51d2e2568c9a8e93124465a4747892234ba3a1c49118ed1cee2488d208e63016461546b380b21aca38dc62b17c51c66028806e8e2f00fc69347138086333a371c04f19911b7e3008b9e8b8b189c2e246a98dc61aa234ec6e30d391a0636f86808cd31c6c33446f18e361bc2270c73b09c11bce39d86f28da71d1c36946618e9a198236ec7550db91b563aa86d48dfb1d0c37e46838e961a0a000c7490001138639884e087fb1c641fe47118e2e0ff236ec71107f9198638983fc84d31b7413440018cc20002334c6690001334e25382fa9943013c6694c938c52324a236c46d194118ee313863a878b017c1e24c498946312205ac10d01691666314859889d318ac27446398c4e18e231bc6270c6d18d63138634824b042c092463d8c4e18f260cc05f1831345e2558d1699a3017c6684d4386c20baa674c3a307d906562488ce902a1063e0c7826f0329350602b806e9a7f12ac17f4d3d80ae01c269dc00d011534e602b8d37894e0bfa61cc0291a691ad624786b5187232aa679c47f19e51c1e0f0870703c534d6029806e99b7015403746ef8242028235ac6b50dde054466d82f49a6708ac1444c77988e067463b4d31800a0292697c19d0a9a31e2696c563097934ae02980f9000e01ba385c58d0bf50f7e1fe870b07bd33a663a84be983308f460c415b8466)) (q (ReplayFast.packedGroup 6 0xdd44c5893302e602ac03681970cfd0d1e1a388f28acf04340878ebf186a3b1a098c083068a27241e38ebd025a28c46398283021a09c408788a7117e0d3445d8c3503161af4689408398e627241e38ebd025a28c420c810d080e043c0418131116630d41b58e6d0ad6159c4254e6d9a2622fa098c083025a22fc0988d1386e6233a098c271050604c40c589c918e60f1c75e812d146211d4086810f0ad6127435e8c651d4e135a041cebd025a3a2c0414ccd821e042c2a98e7b039e33344924083825a020c407ce6d11e50d1e1b9890481073af4041834704e20a0c098818b021a043c407880d1d4e31921a3c12d0832103c2038415068e043c0868c3508323af4203836b0ef9342e271849d0ad614ca532c4190506103c13c8407082a043c08581bb1cdd020e00989c91d7a31cc1e3812d146211d420c810d080e043c0b881731a2619ec60180831d1a30d41b586bd021e043461a8e71006a29941b989dd13ea25147358883144929965038d0b13da220c7358a649d1b10642078407082a0d1e75b89828107344c33d89c902e6004c75e8c73078e04b45188e8d01063adc1b98171083204342078407082a043c61a836b0d7a0dd405ccbf91265020e601817302e204340878981186a27d416d846f144a0d1c4a2808301713a360968045130239c401a8e8c9a2727240b98ebd078e04b45188d13008a010c020899b130225947388cd1006a2774746c1031289344e009806c9a17262c4f68dc312a528c6086810f11fe23245188a1b00260c3c0228d0b1a2605cc4c38c351402020c0078035129e02e416cc67b00d902e6601866501720b62689c8ff119228c450d8d0b008a0c3c009806d0cf61a0c7478e8c9a1701141878013021a043c085834d140230d44c3817300da19f43668375070e342c498412d878e04b452147418b5a1662096cd131d7a103c20a8741025a34a466f83f11cba1d5275cc9fd062a28b2096cebd04e209e41688407081e1124085812c9bcf1b3416181d29a27344c46244d588ea09fc20a84e309aa117c30c86170b3132060368c8118dd344e47d8de71a26272475e8de7094231cc23a841904e2101c75c836b1d9e138c2b5851908be1354768c5ad0c713b3e00989a3008601b433c853918de292a75cc7411bcf3af41e389c905060434138810f11fe232451889a71d72280461a818b1bce261a75cc04300260d3418a806d0cf619e4601853905b6112c389814f1d7224c275ec3c71d7a290a766c9ad13363b2e1bd89169cef06ec73b4ec7802600644774ebd9d7a3b1a764c27104f20b42763cbf913920a0c13c81bf0ee6310c73c4ec58aa221e2761c1bf02b93b0650b830b13f93afe00b801311c10d1e01a83469d7b0f1c521872f18e534b624e85328e5f12742b68c1c878f31cc141810d04e2043c1e3872f1a5a3af461a818b1d453af61828d371d63309445f8309117534b61e388c5063228b2397c3c7060a272469688c5062223ec50b8a4b0e5e15344c2892d02e637ac7418e7a9a5b0f1c69688c49bbb02143c54d2d821e043461a8c25862e27f2397c28304f2043c08580ab184a08721e3c3c7118a27246ee88fb021e043461a8ead0e5e1a045fc8d2c9d5b292c69189fc9bdf00fc4964d2d9bb624b21e3c3c718e63ab42718a170bef129c29943c7918a27246ee88fb0026043c0868c35091e01140368679048e14e4633872d1d3e0f5c6f78d2d08ca282c2b184c10bfa3ac4308860513b2283c25285f7078e265a696c48f1a5937be46289c911f6004c6f74ebb91de3a8e23f8ea29bbb272446288fb1bba261275cc1971ced3ade1ba8bf912293ad64fa8de112fd3ace1ba8bf912413ab646289c91d5a23ec2598419021a101c20a810f145a37744c28c35001e27f41b58339006a0d341e6894b017a224a6eecdfb1bba010c01f8a4b13463a1c496445d88ba1482758c6050c16283c2c68a0a9d5f23844798de1808a3782756cc730ada14fc4e488c5021a043c47d8a4b091637744c28c35001e27f401a8ccf12961cb41238ddb01fa24b467b896a9d57013c3a34ea9895214ca753c2e3001d3a9601b85ca9d470d7c6704ea19d4212a425289b49d4329a425689ac9d3f011417a4e9d89c6320a74dc47f1d2d3a662338469137a00e44bd4e9786be0baa74ac5b90c713a4e12d81289d23128c26b4c73939231cc5234e8f80f2021a746cbf912613a164928e8513353a2e50b830f14593a26373806c9d0f043c0858e85836e02aa741cc290d953a061188cb292fb0434085810301fa25f44ac823101e539fe678806c9cfb010c6374e7b833e073a737c0ab126531ce1388283032223ec0bb87709313067424a8043039e31cc0a74903931239bc481498982e605dc4c44e799cf2067c0cd89ac9cf310642078407082a245c0ce89329cef043c08580aa9cdb0dd47364e75990201b2739cbf9037137be022848f1bdd39c6086810f001d39be0ba88e09cdb2fe446c45c5886e0a842e24e6b841a050a284c085022913f627e850908bd39a623f847d0795399e21f85eb01de0fc2732c62b09ce106a076c4211c3d039e07380ed001d398e2108660868f08441a34e618a0e13ec22f4e5f88b6114c2e64e5d86720cc425083029cb7104420583f099c315b46704e5987420ee272bc47d0a360fee22e85ce868f12140a441c187f60d1c1db41bd8382) (q (ReplayFast.packedGroup 6 0x1304043895b12d21d344bb408799722942032c8ff11be238c48683110dc5007650d88f3133625945098013063201b433c82470a721cb465784c11452182c2c68a24800302ac000801d143624944e088f3148e021c6ed86790a72349c4cd867d0d9a1204041800300ca138c25487130265021e18c8087142501964798925148e28847098a1300ca021e18283171dce27d2032c54d033e291c2408ddb0cfa1b3407081ce803b00040558083007a021c188806511f6004c036867b0cf219f41238c0318ce1b34396892d0106017c523848100060dd41bd801d12ba25a44b984e309521c4e2b68537032e05140b888be803b00f40a58a47090209c42038cb91d421c4c3fa8a4b13fa2944271856d06be00723fac14b1d42291c4fc8a37147e138c65f8d1f14751c4e0a58ea1091e291c240800304fe10542338ccf05b632ac29f83450c221c4c0a3820d0fea166474e8a688feb09c4203815b09c60072389c56313711a0e08088ea80cb019400988fa80cb019c0418065091e0c4401e810b00da19e429c8c6705ea0f5c3418713122d1a0e188848f010600f4036867918ce0bd41eb853904f20a0c0dc806700ca042c34189910e272e7c650468386ea291c6938ecd133e15b40544347868a072623382da810f020c01e89cd11fe24c40098db100da19e429c808712de017c4d3849b0e25021e52389cd126223fc041837b14ae0004055806701a601942548087032e3b7c29a4087948e000c6d8837b14ae12a401e8481010e03860b88144810f291c2718079002609c4203806d0cf619e433e868318ce1b340438cb9039e0d1452e853f003b034428c40018156020c01e828304f2042c6438ebf078e01b433d86791852319c1a381c9032e06e40df805f000227344c388ff126225bc00e817300f2199422587f501c20bd2000c083007a3afc03686790d0e319c643848f05ea202c48a88e112b201e404d80e10001202e041803d00da19e4633848f05ea1a1c33d880b1236239c4ae80790cca038404d480b88d237842478a471bf6159446c8ecf1d7623da1a3ca1b13820d1c6228980878f36c450b41c9990e02ac08583c7140207246d88347124a22cc4054db18622290a0e4c0ab078e10642078407082a1dcc0e48db113050726041803d1d7e01b433d8c291402381429581c9188a295a702cc87010600f40858c731bf605cc45989309b6324541bd898a9403270448d837b13a50f1e05581331d7e321c041803d148e138c2b68ea3078e39bc4e689bd00da119c33d8c0305b614dc1a2845319c10f1e0558133148e321c751856d0ee6321c041803d02160f1c63988130ff605cc7028914878f07242b18a1b130e280418586ac815704cc04180631b6209e402e8283037200f40018a471dca204405589a712f2264447183c7132d204618d8e9a8157020c01e80ab13a6295c4c58905140e0f1e18b8dfa81573afc6438083007a3bb435d824700da20440d2880b1dde02ac18b83c69ddf273418b89bc9ddb1254637814f034a246a775c9a7135a348c4cb4ee986363b9a772c4e3094e15b429b481192620c5c49040df925225a447b899f1022004c03c819b01bd20460368ddb102136c6041805d1dd227346d88ee51a1936c6473808300ba246c0318991007a291c7758db11dca274a775c305062e3b9c4de4ee9810609e402e828300c606e47728e790ee53b9e1af8c2c9dcb09e4041805d0506018c0dc8a4709c6129c29b8edf8ada04ca718c0311dbd056e141827902b638c466f4ee380723b520c3c18706c602424f3c9e70206253a770c5790946229a76fc4810312051276ec3631929340630b8d009db715e423a851c9db309c4203851f0a3a11f431c4ed7894a14da76ac1850ea53b4e02c8bf89d7b065c75e4ecf808a0064036867b0cf20de46018c671b8e3a7a75ec539029d037e06f86788f731e3404287b89d6f0a0c138810f011a0244018818c9d6704340878063001d1ab623980250d5a04da757c04300d905366948063095e337c1f8830280ef01dc0a3820b079d037e3438539029a026c06f80009d4f0c642488ca29d2f066c3d44e8d88c612f2741c9c5146e31bc4cf4e7781c6177c4bb4e6f939a0c444e04e6d9a92384e1bb8deb86ea28826d3c0631b4d37363c486490ef1352620c840f080e1054494893306e62492689c40f080e1122686c10b0eba1064141840f04f2101c20a81bf0ee6026448d8929126639e41b9806312493336085812a98e73abc47f4a319bd63a0c0e74a2d833a343463748ef893a352245fc563039d22ee08580a6916702643fa48a788ea135a408c10d002a3afc6e688da901f15c4709467f832e029a041cc73010604cc33f86cb88fe00b41948e968cff09c414180830cfe00ac0c589c90d9600a44a58415080e00a41e6880f02e623ea407c0bd10211b2e01589848cff01bc041456793ea0dcc50343c791fe05cc4c340ab815623ba1a3c419081e101c20a88f302e6260a099c40f080e042c224812a82631df40428770825b0a0c13c8e76815705cc4bf40839d7a28b4041812d015604c41a6880e82633acc4fa40ab810604c42b383870706272475e8345078e04b45188c7308320a0c0868271081e101c20a810f186a062c35e83470156260c5108173199a1b2c6148133001e02ec01b8944815710642078407082a043c085804506e6) (ReplayFast.packedGroup 6 0x2ac00e8001148e04cc05c8003007a017476e89c50dda267a05cc1330156007452380b90b4316844cf80430cda1a045fc86ed925239d438b4681948e168614182790b4119b6523828304f227142d0ce731dc902e6099846705a602e44e445679dba291a05ccbf91cf202e401f806d078f19e412385390e5a348477540b9922e02e40bec0430e8d04ce000801d1d6600c4017806308ce02ac523866d026624fc49c89491a460d8c4a984e31d0e15b4488803f0d5a05c476c4133803a000423381330cf6300c61482dd00c63acc0188467078d04ce759802f0062119c3368063021e01b407e803f1bde3a1c05c8d2319ee257205cc419081e101c20a80b8815700040558133000600cc017803102fa159c2b285a11d0e17e42338ead0cdb000c3948c0318520b744a583c7878e25f22fcc10b12fe25042348a07091612f43948c2918be03f44ec8e8112c516862b28033006200bc52385a112fe25044908469007e01b433d824718521cb409c84bd03fe12342458a0b141e19b450345a18aca00c401785a102161bb460186810e5201b4667803f008212344898937047a32ca2d0c5650b4219ec6f7806c8b43119c16e8c290b421cb4123806d007e24541e389108b4330a423382dd075a291c66784c1091a17f43fa893912ae04e40fa85a112aa11f42fc47f5999e12346918c2908ce0b745238883078e262c4c7898d0cdb138c2c6847d1905159e00080ab0266000c0198031005e25ec4de8e99127e0b6448d803f00da19ec6018c2905ba0f1e05f813885b3042c648417d815605f40368043134505f60008133006200bc01980ab003a0204123872d05b20f1c021817c878f091c396867b1806291c4c889971dd624ec2b284e3094e220c66789b1091a11f44da858d08bd05f6234867b185204e4622828d048e1cb433c85391bea3a9c690854b02c605f46fc42d992fe25ec4bc84670aca124425e4133815600740008a47021a043c7598133068a0d9c33682d900da19ec33c8c030a72159c63089970e2e003c02e83c68cdb00040558133003a3acc33682d900d919b65238367068a19ec1238c030e5a159c6308df5132d0b66086810f007a003a099cc95000102ae0008a47021e004400c8017010e0d9c04981891309021e718897e803b00040338a47021e007427180ab010e004400c801702660e042b282d906ce202a16cc10f0126062445d897e82671fd45234087948e043c16c8133011a3b74045866d02e20624376808716e519b61a281c90e2504ce16c81330cf601b401e866c826715940408a470832103c2038415021e300c61488d9116631841a2809302e206246228133130523661c08067148e22ee19b8cf29167291c087880b9d6a19fe0c4808a85b3291c0018033006219fc048834505b2300c0e489f50e2625fc2b28de08cff00c40198003010210642078407082a05c416c8c03185231144c1813312fd0b6616c866d821e042c0228043007e3a12099c045091e01b433c824718ce1cb445982f48157291c08789c1008a123c055806d0cf6091c6018c290e5a04cc2b380931d3212f429f8ed88acf0d141b18367138a31844de4133948e05c40c48c4512f502ae08780aa810f19b4622401d80020434085801d026619fc2b38a21091615340438d2308ce1ca43968c03048e0b7403683ad007a01044b280f3046227740818ccb1289021e523810d021e27d4019800f010e00f465145678102291c0878045091e01b433d8679048e300c6148c670e5a0bd440588bb1166281c2b38367188a22fe0b880929167123c2338da111660b6a45dc48f010200cc0188a071316119c6dd8da111670cf46e3480b948e15341b98d230fea00cc0188eb48feb3254389c36306ce27e233fca47021a043c0088019002e159c043837b1c420f1a043c419081e101c20a810f1306021c4fa4567821e281c043898a878f043c4908087122904ce00e8133140102ae00880aa8267016c5fc401d850609e40dd801d1382274c1bd88bb123502ae00c8017137a25ec043c36700cb0624049401d803a010c1418279037600040408065010e000c008803100da262c0be8a64810f291c76e8065144210642078407082a042c51b8375014e24ca032c043148e043c2a68c6f0e8e28b435d846702e2091c036801101260d8c1b3856713f100760008a471322266c4d6854d1bc238c44bc40018106000402d89a30106000402d801d01560f1c043805902663b1c009801511ce23cc46f8065120a236c755810108ca23ac5f589088267020c01e806d0cf214e46908a4b033a2722043c083007a273447f89a714ae004c640401d81560f1c000801d148e138c041805900b602ac01e8087026623cc4cd8965002601b433c85391a4232bc0cb8ed7145104ce041803d0156000402d8059148e138c00e808711f6042c009806d0cf214e4633813312b619fc6904133948e138c65c89a31a42065c76b8a50810f286c47f89a712de004c24d86e300da297433c8ebd1dad007652384e30106000402c805b015600f429f856d010e04cc00e8db10ef602ac0338336826714fc0558067148e13f422f847f0902142c19983c718e6038640680851071021e523856d0a7e12940438a1b11e6266c4b28a131452004c18c8e75195d021e0328013010e36c44d3896f0dc62972043c31100da19e41238c670e5a)))) (q (q (ReplayFast.packedGroup 6 0x1c5c0ab82408e4b063c0c9816503c11c5e2f285e908bd1c4e0b2818c8a5f14bc298845e8ddb0cb46a743f989223a320e0c3f903811ab61868d188d0f0c4c6a3468386263512049c46501251a061478e1e8cff0164684467b808637421e3c293078d068e15081a2822b0a5c08a466d804a36ea2fcc04f1c0116862428e6a8acf128439245178046220a1f4c4a707d1142623d8146809b013465c44d5974e18043048ba4825b120c09644d380723612249c29d1ca911ce1958d548603018c180444b807232a21e3c42b0a110d9e6168cf303150d9621280bd052e044a1b1c431072e11221aec5c1079d0c7647e88fb08350b66629811a84f3036c08d41a38b7618da0d0c1bb037e01ec7104115885a04520a7c5170c75052e1ae83650835033e0178ce5019d04ce0218d20825b00dc6b740df80a630da055c10d021e02aa05cc4e30bed024e2468601097d021e00182fe807b1524667401d86be1462000c001118a0074738840f082a015c02a805100a60fbc13c82830372042c3b9875d0f02036c4ae895b0336244a00ec003004e020a00bc02508e604da000ca47003a005c01e80011d8204cc745403d803a0004523828304f23acc01e808300ba06e40a78d0d0002005c01e808300c2291c23a84a1060a15dc269840f082a021c30b83f105f5021e4b5810113c5019602e8bf8807b005c1828a4719e63ae4523801d1db9005e4e4801d148e0004141810d04f2043c00b857700ca021c75983211b5606e47728e7910f2003c01e80611dba39e4036867b0cf214e434385510832103c2038415120a26b449981a312e5021e5238001003a005c0328577017227242b38083007a01b433c8539010e016c4cd8c6f18562882043c0b9148e000400e80170ace23cc4e48065010600f4036867b0cf21a1c29c89251a1601e45108eed033e266c04d805f12ca035433240178172272400e8a470216037c0a58a13010e38c44c08017034228842a9809313ea04b401e803f19222492049ca47021a043c1b3800f012600f402d817100da249433e819f1bc506865238d0b0001021e06f8a471c62052c05c899b0086037c00e8a47130204b404389f4825b005c036867b1806043c356812d1b75052e00e810f021a003c06f8001148e33d400e8eb313920a0c13c803d00ba06e40a78e310295053e25087448297053c0a589f91d06006473a414f821e262c50380170d5a01b40b8867b0126300c6de414b821e154c0a5817101260d140a78c6f0d76091c0368377003224820a7c979132e005c7448dba829728b44bc86ad132d037e0a7801d139202e404180df007a052a0a7c01d139202e404180df029e00f4523800108ea0a0c13c84a11d66018402e8da903723b1c036867b06c6068434188de834309fc13c823f02160b644cb895b122e0d3403c876903421f1216cc31d0202258c16c891286c7020c52384d51a190c764ec891f05b30d3474b40df807a284c759806100ba25a406f810113c1053e04189c9003a291c000828304f2053c16c84a11d6601740dc87a70e8a39e216cc083007a02e44e4814b8002291c4798d0b002601b433c85390295053e63280b900020c7450b414b807a2884637899b00b639b205cc0b9002623ec523801d0172005c00c814b010e25fa0a5ca47003a043c33f4065802e006408781331d8e25fc1b1806481730074523814b1dba053c0a582f1139202e416c8d491cda0dec51b42d98216056e02d8c9081730a0c13c810b0376029c1788d491cda02e44cf414f8296291c000847509c615ac24e814f0a32146c1b181710312056c523836706c612742b584e3008a14dc0cb82d9036e1ab44fc837512410b665238367008a01b43568679132e14e4700415b808a2dcc03686790a720dd429b8915032e06dc7008978829f291c0a5801d021e023428b808a8297291c0008d0b1392052c525837b1259052e022806d0cf214e4041805b029631bc4d1414b808a01b433c8c670106016c0a582f500b214e44d68dff12e5052e249849b135904ce1938e9a825b0d1445f401d9392000c000828304f20074251812d1d86000c16c8082825b000400e84a319b2291a00ec133003a291c0008d0b0006266c4d6812d1d9504ce00e8003010600cc0008a470296010c76081330e5e04b473c815b0cf214e4637814f093628820adc01100d904ce0018083006600747608a47000211d40338133066223ba099c14b0022000c0968d490173010c0a5806d0cf214e46378deb1d05007600180830002291c05c801d094200cc4fe80331d72010c0188011148e01b433d8679180614e4637813305b6261452583450d5a05c435e41338062291c2258473029e262c0cb8744817300044d181330172040c4f140b9882a000c2508a47081e02e2099c003010600bc4a540b999a213540ad83f11821007625085770642229a000ca47000200741828cf3184a290a055c031001d007600e8a42810f0d9c64a401d8002291c087801d015602e40088019002e1c4c04380930cda06245b940b9815600740008a47017204cc1e385a11d6600cc4fe43c78002007405c83c71d6600cc0178031137a281c2a685f8878f000400e80ab017204cc523810d021e0f1c61a866d16e628dc4e2899f08d205f21e3c99717f2010c1e3806c8cdb11fc6e743c7937a39e41e34133948e1c4c0018c948173) (q (ReplayFast.packedGroup 6 0x646d48b6f178a20fc2ae81fd1b722e2c226c6af0d621cd439b844d0b4a0b54227885109f136a668b85330a8604045b24da19742150c2998ba290a305c46d6483f978218bc5e2465f9ade133c4188851019e11d42678613108a18d4219865f107d214632280cf899e132c23a84791ade033c6d086491069033e0d1828d18461b6c420882710a2204c42580c1010a0b5459c80cf15cd3696135826d1a2e0c0411f4da1899621826cfc42f0dfa0f2a661c29919860b426cec5eb180135be2658d851add26e600589b89b0b19143c249538536254a6c1ca9f0c5e2a8a6bec42f1c3935ee0888d778e42110a6b7c61308ea35543c44cc78862331c2244d55853a18da6a7c42f113d35263638cd70235351e3408cd704f13516286828c9a430a7448d4d1f89420bea68cc09904d1343614781129a13016c621493383b624ca611c2a3184503b614780ec87d301841f44cfd85060004275827103211ad602786b487b30acc1ec474d809e1d325bdc0611c952dae2f583ec96072a4c1898a9c842708546a682129603067c5808b13033a2c0a0cfc19f16d62dea67bc00d019133d625585fa85df120c1774ca580be32923d6c7ad0ec133ce0048003011533963c386430f113366257845e994730641f6416f82de13a264acc951526328c54e4cc384ea09ac10a4cb980861d22058c0b101910e36326838c99530c5c5d541d1833a074264acc95175e0c2c5df4ca386122a5a64ac311062e2ea2643c4810a41320661682e70cce120c10c449588ee11ec10a438d871a1f6a0e8c49503a131f623c82ec98e703244bd445d88ae1172636c5070a1a0bba632c75f078e1da21c6c38d0fc531862408d9e8f5b1e8c3a287ac842330b41e68211079522fe7348520853f0a7c45f4c5f97762f241888a9898a711fc173421b84ea09ac10d4c4580ae362a43cc20710f130ce24185c6972709f4137821a970330cc3bc419f833e066c5c04b6b834a2e4a56fcadf02f22daa61ac24f0eed2e165c28a8f02062ca25a8cb51151e03f45944c338ee6071c3b8428d886e0a32615c0db12fe09e22e4c47d07f61462115c289045606e2225c4850b910526225814909020da20fdc00503f5028e002800301450286006800b014130960f98288984714542db8636982b383472386348db316540f941f785561b620bdc1f702f6045a4cbc2ad132d304667e8029001603325fec29d140f0ad45034beb853a28025d3c5e3074e0fb25d2c5e30bce38fa5cfc4ab18d918c605f8e5885230a4431846d188b6330a100c6d104012dce126820094d317ac30f4a658b1e173a52ec2a31da1295e15182889497120428c40a5801a002c0524a3f99ae1a02114c24d045128ee34a8680946f2ff434045978b2e0ea40f94a298a1e270431b4a2583e20902385c6230e161892510c00d000e023250dc00d0119284e2cd8630829f0a8c0a7495992b213da507c5eb0c45282e15c826105a1281e12d82d0940310dc74a49fd8786032a4bec50d0c690e961d285fa8db710e436d495d853a18e236dc5130b6e18d231dc4390c7618e428085131af51b06250845e851b16e431a41fb800602920fcc2bd12b905ee0fd81f91aee05ea0fbc28d03ed099e4be869683ef1a4c34c86db0d82099c0fb817a93f305945f7818d006214224fac1f10b5e324a4f1c4770b9d10b6216868093c316f431249dd851e109c060811293b3174c1f849d38052031a3a2c2ab0e89273601c8d888db3038c11486d9023527260ec8c22938b001c005806e925b10b414b892d022927060c8818d137b00c46ce45ab806a02522d3cc5b19ae0f1a226c5ab089a169a4dcc003019126d610b80350429023e0048003011d26c6159811a823b0acc08e470f8d3a1c3a4d6ccb300e1269e17b83369347166c711499f85be30524cdc4cb0c49056e0df815b037525ee109897b0289146e240851a932f177c320499183d216fc2d8872e931f18ac63e40eb886a0b7c1e540e588b2146a007c0eb01ca003a4c6c2991845262e0df81b9130f12a40af49858542329a4c1c435186526061d4841a92ff1a8c4bec691020d25ee1098485042d25e610a848111dd25de3ad864092d7134431142c5849e0b124b4c05901e52596268862492c7109c05e83bc92bb10fc0778124925b1a74496495b882610141e642d987420b624aac42712a9256639a872a92af109c1458955817a044a4a9ce1b05a1252605e8e5892830adc0ea82d092730b4415c812a926f33f4014800b019124ce28785808d8f0a5c3634931898a188a496c7510c6124a636a8692924b014c07c473f8e7e16a20f5c1eb0429248628781a2923f12942fd491b8a1a18ea48bc40108220dba48ac0d30485244e1ff8e38922318ac0b4828891e70a7c09e85bf0429027e04f88f2921b0e546be415d80be0572459c435116524261d98d2e920b138c0c648ff85c222ea47bc27d04de0852479c09d001d07b60f6859891df085410b8035028918762df861c91d731641578e4891cf22ec001802d06060cda46dc1bb11b606fa471c033067123866b8828891bf00c46cb48db80b6057a46cc4d10b0d22fe144816908bd220e14f888284070a7c1018da491770ce4197805706051c8e0b2829f00021c8c0c548b385be0da2441c18d10f3080c144480b82d236da3fac16909d11e9e0188d828e8b038c08d472f88be) (ReplayFast.packedGroup 6 0x1ada1b6c417080a0db4269836b0aee0dba364cd0f096a0d744e686b686bb1014209835c86db0a1420b8273080a14441b6857d03210c461888d0f096a1b2450e43119a1e231c25a8311143124ae26f8c2c896b0c1425a8adc90df0a141398141028e12040c84733833a2072365cad9090e2a8c4d48ab109a5137e20b84051dc613e41b644b595b62b941828319096a137c4ff8605081a10143158417050e121c5cf8a5289ef17f4304860113b6230c50644df85e227fc2698487033630b40b88aa30912129c1a286cb149a066c2448cad008630b41a284d302e21ca439387330a7221bc26f854109ed21be178886f146a3b8c495486f9dd22922365c86f135e137c2a089590d95247650286cf137d12d657282f1060a18ac20b8287081a10142308463096a2a8c5cf886f13fe09ec14089cd1baa247410685c1048227945298223105d2b9656d8317060a2b7662288c6902f234445a828504f606ec40b88b695b7291456cc47b0d81205e0ce8816959f18ac2538acf0aeb15d42994ad18032359a551c62b0c5233620c4c62b0c4e146c28c8189068a22a400f81c88a9715942a589d4942b0c2428b48c38c52189c568401d8c56189c29f85650ab2230c00e88cc92bf066c24381b708ca293a0dbc95f063212f42b281b692bf18ac20b8287081a10144e38a15147a2e7c2538a41147218042a684ba9257271c6938c6f147228546f9892a923b118c2328a63147a3ba4513444b88ce18a4313820d090a173c22583ad0bfa0b745fd8aa282a324743938c67090e12440218151043e04cc0cb862b082e0a1c20684050e62257c65780dd13ae3a7c5cf89c295af12f46788eae95ab19e41238c670e5a113c26083d70bfa17d2569c4910c52189c33c824718ce1cb422780a90a7e130425e85fd0bb211945368ad1841a112a567c62b050a09ec2538df3037214f2558c1710336010c4e784a714b22ac4480818914aa151e2a38a2c9563066c2538a5902e2010c4e7828504e602040c88a2d1dd2154c519467f988219fa556c12701ed1b0631586290d8129d61a28a718062060c64f46cf8af61b3a497c62b082e0a1c206840514222e7c4fb46b586222a8c39682470d6a376c02c892e9343040c4a648dd8026005446e481185a620442a08a4891f70d4416d486f934226644ce8ee913551b3e31586270d9d204650c89ff149a129c0cd46cf830a146a365c4630a8212ea364ca450622231a35bc8c714320c2c4ff466d8c2218144f945f7839e1b2436685390e5617e425d846513650de631584a70a790d4e30489e4836f152c4e184a713a9066e3158629090e117a0bac4c1188e15945308811147104d63158135132a276c2488d23199e27bc29f85f6826b18ac20b8629050e10342028135173e117c24484a702ea28245088609188d05d62338d23097e1824535413794c2348c50241358902121409a8491135626cc2ac8c9a826b1b3c6ac8a6280e7123c248899c80930dcc52486cb145d00966ea83931bd1005e1cb8571012223ec00b8af114e9008602789bc802f23ec5e28397012215b41cc853f1a72009400b80511a0e00840398aed15ba2ba42478467097a0124393407388c602440108adb092212f43938aeb00930144677800500e100860288d0700e5005e01283991a720e5c04888fb14e215c42b6853f00422abc039802d05d6120c00b846115f22bb456e860b091e32ec69340179a7201cc01682eb090630b42318017159e2dc4693804915ad01ce575830915cd005e2318d3902ea04d456c84911a4e1adc614801700e62b9209ac48f06122b9c039c02d05d6120c56d8af51a4e01263058cba80430e5c0488399070214fc024846900e6124402384bd15621ca40ba8c29004101ce2348add15b205d42478d95004101261cb83990a7e012456e8ab115aa011c616846715d1012629f846300922b645568047808e01ca024caaf08c614fc0248adb00e7066c4de4025873234e41cb809111f629c42b6853f036e31340398ad115a6123c048838108d212f43948727180630a4633802102ea2ac402482f506f204d401282dd1b8a19b209ac0551a0e2ba2010c86f026a04dc00b833d08560a3c0108e1706a52b466268aed15a205d4406407380aa2bac184807315cd322e0ba8ad2989b01546c54a718aea29c4578c39900e906de02a81b71a6123ee1cb80910ae20e6447d877b06222bc247dc397012215c41cc8c8b15d6129c69b82fb0012000c6268af1062e10ec57388fd11f60ba417583c1194f120c6a74c8b87321dea63cc3110ef52f161cb809114e51fc612e89c88fc32f143f884f50fc12f1627984f10fc92dbe233830919552a8e24884be8ba3082c2e849bd892231e24bbc2b118b214b4428c6a712ed20fe05e826712a91cde1508433194d1cd606c8c5b049a25fa358c20d13791abe2a98a2c8cbf087c29c8ca089f3060c269449b8306237a227c49b191511360cb85f883fb133c03a80cf819e11e423a84cb08aa127c0fe8bb10a8614cc5d941fd893e185c22a84cf099611d4067865f1b4211340fe855b15320c2c5dd8d1702022d7a226ca9f06162f0468b810116c507f624f861708aa132c23a80cf0cbe36846b7847b08c2184c2fe844f1b062a8c54581fd004a157409c844d151d113e24f861708aa133c2658475019e197c6d08d6f08f6118430985fd0616))) (q (ReplayFast.packedGroup 6 0x210427a834f101a23c40c18583084617cc6418a1106da2662211c311080a189c2098485027a0f4c3788a0c87670ccc02682f1065d0db663385391942177c22743338046013423d89fb0c5618a422f849d06e628220cac49d08bd0336211836d10bd008e0268369062218ac3148627019a008c0ca846b076611ec199834b1072213c16d845f0dca1224264849d093e131c426884b0a8a13b453585d50cc50ece0ca80cd004602dc02683690622101431384130b8e12141e985dd091e125c51e83b310aa211c2778d2e892f359c5fd84968bbb28cc52d834b0766211a2e3c19508d60334011804d06d20c4431586290c4e1ab42e38a330696213c16d884b09da117c3728545091214e452c8663190612944d48a5f0bba32822e3c6ad032a01341b485c70696155c42545c7891e065423580cd004601341b483110c5618a431386b70f4e171c47c854106a2088451c884f0dca300c276845f0e52198c2528b6f0baa290235bc6ad032a01341788311138e156419788408bc30b442f046ad8a7e065427580cd004601341b482f1062216243d385c714660d2c19788388b8f11ac24784bd0e52300c6b3822111f106560268195145d126e31586290c4e1adc211c4c708bd06560268369084612140ca85fd093618ac31486271492291428c84c508bd126e20b840d080a104c3568a491c620c72211c0cd016e256c02682f10622108c259832f10760ecc5274423819a02dc4ad804d06d20c4424d8423076620ec524862b0c52189c71884811202117c263851889370d3405e8846819b1014209894d1bae0f2c0664497891e155c667442394c638c448543df8c5e213a066c0cd066503ee0c180fa866701345174221803e23ea066c94d009a0da4315862704420d2c1a680cd08f6292471885190ad60bd61b9890685af0dcc53040cd869a0d2c6eb8311019a0bd441d82d700ea0ccc476890b120222a430780451cfe2dba199ce3113d623340808ccb12e10bd601a804d05e20ccc4e280c8819b375c02682f10622189c301820b0902298c37880cd0665088602683690c4e213c188883905e218ac314832f08f6117c26486431099065624285c681bf08344ad85ce809b0bd4188804d092e108c24d89ff13ca183c5298465091e166c1788629081a104c6ac87290e4e300c29c8c67142a0f7c4a688c701be2694312874a81bf013c1108195089e25b410f83d701bd17c643186470c8a216c1cc885e8bc3217441944bf8c4e27ac30585e08847126c211846713fd108e24b84bf0e52300c2f843df891e006466e81011d3e0b6c1d0833d08460f7a2f9c5390c5618a422f84ad094a2664504852d0bf117c6188827304f6189c4ff89e5149e12146eb894d00460b6c25a89cb05a2158c1618853106912d620b840d080a104c36784b4897f123c18884bd0c9612fa119c629095a08cc2f94497809a0bd417883110c5210342098a4513fe294c2478909149e125c364882f129a180c22985f1193217ca417c2f10c52104c206874b134a013c28b86e50a72319c22783d718d617d4526821f0a5a054a364c4971212293c2098405079627fc5228467062217f4364894d0a2e300c39484b90aaa158c52486cf13951b2652283110c4e180c2408a490aaa18bc44d80cd0669125e4848a4f13fe291418884970d9220bc4a649098c2a230a417c311080a189c2098dd704160f2c52786f1908a20ec2d188228d9314fc48444978a7e27fc522846706221014209833518a20f2c52780cd129a145c60187290c1612e2066c02b04162714066404d85ea0bc4364853f12b20134522882f06690136364853f092e0bd41888a4513fe119c51a896d009a1bc43968d72946b27fc364853f05ea29144ac8311081a0bc42e9841307da125c667883d0e4e177c29c8ca1105208c44d244b594921e9c25a49598d9214fc24b82f505e20c444ff8a4506a6119c25c872718ce01344b68959148a0d4c2e98623108525666c88334906720cc48ec647106d214e41888370732191c419482f805627fc2338497062210142098c510796293c30084b90e521c9c6018c67142a01344a68dd912d91b2617a86c914891cee4d485d304f60a044f48241044620b2364c63f149a181424b83110c5602a4299819709521b24393873b1332119c25c85550ac626ac36789928e771814188873b1956119c231891c8d9314e42fc89a48c0700d46e0449b85ea29121b5c6050bfe296a17ac36b093611ec17883110c5618a4206827b080a0a0420989590ba60fb436485c7079627fc52782f5129a370c4f2860310b2177c22f882f0946090217ac497008a0ecc28b86e518ce0bd42eb885292b311ec315862914a6127c22f45c78c52189c6eb895b0b8d1b2623d862b0c520db225ac35106390dae25a86c90afa0dac1ce46c988f6203c188828504f61b2462481bb11bf210429488188d9311ec188862b0c52189c35bc84508be190c2628842896b11ec4078a4c8937231c196807486db132422f4311860a12d46878311185a1ada1b5c369082e1014367849b06dd0c461828d0f096a0c446ea86b686d3105c202836b1c620da2188cd0f096a1adc36483111b86375c68784b5060a066c24f88df06c20db430f84da91bf28d450c46c9862211ec18286c909b6136424e836d1c62237c0c189591b92161251ac8c7061e28ba4accd0f096a) (q (ReplayFast.packedGroup 6 0x101420980768057180c1e740238aae151452c40198c4e0064452864d11450066450865907150046020801915b200ac033801107020ce460d40198046010456c802b00220c4402a80190aae118c07d89bf1332010c0998747032e0de450440fb8022008c188802b00822b6400c855715a2300c39483f913490156011804115b200ac008831100aa006650189a9003211ac1a580431d120b6a02ac023005600441c08369062218ac2ab846301f626641fc81330e4e065c29c8055069e23c43d38a7108a6248c33d853d141103ee188802b004600442ab8ad118061ca41fc804115b20db4260404d8922159456b4023949201540208ad9005600441c08369062218a47188481009a0ccc24d8e3f1546129c011834d1202241c47488e508ce05f2011c04109022a8c008838106d2013456c802b00460c445018137125e26fc4cc84f700861d0a039c19d02690156015806700822b640088381067200441c08369062220e2015c011004600ac23d8ad911820154031ca231b02060a02ac62b0c520652015c02300c6230450e802b01f623d40378023027e287c02a8073039103ee07d8188839300442ab80230d0e27da0c4c011004627dc50e802b138635fc4ce86830311060e1bb8926829b162424b413f804627dc008838106d20c44718804d0666126c47a89c30a7e05c400f834d19921ba460186850e523a3c493813f17c6348c511413f80e61a1a07dc01107020da407d41378c5618a45028a090902037e253845e80c7231c01ec02b1a8100460208adb145e0044020803d118d00460118a1901be28bc008846300c6293431584a70a7a14cc0cb853f027e0c444d28133808626f2031c0df145e018c526862b094e15d2031c0df145e18ac139827b0c4e2934253853300c60e642f040df826e272c517813701be0b740a6848b0022150446381331806060c008846300460c444f284bd0e4e14e40e48a0d090a2a8c4978c8d1331072618880190392293c24284b4830728bc008813701be27942cd84b30c4e183c317862510c504ce245854108c60c446c940df85ba053424580110a82118c18882330e521c9c60185391396037c09f8133117a235411085171152060c457413381be300c0088463062204cc33d89991366088428b88e5127a060e0c185d0826700442928c030606118c18883230a5a04ca191c9991232088402e8ce711c90c0e2318311050a09ec0cb81c302662664110801911ca29d40e440df8c52189c2428dd701bd08ce0088463062212e42fe88c300220c44181860b14da0fe411989b2860717f446184b306d50b760a68011004627dc4e188c10032122c2a084630622333c3948c030442072447a8345030602420a6c023007a286209bca2f008200f409b89fe827f1034209814c826f28bc00888c70622150431380191a461ca43958c030d9a07243c484f50a5a073a020c02314310046011801113ee287c71888f5003e04dc50e86cf138604fc511854d00822304630817100560c44691872b0d9a39ec0c4c719124d04fe02088c118c205c471888f5003e04dc50e86cf13860c442b68333068a07243748c030d0a1ca4747892717c601cc6f640419c6223d400f8137143a1b3c4e183110c5601046918a230ada0ccc09f8345133a07243738eae827f15b4754404188ce38c447a801f06221ca43968c03048e0b7403683ad0082259c05e85ab128d04de36789c309020c4431586290aee04dc460813f133a128c22f413f8c56010c75786790a7231bc6968a22826f270c188828504f600ac19686ed101e267451181bb033a3b12008c3110c5618a456c80111406295471884810d9e2404551845f139e007c4d48489094e29640ce8135007a232a09ac0431b5d004631586290022129c22f84811491018e60d8ace802300443678a48807b0c8c6224011826a018c09b89d1007a2fec0084137862218ac313813714c2146c24d83950ef504de1888d230e52300c524801186221d4c24d8011068d04d60118311050a09ec5028a09137e1204551892f133206ec27b819d0e86206402183231179018e188862b082e0a1c206840500c600f409b8d231c6212044838aa3173e007c4d7813514d6112c0498a66807b0c444ea848b0079018e3158417050e1034202806313aa27442408b9f01d318fc4eb4063949a1ca4601846706221534031884106462924240833303120d1400c82da80c718a403184ab1c7e2922031c54d0e561b340b8828504f6189c03181bb0c7e26dc0ce88210c920732031c2850c5209cc206827b0826369c2578c0100c62a8c71f813f060606440d080e907e1126e3158627190d125e315828504f614cc05484a903710f7e2fe836b0c0e230c4f4436d8bfa26a430586111366230c4ca43338c56189c525404d8c56189c24081850a41008e0268369004627ec1b68943066623c41ba8cbd12450cce011836d1286375c5068035009a27ec1b48627066626fc76a8a05069e0f7a199c0810666008c1b689431bae00d40268311038a21bc105849702e205dc3a98a04892f276c50689fb1406123c2b28d590847379c395436d809a008c1b483110c56189c1b68a050902148428c8171030a26fc24d8a030a7e189c3c483b38c92190c63d81d286db02dc026802313f60da4188862b0c52189c27583331406123c2318557097a1c9c1d988451072) (ReplayFast.packedGroup 6 0x14e45268c6f134900ae46a88c1116e234445a860f009e1d0a011c01100420c9c4e686270c42291433685f0804300441888ee7004229140118311149e183c3128842804729144f88625097d0086008827309a63b9c14284871a8606440cd83110afa2794140827b093e128c12081371052237c12781d5106100663238860802b00440cd8021094a12ac00a8019143201245264021804600444e68021096600ac310801909a605c418886271492294c7718353139615941d988628057008c00a8011090e10142098c51005500f618f8d4a8047005400884870c5618a40118c830079008e1c080111bd2137c6ea80210966134c142827b0046152c0dd890d103a14b45264023870200446f484df090e00541fa80210032066c4e684d30622103420984a507da286452489cb134a294c2888565009e215c3a485d70bbe279442f82591059008600a801100420cac522402180ea005200ec35d09b5005600c8011090e00740118603118e008400a8ad90d963b8c52a40158022066c2448311143e28744a38ee3093a128c00a89c3144601cc4ce4021918e004424380230c062734106801d00320e040cd848909a605c4188862b0c52008450f8a27128e3b8c23280151386159402681b7133a1cac64186cd1446073c73d80fd032e249c4b382311c990086011838100220084008848715462694008819b094e152c4e688c7090e2a8c20684050c56105c1438b9f0046083400e801907021224188804300c601b4123872d12bd008e00e80110336121c3158417050e103413d84050502010401188c111722a8c5cf84a7116a090446b8223102d008e020801d0022134c0b8819b090e0c4431586290046128c2578c83095a28744e189df1446152c51586090846311a011c041003a004426981710336008c3658a1d1386267424e80430d5e288a011c041003a0064008819b09120c440238e31004623d44e189df133a004c2b2813500861d240ce8a2b094a288a011c4b3003200440cd848909a605c42438039062218ac20b8287081a09ec2028281173e129c120854b004601dc4dd89ef00e6265203bc077132626dc30481750e561b3461a81d280ef010c3a489d7145a29aa023c01109a605c40cd8a1f13a226ac2538811008628b45304041803200447718a48803b00641c0801103360bc400e892b1dc60b5c24e83368043137c0208de8803b0e0431580110c52121c00e8c83033612b425185870042011c52c863f14bd011e00884d302e20c44313854b07662182010c0e913a90076008819b090e008402388b7003a154c465849d11a1011e010853f0032011c2b28553149a00440cd84890622127452a89a91c6224040098cb70269011e02280210a7e0064008819b062227444c98e3111d2004c02389cf0a9601b433c8539089a02a2023c49d0a9e2752010c3110022066c010807705e200641c0848909a6011c24e84a514aa26a47188023026a065c0548511066e30b2023c047003200440cd848709a60c44315862906e6298452c8e31093e0bd453580130e9a03346168511108101de465849d01f5008601080fb09660bc4008819b096200641888045008e01dc036801305ea38c416b40778cf2197c56a404786e626ba010c021134a0044022819b094a006403189cb0622011c7574063896600442438311002a008c7188bdb12a21d2430189ea808f00440cd84a509a605c418886790cfa091c29c8c670d9a1cb465085f9089e074c260819704a2176456989f2804700442438311002623743018076804300440cd84a50a4a006424489cd03ea134c0b88487062222dc45a88d7009e1d2445c820d0c062354457858b0c02024c23285f70e52066439e84510b4a16a421283b106e213843884019870200440cd848709d6008c00c818300c6232c2ab804700422302023c8b7050a09ec55184a7116a160c46881bb0e65008600884d309d60a14139801903220c44243819b0046060c03188cb0aae118c023807b05e2053445a813f004212940cb88d70dc61bbc458414d8046018c008819b090e18ac3148c83095a234431f88d6808f22dc465862b0c5222ac02388b5095e320c0be88c080c700f4275801903060e046c0814c807b00f46c0817c807b00f403141838022008c0cd8ad9093a04fc195807482fb0dd41b989348033008c1c08011033624ac00c832b15b2127409fc8c101f70dcc4684019870210342028449002227341c084df1bd2010400c80558b82189200cc0110702137c02a855b003101561c0801109d6066c02a84a50afd0156008838109be37a402084f9139a105c20684050826188402a87e3069e0c7202ac66d07be297a011c4eb070200440cd89cd090e134c188862b082e0a1c206840500ce008c29f8055125613e426f81db098e37a419b804115462e7c3108077069e1f8c32787cc80ef2404472890f197223b202ac01103360c4402a84c70ef501561c085888047019c1c0801109a605c40cd805500461b2c07d813f066e01da09fc49d094629344d289cb0086151a07dc55f0a8a273c24e89d48047019c1c08011033624ac07d8545026e0cdc2538022826f127452640fb80220e0426f8de9008224ac02a819b090e103420280fb0992112400c40fb80ce18ac20b8287081a101419b8aa3173e1cec52f40778622210202ac5570f09010600884870072))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0e03a803a8cfb1324267845e8a730afc29c467b874e0fc233cc1f3122116661d385988ceb00341d48e0a8cdb05940eb818a8cc738fc0e9465f8c8e19343f94041808218bc29781ba8b271c5c311444d82ae113228dc2a314011456151850f0a3606521d5c59301660eaa1a3c515068d19665fa81f28caf0234648418197ea30920bfc17f03020a22317c629187d17c62f882ec8c4334ec07a45f783b617da2ecc29b0bb10a4621285a3052118461cc80cc8c1f0aac06c8609817a3522303c32f095622ea04fc1ef013d17860ea85e08c07193442c460183b606722fbc51118ad14ae1198ca504a10de6295809918b230841bc45f3867a316404c852d04d117c600383aa8bc309744c645dd92d613442c48cb50b0e129471f45d983b6281a2eac48305cd17462e080fa8b9b07c43a0435786ae1a622e3c5e70bc6117a2d5c5150c7916a621f80e70249167665983f28b07058c33a457583aa04d22b2c59d050d157e21d8cc08aaf16b4297455385f60bf4229800305d515361758d7c8a9710bc22484090b720a346cf8e07079d151e1738c53090618d2245c48b08910d5e37983568a8b10cc22445419a4204a21dcc43107710ef614c8c8887770eec1fb83bc8a73027c0924533870a1f9228dc16503ae2702114c681125208a228bc50108bd1416219863c8a0700bc50d80c889f30d7c62944f78a1e1612277c25d17d6032a276c27517e1138605d80bd11010d4e1ae8352827307fc39f813889bf11f4272845e8097012c66a44c199d618e225fc52d02e912f615085cc897310ec1b143b3885e0eca25ac3a3198236741f74035806a0f42258cc01194512a614e863a8477161c2718588846f08ec11b8288893710dc2dc828d0a0e13ec31c861b04da1314649845e892f07f44f0448b887a04a2244c1d717dd121e003800301f1121632b883488f72cc407e8a9088cf096423342d7884e0b5a143c42b050d018e217806284e70a6c4a04251856a0942106c27304190a4e282880a84130824065417b852605ea115c2bb045511ae15d872e88cf0aec4c842038022080a232c2b117c9118e008887888a3194442f444f8c4e295a09bc2a3026d113615d82488897393c2244193832615ec0c540c18742030221cc43912f905e65918ab702f22cb208fc52d0132047a211c27305a1105e5a7863f169507de2ef81f6880b0acc6a343f9873223621fac5df04510f7e217844887a70f4c1ef8b3f062a2cd21efc30b061e2cda1e9ca8114fe0c1c54143b9872611221d9c39908910ec606989b087170054094438781b2258209bc1d7026d08a60f3822886f30e1c71243778fc21e543cd84ef0f3d0dce0df8e9d037102360048003011905560f4815486e311dc6064369924a001c63142799cb20da413c436d879e3a941e5411b92fe046a1b5c2a10c71060e68c8c588183109c060818285b3036c16c43698e061a8a1aec6450ca620da1a9c8350c9221821a8c48f08ce0c2425c434b854629746118c05068f140c22f4333894a301427180d08657017417e40df89c6037a194c58f077e173a191c4d10c350c6e21d8ce886230bfc22c834286070c0c589837517850c0e1b9837716110bd612c8c3c85bb00b417442d7817a0442143c297010a390a01cc03909a636646c440cf82e628c2055c4db093e033c26b402581760092041c0ab01050a160038cb085030a041428aef06962b9a142c34f06a22eaa140cbcb15e60d345d8404588ce0112119c2b50465094612b8c3c848f0a4c4aa423384ae36ca117c2b304f10836142820c83830e8405e81c10db9088e14d825d127104d614c8134844335dc1e3420d802206320e9c011050a09cc0ea818c80e7075403941cf82062c7a0e3c421038d067614c819c8393110c3908954817f02fc39a41c788861c8407641b7886a0f4a0cec25d05a1066e06e883e833302ec08341958546143c31b418985461bea0c1c9dd1c5e0ee20bec1c702eb058c04c88ea82a30e1c720414d886e04fe2878e50826f143c389413584ae35e207dc29903d2095c10b40e983d2095c15a823e819b13442c440c3817a35ea049c493025101ee0ea8bfe80ef10ec1f64073856e31c2036c43300c710ec224404f82e62bca026c4390c71012614c87f0804f009c47140478afa136a022ccc9062635aa020c22f1a6500ae22984590a39009605e8824804300b429d401d879a38cc1e7401588662572008c015145e00444e68021041a375c18889e500561704020802507260d7c1cb8a49003a29143088555113101060108011139a00ac2e0820d13ca066c1888041004b00846eb8011139a08344f280251859010631382df0082181c3088a53093e2912020c8970c8e2272015c011139a008410689e51bae3754012c3291342231a011c60b0045008600884d30042121c301840508260f3c0128de906c20d7c14282731ba60642011c5551a35008600880211baa0c9c52280110042375419389e5008a189431385f080432794008802106360c9c1948273139a0a0410b80c30336008c01584f9148a011402088c6808b183c5274041895a04045278a19134a23f44b684650d6900ae0088021064e291400880210652066c01184ad094a0c6c2448311005601046ac8a4e80831c9c29c8041133a288c73e89c280831c9c29c8011062201044ea899306f60542020c727008a) (q (ReplayFast.packedGroup 6 0x146c4908007065202fc221871f01da072443e40ed8d2a03b2003c1951242146c151841f0882076c2ec8007065224e41c08619088624cc38e871f0a4a1a6c34a899701da072443d41898b4618c20b4c00d1aca07c437385d905721e04300841f0c8e1efc24082ad0bbe037411440078bb2076c1a089210312101c151850f09ee16245148169093a09dc00386788a331a9c3ad8996898f003c29c449b84ae35d2228c3c70f2d0d2606e80db0ec9088634a841f078e072421b85c50f2d07263808695083e0e8405e82d71cc6071e1a483b681870a3424d850709f61c5a03ec62304860904262815c801b1df41c2800c8033191c299400d9b46071c00c807d001a2fac263865101861f9a00cc07d0031071e03e8450826f0fac30d407d9b4601f420f822080fb00346b281370c8e19340e3807d0f3a01240e441c7801a21d402481c710d514560428e10886f1a043c6407d8c4e10fc085843700fa394427d867489cb139428e450988fe120c6aa44c78ca21e6a240c6470f9510860ab826087ff02143af43bd8a620ef21cdc681078e21a20b7c0d9055605ba129c1650cda33f42408011008104de09b881b04a60ffc1c28da317d6003420f81370886377438f8695078e0e6a1ffc1370e21094e09b864d103d04de210813682370364129811a826f04dc3be43fd8af2188a1fac25b0c4504de6b2843f026e0fd20e4c79703921e321fac00d0ee104de1e386930d3a1a6c37a813680ff110c38f8695078e1e7a03ec29d0c4e10fc15c810b0746171421b8c050c72106c27d834300fa01fc0fc8df0826f0cf41c283fd073e04da095c11902550f1612d896a82c305841f643bd898e161a0ccc25503310e6e16b8864871b1d0426d4371851e1ba21a3c2b50779060615681808683248428a4329801a1e0218fc5e50b990bde18f8d3c8447184c1b841f383aa26320e9c4830651060606e83f482df02ec6a44035985a00d2061c41f018504de158852d0c820df42e98e3c8187021406140bf870a1f3205cc34102dd00c63328728801b00340a786ae801b368c00681d50536059405c80310bb204d4514865e8063003405c8da3088233340ea829b056e0b440b28031026e118c05f41379b4600340ea829b056e0b440188260817f04dc32f4031801a02e46d18441199a0a6c15b81650092165c05f86b3006231040518735192201740c08ba507e5060615b81d502ca0a6c0e9818d1bca0a22018c43f0db22e9401840bf801a02e46d180490a2a0a6c2208ccd03aa0adc168816518aa01cc4c585310012002c00182230e6a16a41ff840d19da0a242c8889f017d02e66d1800d03aa0a6c05c8a0708a102e66d1800d0882333422881d505360adc168816504ba196405c8c410146060439a81a10e9e2fd427181f3089e1462111c2b704ba165c1e28c0107dd060615b81d502ca0a6c03d81d30302056a0a6c0010a6a33f2006c00d1b460d9c0a686ae82d316242c284c50a1205a429e41678a5a1dca006c00d02ce07c6326878682cf368c1b381db0882088a006c441001a04aa05fc6470ede1efc3f580bf0f9500362208ccd1b460d9c14d800d0cbe053c2878537032a377c0b3838d073607c20b3c1db05360ae41688ccd04c203bc397853d02cd00366d1836703b60a6c15c82d1087e281c00682f709a2132c30b84c50ddd0bde6d1829b06ce076c50382d108821abc0a7813f0a1e0d1c20085890e960fb417b839a8d5f191c3c4443589aa2f4a1e6c0990f610d9e328878483e3032c0f8422d8bda28920fdcc2d06ce06320f8c0251685064e21a82e50799059e14d82b905a2282c0f8800d03f6325c0c985810a12059a0c9c50b1c5208b40c9827d191e016c12441f18b0e16146848475098e08b40f88e3e845b17b42f7822c83e307c4124420d841a0a6c44182d08c6f129c389416982d22412317c2b50c5d114632684508a6f301431b84371cbd00c60ea8165053600c229ac4eb1d6d08b611686ec80e314d429b4029874600a43a68070805300b401483cc8a6f1abc29b474d80a6015c713416182c20fba3a1ccb3011a1d0a39dc361031d1b6635983f0806301ec018818c81730a6c0b285e1056e042c2cb843f03aa1cec35983f107de179c46d874f01721b640c68007028d0d1e2f18346814b335c686400d801a001c05285a88e9719e42c046ef8536042c21f82b90dde1d2639e83f08e8f1cfc3124743943603ca1a3c5e70c2a0d1a39fc32f0e7e0cda3a0c5e703fa135a39fc02d05dd0d1e1a386368033194400c473d9b7e0fb239dc1d503f2196239ac1d502ca0a6c715807a8e67114c6b6472f83f204aa396c45708b6135a395cdb507e51c9e48b83ec8e43023467c47138b0e08ec29e47118c8e208232cc2b705363154039865917ea1d3c4c78c828cb30adc0b2898b18aa002c32c46fb96862a6407e8b5e89030644240818a8de3163c4f145978826165c14446ef874e165c376c91108bd1b662e386d91221072614781c88dd3079c05d8b728dcf195448e41c988420722372c3a31ad11b8e197802d066d1b462c38585098a38fa2dfc5bf13351b3e65980948d970e8c1f6806119811b267298538806300c464b468598fe1a143f446b78faa27743db46b5821a26022d5c2a30b6e16aa357c16903211ab63ae877306f21df233cc6d10cf214f2343c4011b351a163f985a30f79) (ReplayFast.packedGroup 6 0xdc20bccc5f02f2063454b434d8aa22da20b6c1b902da06f2186c62911c10c261598d4884e30d3466484c3072109a61cc84d1065e188c65a8cf4849b13441cc84a7094a1cfc19142458a9a35f401b8d4e846f02ec41341cf9682073c5a3420b8c961e120f6c08515e5073e1848b38839b2d745ce8101152d06de72386828367144c28b41ab81ee1ffc02841a1881611220c6c30d153905e618c85a882ab14b440e414d94fe2a0c1898a86828f187c05586248283120c282413d813209a4285410d8866394421d825b0bd62ff41228545021a340a087c2551855043631183211dc10396219836a811302f42b24083856e0a640f48597042901960d5823680bb02f4143405b88a60392028c1cf16ad001e1bb84930cb6197427980068003014413882b705a2014400084eb0506043413882b7032e0b040328171029a33f40c680891b1a1ac404181a100b2016c02e810f0aea178409e820b028224ec49f89450bf21ae436681cd0a7e1564634894e8283082c358800109d605041b081470b120004275840704e218f40aa80fd12ea008c4b7415589d6101c138863d1192008c4694147881e1054634852f07de17d40f64141882a06dc099c0bd0efd043e67e8089000213ac1418271031a043420a819713f227340a380c7036e11840128001127624fc4a788ad0ab23ac4099406580a20004275810d00ca2fe40018cf30282031c3b887750176240c0bc406584ba014400084eb199a124c672405183aa07643758bf9035a075402882b700ca043c138827f00b20e6c0aa84570bea1704477410f987a042c086896902161d743bb8e770f010196769840f082a01941f7405183b207540d6827f021e042c15b80510dd62fb411f405183b2075466686eb03660764085810d12d2014403a866d021604344b48527049901460ec81d5036604340858bf901461acc02880c70cda09342a483f6849b042c413882d0ff609341c3466d92e6233c08089ec87ef344c1c98543148e231428f89e707ee2fac012894a8cc711e423f85888cbf1ccc45341df83d204d415a82570bde09040ab81de8c13036c3044007800e1fb21c8c0070721197600387988cb7001c42444c7800e1e0a077c0070fad027628f8a46801f003c077867e801f027400740ef81de04a2242c485098d01fe12a807e8cb30fbc69f83f0876b0edc4d183b48c5318a4315845e8cab0a2c38a895689fb1df43b884fd0ee50d2e219834a8ca309ac6c343b18d3e0ec226ac2fb0d5212843114435886a166c36f84d517a9137626e865117920c545d74651863232a20bdc21d02f519363ee87eb0fca0b541798ba88c17325441845398c162f52263c4c70c92191444744c7914a194c4484485898e196c24244c790c2197441b411f823e1e3a1b3c16308c9027e15f800f02ae2fcc04f8248816b0d9c00780b50a710d9e0f784c6839305940ea81c8800f001c1b34441872a1932003c0070d5e1104690812e8c9b134416f860712d5191e04c87b28c73132431144fd878e1a4c34f8c588327064c68a85af09f918be48a850a8c0709bc46d4583867a160a300cdfd0795152e6a2854a8bf7109c4a4417f802205fa0c4c4250311142614e89c880830aec02041779a421424173404f809e2b7c0bb8c8a809f2ddc0278b908bcb02143c745cd895634922ddc52d0a4e1eba266c4530999114622887de89fb14bc27e45a9861e2efa1edcaa515120f6c54b4597931e119a2c8cbb507b62d6229ec3370dc61c6229bc68b02a5115e22b84530bf5073e0e78a888a6b00440bf897a8a6736dc22f44fd8b0a161c26284fc8a43096450744cd899a23fa28dc5d70bbe1f2215cc2b90c0114662f289f48a170abc71644f784da355a26ecb031531136601b82ea85df239c17740f580c203d21fdc47d07f61482260cba31696040c5504481815e3212238c0190e1a265a227c4a508bd110e24385ca883f000c0634195947e316a09cc2b30bae0b62083c19505fd01fe05d8107027201fa0d4c2b103510fde0158ce281c70acc07185df0eae265a1e7c3a306d904e609c868c8737002c0018c7282db05b426e438587e61a1c06f8c0484a7115426c422b83b605340b282b70536094c317865702b608ac298866286fb13ac2494373855a0df44cb864105e21e042e983ec868310bc1e743298a321d12150c4cb0a161622058c5e503d216c40f68e3b136a02c2133c4eb1c2108a62da8e608383070417d422198a6312c2c441f783ce07da102ce611809072662a815b0391054621584f3010a0f1c707815083e30054249847d053a10cc31382b703aa0594139814d089e1304093820506e6195c0e4c0a30e6907061958195894e05ee60d81bc82d317ac4d880d30abd01fe03f868082730fdc33b40ed88e204e205fc92101d9001e3be8655000e0d9a03fc0bb04cd006606e85df17d100362f48622800f001c05f8d651b4600640b4809100fe00320b4c2b90b7609740d1819d0af2189203fcbeb00fe088436b87090eee177c06e818117d21eea03fcbeb17fa096c0e281d90196107c01287750ee61dc41588163010a05ec55c400d801a1e0200cc6470032107c03f40ed854216ec0d1825903d225e205fc00d000e180c326865f017e17143ce841f078e1a4c34b86950e061c7c22181c10fd102fe326841f07361a5438f83850885001e0f8841f02d2))) (q (ReplayFast.packedGroup 6 0x37439b84e10196025c44388811006224c147842b02260acc3498d470d3e02b204bc00f012e02cc05f888b110a20041bc8876817f277434b87030d261a7c21380150b3618c4056c7670f0202b44d840b38bfa02fa04bc7371046109c21989dd0d261a5c34f8703016638dc2d582a3069629740f8859b10020634318811d13621f0c444809701a617a40ab838517e502ce00780b30926005401585b70b5a038404884d708be2afc2718ac10a922102059c00f0165037609380dc8287024455e412f8ca6003c3ec40e790fe277444940dd9062003c061c6530f0902fe3db87370fb502e62e08146816b0374127883e8127100437e407d8876112a01dc3ff0ed1003e26380930076003c03e82cf07f101f6263803b001e005471a8d210c322fac39b817700ea01f2007c03b001e131c39b825e813f053404f8b3706322cea04fc317062a2d1203ec0cb00fa00945a38a85062e2ce203ec091019613840708abc807701f405f809f016a00ec00784c70866024c2bb84c50afa30141358602807701f405f809f016a003c263873701960e5c71a8091073210cc04986250c4616dc17380c3180a09b403a8e0d00761114094812f0b8e02e407386c8825f01d406586a9192a009430587c3049e04ba061c07d017e131c1cc83970c4a16dc1738623013e02d439b80cb1c6a13ec2bd85c7038201d40128b850c160b0c097409f80fa02fc00784c707320e5c71a87370926049c00a81770a0e13ec2bb85ad00ea117c31185e70d52325404f40bf8b720a342bb8624816b131c03e83991c6a1cdc06580bf00ea02d205fc0bf098e38d40498623196a179c73081dd0b0102fe03e84c7073201d403e800f098e1cdc06583971c6a0e6404980b50c46115c35482e7192a060c0288731028502d62be8b811709027e065809101ee1ffc27080e1156501f600784c700da1cdc2198449087a03dc2a0809f04d2152c03a80cb00f9027e00784c700da10cc224843d01ee102404f807d025a00dc6b189651c1231b204fc47305ee01d431285b90e8d01f602883490f01010606d80d91055003e007850709f601f402087171d26188a03ec041001e13ec287850d1db62ff4094404180fa10cc007843d008215dc2244041801e143403e80bf0186032c093850f012601045c081dd0b0e0fe427c8075004a02445958ab7164e02d453d404182fa01f4007850d0a1e024405f80c30196141c27d8717012606b42c383f909f206dc30d81ad0216003c28384fb0e2e024c31385ad0c663984020816b013d06b6007807d087a10cc2bd844882fb003c28384fb0b2504be0488ab914fa2ccc59780b5862e038203ec00f025e096c28384fb0e2e0ff45fe400f801e38d42ec812e801f024c0078d21037e15fc1cb812e801f01f405a81510b6e1c5c1fa800f180a10cc097400f816a084c0a885b708be1c5c049807d0afe02440be828d017e09b4135826f053a032c09781ad0b4207740ab81c309ee0e6417380750076003a0d6c46b03b902d605a81a18866131a05ace51025e024c6028e5100fa15fc0be828d017e0e6405a4143819602442608c9509c20384554837b157502d622a82e704de13a420584110172050c0ee80910342082403a8129007602d20d0c1dd04de09ac1368623034206b46e5823e8343070c60c81ce80fb084c0be8093099615f4262845f00fa07740978d7108660684274407d89961314109845f02fa024c7288d5503b20b2412d84030c2601f413e84e8842716b418f84010c6905f65fe817d025d06fe26284cb012610e448d85ad04de14ca0bec0930b02131426584331ac630142d686190c2609b4135826f08be090c03e81bf0172372a0afc2ef1175024e04984c681f30a14631409384621434049815f086601b471a87370a4a14fc126854b19a6098c0bc827101f218cc199862302fa13bc2708e47042505f62198449087a05e43b38819101a05f441842718866112421e838a84c701d4126c2310a1a057c2198449087a0e2c2dc85ad049a3982118c4330926057c245409382be10cc224843d0ad6024a109c0e1012201d45378abf156a378455d41a3963a2c6c1ba8afa83071f0c06e878082bf15b426383971c6a0e6400b80e108663014135828d02be16dc1738493034615c40c18cd31be634dc21d8061039f04940944183819600940e7415f8ada05466aa8d63025d03e62db85568167222c4368151110902b606980d9021a1f0a037cdd5042501163658d36807f0cf40c1401b8462017c00d815e80630bac65382e8803700c400d8cd10462017c4d384af095a05e401f843f07da100422480ee807f03cc05983ed087603ba018c0751a52334466d401b9a3a3344037832f066e03bc1b4801b00de33441978337087a049c32986450a8a223200dc4c704c63344197806f00be08c461b80f901ee121c21e80ad066e0f7c224812108622884174804517922d0c5dd8b0b15de2a645d5801b007e01e40188350808b01145df8ba904e22baa022c04506ea2c3a022c04506ea2aba022c48f008a0dd45824263898e17f41188aad04c50da611880f6865f08c4695406f99a208c4182836902f1015e037807500ae0cba1c3c53b090632fc1df833f05d50dde14c849a85232774339829086d702640d484650d8a174c353862e838f10ac38080bd0742071c33042a1854214bc368418d946e) (q (ReplayFast.packedGroup 6 0x131c02485d904ba076c0ce827511e609dc15c829b04d201d405089530ca201bc21785c10c4a187c26280ad048a0e9410840ad872e12e4662858480df01bc0568270814301d42888217014217046eb82710315028603a82170a22381c31285771b3e01d4263800f00de02b413881910316085c6eb86250c3e2e943c08d1f0c9a23cc0c8818b09fe04ec10b80b71372375c06486c702b2189430f80a10d2615ac2e3869f16021eb210bc21700a216c413780f684e31d0c281805084df2e944988e3e84d30fe44b2861109c6079c4b5426387263172126c08509ea0d52123c07501d1079e2c6844e81c7079c071401d885e0072121c5911751025e18282da80d701ac04b423f862e025a11ec389012d08c61c18096844b0c5404b42138626025a034c069012d0826187809683eb0c2c04b41df860e025a0e7c319012d070e25b80968163096405841bf83ae0a820dbc5730151001e2758006835f0e5426641ab87ca0eaa072c0e5098d061639b84c682ff18a414f417d9a96347c0d3415d88f21362005c00b083d051614285ca825b191c3b740fb99820e8c39e40c7892a1872057cc05097a18d2041c5e30cf501860418c39018e018419a80e9072604b2030c0af18260184311825b024e03ca063c62504b6097407d40838106133c2688d010c2605142f582390e2e031c0938284818f0ad405780c7053204d410a88ef030a09cc0bf80a908321fd20a2c0fb024e03dc367842f00c60c9c37240838106096c12e861901f7032c221842f079d020e09381450356025407d815d04e6134415b81450356032c39b851f033a187c21d8dd70006028c659817d08ce020c0d78415080e106438d41ab80c60c8418d417d8992133c3148a25187a090433e80cb13fa09fc27684e71ab90516142814481f70ee4093843b01f5057626881270d5a1e120a2c0af01ee14ac06340fb81ee096c1428393077219fc04980fb0c3e05142e085cb133d03ee1dc840f1a6a0e4c15a84cf09a2304c11c823d0c261c5c19882df012a03ec0ae80a9004a16ec5a5415d82da0b344c74145899212a407b825b099e134430f814504e602a40ae4145850a025407b82b5028a0ddc2e78e57144a244c02f862082bb096c15a84c904e60a4c0ae8a250cf901460d5817d00a106b61e6876c828300b40a041ab88f601420d3c4dd0672025a0c1c38f012d05f607f81011509027e04b809f0eaa0f4a0bcc42b06ae04420a0cc7702820baa0bbc011185a37541ac89828287050c2b1834c82872d542a48b52825f089c11281a6823b0bcc04b41138a361e02087c6430f0d03be3bc864f0f0d03a619b8179012d039e33182ec81bb325404b40bf85aa025e04b81768167301c06540ad8a220e5c663409781de049c05680b3017e025c5f586b6812f210c05f80971a42082a04bc0ef017e1d9c04b80dd01de02fc04b80e9002a124c05980ad0d7e039c29f842b078e1a040894097825e025a074c0ef017e04bc0a780e9012f2fac04b40e9817e053c05980ad01d2039c21586810f6d03a605f814f0ece037606e87d281c302ec08740bf817e02cc3db40bf815a10b43ee40b381661d9c05f82b301de10cc4c28843002a16d424980ad01d202f412382d70272046c3e180e11a42053c0d981df10e503860778433130a210c0708e350c962102074c0ef0866261442180ad023a224c1e388711c6a03a208ec0ef086626144218d2101d3192c44a40bf816602b43ee83650fa902ce05680b3016e1b1c2e287dc816703bc2e280bf085e170412e85d1113e01d40d540ad81de050c07780b3086602b44c288430d261a7c4d8864b01a6047407780150b6a124c0748233095a39843c240ad815a208a059c845037e03bc349869f030602cc0778143824e1d9a059c6930d3e1e04059811d98b61f0a059c25b0bd6188c30f8477016604d41288233094605740ec84d6816717ac07786930d3e26c4069855f023902b6349869f015a02cc1178780816703bc0938143016605f20a1c143015a1a5c38186930d3e03bc00a812717d6166c0d688050bf6200a0d6c22f107902b607780ad0f8602cc34b86d30d261a7c09383710b36005462d817d900e191440440ad81de10ec1eb80b303ea049c0a1825b0bd6187c311847702fa10c40db8411082a0e8c53286930d3e02b4077417d84b617ac311861f08ee0ad40fa8e910bd6188c30f8477045a05f41ce806282fb04bc04b85ce8287210c10580b381de05f40598143035a10ec1d181b7037f190c42141b784b617ac3a48622835b1e0407786930d3e060e093822f0fed050e0a1878101661a5c38186930d3e03bc0c4822f0305050e0fa80cb01de13840be81ad0bb212e40a141ad83ea032c27080b30c5a210c291859f169902ce05981ad1089047621d825b0bd60fc472d8687082a04720d6c1f5019603bc2708e351a42050e0708142816703bc3ee8e35001e3484093880d107202cc3fb417d82fa1f0a0c1c127100505f607786930d3e049c62d876682ef20c4097c649108a04bc3278842829b05342ff8538829b2f4c3028bde823b187c37886228227219c71a882681bb02fc07780b310861e4c71a820a817f210c32187dc816703bc42186430fba05c41a28091010a02cc35081191362034c1178c5b0f8620f4217843b0746157c2f785ed0252124c00a84df063902ce34a83c6812f) (ReplayFast.packedGroup 6 0x96c3da87650f9602ec118803f050e059c0df878e820f0264083825b0eed041e2638075006a049c21786250282347c3c08107050a04740e641079aa618041e84035804e00d204cc4c70efa10ac0648107004e02640c8833d030200d612e85c1009207ec6618625006a365a0c0c4c7085e1d8c340818d0d26166c36a86dd03020e7c3c0834106da10ec0058cc11c4e0ecc2f382fe8323131c083809901921df421582ab007e018c049878118b6351c3508695078e06543c685df065225dc29281910f410656217802704ba17040fd82111985026604c80c9020e003c3fc87eb0556036462d8d490d42009434a804908a1041e263810717d610bc3c280c90efa065412e85c10c4a08141328d7d00c60c9c0a042658f02149c1944195840a10ac32281950f7d041e3c280c901321df421587f90c8a1fac62d81850d4228ec3dd4099898e049c04c8185020e012410fc7850c8a1e22102c6450edd041e10f81070eb907ee013825d0b7e09a204cc1fb040a0eb406580bd098e1df421580150b3602640f88091157a06343dc4099801e16ec0538aff031a1d8c04c87a084570a6c13982d1004e02a2102c4c703f610cc0078e51002a138c23e851d03e202a20fdc2050efa10ac0fd818c840b1d8c30787be83f7168c3c4412b898e049c3e686490fca194c3278785001e1f8a08dc9b91a0901be11d806e81131e7403f864f0f2101fe26380890f3e049c3af82b300fe1e0400a859b0f3a192c3c280271a42017401f879500c610ac3cb80bd017e046c4b1878f0e0a04d434e84368113190c3ce407f82561e4403f84c7024e022203fc79d02561e4403f878d0b8a190c3cf407f851e131c03f81270ebd04ae327879c823308ac139403f825600fc1cb820507021dc43be842b078e0cf434c81d90de61e241be8354820f1ddc3b885a70ef900fe095826504ea0e5c08c8657011a00fc14d80270312059470c810703f615c406e4275872e0624390420581020814132c265007f04ac1cb8381007d099614d8119139212242b6815a82cf09942f987b302de1e8201fc77d0ee6059c01f42658be61e8a102c12b072e04c20e3c7e5010a1e7a0bfc433040904162b885771771025e479817e803f109c05e83a101b60acc1178d4705b209e435086a30bb61a5438086910cde0b5c1db810507ba071c237801f03ea025c33585a484ab0acc30441619b4e0582124c717049100de1ac8037078231f2056c4990159084e2ae878483a315440e8420197562a640fa8bba839307245c540e1839e03820ccc4d90782114c109800905fd03ee05580fa81c32d1c07e8b6080ff036c07080bb04aa066403f82650d1e17fc100426f84de2a7a138cb5d16be0824544424198263474120426f84122f0212ccc1b0d52334c7018bf2849b2f3c5e08c79153d08a654f8227976208fc5e74223953e2ec40fa8bc0822f08945d84019817a00643878116842f093c32a421388aa0b941a141ed970e2e341128a8e83cf17ac17a41e584b2170453441db831223620ecc42b078e383c126415b83aa0adc0b2829b18aa056c00080a317de062c2318e2883932a3c0fa8b86835314046b14191856e07220c4c399098d05d61df8c3282c710ec5b5413b8276097a0accdab0ae206f20a0c625113e05746be413d8cc614ba09dc18506a504e6582823f03ea2c3c60f8b0881cb08a4072403380660d8464b412f82d60594045411f8876260a056c04b044e0f5202ec39900d9009e056811f0566017401381db038a04e404c852d02761e5414a815902c60d9c6fb812f0c8607943e287e3056a096c1b5413b8a5a026415984c7085208c419e83d906fe04f43c086f70ce2034c21d86610eb20e7c4ec8640827307643b940ad83b21dcc08f82b30232017401381db03b2071409c87e50f3e04b4056413983b2047c08c80a700ba009c263829d092615bc2bc857b013214b458b8b0d0426073c583814114f1047e3ae80c9824e131a056c52d0462160a02ec4c7038a07640ed812706c61d74263843b0ee61dc43c080db02b1009e26381db03b20e6402e840b087610f43c080c91a4202b4013811f0ec21dbc3b582b10a5a11c43b281390dfe1a6c321864102761db209cc4c7087a1dbc3b5842508761e041d0840f081a06243b1834704ae0ddc1da852b11ee0b4c1118606804f0e64459826305be15e4013805780ae069a08fc4c700ba10ec3c080db023e032469084c700ba10f40ec81c502ea04e408f81c502b205d415981d90322190c3d8419183b2131c064805d08761e0416782d908821eaa0bac11f098e017421d878103b207142e985d70bbe05643d883c50f4505660b1850b1c8a06a208fc0c91a42131c02e843b0f0210f40ed81d90ebe1e2c3cf80db023e142c157852d0d4e1d6c32186410f3a04ee2e983c482731ecc0968366819301740ed81d909fa131c21e875c80bb131c1cc854500b902263af879d02721e5a02ec1d9098e049c16780b70766076c0e2805d0f121dc40ec81db011202440e28159097e14b43b6803b15c6183409d80c882b30714292856f02ea1da427a81ec81131eac3d887a901121e2a02ec4d112ca188c2cd85d3019205643d487b300ba1e2a0acc13b12ee1d7a09dc4bf0ede01743b440c98f2e1dac25f87aa816f0d8c26340ad89a6356c7188c0a814312e4263406f8c4a188c0f385868093)))) (q (q (ReplayFast.packedGroup 6 0xdc021c103174100de30c815117b20d4c0ff825d0ee900c65248a47019a002601b815c800b00141698229183e00141698009018a03743be808d0501002602180311836001403483810ae215f43be8159017e0024250821d1622347c60d83a3033e1eaa004c00514921df405f84a1183e002468f81411b7e0b4c1788a4707e2106c2e9833b0686094c30985eb07961f1c3d582a90a5a1be2034c2111a3d010e01880a11a3d00c660f80030012347c0a084a1043a36fc60d800505a6136c0758b11073a00c41b780430f0a0d4c064808b00e619140964043800600240a7808a800b01a45e78bb1000a01a403c8a471a3e307c0018c7d023e0d6403140318282020c19f8e5b03fa117a002c06900f201ac5238c1b000a2edc5be8c1f1b7e00c402181171759010e021839d0a7e15f40828b89131207440b882c3011e2e6c5748dc302e62db2018cb5b01fa2cf2002c553028202b4018800500060bfc188845305ce0efc0db407994aa281423c86c080d701a454a8aa708f21284035808705d501ae0628479119a291c68f8c1f0282000c176811f06b203aa034ca9f01aa01a403581cf179601e40a08a49148e306c5bf809b015a00c45a48005000603f418880dd185e2d8a056c1990ccd026e0a083d7039e2f2c5248a47018a0d64086841b07ce1e141f18bdb03862d8c05680fd0b162d246a68bd880f30c045bf84911c06154c1958cd316c60d845888bd715e6069403c809a81ab12cc113409b8136035406b8536813719a433286bb0d12054c06c809a851f26e437d428785260a1c14741c984ee07246df8b5084ef09dc6df855115422d9407e8b4a852b13042a88b8485270a4c1438b9485270a1c2a88be0852315445e8428f8ac615245cc42878a8615742aa8b9684ff0a1402842798aba15441118c1d04c909de2a88265978609945d94275971e2a3c63c8b8a818303045c741cb83961dca138c23100c6154a118cc4b05ce0b741748453010e03a2093c2310ef900a60a081270051089608e8bba840301d40efc201044a2a4c0ef8a9684d313b4235426583ea2a82122c14f03c508ee24f8bc700ea2a9411d824504c704743c04245893e2f1c0fa8bb51b922bdc528849d17ba128c5c18141031a05dc27c8c7d16f22f6c002800308da0dec3558cef162908ee24f823b093e2f3211dcbc7041201d45524225840208241128ba8842b136c1c682050e5508460a080ea83b30e8c0ec420588ee07f430f40498092131a02fc05f098d07ee60484c680bb017426341f184d2131a0d4c1a9098d079613184c6803b007426341d99abe131a08fc11f098d058e0b184c680c3018426341bf8772131a049c093098d00c601884c6836f0914263407d80fa131a0d9c3df098d01b603684c6832b151426341918696131a0c6c31b098d060e6be84c6802b005426341818926131a0bfce37098d05ee71a84c682d332742634167981e131a0a0c43b098d049e21784c6821f10f4263410d872e131a083c393098d03ae22484c681bb111c26340cd888a131a062c431098d03065c3823f151d018e03184c6817712840bd407780ee131a058cc2719fd00d601a8784812f025c3be40a5866a037204fc5c101d502761d184b1096902660c480cc812f060c3c24049980a05fc0d9839c806b194c3bc4017821e001e0038beb002e1e143be842b098e00d402482b30c8a017c3df80bb1a1a351c34987810d3e05a202fc51904b60ad409382990b8207a409a85d103ca03142958625042a17a424b8ed51b2e025c38b8273083206dc3fa4049898e2fac0938204806b001c5f58034800f02643bb825b000e005c3c284c70efa0094093805f17fa012202fc007004a096c26380170f0a17f43be842b024e012431680150b36017c3c0809d003e10143dd409d8ff203043b1405f898e1df400b8785000e096c0128127009210cc72884eb038a10ac2f5806d021a188c1c080d30966017c3b18d0d0d321ce4293856880bf001c012877d0856017c3dd80a51361017e25984c700da0e042198e5109d6001c00b8785098e26c435086a50d2a1ce416b89dd0ad21ee429481f10f41012626385fd0856081402c80490f02191421d85eb0f7e187c3118d0d08ee173c34983b10105016632287ea8093191400f4007802e1e1426385fd0532049c0c280490162001c3c082050c8a007c3f54007853207a415a818504ba17ac0f38521018e08cc251805f188617841868007013901260c28035802e1e1404c86450f95005e04c84c70efa009c01a801704ba01240fd81350122179464087c7017e2b9a00bc035001e02643be8025020e005c3e387b50f9602fc2d183bb0e0a1a742164017820e00d426380270bb2049c02c809f0b12160401f803b002d027e0488c4b013e00fc3ae409f85021df202cc035004a176408380cb001e314c1fd8027140e176412d86250c3e01d435e85770bd63694028809f040201641814107806a009c0078099098e134430884eb020e096c2ec83fb0c49041e3e387b505221f2a01ac4c7004e003c04c877d085610bc0938035020e0ecc0c484d10c22102421d823b0f0222fc2ec87b5080a1d92083c4c7006a049c00780990efa041c2de85af0282059c3b78765067a08c42ec81d90ebd059e2638035024e009c01f8063012601bc3c08d1f01b601d41388145050a00720a0c59b001e) (q (ReplayFast.packedGroup 6 0x1d401d8ec9019a00241ce835f000a00ec1098b8481af0684313814101d604a427c83a301ad01c624e8070805f00bc67b808a81af11fc087810b0836052c2724017802e1f2a059cb5d151207d45ac40af8c4e13e42a3815106b20452011c0e901ba02940c6807709f20e9c05986230046054424180ae804702cc31180a501d2063427c800500ee0ea41d3810d019a05dc61980d7086a188c01d8c3b0045035e642821881670294074818d09f2001403b83a7082633fc08680cd02ee0fcc01d80b3022e120406b825d06a5035e6198107029a086c24282cf041a035a08bc0b300ee0ea42098cff021a03a406680a502ee063406e81d31876186c0a680a501d213e4002803b0047008c5a38b7517a607fc3de40238aaa008c11b8b4c81670294074818d09f2001406e803b016607ec08b85550f09045e0128b46822b163c241841b077e17c2088ca45118e31e450c410d9486285c63c88c4821301d4052405980b21e12083c28302ea2e4a039cdd51a9a01ca082c5d7035903f6083807481f706f415d81bb04fa05ac5f6844c81eb02dc26b40ed8662077a063c29904ba0ad40f485eb0a42079c0638e9081c719140e340e18f0a1e043ae87770eea149c07140d790c6217c278881480cb019462140d59b0a04b2050ccfb1cb9012e009803b00c60284118812701aa035c03a804a81af00ec60f83251b7e0a3a06ac0130076080200dcd1f1a961aa46698e030df6038400d40cf802600ec0be8200810326e404040bf830a032a05ac0c901ed026e0648cb318fa36fc63180f7028202dc04cc5bb04c9021e0c38dc9000a150c1324083873a00ee041800f007603246e6406780ce02947018b59047e2d82041c03b019203ba01fc65718aa024201dc03b007e04a201dc129021a00c4086877d08560cf41c0817b030200ec1338c648103305c04740578ef203bc324800f0f11012e0d3827101d100f60f1814f06a5006e60d8e0315422a2c5468a9d15122a94234854900950066094825f024207e2009c013007a06240498129057a399c00c8965064608d400d401980ae0624009803d0252043c0d9801880af13440c48013007a04a408780b70366024c733845302bd00f6013825b0132259423e81f0805b0acc428822e803713440c4810f024a173429e40198312024c268800f021e0af473380eb0032239c371845b0bd2347419182f50b9d00660b480568027062400d80130142001c00c84eb0132003c05f81c500c6003c01687d10fd60a9410b402d838a0a5c08a86950dc21de415282c48033004c050818900c6001c00780bf003202f404340198312004c108841d0036003c050877d000e044434b869109a200643e8824f067a05e4169810900ce069a00cc1890026084420e801b01421df4031800702221a4c49686490f9e0cf436e83af02f1004e00d800f03121e0401e8013016e06cc075841d000e1f043e887cf052e0062009c189007a1e0401684570036134429f840d081e043c3bc80f70692009c00981f1094a247c66282c70596239c2ca80ed051204bc0da8acd158e2b246c78aaa807b0b040078781005a13440c48129021e02dc0d9803d04961c2c2558746805b134400781890c46092c016810f019206cc3c0803d0f821f443e78297033500f632487cb0fd60a2c0cd402d8646166c00d8d110f021de4268800f0312009c00980990a4a13ac49687cb06521dba00dc1890126003c016803d021e03240d980810fa21f2c3f5828b054e093c05a86550f02071404c85dd174a01dc03e80d50d66048c00d8c70810300b401e8649021e02dc3be8189036603243e087cf052e2554349869d0d361bd43a880810a4a14b40ed81d70f49020619e82ad031203ac20e80930c820dcc2e9834f14260c8a01ec1290bee001a016c00f005a00f40038128807b04ac064809b038d00b604180810312028405b81af0816043c0b38c5d01ee00f4016878102520d2401381f1058e06740128c110e32068a041c4d10312069c007808301ea062405082e101ad020e268818901d2069c29f80830f0203ec06280b705be0b8c170840b021e04a41a4802703e20b1c009819d01aa358401281490016065c58c8b21019e2d4207dc00f01eb1df40e380f5004e026e324809a81eb13440c480e9034e003c04c81db0cc6117406f408389a206240d3800f0282028404189a70efa071c324809b004e004c09e871281db173438c80e881cb043c09440d7890e03dc0b4810f01d5035626881890c6e076a05fc7c10c921f2a056c77703ee1dd204dc0850f21023e0a08658810f1f3c32487ea80f703940fd404b891a12ec63a804a80f3043c092402b88ea197c26b817f005501ce0658c85053207aa035cb37150607d459f40698282188c31285e70bd63534241862900a232cc1c34047828203ea008c29b03aa05940c5801100f613ac15b872303e5010e07a80f703de2dea01bcd21027e0242009c0270b0d00160028013006e08245e54005800a004c1378bbc806f0014009826f1535004e002824d000a004c1114031802e1dba009c0130062004c6e48c2d008e013c0c780888063043426d4013953e004c23c849f0c52185c52380cd00122e840818b4880272a7c0188b491b922bcc0098bdb006e30b46258b77075a010c2fe861917b2162c0764037821a00dc146821e806f00c45a48dd516ee) (ReplayFast.packedGroup 6 0x5e5f580be8027038c3c2400d801e00640078285056a010c07c8017001a06cc17680ec801b00ec1ce803b056a03241428013008603e400b800d098216ec00780c901f20a1415a80430cfe005c006801d01ea1cb422c815704d1003600781471c2a188c006810d014a18a41c3401d801e005c14282b50c4a188c00686290036010c08683870149006e0078019837e001a00bc2b5040a18943118483047209040524013850a051402f80948023003c0d98075138a0cb402a89d2801f05043c08003021e1d74008800f01ca036c00c8beb030a032c0128b1e8023003c0668785021e192c3b680db0025003e06687850282043c204828501ee003c00d864b0eda005c159802d0fd2174c00885cb0f7a351c215877d133e08f47018224801f03940a0810f0cfe03343c28409003a149c007800700c2267c3fc80bd16862bf45a5837507d22d0200ec0190282039408780f704b6039414e80cd0f0a149c016800f000e174c31c863a803317f407280cd0f0a001c00b800f0032016200dc7850c961fba00cc141081610244cf81e505be027c00580a0802f095400f400f847a003c112401396be153c2b0855b16ca2d846858b628023039415a8141021e103c119852b03d20a6412b82851aea14d4168400f8282000426a40038006031401d821100ae004400780c90f0202d42fa811306922d9a007c00f00ae004c000804b019e01d403980b500a1004602b80c9001e009c01d81350196004400980010096033c03a827f01cd004602b80031a423392001c0570192006c3be8057001e006401380110112000c09a80cb004a005c2918685010a2b0a00bc01b001e015c0138003026a00940658019002202240d08c1516522af40b98b24800700440018057001e006400b850900ae0054001800f0032009c01d826100f6083c29883bd0b0e02ec03a8221024e04cc035401781121df401885a7002d004600d800300ae003c00c80108037000c02b82b7004e0244046816504e6032408c815b130e32440dc401184e6046400882608033004c0258019019d003e00780570076018c04980c900060adc0138013000206743c080750382098c11281cd024e05140c9400f99ca015c01d80c9004e000c2848181002a17142d9850709f6170c130852f077a10842c38d5101f5002601281311589000e01d8003021e06cc004800f02f6373200cc00118961754312400f80122e04007807503ba000c087803b016e08840f6400f8012004c07740098192000e09480030012012c6724009809605ec690818100ba13ac093807f0efa0cf42158515078d000e001818109f6068401b829d1a42003c0bd80a700761e0403f877d001204140428aef15ee0dd406884ab15d500260988aae8007000c03a801319c9000e6728781004e029c01d80130002033c08e866300de347c5848b9d039a2a5c09680d30eba040c18440018032000412380750006000400c80090036044408680a501ba033409482bf00f2020c1af83590836007414680af0356008a00ec03b06a5006e000801900ea0b3c04180a500760d7c00d824c8013000400c8075014a00ec019801d04ba2734015827501060d7c004824d009e1574409402b859e0076000801900ea0294019810d000600ec041835f005600bc00e81b103c6080c392401d814a0d7c01c801c805f0444086803b04da09ac3838207003900ae00c800100ea020c05280330076273401e801d814a0d7c004804f0ee1000e01d8001003201d4052808306be093400d82cf0005006e109827480130d7c39d400383c2007413a4001801200ec000801900ea000c00d802f005604ea017c1e1003a0302015c32b04b1006e00080090496097412d803b0055000e00080090076092c0178001001200ec17d839d05fa114c1af800300360bb200ec78503961de200dc28d06a5002600082fd00061aa400c8009034e17f430d8c4f1a9a006a004cd4b000301d40a08019006a097412d8001034e03ac0d980c9059e031461880cb0b12025c00e86fa800300d412d825d003200ec022839d01920b3c0008009104e2184416816f0ff50006167803b00021e1200ec13707c632cc361801d0ba9011601a825b0032032400a8181053a0b3c2db85ad01be0684313803b02820e74024835b05f21ad407987850eee1d7406c8142806b015c01a4019849600643c08045009a097412d80c9015a1d72026c00f1b99011601a8019049600be12e825b0057032407040198c3200ac00a802f0f0a001c00c82cf000100be0a080b7000d00ae02586190f0a0d4c0bf815101ae00ac00cc141016e0064167824506b9006630c8617005e0d740c2804d0db606a4136826b0b32117c25180190492097a017c619030614fc12e80751c2a032c0e4400980120d7412e8075019603040128563168d00260c186190c2a00a4060802f0ac60a42000c141037e01d412d825d018a0b1c07580c90a7e0d7c00482e50746011c04e8287015200bc2e3816d00023992017c141008a008a004c53f0012185c63e85670b39002629f828717ea1d3c05485cf05da186c00180a319be05b2002c141018a03ac0df8ec901d20014004807500d100160a081bf0a7e001408d80cb005e26e409a819d01020adc48b80a701aa016c09c8a7705fe09e2002c141037e01d429f8b85052a15743a78bf7000903a613d84228013))) (q (ReplayFast.packedGroup 4 0x8c07a402581520262011c00f0bce016c39340219b7e0024659801f004233cc5f3808a804309cc1158265010e0552002c00d040a005c00480c9016a03a401080dd0046001c0028cf304e602a404d40058012005400b800d003e032405a820519660bb45c280070f0a001413b829b04e601c2011c00f01e61ad405885c7067e0e72010c00f01d60314003401f80a603244d6401780ea014200ac00d002a184c00b8185003e12740128416803f003c00a85ad032a0a740d08048801b188c31280090192003407b86a9021235340108050801b002406486230c4a01d40068051010235341f080a4801b32cc1f5853b0149002600685eb0c4608140018009018e01d426b849d0942063411d80cb0c7e1302004c00f001a17ac311801f01e2000c102861f01920ad40df84c90c5200240d980eb00da024c20381630046159c2e785c9045a2fd43be8161007e0a02004c00f001a17ac311801f00c20cb40df84c9040a187c190818d174e03c43148077082a008c2e78191030233842608bfd030e18fc0044023853204d40328250803f000c1f9807d06420852006c00f0192003400380c5037e02dc07580fd028e014400b8d4d0f02007406d8a890166347c033401d8ffa19143fd40119596007455e801115c20404539401d81fe2b82008c011126d) (q (ReplayFast.packedGroup 3 0x30a000c77900021e1c001820a8003003c0028019000100160028beb0192001c00780a7036600ec06a803b015216ec589400784e600145f580070012003c0df81b30076024400980108013003c0038005036600ec0648beb001201d405c8147003a014400583c90786023c17e80410165001e00d800f000a002405a8029019232cc0d9803b028e02e402385bd0b96188c2e381d91a2e179c315810d070d00160078019001200340018005023626e403980c9182e085405587810eaa090c1ed81f50399001600a800d040a002400b80c919660bb40028007001e002400f82c9016a032410280c501d636fc010802504e6) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22216 : (runProg 6 (evenMask 217) (s22216,get4 s22216 0) p22216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h20 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u14 := (R (R (R (R (R Z4752 u8 8) u20 20) u72 72) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s22216 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5258,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1330,Z6546,Z1330,Z1330⟩,(R u109 Z2314 109),Z3054⟩,⟨⟨Z247,Z5610,Z247,Z247⟩,⟨(R u93 Z1495 93),Z6755,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2555 113),Z3359⟩,⟨⟨(R u12 Z573 12),Z6080,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1815 u97 97),(R (R Z7100 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2768,Z3708⟩,⟨⟨Z1132,Z6366,Z1132,Z1132⟩,⟨Z2030,(R (R Z7614 u44 44) u108 108),Z2030,Z2030⟩,(R Z2888 u128 128),(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5338 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1368,Z6586,Z1368,Z1368⟩,(R u45 (R u14 Z2333 14) 45),(R Z3102 u108 108)⟩,⟨⟨(R Z347 u72 72),Z5863,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1533 93),(R (R Z6865 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2604 113),Z3462⟩,⟨⟨(R u80 Z755 80),Z6130,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1850,Z7182,Z1850,Z1850⟩,Z2785,Z3763⟩,⟨⟨Z1160,Z6420,Z1160,Z1160⟩,⟨(R u45 Z2084 45),(R (R Z7713 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2962,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5378 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1408,Z6624,Z1408,Z1408⟩,Z2435,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u14 Z478 14),Z5996,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1606,Z6913,Z1606,Z1606⟩,(R Z2653 u20 20),Z3531⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6194,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u109 Z1917 109),(R (R Z7258 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2841,Z3848⟩,⟨⟨Z1199,Z6458,Z1199,Z1199⟩,⟨Z2171,(R (R Z7777 u44 44) u108 108),Z2171,Z2171⟩,Z2988,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5413 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6676,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,Z2522,Z3317⟩,⟨⟨Z525,Z6046,Z525,Z525⟩,⟨Z1750,(R (R Z6985 u44 44) u108 108),Z1750,Z1750⟩,(R Z2705 u61 61),Z3615⟩,⟨⟨(R Z988 u81 81),Z6250,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1963,(R (R Z7377 u44 44) u108 108),Z1963,Z1963⟩,(R u64 Z2857 64),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),Z6502,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2229,Z7833,Z2229,Z2229⟩,Z3023,(R (R Z4872 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5275,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1345,Z6556,Z1345,Z1345⟩,(R u109 Z2318 109),Z3061⟩,⟨⟨Z292,Z5711,Z292,Z292⟩,⟨(R u93 Z1499 93),(R (R Z6772 u44 44) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2575,Z3384⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6090,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1821,(R (R Z7138 u44 44) u108 108),Z1821,Z1821⟩,Z2772,Z3718⟩,⟨⟨Z1140,Z6382,Z1140,Z1140⟩,⟨(R u39 Z2036 39),Z7647,(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R Z2892 u128 128),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5353 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,Z6594,Z1383,Z1383⟩,(R u45 Z2337 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5956,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1564 29),Z6884,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),Z3467⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z6138,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1857,(R (R Z7231 u44 44) u108 108),Z1857,Z1857⟩,(R u63 Z2796 63),Z3794⟩,⟨⟨Z1172,Z6428,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R (R Z7734 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2970,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5385 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1412,(R (R Z6636 u44 44) u108 108),Z1412,Z1412⟩,(R (R Z2482 u108 108) u128 128),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6006,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u80 Z1640 80),Z6920,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2662,Z3545⟩,⟨⟨(R Z934 u81 81),Z6202,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1931,(R (R Z7273 u44 44) u108 108),Z1931,Z1931⟩,(R u64 Z2845 64),Z3866⟩,⟨⟨Z1205,(R (R Z6466 u44 44) u108 108),Z1205,Z1205⟩,⟨Z2182,(R (R Z7797 u44 44) u108 108),Z2182,Z2182⟩,Z2994,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5440,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6694,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2526 49),Z3325⟩,⟨⟨Z554,Z6056,Z554,Z554⟩,⟨(R Z1760 u97 97),Z6996,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2731,Z3635⟩,⟨⟨(R u93 Z1077 93),Z6262,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z7384,Z1971,Z1971⟩,Z2863,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6512,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2233,Z3034,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5320 u20 20) u84 84),Z35,Z35⟩,⟨Z1353,Z6564,Z1353,Z1353⟩,(R u109 Z2322 109),(R u64 Z3070 64)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5750,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1507 29),(R (R Z6832 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2579 49),Z3434⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6102,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1828,(R (R Z7153 u44 44) u108 108),Z1828,Z1828⟩,Z2776,Z3733⟩,⟨⟨Z1145,Z6402,Z1145,Z1145⟩,⟨(R Z2056 u8 8),(R (R Z7668 u44 44) u108 108),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u113 Z2928 113),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5363 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,Z6606,Z1394,Z1394⟩,(R u109 Z2357 109),(R Z3183 u61 61)⟩,⟨⟨(R u65 Z441 65),Z5968,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6896,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2626,Z3493⟩,⟨⟨Z883,Z6146,Z883,Z883⟩,⟨(R Z1866 u108 108),(R (R Z7241 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2820,Z3806⟩,⟨⟨Z1182,Z6438,Z1182,Z1182⟩,⟨Z2146,(R (R Z7749 u44 44) u108 108),Z2146,Z2146⟩,Z2976,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5399 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1420,(R (R Z6646 u44 44) u108 108),Z1420,Z1420⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z6016,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1654 u128 128),Z6950,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2671,Z3564⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6216,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1943,(R (R Z7336 u44 44) u108 108),Z1943,Z1943⟩,(R u64 Z2849 64),Z3879⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z6476,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2186 u108 108),(R (R Z7819 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2998,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5466,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1487 93),Z6719,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2531 49),Z3335⟩,⟨⟨Z558,Z6064,Z558,Z558⟩,⟨Z1765,(R (R Z7016 u44 44) u108 108),Z1765,Z1765⟩,Z2749,Z3649⟩,⟨⟨Z1095,Z6276,Z1095,Z1095⟩,⟨(R u39 Z1978 39),Z7533,(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2872,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u93 Z1293 93),Z6524,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2238 u108 108),(R Z3046 u127 127),(R (R Z4899 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5330 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1357,(R (R Z6576 u44 44) u108 108),Z1357,Z1357⟩,(R u109 Z2326 109),Z3093⟩,⟨⟨(R u39 Z320 39),Z5783,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1527 93),(R (R Z6856 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2590 49),Z3455⟩,⟨⟨Z724,Z6120,Z724,Z724⟩,⟨Z1837,Z7174,Z1837,Z1837⟩,Z2781,Z3741⟩,⟨⟨Z1149,Z6412,Z1149,Z1149⟩,⟨Z2073,Z7678,Z2073,Z2073⟩,Z2942,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5373 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1402,Z6616,Z1402,Z1402⟩,(R u109 Z2363 109),(R Z3207 u128 128)⟩,⟨⟨(R u14 Z466 14),Z5988,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1582 93),Z6906,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2649,Z3501⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6178,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1870 u108 108),(R (R Z7250 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2837 u103 103) u127 127),Z3829⟩,⟨⟨Z1195,Z6450,Z1195,Z1195⟩,⟨(R Z2159 u44 44),Z7759,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2984,(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5405 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1443,Z6660,Z1443,Z1443⟩,(R u113 Z2511 113),(R u64 Z3276 64)⟩,⟨⟨(R u12 Z518 12),Z6030,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1734 u33 33),Z6962,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2678 u84 84),Z3575⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6238,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1951,(R (R Z7355 u44 44) u108 108),Z1951,Z1951⟩,Z2853,Z3884⟩,⟨⟨Z1236,Z6494,Z1236,Z1236⟩,⟨Z2205,(R (R Z7824 u44 44) u108 108),Z2205,Z2205⟩,Z3009,(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5547,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1491 93),Z6744,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2551 113),Z3351⟩,⟨⟨(R Z562 u76 76),Z6072,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1811,Z7028,Z1811,Z1811⟩,Z2759,Z3684⟩,⟨⟨Z1114,Z6350,Z1114,Z1114⟩,⟨(R u39 Z1990 39),(R (R Z7550 u44 44) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2879,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1310,Z6538,Z1310,Z1310⟩,(R u45 Z2299 45),(R Z3050 u127 127),(R (R Z5201 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1335,Z6548,Z1335,Z1335⟩,(R u109 Z2315 109),Z3056⟩,⟨⟨(R u14 Z255 14),Z5666,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1496 93),Z6756,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2556 113),Z3373⟩,⟨⟨(R u12 Z579 12),Z6082,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7111 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2769,Z3710⟩,⟨⟨Z1133,Z6368,Z1133,Z1133⟩,⟨(R u39 Z2031 39),(R (R Z7616 u44 44) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2889,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5342 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,Z6588,Z1369,Z1369⟩,(R u45 Z2334 45),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5864,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1535 93),(R (R Z6866 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2605 113),Z3463⟩,⟨⟨(R u80 Z756 80),Z6132,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1851,Z7203,Z1851,Z1851⟩,Z2786,Z3765⟩,⟨⟨Z1165,(R (R Z6422 u44 44) u108 108),Z1165,Z1165⟩,⟨(R u109 Z2110 109),(R (R Z7714 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2965,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5379 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1409,(R (R Z6630 u44 44) u108 108),Z1409,Z1409⟩,(R (R (R Z2457 u16 16) u44 44) u47 47),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z495,Z6000,Z495,Z495⟩,⟨(R u64 Z1624 64),Z6914,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R Z2654 u20 20),Z3540⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6196,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7265 u44 44) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u64 Z2842 64),Z3854⟩,⟨⟨Z1200,Z6460,Z1200,Z1200⟩,⟨Z2172,(R (R Z7778 u44 44) u108 108),Z2172,Z2172⟩,Z2989,(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5415 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6680,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u49 Z2523 49),Z3318⟩,⟨⟨Z531,Z6050,Z531,Z531⟩,⟨Z1751,Z6988,Z1751,Z1751⟩,(R u113 Z2708 113),Z3620⟩,⟨⟨(R u29 Z1044 29),Z6254,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R (R Z7378 u44 44) u108 108),Z1966,Z1966⟩,(R u64 Z2858 64),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R (R Z6506 u44 44) u108 108),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2230,Z3028,(R (R Z4873 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5313 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,Z6558,Z1347,Z1347⟩,(R u109 Z2319 109),(R u64 Z3063 64)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5713,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6799 u44 44) u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2576 49),Z3385⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6092,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1822,(R (R Z7145 u44 44) u108 108),Z1822,Z1822⟩,Z2773,Z3719⟩,⟨⟨Z1142,Z6386,Z1142,Z1142⟩,⟨(R u39 Z2038 39),(R (R Z7653 u44 44) u108 108),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u49 Z2895 49),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5357 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1388,Z6596,Z1388,Z1388⟩,(R u45 (R u14 Z2338 14) 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z352 u103 103),Z5960,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1565 29),Z6885,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),Z3488⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z6140,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1860,Z7232,Z1860,Z1860⟩,(R u39 Z2797 39),Z3795⟩,⟨⟨Z1175,Z6432,Z1175,Z1175⟩,⟨(R Z2133 u97 97),(R (R Z7741 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2972,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5386 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1413,(R (R Z6638 u44 44) u108 108),Z1413,Z1413⟩,(R u49 Z2490 49),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z6008,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u80 Z1644 80),(R (R Z6925 u44 44) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2665,Z3546⟩,⟨⟨Z936,(R (R Z6206 u44 44) u108 108),Z936,Z936⟩,⟨Z1936,(R (R Z7274 u44 44) u108 108),Z1936,Z1936⟩,Z2846,Z3868⟩,⟨⟨Z1210,(R (R Z6468 u44 44) u108 108),Z1210,Z1210⟩,⟨(R Z2183 u108 108),(R (R Z7798 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2995,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5441,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1484 93),Z6696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2528 49),Z3326⟩,⟨⟨Z555,Z6058,Z555,Z555⟩,⟨(R Z1761 u97 97),(R (R Z7002 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2734,Z3639⟩,⟨⟨(R u93 Z1082 93),(R (R Z6266 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R (R Z7505 u44 44) u108 108),Z1972,Z1972⟩,Z2867,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2235,Z3035,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5323 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,Z6570,Z1354,Z1354⟩,(R u109 Z2323 109),Z3080⟩,⟨⟨(R Z298 u78 78),Z5754,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6841 u44 44) u108 108),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2587 49),Z3451⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6106,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1830,(R (R Z7154 u44 44) u108 108),Z1830,Z1830⟩,Z2777,Z3735⟩,⟨⟨Z1146,Z6404,Z1146,Z1146⟩,⟨Z2067,(R (R Z7669 u44 44) u108 108),Z2067,Z2067⟩,(R u113 Z2933 113),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5368 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,Z6608,Z1395,Z1395⟩,(R u109 Z2358 109),Z3202⟩,⟨⟨(R u65 Z447 65),Z5974,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6901,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2628,Z3496⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6154,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1867,Z7242,Z1867,Z1867⟩,(R (R Z2834 u103 103) u127 127),Z3811⟩,⟨⟨Z1184,Z6440,Z1184,Z1184⟩,⟨Z2156,(R (R Z7750 u44 44) u108 108),Z2156,Z2156⟩,Z2978,(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5400 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u12 Z1423 12),(R (R Z6648 u44 44) u108 108),(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u113 Z2506 113),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z512,Z6018,Z512,Z512⟩,⟨Z1712,(R (R Z6952 u44 44) u108 108),Z1712,Z1712⟩,Z2675,Z3566⟩,⟨⟨(R Z962 u17 17),Z6218,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1946,Z7337,Z1946,Z1946⟩,Z2850,Z3880⟩,⟨⟨(R (R Z1227 u8 8) u20 20),Z6478,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2187,(R (R Z7820 u44 44) u108 108),Z2187,Z2187⟩,Z2999,(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5467,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1488 93),(R (R Z6724 u44 44) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2532 49),Z3337⟩,⟨⟨(R Z559 u76 76),Z6066,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u39 Z1770 39),(R (R Z7017 u44 44) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2750,Z3675⟩,⟨⟨Z1107,Z6278,Z1107,Z1107⟩,⟨(R u39 Z1983 39),(R (R Z7539 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2873,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R Z1304 u81 81),Z6528,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2239 u108 108),(R Z3047 u127 127),(R (R Z4901 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5331 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z6578,Z1358,Z1358⟩,(R u109 Z2328 109),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z321 u8 8),Z5784,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1528 93),Z6858,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2591 49),Z3456⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6122,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1845,Z7179,Z1845,Z1845⟩,Z2782,Z3756⟩,⟨⟨Z1154,Z6414,Z1154,Z1154⟩,⟨(R (R Z2078 u72 72) u103 103),Z7692,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2946,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,(R (R Z5375 u20 20) u84 84),Z87,Z87⟩,⟨Z1403,Z6618,Z1403,Z1403⟩,(R u109 Z2409 109),(R Z3208 u128 128)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5990,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1590 93),Z6908,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2650 u20 20),Z3505⟩,⟨⟨Z926,Z6182,Z926,Z926⟩,⟨Z1871,Z7251,Z1871,Z1871⟩,(R (R Z2838 u103 103) u127 127),Z3830⟩,⟨⟨Z1196,Z6452,Z1196,Z1196⟩,⟨(R Z2160 u44 44),(R (R Z7769 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2985,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5409 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1446,Z6664,Z1446,Z1446⟩,(R u113 Z2512 113),(R u64 Z3277 64)⟩,⟨⟨(R u12 Z519 12),Z6034,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1735 u33 33),(R (R Z6964 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2679 u84 84),Z3589⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6242,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1953,Z7357,Z1953,Z1953⟩,(R u64 Z2854 64),Z3885⟩,⟨⟨Z1242,Z6496,Z1242,Z1242⟩,⟨Z2209,(R (R Z7825 u44 44) u108 108),Z2209,Z2209⟩,(R u63 Z3011 63),(R (R Z4865 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1492 93),Z6752,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2552 113),Z3352⟩,⟨⟨(R Z563 u76 76),(R (R Z6074 u44 44) u108 108),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7037,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2762,Z3688⟩,⟨⟨Z1116,Z6354,Z1116,Z1116⟩,⟨(R u39 Z1996 39),(R (R Z7571 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2882,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1321,Z6540,Z1321,Z1321⟩,(R u45 Z2306 45),(R Z3051 u127 127),(R (R Z5204 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5271,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1337,Z6552,Z1337,Z1337⟩,(R u109 Z2316 109),(R u64 Z3057 64)⟩,⟨⟨(R u14 Z267 14),Z5708,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1497 93),(R (R Z6757 u44 44) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2557 113),Z3375⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z6086,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1818,(R (R Z7130 u44 44) u108 108),Z1818,Z1818⟩,Z2770,Z3715⟩,⟨⟨Z1134,(R (R Z6374 u44 44) u108 108),Z1134,Z1134⟩,⟨(R u39 Z2032 39),(R (R Z7636 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2890 u128 128),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5345 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,Z6590,Z1376,Z1376⟩,(R u45 Z2335 45),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5869,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1554 29),(R (R Z6867 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113),Z3464⟩,⟨⟨Z776,Z6134,Z776,Z776⟩,⟨Z1854,(R (R Z7208 u44 44) u108 108),Z1854,Z1854⟩,Z2787,Z3767⟩,⟨⟨Z1167,(R (R Z6424 u44 44) u108 108),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z7715 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2968,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5380 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1410,(R (R Z6632 u44 44) u108 108),Z1410,Z1410⟩,(R u80 Z2470 80),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z505,(R (R Z6002 u44 44) u108 108),Z505,Z505⟩,⟨(R Z1627 u16 16),Z6915,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2659,Z3542⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6198,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1924,Z7266,Z1924,Z1924⟩,Z2843,Z3857⟩,⟨⟨Z1201,Z6462,Z1201,Z1201⟩,⟨Z2179,(R (R Z7779 u44 44) u108 108),Z2179,Z2179⟩,Z2991,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5424,Z139,Z139⟩,⟨(R u29 Z1473 29),Z6690,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2524 49),Z3319⟩,⟨⟨Z550,Z6052,Z550,Z550⟩,⟨Z1755,Z6992,Z1755,Z1755⟩,(R u113 Z2713 113),Z3632⟩,⟨⟨(R u93 Z1070 93),Z6258,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R (R Z7379 u44 44) u108 108),Z1967,Z1967⟩,Z2859,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1254,(R (R Z6508 u44 44) u108 108),Z1254,Z1254⟩,Z2231,Z3029,(R (R Z4874 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5317 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,Z6560,Z1348,Z1348⟩,(R u109 Z2320 109),(R u64 Z3065 64)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5715,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),(R (R Z6811 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2577 49),Z3432⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6094,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1824,Z7148,Z1824,Z1824⟩,Z2774,Z3722⟩,⟨⟨Z1143,Z6390,Z1143,Z1143⟩,⟨Z2041,(R (R Z7660 u44 44) u108 108),Z2041,Z2041⟩,(R u113 Z2921 113),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5359 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,(R (R Z6602 u44 44) u108 108),Z1390,Z1390⟩,(R u45 (R u14 Z2339 14) 45),Z3158⟩,⟨⟨Z406,Z5962,Z406,Z406⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6892,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2616 113),Z3489⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z6142 u44 44) u108 108),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1863,Z7233,Z1863,Z1863⟩,(R u63 (R u39 Z2807 39) 63),Z3799⟩,⟨⟨Z1180,Z6434,Z1180,Z1180⟩,⟨Z2136,Z7743,Z2136,Z2136⟩,Z2973,(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5387 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u12 Z1416 12),(R (R Z6640 u44 44) u108 108),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u49 Z2492 49),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z509 u76 76),Z6012,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u80 Z1646 80),Z6926,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2666,Z3547⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6208 u44 44) u108 108),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1937,(R (R Z7275 u44 44) u108 108),Z1937,Z1937⟩,Z2847,Z3875⟩,⟨⟨(R Z1223 u20 20),Z6470,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2184 u108 108),(R (R Z7801 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2996,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5454,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1485 93),Z6704,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2529 49),Z3328⟩,⟨⟨Z556,Z6060,Z556,Z556⟩,⟨(R Z1762 u97 97),Z7004,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2736,Z3641⟩,⟨⟨(R u93 Z1083 93),(R (R Z6268 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z7526,Z1974,Z1974⟩,Z2869,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),Z6518,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2236 u108 108),Z3041,(R (R Z4894 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5324 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,Z6572,Z1355,Z1355⟩,(R u109 Z2324 109),Z3082⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5770,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1509 29),Z6843,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2588 49),Z3452⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6114,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1831,(R (R Z7156 u44 44) u108 108),Z1831,Z1831⟩,Z2778,Z3737⟩,⟨⟨Z1147,Z6408,Z1147,Z1147⟩,⟨Z2068,Z7673,Z2068,Z2068⟩,(R u113 Z2934 113),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5369 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1396,Z6612,Z1396,Z1396⟩,(R u109 Z2360 109),(R Z3205 u128 128)⟩,⟨⟨Z455,Z5980,Z455,Z455⟩,⟨(R u93 Z1580 93),Z6903,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2642,Z3498⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6156,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1868 u108 108),Z7248,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2835 u127 127),Z3813⟩,⟨⟨Z1187,Z6442,Z1187,Z1187⟩,⟨(R Z2157 u44 44),(R (R Z7752 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2979,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5401 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u12 Z1429 12),Z6656,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2507 113),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u12 Z513 12),Z6020,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1723,Z6954,Z1723,Z1723⟩,(R Z2676 u84 84),Z3572⟩,⟨⟨Z979,Z6222,Z979,Z979⟩,⟨Z1948,Z7339,Z1948,Z1948⟩,(R u64 Z2851 64),Z3881⟩,⟨⟨Z1229,Z6480,Z1229,Z1229⟩,⟨(R Z2188 u108 108),(R (R Z7821 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3000 63),(R (R Z4861 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5506,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1489 93),Z6725,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2549 113),Z3339⟩,⟨⟨(R Z560 u76 76),Z6068,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1789 u33 33),(R (R Z7019 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2754,Z3680⟩,⟨⟨Z1108,Z6282,Z1108,Z1108⟩,⟨(R u39 Z1984 39),(R (R Z7546 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2876,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1307,Z6534,Z1307,Z1307⟩,(R Z2240 u108 108),(R Z3048 u127 127),(R (R Z5193 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5336 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,Z6580,Z1359,Z1359⟩,Z2329,(R Z3100 u128 128)⟩,⟨⟨Z340,Z5786,Z340,Z340⟩,⟨(R u93 Z1530 93),(R (R Z6863 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2602 113),Z3458⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6124,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1847,Z7180,Z1847,Z1847⟩,Z2783,Z3758⟩,⟨⟨Z1155,Z6416,Z1155,Z1155⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7698 u44 44) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2958,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5376 u20 20) u84 84),Z88,Z88⟩,⟨Z1406,Z6620,Z1406,Z1406⟩,(R u109 Z2412 109),Z3209⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z5992,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1591 93),(R (R Z6910 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2651 u20 20),Z3506⟩,⟨⟨Z927,Z6184,Z927,Z927⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7252,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2839 u103 103) u127 127),Z3843⟩,⟨⟨Z1197,Z6454,Z1197,Z1197⟩,⟨(R Z2162 u44 44),Z7771,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2986,(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5410 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1452,Z6666,Z1452,Z1452⟩,(R u113 Z2515 113),(R u64 Z3282 64)⟩,⟨⟨(R u12 Z522 12),Z6036,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1736 u33 33),Z6966,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R Z2680 u84 84),Z3594⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6246,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1956,(R (R Z7363 u44 44) u108 108),Z1956,Z1956⟩,(R u64 Z2855 64),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z6498,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z7828 u44 44) u108 108),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u63 Z3012 63),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5601,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1493 93),Z6753,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2553 113),Z3353⟩,⟨⟨(R u12 Z567 12),(R (R Z6076 u44 44) u108 108),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7046 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2763,Z3691⟩,⟨⟨Z1119,Z6358,Z1119,Z1119⟩,⟨(R (R u39 Z1998 39) u47 47),Z7592,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z2885,(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1322,(R (R Z6542 u44 44) u108 108),Z1322,Z1322⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3052,(R (R Z5206 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5273,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1344,Z6554,Z1344,Z1344⟩,(R u109 Z2317 109),(R u64 Z3059 64)⟩,⟨⟨(R Z270 u8 8),Z5710,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1498 93),Z6758,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2558 113),Z3382⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6088,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1819,Z7133,Z1819,Z1819⟩,Z2771,Z3716⟩,⟨⟨Z1137,Z6378,Z1137,Z1137⟩,⟨(R u39 Z2033 39),(R (R Z7645 u44 44) u108 108),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R Z2891 u128 128),(R (R (R (R Z4796 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5348 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1380,Z6592,Z1380,Z1380⟩,(R u45 (R u14 Z2336 14) 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5954,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6869,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2613 113),Z3465⟩,⟨⟨(R u80 Z813 80),Z6136,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1856,Z7228,Z1856,Z1856⟩,(R u63 (R u39 Z2795 39) 63),Z3793⟩,⟨⟨Z1170,Z6426,Z1170,Z1170⟩,⟨(R u109 Z2121 109),(R (R Z7716 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2969,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5383 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1411,(R (R Z6634 u44 44) u108 108),Z1411,Z1411⟩,(R u80 Z2476 80),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z6004 u44 44) u108 108),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u80 Z1638 80),Z6919,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2660,Z3543⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6200,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1925,(R (R Z7272 u44 44) u108 108),Z1925,Z1925⟩,Z2844,Z3861⟩,⟨⟨Z1203,Z6464,Z1203,Z1203⟩,⟨Z2180,(R (R Z7780 u44 44) u108 108),Z2180,Z2180⟩,Z2993,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5433,Z141,Z141⟩,⟨(R u29 Z1477 29),Z6692,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2525 49),Z3320⟩,⟨⟨Z551,Z6054,Z551,Z551⟩,⟨(R Z1759 u97 97),(R (R Z6994 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2719 113),Z3633⟩,⟨⟨(R u93 Z1076 93),Z6260,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R (R Z7381 u44 44) u108 108),Z1969,Z1969⟩,(R u64 Z2860 64),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6510,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2232,Z3033,(R (R Z4885 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5318 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1349,Z6562,Z1349,Z1349⟩,(R u109 Z2321 109),Z3067⟩,⟨⟨(R Z296 u72 72),Z5747,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6822 u44 44) u108 108),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2578 49),Z3433⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6096,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1825,(R (R Z7152 u44 44) u108 108),Z1825,Z1825⟩,Z2775,Z3724⟩,⟨⟨Z1144,Z6394,Z1144,Z1144⟩,⟨Z2042,(R (R Z7667 u44 44) u108 108),Z2042,Z2042⟩,(R u113 Z2927 113),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5360 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1391,(R (R Z6604 u44 44) u108 108),Z1391,Z1391⟩,(R u109 Z2356 109),(R u64 Z3169 64)⟩,⟨⟨(R u65 Z434 65),Z5964,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1567 29),(R (R Z6894 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113),Z3491⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z6144 u44 44) u108 108),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1865 u108 108),Z7238,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2817,Z3800⟩,⟨⟨Z1181,Z6436,Z1181,Z1181⟩,⟨Z2144,(R (R Z7748 u44 44) u108 108),Z2144,Z2144⟩,Z2975,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5388 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u12 Z1419 12),(R (R Z6644 u44 44) u108 108),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u49 Z2499 49),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z510 u78 78),Z6014,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u80 Z1649 80),Z6946,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2668,Z3550⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6210,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1940,(R (R Z7276 u44 44) u108 108),Z1940,Z1940⟩,(R u64 Z2848 64),Z3878⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z6472,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2185 u108 108),(R (R Z7818 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2997,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5464,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1486 93),Z6714,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2530 49),Z3333⟩,⟨⟨Z557,Z6062,Z557,Z557⟩,⟨(R Z1763 u97 97),(R (R Z7009 u44 44) u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2748,Z3642⟩,⟨⟨(R u93 Z1088 93),Z6270,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R (R Z7532 u44 44) u108 108),Z1975,Z1975⟩,Z2870,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u93 Z1292 93),Z6520,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2237 u108 108),Z3045,(R (R Z4898 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5328 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,(R (R Z6574 u44 44) u108 108),Z1356,Z1356⟩,(R u109 Z2325 109),Z3087⟩,⟨⟨Z300,Z5780,Z300,Z300⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6849 u44 44) u108 108),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2589 49),Z3454⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z6118,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1834,Z7159,Z1834,Z1834⟩,Z2780,Z3738⟩,⟨⟨Z1148,Z6410,Z1148,Z1148⟩,⟨Z2070,Z7674,Z2070,Z2070⟩,(R u113 Z2939 113),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5371 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1400,Z6614,Z1400,Z1400⟩,(R u109 Z2361 109),(R Z3206 u128 128)⟩,⟨⟨Z459,Z5984,Z459,Z459⟩,⟨(R u93 Z1581 93),Z6905,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2645,Z3500⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6162,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1869 u108 108),Z7249,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2836 u103 103),Z3823⟩,⟨⟨Z1193,Z6444,Z1193,Z1193⟩,⟨(R Z2158 u44 44),Z7754,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2983,(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5404 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1440,Z6658,Z1440,Z1440⟩,(R u113 Z2508 113),(R u64 Z3275 64)⟩,⟨⟨(R u12 Z515 12),Z6024,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1730,Z6956,Z1730,Z1730⟩,(R Z2677 u84 84),Z3574⟩,⟨⟨Z980,Z6226,Z980,Z980⟩,⟨Z1949,(R (R Z7346 u44 44) u108 108),Z1949,Z1949⟩,Z2852,Z3883⟩,⟨⟨Z1231,Z6488,Z1231,Z1231⟩,⟨Z2189,(R (R Z7823 u44 44) u108 108),Z2189,Z2189⟩,(R u63 Z3005 63),(R (R Z4863 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5532,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1490 93),Z6736,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2550 113),Z3341⟩,⟨⟨(R Z561 u76 76),Z6070,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1799,(R (R Z7020 u44 44) u108 108),Z1799,Z1799⟩,Z2757,Z3682⟩,⟨⟨Z1111,Z6286,Z1111,Z1111⟩,⟨(R u39 Z1987 39),(R (R Z7547 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2878,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1309,Z6536,Z1309,Z1309⟩,(R u45 Z2298 45),Z3049,(R (R Z5198 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5337 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z6584,Z1360,Z1360⟩,(R u45 Z2331 45),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z343,Z5811,Z343,Z343⟩,⟨(R u93 Z1531 93),(R (R Z6864 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2603 113),Z3460⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z6126,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1848,(R (R Z7181 u44 44) u108 108),Z1848,Z1848⟩,Z2784,Z3759⟩,⟨⟨Z1158,Z6418,Z1158,Z1158⟩,⟨Z2083,(R (R Z7712 u44 44) u108 108),Z2083,Z2083⟩,Z2959,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5377 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1407,Z6622,Z1407,Z1407⟩,(R u109 Z2421 109),(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u12 Z475 12),Z5994,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1593 93),Z6911,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2652 u20 20),Z3527⟩,⟨⟨Z928,Z6186,Z928,Z928⟩,⟨(R u109 Z1905 109),Z7257,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2840,Z3847⟩,⟨⟨Z1198,Z6456,Z1198,Z1198⟩,⟨Z2170,(R (R Z7776 u44 44) u108 108),Z2170,Z2170⟩,Z2987,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5412 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6668,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u64 Z3284 64)⟩,⟨⟨Z524,Z6038,Z524,Z524⟩,⟨Z1749,(R (R Z6975 u44 44) u108 108),Z1749,Z1749⟩,(R u49 Z2682 49),Z3613⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6248,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1962,(R (R Z7370 u44 44) u108 108),Z1962,Z1962⟩,Z2856,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z6500,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7830 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3018 63),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5608,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1494 93),Z6754,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2554 113),Z3357⟩,⟨⟨(R u12 Z568 12),Z6078,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7049,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2764,Z3707⟩,⟨⟨Z1122,Z6362,Z1122,Z1122⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7613 u44 44) u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R Z2887 u128 128),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1327,(R (R Z6544 u44 44) u108 108),Z1327,Z1327⟩,(R u109 Z2313 109),(R u64 Z3053 64),Z5248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22216 ok22216)

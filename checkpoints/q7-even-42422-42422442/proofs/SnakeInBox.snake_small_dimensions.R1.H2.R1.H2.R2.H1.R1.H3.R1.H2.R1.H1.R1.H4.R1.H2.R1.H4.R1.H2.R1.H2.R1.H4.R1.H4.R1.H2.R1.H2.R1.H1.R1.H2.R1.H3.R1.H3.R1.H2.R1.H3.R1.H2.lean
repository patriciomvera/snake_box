import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s34262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 1062946276330831904) (lf 57349)) (node (lf 88858040197222780681601030) (lf 1080987066810892384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548445) (lf 105561572507688) (lf 1548445) (lf 1548445)) (node (lf 6510338079) (lf 1107982275759226928) (lf 6510338079) (lf 6510338079))) (node (node (lf 1171595) (lf 3350935) (lf 9076734923155465437220) (lf 1171595)) (node (lf 15906250925) (lf 98964502642712) (lf 15906250925) (lf 15906250925)) (node (lf 15637995657) (lf 954858784151945262) (lf 15637995657) (lf 15637995657)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3244397) (lf 9076861041537218084932) (lf 46732801187861)) (node (lf 12282388627) (lf 7084360458003596869660) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 1080969471202017344) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 6493992582353198022670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221203) (lf 1080971123556745246) (lf 221203) (lf 221203)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 972862741193359374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 738672804677025814) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1044943972181000224) (lf 1335443)) (node (lf 26940786663433) (lf 963856087935844376) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 123153758814248) (lf 12819292319) (lf 12819292319)) (node (lf 6510288929) (lf 1071975468972752984) (lf 6510288929) (lf 6510288929))) (node (node (lf 918828892453683332) (lf 3260743) (lf 8781478932684030279718) (lf 918828892453683332)) (node (lf 131403519221931) (lf 1008918473160097816) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044953874766004360) (lf 7822284277342989189172) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15638257831) (lf 7674638242969750470664) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447000599) (lf 3441023) (lf 9003056061838852423768) (lf 47832447000599)) (node (lf 99517816152213) (lf 8265060165114212745244) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 8855401037858544992332) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 6789194530728616263694) (lf 7584211025) (lf 7584211025))) (node (node (lf 86440483642843358226989070) (lf 107214061682734) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 31339638497305) (lf 963857187447881758) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288921) (lf 1044920335768289302) (lf 6510288921) (lf 6510288921)) (node (lf 974905) (lf 8781388851895389683734) (lf 974905) (lf 974905)))) (node (node (node (lf 1613957) (lf 3326245) (lf 6494001601647080685604) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 98959536488472) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8781289765007005958152) (lf 1892581) (lf 1892581))) (node (node (lf 95667109314694) (lf 3375445) (lf 9076626843361478115376) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 123153758814232) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 8855446060660679245876) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870386419851410) (lf 123151745310744) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9002857885867424645268) (lf 774706000279437342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 8855446078252865290324) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 8781587005880947834894) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 35736342749209) (lf 1008911876090257472) (lf 35736342749209) (lf 35736342749209)) (node (lf 516147) (lf 864785690750451752) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 134150821412896) (lf 1827037) (lf 1827037)) (node (lf 16376365244) (lf 7969930271034297679894) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 7305739405685070168100) (lf 11208302727)) (node (lf 59927477723173) (lf 1080958476085461016) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027664488512300269574) (lf 1080958477025542188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315726437) (lf 9076473698983914684424) (lf 7315726437) (lf 7315726437))) (node (node (lf 1225023082331226120) (lf 3473755) (lf 7674737348549831868472) (lf 1225023082331226120)) (node (lf 7583703081) (lf 1008892084880736284) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330887) (lf 8855392018564662329398) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057823917) (lf 7674521152677973508110) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48930482233365) (lf 1080971123422527516) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669491) (lf 6715398556030482104350) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 882790748243132424) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1071938082556870676) (lf 16443662547) (lf 16443662547))) (node (node (lf 1400995) (lf 123151745400899) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 963869282075574312) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 828753601303609382) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1062939679260966944) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 891813885987192864) (lf 1106053)) (node (lf 100617059360903) (lf 123153758814275) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 112158642372648) (lf 4362592287) (lf 4362592287)) (node (lf 8523604047) (lf 891820488761327684) (lf 8523604047) (lf 8523604047))) (node (node (lf 13624270987) (lf 3473729) (lf 7231916401692590342182) (lf 13624270987)) (node (lf 1433647) (lf 963870381587218456) (lf 1433647) (lf 1433647)) (node (lf 15638143173) (lf 95665967972398) (lf 15638143173) (lf 15638143173)) (node (lf 7449944167) (lf 6494001586253917896712) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 3309935) (lf 8560262136579375169606) (lf 117108525670547)) (node (lf 31339638579237) (lf 810733703289798684) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 954868682575216704) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 7674584203072756809742) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 13086867496) (lf 1269899) (lf 1269899)) (node (lf 35737953558581) (lf 864777995108745246) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 85222083526676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 891795194289324054) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1044949469739221024) (lf 1409359877)) (node (lf 57727112241161) (lf 86864103194648) (lf 57727112241161) (lf 57727112241161)) (node (lf 96716463925156082222497824) (lf 8264925065921484406828) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1013431976714764496) (lf 1108015258960576620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154239499) (lf 3391821) (lf 8781541983078813581350) (lf 3154239499)) (node (lf 105015240155279) (lf 117653516173336) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 8781442887394336833544) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447049751) (lf 85766403489816) (lf 9076861061328427384936) (lf 47832447049751)) (node (lf 103916265447573) (lf 963856087936253980) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 1080976069211586636) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 8781442890692871716878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86441664369572064459407374) (lf 1080962874132160564) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543145) (lf 7896161313535881281566) (lf 4362543145) (lf 4362543145)) (node (lf 15101272279) (lf 91269867290656) (lf 15101272279) (lf 15101272279)) (node (lf 958521) (lf 6789194535126662774806) (lf 958521) (lf 958521)))) (node (node (node (lf 1105927) (lf 3309863) (lf 7969741127546529169444) (lf 1105927)) (node (lf 11745468587) (lf 116553870016536) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 6493920521460625080328) (lf 1876131) (lf 1876131))) (node (node (lf 2214715401) (lf 3539285) (lf 9076689893756261417008) (lf 2214715401)) (node (lf 26941189365801) (lf 6641539521041959993372) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432133) (lf 8265006136212335362102) (lf 14027432133) (lf 14027432133)) (node (lf 1941613) (lf 9076770936559321677832) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768341) (lf 10939777048) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772698647) (lf 918821190502776862) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1080981566769725526) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 8781695092272004923406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214830105) (lf 1080971125838446656) (lf 2214830105) (lf 2214830105)) (node (lf 94905178124558540946620442) (lf 1080958476085461032) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 9076770944255903072278) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 8707691955289546227748) (lf 13355835527)) (node (lf 11068532865974057410602) (lf 864786790262095896) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14430036103) (lf 810743598894448686) (lf 14430036103) (lf 14430036103)) (node (lf 7852630117) (lf 828737101985218568) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3375457) (lf 8781541992974418231352) (lf 1204243)) (node (lf 132504104607919) (lf 774704903049543708) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364581849158054887438) (lf 8855446061760190873654) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 738668406630514702) (lf 15906676941) (lf 15906676941))) (node (node (lf 31338296188937) (lf 878297595452440606) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107859607) (lf 7895990176750040891422) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1044920334828765192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 8781388850795878055956) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 8456355907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 864791188308672552) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 972868789379727398) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 828753594659684384) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1062950674377408544) (lf 1597573)) (node (lf 1035923583015338118) (lf 131954482593904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341879) (lf 8456355880) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 936857584546742342) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758734475) (lf 3195205) (lf 8560081975002093977638) (lf 13758734475)) (node (lf 61027123585063) (lf 918839882200645656) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564335753) (lf 963865986225324078) (lf 14564335753) (lf 14564335753)) (node (lf 7449927751) (lf 7969741112153366380552) (lf 7449927751) (lf 7449927751))) (node (node (lf 810733704834072708) (lf 3252619) (lf 8560262142076933308496) (lf 810733704834072708)) (node (lf 64324987297813) (lf 819740902544556060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8781388847497343172622) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 954857684640227372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 8855301933377975222302) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401685) (lf 936833944576983060) (lf 5973401685) (lf 5973401685)) (node (lf 135805122822326) (lf 1071939182068498454) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 1044953867785797664) (lf 4630683653)) (node (lf 31338833158153) (lf 918821190502694936) (lf 31338833158153) (lf 31338833158153)) (node (lf 869299194305118384) (lf 8855247897879028072492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958062288) (lf 639585916024897544) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 25840603750411) (lf 3539277) (lf 9076861025044543668262) (lf 25840603750411)) (node (lf 131403384971431) (lf 963886874261880856) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 1080962874132250676) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 7969822176946659196936) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279848181766) (lf 98960543219736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 7896161312436369653788) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045589) (lf 1080981565829988430) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722499121) (lf 7969822180245194080270) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 999886538786652302) (lf 1080971125167358006) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105565532897460) (lf 8265105202209998159902) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 107756703186971) (lf 761939) (lf 761939)) (node (lf 860217) (lf 9076590800270807924758) (lf 860217) (lf 860217)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 7231916400593078714404) (lf 4764803079)) (node (lf 15772016811) (lf 8456044568) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512599404548) (lf 1008900880974069804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 8781316786604770230280) (lf 1892515) (lf 1892515))) (node (node (lf 5436088335) (lf 3473751) (lf 9076734929752535203888) (lf 5436088335)) (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 8265060179407863906358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177963) (lf 9076870015751124008968) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143619768329) (lf 864776894858919964) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 1080950779504033822) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 698136016694919176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 6789077440436839301140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509830173) (lf 112155421147203) (lf 6509830173) (lf 6509830173)) (node (lf 1548443) (lf 95662746484776) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 8523751521) (lf 747687700647411744) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7674737337554715590692) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 1008901980485435416) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564253893) (lf 7527136368864564609070) (lf 14564253893) (lf 14564253893)) (node (lf 6778560549) (lf 1071931485487104008) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3514795) (lf 8781587028970692018232) (lf 12013707411)) (node (lf 1080969475564880044) (lf 8855211860285916020764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412365) (lf 7822338327135587500096) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 882783596853854222) (lf 1957999) (lf 1957999))) (node (node (lf 84626873552489231146975240) (lf 918821190502998046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 698139315632504846) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547861) (lf 9002758786880050085908) (lf 16443547861) (lf 16443547861))) (node (node (lf 125906229502117) (lf 1008922877850550356) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 1080963973643681832) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 828759098861748272) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1071947978161569824) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 972885277557686304) (lf 1597575)) (node (lf 31338833174565) (lf 783712100156669976) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 1008923970718318632) (lf 12953575607) (lf 12953575607)) (node (lf 6510321745) (lf 1044949473161969744) (lf 6510321745) (lf 6510321745))) (node (node (lf 94568470102148) (lf 3342661) (lf 7305739406784581795878) (lf 94568470102148)) (node (lf 91277957943850287122169870) (lf 1008911876090232856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972891882010476680) (lf 7084369478396991160372) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6912794663) (lf 9076545756577952743432) (lf 6912794663) (lf 6912794663))) (node (node (lf 954862087519248516) (lf 3187075) (lf 8781713142954398154832) (lf 954862087519248516)) (node (lf 93091568025198314593222676) (lf 7896071240443822080028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 1080976068271784012) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 7305658328797149446158) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832345237) (lf 1008901980485607470) (lf 14832345237) (lf 14832345237)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 747682760361295894) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 6789140491931134230550) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 1108013059601661984) (lf 11074084997)) (node (lf 57728186064937) (lf 1080950779503951896) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115490054320) (lf 8855256905078282829868) (lf 106115490054320) (lf 106115490054320)) (node (lf 827427) (lf 6789041405042750504968) (lf 827427) (lf 827427))) (node (node (lf 96217938911371) (lf 3539279) (lf 7969822198936891752496) (lf 96217938911371)) (node (lf 131404458745999) (lf 1008923970718318616) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124497688531386436) (lf 8855392017465150701620) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145189) (lf 9076626821371245559816) (lf 16175145189) (lf 16175145189))) (node (node (lf 118208171532423) (lf 112155286855704) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 963856090620674076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 131949851967566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 7969885230639977381902) (lf 7583965233) (lf 7583965233))) (node (node (lf 18144022470681) (lf 107215269249088) (lf 18144022470681) (lf 18144022470681)) (node (lf 12886417588) (lf 1008893186406088734) (lf 12886417588) (lf 12886417588)) (node (lf 778315) (lf 114359611818016) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 8560117995003019984918) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 8560081973902582349860) (lf 4764917767)) (node (lf 26941055131685) (lf 918828887084204056) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369609413) (lf 8855401020266358947884) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 6789077433839769534472) (lf 1990851) (lf 1990851))) (node (node (lf 5436219401) (lf 3277145) (lf 8781713125362212110384) (lf 5436219401)) (node (lf 62125695672361) (lf 774704900767809564) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028331806791) (lf 1008906378532208694) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 6051207674188580175886) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945346057) (lf 963856087936163868) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104703966975552176150) (lf 7895981169550786134046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 792714901499150356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 303139) (lf 112158642372675) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 95665967710248) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1071946881670430756) (lf 6510321749) (lf 6510321749)) (node (lf 925761) (lf 891802890870751264) (lf 925761) (lf 925761)))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 8560226089090658467876) (lf 9740061028098481635332)) (node (lf 103915728511141) (lf 864790088797028376) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077639) (lf 864786794422992942) (lf 15638077639) (lf 15638077639)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3211625) (lf 8781695115361749106744) (lf 1220629)) (node (lf 3691421747) (lf 783712102304301084) (lf 3691421747) (lf 3691421747)) (node (lf 6510223439) (lf 918839885556187200) (lf 6510223439) (lf 6510223439)) (node (lf 62129856700463) (lf 1044913185855111182) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84628054252200188107194376) (lf 1008893184392585246) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135801968320663) (lf 7084369466302363254814) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 792718756098211854) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 9003056024455457079316) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682161262724) (lf 1080981565829988419) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12685058205) (lf 954868679756480552) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 972874286937866288) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 891809487940616224) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 1071953475719790624) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1080987063388209219) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 112155421147176) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 936849887965347896) (lf 6376054863) (lf 6376054863))) (node (node (lf 1400971) (lf 3375425) (lf 8560262117887677497380) (lf 1400971)) (node (lf 12684992677) (lf 864791188308672536) (lf 12684992677) (lf 12684992677)) (node (lf 14564335813) (lf 963865983540903982) (lf 14564335813) (lf 14564335813)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 7969930297422576746566) (lf 83417800140907063963435012)) (node (lf 16308953267) (lf 7896017197248293535772) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 105561572622400) (lf 7584096337) (lf 7584096337)) (node (lf 132507192058031) (lf 6789140487533087719438) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 89620801896478) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651826838) (lf 8855256897381701435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1044920335231418382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 792716001010778134) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1071965570347876384) (lf 1597587)) (node (lf 57727649128487) (lf 1008892084880637976) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819226783) (lf 131949851967528) (lf 12819226783) (lf 12819226783)) (node (lf 6510223393) (lf 1071984265065775208) (lf 6510223393) (lf 6510223393))) (node (node (lf 112161730035844) (lf 3293511) (lf 9076626837863919976486) (lf 112161730035844)) (node (lf 105015240155303) (lf 1080976068271767576) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302231115) (lf 8265006135112823734324) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 7969786148149640167432) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327059) (lf 3473791) (lf 9076843038133824847960) (lf 30238650327059)) (node (lf 134702322573477) (lf 8855355975473992138780) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 963882478899740748) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584210993) (lf 7674638246268285353998) (lf 7584210993) (lf 7584210993))) (node (node (lf 86441664234464075638292494) (lf 954862082686738484) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 3825639465) (lf 1008893184392675358) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210438565912) (lf 1071941933532561430) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7986815065) (lf 6789149499130388987926) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 1400875) (lf 100059182333976) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9076437670186895654920) (lf 1925349) (lf 1925349))) (node (node (lf 95668115988618) (lf 3391829) (lf 8707746005082144538672) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 131949851967512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 1008905281033994292) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 8781587002582412951560) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870385950048390) (lf 123158389325848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1499191) (lf 783713199668396062) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1008922873220038740) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 9076734911060837531662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53328528793625) (lf 1008913531800387648) (lf 53328528793625) (lf 53328528793625)) (node (lf 516139) (lf 918828887084204072) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 135247849324571) (lf 1810643) (lf 1810643)) (node (lf 15839494332) (lf 9076734915458884042774) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 7674674287159932289060) (lf 13355786375)) (node (lf 11068316686594672508964) (lf 94566456066072) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12027736546106338197510) (lf 7084360467899201519662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852597349) (lf 738665108095631368) (lf 7852597349) (lf 7852597349))) (node (node (lf 1225023082331373582) (lf 3490139) (lf 7969885253729721565240) (lf 1225023082331373582)) (node (lf 7583834161) (lf 1080949679992406044) (lf 7583834161) (lf 7583834161)) (node (lf 61028197523471) (lf 8265105215404137693238) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177933) (lf 7969669057857863204878) (lf 16175177933) (lf 16175177933))) (node (node (lf 31337759285257) (lf 85770363232284) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 7527055295275178770462) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 891797947497889800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1107966880112705556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 131952334995534) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 1008905279020367912) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 882796796832153638) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1098968476816801824) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 936849882931986464) (lf 1138821)) (node (lf 127005875364007) (lf 123158389571680) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 117653516173352) (lf 8523358271) (lf 8523358271)) (node (lf 6375989279) (lf 936856485035114564) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624500363) (lf 3522881) (lf 7305703377987562766374) (lf 13624500363)) (node (lf 26941189316623) (lf 1008906378532012056) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564237449) (lf 8265096203806836424750) (lf 14564237449) (lf 14564237449)) (node (lf 7986815079) (lf 6789149491433807593480) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626117) (lf 3457393) (lf 8781695123058330501190) (lf 99516339626117)) (node (lf 29140480991253) (lf 7896026204447548293148) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 8265105220901695832128) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268718) (lf 7969732108252646506510) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1286173) (lf 123158389325864) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 7822284265248361283614) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 738675560972320788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 936831191234117654) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 1062963868517138464) (lf 2483101701)) (node (lf 31339370061861) (lf 774706000279355416) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691389105) (lf 783720901618548780) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 1099009161364930670) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154370575) (lf 3440973) (lf 8560226090190170095654) (lf 3154370575)) (node (lf 131404458762415) (lf 123151745400856) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 8855355988668131672116) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 9076590792574226530312) (lf 16577781927) (lf 16577781927))) (node (node (lf 84022336846697872777953286) (lf 107212852920344) (lf 9076870070726705397868) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 1008892084881047580) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1080980466318344270) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695729) (lf 9076590795872761413646) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014031999119) (lf 98964502765620) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362543129) (lf 8265096195010743402526) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 96767425511456) (lf 15101272277) (lf 15101272277)) (node (lf 7852597337) (lf 7305703369191469744150) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 11611234443) (lf 117653515862040) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 6789068426640514777096) (lf 1925351) (lf 1925351))) (node (node (lf 3288457225) (lf 3359063) (lf 8560226095687728234544) (lf 3288457225)) (node (lf 35737416622125) (lf 6715326497336932417564) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 8855301946572114755638) (lf 15906513101) (lf 15906513101)) (node (lf 62129722466349) (lf 8781695088973470040072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13745439023113) (lf 8456265752) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508519) (lf 86866653413406) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 1080987064327864416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 9076861011850404134926) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 35736342732825) (lf 105564056043584) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564861) (lf 94566456066088) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 792723704772952100) (lf 1827019) (lf 1827019)) (node (lf 1040497) (lf 9076843001849941131286) (lf 1040497) (lf 1040497)))) (node (node (node (lf 11208417415) (lf 3473717) (lf 8781478931584518651940) (lf 11208417415)) (node (lf 11068532865974057410596) (lf 918829986595848216) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15503777927) (lf 8264961095818015064110) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 936823494652723208) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3408225) (lf 9076689898154307928120) (lf 1543675923)) (node (lf 132504104607917) (lf 7822194192156302082076) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465358) (lf 1008906380545622070) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 747675606019473422) (lf 15906676909) (lf 15906676909))) (node (node (lf 48930482233353) (lf 878301993499017246) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 1071941932593037320) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852433461) (lf 9002749779680795328532) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274414891845003001860) (lf 13087260750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074909) (lf 918834384642424872) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1044926383417786406) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 936839987327189024) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1071957873766367264) (lf 1138823)) (node (lf 1035927981061849222) (lf 711654505045000216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228243487) (lf 1008922871206674472) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111))) (node (node (lf 11611119749) (lf 3227973) (lf 8707655927592038826022) (lf 11611119749)) (node (lf 61026049777679) (lf 105558351282200) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638077577) (lf 8855446057362144362542) (lf 15638077577) (lf 15638077577)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 954848892909928580) (lf 3309943) (lf 9076770976141740277840) (lf 954848892909928580)) (node (lf 93089501971846011145191444) (lf 7527136358968959959068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 1008911878103760960) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 9002749776382260445198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020239958042) (lf 1008913530458210348) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362543159) (lf 864777998329970718) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603545) (lf 1044920335634071572) (lf 48934106603545) (lf 48934106603545)) (node (lf 1112522164304265398) (lf 1107967979624333334) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 1071975465952673824) (lf 4630814725)) (node (lf 57728185999397) (lf 86866653331480) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624304824) (lf 810742499382820908) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709823844560) (lf 6051171642093026263048) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 43432789794827) (lf 3359055) (lf 7231952435987167510576) (lf 43432789794827)) (node (lf 105015105872015) (lf 1008922871206674456) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 98964502855732) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 8560117987306438590472) (lf 7584161833) (lf 7584161833))) (node (node (lf 100615985488019) (lf 107214597963800) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859460773) (lf 8265096193911231774748) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 117656200593486) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 8560117990604973473806) (lf 7584161873) (lf 7584161873))) (node (node (lf 999903581552459926) (lf 107214598553654) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565532897460) (lf 8855401012569777553438) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 107760394469408) (lf 761931) (lf 761931)) (node (lf 729145) (lf 7305739397988488773654) (lf 729145) (lf 729145)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 7305703376888051138596) (lf 2617368583)) (node (lf 15771984011) (lf 783720896249823256) (lf 15771984011) (lf 15771984011)) (node (lf 11953940565910645915652) (lf 94566456344620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 9002677715489687502856) (lf 1990891) (lf 1990891))) (node (node (lf 5436219407) (lf 3490135) (lf 9076770958549554233392) (lf 5436219407)) (node (lf 4362477615) (lf 8264852999531353325596) (lf 4362477615) (lf 4362477615)) (node (lf 44535523139655) (lf 8855355989767643299894) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873101) (lf 666610812324053006) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31338296188951) (lf 878307490923020316) (lf 31338296188951) (lf 31338296188951)) (node (lf 65424633159703) (lf 86869874638878) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 698139315229851656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587504) (lf 7969669061156398088212) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4362346521) (lf 963882476215304259) (lf 4362346521) (lf 4362346521)) (node (lf 1564851) (lf 963865983540641832) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 936838892849070116) (lf 1663131) (lf 1663131)) (node (lf 8523751489) (lf 792723697592205344) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1122313) (lf 3408183) (lf 8560181053094384680996) (lf 1122313)) (node (lf 11611234469) (lf 1080959575597105176) (lf 11611234469) (lf 11611234469)) (node (lf 15637995717) (lf 864786791201767470) (lf 15637995717) (lf 15637995717)) (node (lf 15906709733) (lf 1107960283042938888) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3162467) (lf 9076734934150581715000) (lf 12013723795)) (node (lf 131954281685166) (lf 774704906270769180) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843434573) (lf 7896125303430559924288) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929839) (lf 891790796242812942) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84628054252200188107210772) (lf 86866653634590) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 698140415144149006) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 7969786154746709934100) (lf 16443547829) (lf 16443547829))) (node (node (lf 810742502000967812) (lf 1080980466318344259) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559197) (lf 100064014286888) (lf 12953559197) (lf 12953559197)) (node (lf 1810637) (lf 882802294390292528) (lf 1810637) (lf 1810637)) (node (lf 3383707) (lf 1107976775717404704) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 1107993268392067104) (lf 1204363)) (node (lf 22542605918217) (lf 864776894657298456) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 1080981565829988392) (lf 12953575599) (lf 12953575599)) (node (lf 6510321697) (lf 1071971070926241872) (lf 6510321697) (lf 6510321697))) (node (node (lf 112160656146564) (lf 3162439) (lf 7674674288259443916838) (lf 112160656146564)) (node (lf 91277957943850287122137102) (lf 1080969471201902616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476048404616) (lf 8264961099116549947444) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040927463) (lf 6789194527430081380360) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 3219847) (lf 9076861048134287851600) (lf 1237015)) (node (lf 101716973740197) (lf 8265006121918684200988) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 112158642389068) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 7674593210272011567118) (lf 7584211049) (lf 7584211049))) (node (node (lf 990895282651873428) (lf 1008913530592428078) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953542185) (lf 8855355976573503766558) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 792718756635082774) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 7674584207470803320854) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 1108015258624950304) (lf 13221568645)) (node (lf 57727649128457) (lf 86869874556952) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 819749698637578284) (lf 565315) (lf 565315)) (node (lf 843843) (lf 7674485120582419595272) (lf 843843) (lf 843843))) (node (node (lf 96217938911367) (lf 3178833) (lf 8560118009296671146032) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 1080981565829988376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285802504266) (lf 954862085505450036) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131957033582820) (lf 7969876220142187741192) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118209782210711) (lf 116553870237720) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 8855446047466539712540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 8265105231896812109908) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111225344864161882050265136) (lf 8560181040999756775438) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214846493) (lf 954868679756505152) (lf 2214846493) (lf 2214846493)) (node (lf 516157) (lf 1080950780444147742) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 118755510911008) (lf 1007711) (lf 1007711)) (node (lf 16443613373) (lf 9076626829067826954262) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 8707655926492527198244) (lf 4765048839)) (node (lf 59926403964965) (lf 94563234840600) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369674949) (lf 963864886713696300) (lf 15369674949) (lf 15369674949)) (node (lf 1990819) (lf 7674521149379438624776) (lf 1990819) (lf 1990819))) (node (node (lf 5436219425) (lf 3359067) (lf 9003074054247129382960) (lf 5436219425)) (node (lf 4362477613) (lf 810733698323644444) (lf 4362477613) (lf 4362477613)) (node (lf 44535523106831) (lf 1080963973643878454) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 6493929531958414721038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846103) (lf 1008892084880957468) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407757334) (lf 8264916051025648255006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 747682759421771784) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 828743699054985236) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 117653516173347) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 819754091852234792) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 1098968479434702884) (lf 6510321741) (lf 6510321741)) (node (lf 794689) (lf 936838887815544864) (lf 794689) (lf 794689)))) (node (node (node (lf 9195012228) (lf 3391803) (lf 8707800041680603316260) (lf 9195012228)) (node (lf 11879686309) (lf 98961281417240) (lf 11879686309) (lf 11879686309)) (node (lf 14027382921) (lf 918829986730311726) (lf 14027382921) (lf 14027382921)) (node (lf 16443613413) (lf 7305649318299359805448) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 3309929) (lf 9076861034940148318264) (lf 29139004497941)) (node (lf 12282405043) (lf 8264925057125391384604) (lf 12282405043) (lf 12282405043)) (node (lf 7583965263) (lf 954868679756595264) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 1071934784021987342) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 7527091324072197799966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 882790748645785614) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896983) (lf 9076843000750429503508) (lf 7986896983) (lf 7986896983))) (node (node (lf 8412526040113556504708) (lf 1080981571400237142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548469) (lf 963875879145439272) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 972874284790382640) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 936845484885409824) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286739) (lf 3440913) (lf 1098975073886666784) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1080987068958376032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 954875276826345512) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1044936279022436408) (lf 8523604055) (lf 8523604055))) (node (node (lf 1663115) (lf 3408193) (lf 9076861023945032040484) (lf 1663115)) (node (lf 15906218149) (lf 918834384642424856) (lf 15906218149) (lf 15906218149)) (node (lf 15638077637) (lf 1008901980485697582) (lf 15638077637) (lf 15638077637)) (node (lf 15369543845) (lf 8781388844198808289288) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840614172431630340) (lf 3244399) (lf 8560226107782356140102) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078771788) (lf 8265096213702441074752) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131957436268774) (lf 7231862345302922264590) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1302683) (lf 86869874860062) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 819742002056183838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1071941932995690510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113039213249465437307715638) (lf 828744798566613014) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 1107994367903711264) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1080949679992307736) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 106389051217826615441096736) (lf 1108015258624950299) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1171471) (lf 3342663) (lf 7674737338654227218470) (lf 1171471)) (node (lf 97318524477583) (lf 112158642372632) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302214667) (lf 8855301945472603127860) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 8560081958509419560968) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832446984211) (lf 3506559) (lf 9076861052532334362712) (lf 47832446984211)) (node (lf 134702322573461) (lf 918820094346887196) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 8855446073854818779212) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 7969786151448175050766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86441664369572614550798358) (lf 1008905279020490804) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825639449) (lf 1080950779504345118) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509781) (lf 1098963531296833558) (lf 123709622509781) (lf 123709622509781)) (node (lf 958569) (lf 8560036930209727168534) (lf 958569) (lf 958569)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 7305658340891777351716) (lf 13221666949)) (node (lf 3154485291) (lf 105557411561496) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 5534689829625983565832) (lf 1990885) (lf 1990885))) (node (node (lf 95668115988614) (lf 3424597) (lf 7969885249331675054128) (lf 95668115988614)) (node (lf 8781505959233624260750) (lf 711654505716105244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480331) (lf 1080962875072053300) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 9076734907762302648328) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870386419851398) (lf 131952334995480) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772796967) (lf 810734797835272222) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 1080980467258097748) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 8560262105793049591822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4362346527) (lf 1080969474624847936) (lf 4362346527) (lf 4362346527)) (node (lf 1007679) (lf 963864884028997672) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 135250333057056) (lf 1810635) (lf 1810635)) (node (lf 134156258083004) (lf 8560262110191096102934) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 7969822192339821985828) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 810743593928343576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 8264952088618760306734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 747672307484590088) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090458612383752) (lf 3539291) (lf 8560181064089500958776) (lf 10035389090458612383752)) (node (lf 106114751783085) (lf 85770363011100) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465414) (lf 8855401025763917086774) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 8559964868217642598414) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945329673) (lf 774706001822973982) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 783713201815928862) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 936833943771676680) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 6493992585651732906004) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 131948912164931) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 1080962874132037672) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 891803996086911014) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 1107975676205760544) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 972878680487821344) (lf 1204357)) (node (lf 819750800901554310) (lf 131952335110256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309039) (lf 123151745400872) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 972885277557686299) (lf 8523603999) (lf 8523603999))) (node (node (lf 11611119755) (lf 3547567) (lf 7674638259462424887334) (lf 11611119755)) (node (lf 61026184060967) (lf 1080963973643681816) (lf 61026184060967) (lf 61026184060967)) (node (lf 15637979273) (lf 954858786970566702) (lf 15637979273) (lf 15637979273)) (node (lf 7047274567) (lf 7305658325498614562824) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670533) (lf 3482023) (lf 9076843028238220197958) (lf 117108525670533)) (node (lf 33538930286629) (lf 8264961085922410414108) (lf 33538930286629) (lf 33538930286629)) (node (lf 16175079633) (lf 8855401031261475225664) (lf 16175079633) (lf 16175079633)) (node (lf 131957436235950) (lf 8560027918612425900046) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10478020867438799962132) (lf 131954482479144) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 747682760227078164) (lf 1777753) (lf 1777753)) (node (lf 135805928128694) (lf 972859988789952534) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 1071971067906097184) (lf 4630585349)) (node (lf 26940786647049) (lf 783713199668314136) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095064) (lf 1108016360619688046) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 5301854223) (lf 3457357) (lf 8781587019075087368230) (lf 5301854223)) (node (lf 131403519221903) (lf 131948912164888) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 918833288486420532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 7305739390291907379208) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517438318590189256710) (lf 107212987154456) (lf 9076897092324469669996) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 1080949679992717340) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 116556688949326) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 7305739393590442262542) (lf 7584194641) (lf 7584194641))) (node (node (lf 122606218043535) (lf 963877534855512118) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825541145) (lf 8855392005370522796062) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687700) (lf 101165472088096) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852597305) (lf 7674638250666331865110) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 8707610890496253411364) (lf 1543577607)) (node (lf 15772000427) (lf 123151745089560) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 918828890439909420) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 7969660047360073564168) (lf 1990887) (lf 1990887))) (node (node (lf 5435940873) (lf 3408215) (lf 8707800048277673082928) (lf 5435940873)) (node (lf 3288719405) (lf 7084261378811794538524) (lf 3288719405) (lf 3288719405)) (node (lf 15906480325) (lf 864791192469504054) (lf 15906480325) (lf 15906480325)) (node (lf 13429734148749317144652) (lf 9076842994153359736840) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 31337759301653) (lf 711654507528044572) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508503) (lf 963857187447570462) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 85221681618958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 9076870019049658892302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 53328528777241) (lf 105561572532288) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548467) (lf 864786790262095912) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 828752501791981604) (lf 1826971) (lf 1826971)) (node (lf 1040481) (lf 9076861016248450646038) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 7674728330355460833316) (lf 13355901063)) (node (lf 97318390292645) (lf 95662746484760) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 972852292208558088) (lf 7315693605) (lf 7315693605))) (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 7969930289725995352120) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 7895981168451274506268) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929432590) (lf 1080963974583681078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 792711602964267022) (lf 15906480301) (lf 15906480301))) (node (node (lf 48932092911641) (lf 864777994370547742) (lf 48932092911641) (lf 48932092911641)) (node (lf 135802102669463) (lf 8855220868584682405918) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1098963530357309448) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662549) (lf 6494001592850987663380) (lf 16443662549) (lf 16443662549))) (node (node (lf 88255274414894044026257412) (lf 963886874261880899) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 963870381587218472) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1071947981182058534) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 1044926379994693664) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1107986671322202144) (lf 1204359)) (node (lf 8486322024707295297670) (lf 85764591550488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 1080980466318344232) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1071965573368102982) (lf 1843297) (lf 1843297))) (node (node (lf 13758734469) (lf 3260741) (lf 8781442903887011250214) (lf 13758734469)) (node (lf 91276186993368266130636814) (lf 954868679756480536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638143113) (lf 1008901982499110958) (lf 15638143113) (lf 15638143113)) (node (lf 7986798663) (lf 8707610875103090622472) (lf 7986798663) (lf 7986798663))) (node (node (lf 954862087519248530) (lf 3424633) (lf 8707908152260916215888) (lf 954862087519248530)) (node (lf 93091568025198314593337380) (lf 864776895597117468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 1080969472141819968) (lf 5704933395) (lf 5704933395)) (node (lf 7584211053) (lf 9076536752677232869390) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606868) (lf 94566456254508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772715033) (lf 918821190637289502) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288983) (lf 85222217744406) (lf 6510288983) (lf 6510288983)) (node (lf 974965) (lf 6125057705276382412822) (lf 974965) (lf 974965)))) (node (node (node (lf 1122437) (lf 3490079) (lf 1108004263508508704) (lf 1122437)) (node (lf 57727112224777) (lf 963857187447488536) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115624304816) (lf 7896026213243641315372) (lf 106115624304816) (lf 106115624304816)) (node (lf 843877) (lf 6124958618387998687240) (lf 843877) (lf 843877))) (node (node (lf 43433863536651) (lf 3408207) (lf 7305739412282139934768) (lf 43433863536651)) (node (lf 131404458746023) (lf 1080980466318344216) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 7896161325630509187124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 8707691939896383438856) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 118208171532435) (lf 105557613084696) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 8855392004271011168284) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1080987063388209230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 8781478919489890746382) (lf 7584161841) (lf 7584161841))) (node (node (lf 999903581552459918) (lf 918839882200670272) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12416630964) (lf 963857190132301854) (lf 12416630964) (lf 12416630964)) (node (lf 1007709) (lf 108862053597216) (lf 1007709) (lf 1007709)) (node (lf 7047159865) (lf 7674674279463350894614) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4764852231) (lf 3440941) (lf 7674638258362913259556) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 819749693805658136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 8265096202707324796972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 675614713043927048) (lf 1925315) (lf 1925315))) (node (node (lf 3288604681) (lf 3539287) (lf 8707908134668730171440) (lf 3288604681)) (node (lf 7583703087) (lf 8855148809891132719132) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806795) (lf 918834387998048310) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057873069) (lf 6051198666989325418510) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48930482233367) (lf 918820090991370268) (lf 48930482233367) (lf 48930482233367)) (node (lf 93694038668630720082395158) (lf 7084324430306089467934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 698140414741495816) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 738671705165398036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6509830169) (lf 1008918473160097859) (lf 6509830169) (lf 6509830169)) (node (lf 1564843) (lf 1008901980485435432) (lf 1564843) (lf 1564843)) (node (lf 999920077649821850) (lf 972867689868099620) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 8523620417) (lf 828752495148040224) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2751537159) (lf 3424567) (lf 8781541981979301953572) (lf 2751537159)) (node (lf 130303739125925) (lf 95665967710232) (lf 130303739125925) (lf 130303739125925)) (node (lf 13356277897) (lf 8265006131814288850990) (lf 13356277897) (lf 13356277897)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161207443) (lf 3195235) (lf 8560262128882793775160) (lf 14161207443)) (node (lf 131954281685164) (lf 7084333436405832597532) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436465229) (lf 8265060184905422045248) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 936826793187606542) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252196339615170568) (lf 963877533244899358) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015642742935) (lf 8855247890182446678046) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 738675560569667598) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443416757) (lf 9002803822876323872788) (lf 16443416757) (lf 16443416757))) (node (node (lf 1026919682631049378) (lf 116556688949315) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581245) (lf 918839882200645672) (lf 1581245) (lf 1581245)) (node (lf 14832738461) (lf 891809493645049904) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 828759092217905184) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3473689) (lf 936857579513495584) (lf 1335435)) (node (lf 57727112241189) (lf 918820090991050776) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 117656200593448) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 1107999867945271376) (lf 6510288977) (lf 6510288977))) (node (node (lf 112161729888388) (lf 3211591) (lf 7969822193439333613606) (lf 112161729888388)) (node (lf 97318524510375) (lf 105561572507672) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044953874094915720) (lf 8855256909476329340980) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577798375) (lf 7231916385199915925512) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650343447) (lf 3416479) (lf 9076870055333542608976) (lf 30238650343447)) (node (lf 101716973740181) (lf 8855301932278463594524) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 8855392030659290234956) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8560036925811680657422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 1080971124630487086) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 918821193858514974) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 882790749182656534) (lf 53332287332377) (lf 53332287332377)) (node (lf 974953) (lf 7969732112650693017622) (lf 974953) (lf 974953)))) (node (node (node (lf 1220741) (lf 3260709) (lf 1108016358136594464) (lf 1220741)) (node (lf 57728185999369) (lf 94560953106456) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 942187) (lf 7969633025762309292040) (lf 942187) (lf 942187))) (node (node (lf 783713206178758790) (lf 3211601) (lf 8707691961886615994416) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 117656200593432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153092) (lf 8855401024664405458996) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 819742003734659206) (lf 117653516083224) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002839869819446395028) (lf 1008892086894460956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 8855401042256591503444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 9076689875064563744782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 35736342749213) (lf 963875879145463872) (lf 35736342749213) (lf 35736342749213)) (node (lf 499755) (lf 783720896249823272) (lf 499755) (lf 499755)) (node (lf 680011) (lf 127553751547936) (lf 680011) (lf 680011)) (node (lf 16376496348) (lf 7674737329858134196246) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 9002803831672416895012) (lf 9597689991)) (node (lf 33538393350181) (lf 963864884028997656) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 8855446056262632734764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 7969669054559328321544) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225005489071439880) (lf 3391835) (lf 9076861030542101807152) (lf 1225005489071439880)) (node (lf 7583703085) (lf 864776894657396764) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806735) (lf 100064014483510) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 6789077437138304417806) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619751945) (lf 1008913529384468508) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 8855211861385427648542) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 792718755695558664) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679219) (lf 936830091722489876) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 117653516173379) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 864790088797028392) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 1107975678689460260) (lf 6510321693) (lf 6510321693)) (node (lf 7584096321) (lf 972867685371379744) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1138699) (lf 3473723) (lf 8781587017975575740452) (lf 1138699)) (node (lf 130304007577765) (lf 1008905279020367896) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143175) (lf 8265060175009817395246) (lf 15638143175) (lf 15638143175)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190542357) (lf 3342697) (lf 7969885260326791331908) (lf 46731190542357)) (node (lf 12148170899) (lf 8855220867485170778140) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 963875879145553984) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1107963581577822222) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 237595) (lf 1080953531370700830) (lf 237595) (lf 237595)) (node (lf 9076653869361651925158) (lf 819741998834958366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 891797947900542990) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 9076861015148939018260) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368103) (lf 117656200593475) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 1008911876090232872) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 1044931880975925296) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 972874282441244704) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 1107982273275625504) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 123156242088032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 1008918473160097832) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1071957876786708536) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3440961) (lf 6789194543922755797030) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 100060793061400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027366537) (lf 1080959575597367342) (lf 14027366537) (lf 14027366537)) (node (lf 1892455) (lf 9076536749378697986056) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3285391) (lf 9076734941847163109446) (lf 99516339626131)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 8855392024062220468288) (lf 15101206733) (lf 15101206733)) (node (lf 1080995317913796782) (lf 7305649321597894688782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 107212987940894) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 698140415546802196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 882787994900365334) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3473693) (lf 972891874627551264) (lf 1089541)) (node (lf 57728185999399) (lf 85770362912792) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362543153) (lf 7895990184446622285868) (lf 4362543153) (lf 4362543153)) (node (lf 123710025179345) (lf 1108015261108060268) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2080497675) (lf 3375437) (lf 8560181054193896308774) (lf 2080497675)) (node (lf 131403519221927) (lf 116553870327832) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 864790092957876276) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 8707655911099364409352) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238650327047) (lf 3277185) (lf 8781713156148537688168) (lf 30238650327047)) (node (lf 103916265447589) (lf 954848888547295260) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 1008918475173527628) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584194665) (lf 8560081961807954444302) (lf 7584194665) (lf 7584194665))) (node (node (lf 86441664369572614550798350) (lf 1008913530995081268) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35737953443865) (lf 86869874950174) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564384981) (lf 90170355646496) (lf 14564384981) (lf 14564384981)) (node (lf 958553) (lf 8781397859094644441110) (lf 958553) (lf 958553)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 7674593222366639472676) (lf 13221798021)) (node (lf 3154468875) (lf 5234819096) (lf 3154468875) (lf 3154468875)) (node (lf 1663171) (lf 864785694911365164) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 666607513789169672) (lf 1876163) (lf 1876163))) (node (node (lf 783713206178758790) (lf 3473749) (lf 8707755012281399296048) (lf 783713206178758790)) (node (lf 1450033) (lf 6346391615862070296604) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 7896071254737473241142) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458493610) (lf 8781623031379431981064) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026205551422750854) (lf 131948912074776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638441930791) (lf 864777994169024542) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 1008923972731666518) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507191877809) (lf 9076770939857856561166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6509830175) (lf 1080969471201927232) (lf 6509830175) (lf 6509830175)) (node (lf 417835) (lf 1008900880973791272) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 135248185573408) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 8781623039076013375510) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 11068532859376786292772) (lf 819750793317302296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15503909063) (lf 8855247898978539700270) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 792708304429383688) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023082331373576) (lf 3318163) (lf 8707755016679445807160) (lf 1225023082331373576)) (node (lf 132503030849709) (lf 7084324429206577840156) (lf 132503030849709) (lf 132503030849709)) (node (lf 100948774286038799349235726) (lf 963870384271835190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 9076473702282449567758) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 48932092846101) (lf 783713201077731358) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802505339063) (lf 7822203200455068467230) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 972862740790706184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019665060905138) (lf 7674584206371291693076) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 29140078370853) (lf 131954482479182) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575901) (lf 98964502642728) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 936839992360697894) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 792724797103849504) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1044936275599491104) (lf 1335429)) (node (lf 1035927981531652258) (lf 131949851967555) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228309023) (lf 131948912164904) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 1044942876092203076) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758603403) (lf 3178821) (lf 7969786164642314584102) (lf 13758603403)) (node (lf 61026184060943) (lf 100064014286872) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638143185) (lf 8855401021365870575662) (lf 15638143185) (lf 15638143185)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136348821) (lf 3539313) (lf 9076861042636729712710) (lf 117110136348821)) (node (lf 31339638464533) (lf 8855256896282189807644) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430988) (lf 963875881829974080) (lf 131956429430988) (lf 131956429430988)) (node (lf 131407344877742) (lf 8707601871202370748430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478164982626875818004) (lf 8456265768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 3825655861) (lf 8265006123018195828766) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 792718756500865044) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1044917583901622294) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 1107999865461932064) (lf 2483200005)) (node (lf 57727649128485) (lf 864777994168942616) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194305118384) (lf 8264952087519248678956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 5534662808028219293704) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5301985295) (lf 3490125) (lf 8560262118987189125158) (lf 5301985295)) (node (lf 96218744414351) (lf 8456355864) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1008905279020580916) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 7674674271766769500168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546404981246148614) (lf 95660598911000) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 85770363322396) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 1008923970718318670) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194609) (lf 7674674275065304383502) (lf 7584194609) (lf 7584194609))) (node (node (lf 855771350710796430) (lf 1080963977066709046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719541) (lf 954849990877544478) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 101163324604448) (lf 778333) (lf 778333)) (node (lf 860249) (lf 7969786155846221561878) (lf 860249) (lf 860249)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 6789194542823244169252) (lf 2617319431)) (node (lf 11745452171) (lf 131948911853592) (lf 11745452171) (lf 11745452171)) (node (lf 11953940565911115702338) (lf 963864884029276204) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892547) (lf 8559955857719852957704) (lf 1892547) (lf 1892547))) (node (node (lf 3288604687) (lf 3424599) (lf 8781587024572645507120) (lf 3288604687)) (node (lf 62125695688749) (lf 711654508266242076) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906611405) (lf 7896125297933001785398) (lf 15906611405) (lf 15906611405)) (node (lf 110016382146554406048989228) (lf 9076861008551869251592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48929945346069) (lf 878288799225069596) (lf 48929945346069) (lf 48929945346069)) (node (lf 30239992635415) (lf 1008893184392364062) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 96767426125872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 675621310113693716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4362346525) (lf 107215269642304) (lf 4362346525) (lf 4362346525)) (node (lf 1548459) (lf 918829986595848232) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 1040449) (lf 9076870023447705403414) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13356032135) (lf 3522869) (lf 7969876235535350530084) (lf 13356032135)) (node (lf 11879686315) (lf 963865983540641816) (lf 11879686315) (lf 11879686315)) (node (lf 14027382981) (lf 819750798149206062) (lf 14027382981) (lf 14027382981)) (node (lf 7852564549) (lf 1044909887320227848) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3473761) (lf 8560226100085774745656) (lf 10134659219)) (node (lf 131953275027628) (lf 8264916049926136627228) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 918839882334961728) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 828740400520101902) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48932092846089) (lf 878307491057238046) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 783713205037154334) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653084887) (lf 1107970729612066824) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662517) (lf 8781397857995132813332) (lf 16443662517) (lf 16443662517))) (node (node (lf 99517413499013) (lf 1008922871206674499) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 1008906378532012072) (lf 12953559221) (lf 12953559221)) (node (lf 1810645) (lf 1107976778201088038) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 1062940778772611104) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 936856480001851424) (lf 1335431)) (node (lf 26940786663461) (lf 774704900767711256) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341855) (lf 116556688949288) (lf 8523341855) (lf 8523341855)) (node (lf 6510321753) (lf 972891879123910736) (lf 6510321753) (lf 6510321753))) (node (node (lf 13758734493) (lf 3293509) (lf 9076590809066900946982) (lf 13758734493)) (node (lf 91277957880799342247591950) (lf 963875879145439256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044953874766020804) (lf 1080959576537169966) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7986798631) (lf 8781397851398063046664) (lf 7986798631) (lf 7986798631))) (node (node (lf 954862087049461892) (lf 3449251) (lf 8781695128555888640080) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 7822284264148849655836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1008918473160114252) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 6494001589552452780046) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684861589) (lf 107214061289518) (lf 12684861589) (lf 12684861589)) (node (lf 3825655849) (lf 7822338308443889827870) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348761) (lf 738675561106538518) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913385) (lf 6493992586751244533782) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 1071984262045827104) (lf 10000343173)) (node (lf 31339370061833) (lf 1008893184392282136) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115624272048) (lf 8264961094718503436332) (lf 106115624272048) (lf 106115624272048)) (node (lf 876645) (lf 6493893499862860808200) (lf 876645) (lf 876645))) (node (node (lf 43433863667727) (lf 3457359) (lf 7674674293757002055728) (lf 43433863667727)) (node (lf 131403384938639) (lf 116556688949272) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458500) (lf 8265096207105371308084) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175145191) (lf 8781478916191355863048) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985488007) (lf 107215269134360) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 954848891365916700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 123153758814286) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 9076626824669780443150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140077751713934) (lf 105558351306816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12886417590) (lf 8855446048566051340318) (lf 12886417590) (lf 12886417590)) (node (lf 778323) (lf 108859906113568) (lf 778323) (lf 778323)) (node (lf 13872483031964266987576) (lf 7969822184643240591382) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 7969786163542802956324) (lf 2617434119)) (node (lf 1417261) (lf 864785690750451736) (lf 1417261) (lf 1417261)) (node (lf 14295867589) (lf 954857687458938924) (lf 14295867589) (lf 14295867589)) (node (lf 1925283) (lf 6051207670890045292552) (lf 1925283) (lf 1925283))) (node (node (lf 5436088329) (lf 3178841) (lf 8781695110963702595632) (lf 5436088329)) (node (lf 3288703017) (lf 711654511487467548) (lf 3288703017) (lf 3288703017)) (node (lf 52232238784583) (lf 963870381587415094) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906726093) (lf 675618011578810382) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759301641) (lf 954848888547205148) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 85221278220296) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367650955440) (lf 747678904554356756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6510092321) (lf 1080976068271767619) (lf 6510092321) (lf 6510092321)) (node (lf 1564827) (lf 1080959575597105192) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525)) (node (lf 925793) (lf 882795691481792544) (lf 925793) (lf 925793)))) (node (node (node (lf 2751668233) (lf 3506487) (lf 7969930278730879074340) (lf 2751668233)) (node (lf 15906218155) (lf 819754091852234776) (lf 15906218155) (lf 15906218155)) (node (lf 14564335815) (lf 8855301942174068244526) (lf 14564335815) (lf 14564335815)) (node (lf 15638241477) (lf 6493992579054663139336) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 9076770962947600744504) (lf 7748434236364146507923)) (node (lf 1466419) (lf 7527055294175667142684) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 8855355995265201438784) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 972855590743441422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84628054252200188107210760) (lf 1008895937332641822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135802505322663) (lf 810734802801426462) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 747682759824424974) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 7969822183543728963604) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1026915284114751620) (lf 1008923970718318659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685058221) (lf 105558351282216) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 936845489918836784) (lf 1810589) (lf 1810589)) (node (lf 3211529) (lf 882802288551657504) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597579) (lf 3522841) (lf 972886377069330464) (lf 1597579)) (node (lf 31339370061863) (lf 85767141687320) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292335) (lf 1080987063388209192) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 1044953871208480856) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112161730035850) (lf 3227975) (lf 8560118003799113007142) (lf 112161730035850)) (node (lf 97318524510351) (lf 112155421147160) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044953874766020744) (lf 864790089736650804) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257863) (lf 7305703361494888349704) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836387863) (lf 3383707) (lf 8781695132953935151192) (lf 47830836387863)) (node (lf 134702591025331) (lf 864776898818342940) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 954875279644983372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 8781397854696597929998) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18144022421519) (lf 95668451393582) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543157) (lf 954849988058923038) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 891797948437413910) (lf 5973385241) (lf 5973385241)) (node (lf 974937) (lf 8560027923010472411158) (lf 974937) (lf 974937)))) (node (node (node (lf 1351813) (lf 3309861) (lf 1108019656671526944) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 95660598951960) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8559928836122088685576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86871016292486) (lf 3244369) (lf 8781478938181588418608) (lf 86871016292486)) (node (lf 8781442908838841073806) (lf 1080987063388209176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285802504260) (lf 963869284760207412) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040960235) (lf 7969930263337716285448) (lf 16040960235) (lf 16040960235))) (node (node (lf 963857191810515078) (lf 117660831105048) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 1080949680932519964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007239381) (lf 963886876946251860) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107217) (lf 8560226076996030562318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214846489) (lf 963877535526600768) (lf 2214846489) (lf 2214846489)) (node (lf 1007677) (lf 810742494416699432) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 130852286480416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16376496316) (lf 8560181045397803286550) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 9076590807967389319204) (lf 10134560903)) (node (lf 59926672416805) (lf 1008900880973791256) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 1008900882987483180) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8781325793804024987656) (lf 1876069) (lf 1876069))) (node (node (lf 1225023081257484296) (lf 3440987) (lf 9076870037741356564528) (lf 1225023081257484296)) (node (lf 4362477609) (lf 954848888546983964) (lf 4362477609) (lf 4362477609)) (node (lf 61028197556295) (lf 8265096208204882935862) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823949) (lf 7305586271203111387150) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31338296188949) (lf 1080949679992627228) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107957911) (lf 774706005782396958) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 828747552714588168) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577896691) (lf 972858889278324756) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 117660831105102) (lf 1368227) (lf 1368227)) (node (lf 855787295240175770) (lf 954862082686615592) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 792724804284579878) (lf 6241820749) (lf 6241820749)) (node (lf 1729451533659799616) (lf 1044925280483049504) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 9814001136677396004875) (lf 3506491) (lf 9002947946860493013028) (lf 9814001136677396004875)) (node (lf 12685025453) (lf 1080962874132037656) (lf 12685025453) (lf 12685025453)) (node (lf 14564253833) (lf 918829989951537198) (lf 14564253833) (lf 14564253833)) (node (lf 15906676901) (lf 7969732104954111623176) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 3195245) (lf 9076770969544670511172) (lf 46732801155093)) (node (lf 16308936883) (lf 783712105525526556) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1008911876090347584) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 6125057700878335901710) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253979) (lf 1080950779504255006) (lf 253979) (lf 253979)) (node (lf 9076653869361651925142) (lf 7896026205547059920926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 936833944174329870) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 9076870022348193775636) (lf 8523800631) (lf 8523800631))) (node (node (lf 30239724216359) (lf 117660831432790) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548461) (lf 1080969471201902632) (lf 1548461) (lf 1548461)) (node (lf 8523620447) (lf 1071953478740197424) (lf 8523620447) (lf 8523620447)) (node (lf 3457291) (lf 1044931877552914464) (lf 3457291) (lf 3457291)))))))
set_option maxRecDepth 524288 in
private def p34262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4942948c28d04054a3e0ed868f0c7d162621d866f0a52114a2c3c5870b921622946c52b08a50d0621d80590ac24a041a0812ea5170134097800300f14a260a88fdaa50f0d4c93c52858f6a1eac831832f20fd4a0e21e8465025a0d061a088a0a5031a542b08464a4ff23ec93ec0790707239c3fd438187020f4c1c1527b806a48ea8f0c1d923c149e60ed926ea4ef0034004813ca4eb002409f527383b608941019271a40a01e2937c68f00ae0812936c8470683241c40a433d86820f3419e462b8bca183c315490180de240292ec50724b949ae01a807b00260272934c1451eb60594806414582c605bc7af4141828a00540a05267a4ce49a47ef8231201d49a611a823d1fa9499e7378e690466398a932c1dd007e07ca931c3ad075229e2930d2611ebe40340a68f8ca4c349847ad815b1e9d49860b3814f1f09497e0778110a4bb17942d5862aa4b718b4248862ea4b317a4286862e90af243442b525791ee246492ac8431136080c057920ea4a7091414c5251810202620dac3d1079618440da524f86ce0d841ef42158842108c10a524da49a2a6c0e28a38a49b06fc0e98b90a497107c1bd524581de04fa799c4fb24893cc679887af1e653d163d88f44a49322a448e88b4a48f1f4451d5245815e1be47a04d1789f6140c2808d16a48710742195241910223f2852c68d0d1e429291fc0ef022d48f604080bca477020404e47918ebe1dda3c6c78d0c9a1e4291cd0cd219e1c4c8655237883a10d2916c109245948d691a8abf038e28e291ac1bf03aa2eda8e7d1cf039228940dd8a38897f106c25f522f81020302319d1cd245d18c631985c10c6121d648b8874a4671e043be8a8ea463110c340845d0be215240cd522fa45e288c0dd8a36a45f06fc0e48ad2a45b17c40cd522b88861a148d8810908b948a6913922903ae071c5175229a44e28dc0e28a98a44f06fc0ea81d3171d4896143824b0135472e8e5922383ae07540e88a1aa44348840e981c5039e284a910d221143606ec5175221837e0724566521f8102026a90ec1890306026a90dc081017d486618e8110a42f07841258024a42b0d2c1025213883610ba908c2890e11483e34c920d887a118a905c43d00b61192904c2fb07bd481e0ef86a70cb9481638687f48a3f03d42b6851ea4070f442ea52018d4e0184108483b907647fe48d87f6a3fb1ad410191fb8e1a23da45dd1eb117547e644d89190fe947de00a801b017d47d612482ba918b245c46251f38d361aea8f8c3ab0732332a48aca4d09ee291a3f5c7eb122947be21d8450a3db20e48f5c919113547a68f491eb1fda085c7ef51eb845e088c7e851e99fa63ffc10e8fe683d307640f451e782ba05440b48f50a3cb47946aa81491aa547960ae81511b0d478e21d866508a11d863b085d4a3c30c3c333802f03d5477e3ba87c0a3bb03bc08940a38946176c25b409f813e002c05151db89fe071c07151d982fe103c08e81a4a3af05fc20980b7034d47563b8876d0cb906ce0c281b2897f092417282c0897312e42d984bea3a7159c8e8c8d31061473e51281bf15a947360ea81d1038e284a8e5d1cb1446073c54c51cb8392074c58d51c98be61f0a08cc7c10f861d7c33d865c822b045400681188873077401c8683065a07e221bc439079610da8e3c7f70fcf001c3f387e488db01b4236516985ca45a240dc917103511b6222857f0d5211b28e2c66703d1470e0ef8369042547062a285aca37f077c3508210a37b19d435d51bb8d521d7c1b6878ea3730c0c1ef51b785f60df28dac01b027d46ce0778142a363110c0ee8047004946be48d880e9207246448151ad9b0a17528d5d1a711f146a64738896a34f246c41d51a58ebe1e3a8d1c0f107bd21060218335022d1fa63f48840853b0a8c14e83de91b3241c46c51a18d4a1ab415e518fa2ea35e2416d18f1059467e273919d8fda20ca8cdc01b0279466635f8704a32f077c10a519581e604f28c9c0ef02794646283862aa31f247c474410d821a0424012518d8d52462e222846ca3131114356846ca30f077c3568214a30b0fd421a48b3923e22ca408c9071021460e44986cc90df1b8c3768c5c8fe31fc443751818bd245fe1fd87c2a2fb246c44849018d5a084a449c9011222224a465c91f119522de40488ea8fdb1fb445b4853923a214a469c7eb119d21de46988f110ed45ee44b88e7107d45e64348917104944de89b888ea2ef224448d88f8a2eb06140c480bea2e71a8c382517184920af28b7c64d0ca61c128b6c6410c861c128b5c6a30f15242e3f6890aa2d30fc42175167870a45961ec82c4a2c707840f183dea2c3210c48c888ea2bf0ffc37687c4a2bb019405f515b8fda201c0714823910a202648e88228fdf1fbc404515987663fd28abc317110a219e48e8866a2ab111c22485d4a2a70be418b51518b22144c29c514f8a26159a8a6c2fb229709241fb83de8fe71fcc465856691e720e4386c91910851c2e385864b0e1903160558eec8187030c00980c491171fc444548638fe2218a3f1c7e311e618fa8a4c2991246217e486885e90b7247c42d514781de00928a2c1850369450e02e80bea283220c89fc91f105944f6492883591e220d289dc3ef085d44e61fb8286a26f246447948298fde20a289ac17d032644ce071913190462474401419b8306066a897c4a709a1) (ReplayFast.packedGroup 6 0x81c0988289033a48f231dd071260241ec34e822120aa08948318dd30c7646d4216842b245e0a7c1ef92d18eca1e2a31dc0811ba60d0c1b08367256618ec21683df053e030231dc69d0d3210f40ed863aa36b089483183b706860ee417d8699087a088482a81db1ba61a74980836720f64acc31dc2ed0512081c422884b1236220447a88a5256e4b44232434b833a486a002c005009e012c8238f0925324c1a002d1b520e24b3c002908125aa411c34b81db08fa41dc7ed816b00f21fec4738849040a0d2c31d9062a5d33c2494cc2a5237d46d6028800521024b5482392d91f364a64002908100a24b5482392d91f36076c34a8dd3260a41547ed80c91e12020497a807902d205748318f67007a4a5407791b525d2228a8dac43d08ca46d42aa81ab0182050c14f930986be0f7a97ac1db0ff64ba6473884904064b8e14480c0a36b10f42328555236a02fa96cc43d06a64a0496692ada55a228a96ad307237e18fe15283719e1203247ed40058d3a00143398909260d00160029047009e0dc4838847d20ee4b3c31f8fdb20c605ac31d8078a59f00b496c463f88fa4b4a2bcc5790ba90dc60029047009e41ec34e86990c7e41dc982905506e23f6c064816b1e1201e4001802d252e41b47cd86770ab24a0c95cc6bb033a07140e3923d0c620ba45fe463f800a411c027907b25864c1482a837100f23f6c0b4815d02a2418c7b38f9b25ea4b8a1b8c7fb2572239c1a192e8800b1a746e981df000a41c423e90770422084c239836b06e20de483690631f3610ec016816f009a01e43fb891b11224b54982905507f60a72002c1df20f61a7421e80510422084c1a1836b06f2418c7cd8157000a01e400192c320ee15640978815120e2284852846520aa1a44065907d056e3c22002c051087a1a743fb87fd0fea246c440891911ea229440990a520aa032c78482b720fa1af434884650aaa486c3c4819d0eb604ac002863ea14b4294967907d0d224832983d055260b03547ed5303853e09c404382548dfb122437e51c38cde41fa489d2dd20ed24263a586ba86ef0dc41bb83de8f0b172c31746fd8f3e41da31ed30121021a54028843d0ce61aec388873d0e9641f482a87c7046e088483190472386077c10982111f360d0c14492810ac2228c473890912261bf431e8784a60319cc34e86bb0e96415411b822120c6411c1b592ff83be084a97ed2d320c54a6e94d9076a5f71e5483f52f98a920cbc3bb52f79ece05747ed52f586da4a247cd52b78c8a1d6c35d863f0e8a4ada3bdd0810e8a41f435e877b0c7d4b86970869f25e719cc35d52158d2e4852978c6bf0ddd4bbe1b58212a5db10ec0168452a5c31cf43a592e120f94bae35f8708a5d3212496652e78e7a1a6c38452e58e7a4662963c75f258d4b8e2bb91b28c771fdc48d88910c7611cc836843b005a114c2c4852b25be148483f8f6721020cbc1a9803d247e3e6a970c28d20a94b7e21d92de8c77013c0ed87f70ff6246c47388911092081431d8697210211cc83692df805a114c2c4852b25aa41fc1978f66a5bb1e7c84052db901220ba96cc47320d947fe8ff8890a5af00b42c452d5805a114c2c4852120fe19d43c852d38f6641da968c5550f114b3e85282a520fa138c78452c78eee14842a092c6a59b076c34c8204a5971a848e152c98a42150c963c45320d94b160958007033a01f405980c71e114b0e016848920d94af60b48fdaa5731a7434c81db087a1fdc3fe87fb2572246c44088e70e8a23d4452884920fa4af435e875b0c7d4b063d3907ea57f0a2c10152bd887a076c34c820508ca0d0c2aa878ea5731a640ed843d0fee1ff43fd891b1102239c47a88a510921194101855505124ae295dc8a3255a080a95cc78f0ca61d6c384863f256f1af483e526f887a1a542ab8464a14b0a9c8df453f8a7e429473e87af091641da852cfdb20f601240648f0900ce01a40329047214a41c4114926f123223dc952526f887a076c7cd8843113649bc94384650686420495ac5550f1949560ed9254a4ff150c089453fa0f60124836853f1cfa00b47ed80c91e12019c0348065208e42947cd8229254a054493f52b384fe4ac613783dea4af45f444e453f8a7e41b40188f670092018403190a500be3e6c82380031fb60174784819f24ae418c3588497254e4abe3d2907ea54f002400a926d8a8a0cbc08b525783b6054c1a48227025649b4102453fa0da018c838805d1e12018482390a520f61ac40249257044e088c8319055092e1acc29f91618f3a420229fc04900c641c403090a500be01747ed9047087600240098dd322c210b421581af0f4a41fc29f85550b52119491a889d05d6246c953453fa55e16b4319853f0a8a066a957c75f002e00642d5878d075e1ddc32086430bd204628b0c1db08760124004801307720edc1a182fb06ce06bc91083f907be09bc04e82ed095e0a242289161040d4ab64738848a55718bc954c5cb09a14a9e448809d095e114292bc1db24ae4a9639386b4a5470a0404e84af099a41b40168450a5430024009866125414a7e140929ea54341ec332828120da4a7e266809c8ae3194c387456d8ae215b42ea529da3d623da94dc16b1fb54a667ed929780523d9c077802d20da110c0138dd301aa032482a8f09010200940f181e1252a0f7c0d582a924794a5613f9293832e)) (q (ReplayFast.packedGroup 6 0x246c448930b208e076c10192890a7d18e636193028a7f0a24002868d087a39f40288465113624643fa889d1236224403c802700064a0c29f819d015618e2985d071087a077c1b586ab04264c1e004853ea5ef0fec1ef52a3920a4a8c982836d0f194aee8d992f6a573076c96a829325754a8e83893052546411c7cd8e7d25123e6c98393051cfa01440028079005a00a495c906ca60f00143fd88e7109249e41a1878c90f300143518878a5470dac3c652a18d464baa29fc07120aa39f4002801325424a8c29f5305800a1ec483153018f5e001296fc1df25bd4bee014816500f14be62ac8464a523076c94852e1809e4b840ef9046a5eb16fc467c8cf122e237a977c57322c14ba6238906ca5c3013c02690471f364b7e1b48900a5a702142ea52c380d2462a960c6650d121c7c35a52bf87de10d295ccf67255e1d7c34092f8a4831aac97751378e6a001283cc7b10009241684088ff8f3a001246bc7fd24821ad243cd1a5255d15f68ff80788af315f42bc4791923623fa2b7c91112090d2e48f8879079101c69828e7c800b001403880631cfa01a41b84071800a012483c9071087a0d2c038805f00c201747cd90471e121a6424a90770ab211944508907102a3f6c0cf8155250604c407583430ade3d9a334c48b20d901c683c800525a601c22b7c3b5065e4b0218ec1db04424afa038ce7d1f364a243bd8f9b20e2411c34c8e7d069610f4024807120ee1564232889b1232235c7ed831d0f223d9a18ec029020501c63bd80711f3641c4823869903b610f4024831d2102158494083531146228447389071092205410392b902610c767ed8e7d01aa4154961877b00e23e6c83890470d320d2c21e8049001200546e991370aaa15bc232889d1146246c47388911092040c7b392950cd2045c18e880f076e10ac1ef81b3053e030a407c1db06864b441d7820705120bb2081c43d08ca22844838815113a246c40780eb250604bc0dd834302060c1c1da51378d3a39f496190710ef6411c34c81db069610f40048dd3226e4a5496f801700260ed41db878f063a10ac32992b307be0a7c12a52df802e004c1b3836125a20f7c14f82550ca61e2289bcdd31ece44dc9689251247617d40cd842d07f20ee295bc75f0f111e4696e90770c42168c3d3852120fe19d41978790a26f1a748d2878f20fe191435d84890e9641b483d85330cde4adc89b8452a57b10040cd52b9851248160ce80c28ef74ae473e434b869641c473e92fd20c60124902806b00ca411c78492c3257a1a64112843d24e601e4144828b05261ff43fd905520fa220447387450d36229442484650ef64b342aa908106861c24329878ea40b4b0c83180491f36481495c9046a40b055c90252c98ce61afc39e86ee8cd319a496440a7814e001a96ac69109c64832969c065259f0dc473e5205844a01e4902929aa573019c1b8529b86924b32002c0051cfa4a5e01a807a86970d2c831528b83be24022a9c03700f5153e2a785c30aa549c60cf8f08a387184431751b59ece05247ed50a58c861c22489c675112f1a7435d4639a47a3c221bcc3cf05750d2e24a92d280eb24644094005a0f20d2c002847d253500161bc834b000a01d4239847d20da41dc335907b26024b7203ad2cf0c7218d403a9047009e01e43fd88e71092080c970891280eb077c480836b00e90de68318fdb000a0d2c8da92cf019203547849055112e4a6403c90470ff6239c42490a50ef63e6c1bc9080a36b08dc8da905486f34b3c34f86390c6a15fc239906d0cde41fc3af878f06860de4823804f24e208128dac69f0cbe2424489c4731225429631c86350dfb0d24102434b86964a6c00292bd20c63f6c0a8815d1f363d9c0778669007a122408b906d065e470a334c5430a8a470c836463d8aee0db40a0463b865e15143bb434b800a18ec982905525aa411c11290631fb60324784863d20ee4b7483b907100a2197c31a80730d3a4c0483d84990cd241fc3af92f91ece0d2c7cd836d0f1518f6112906320e201446e990a5210246d47cd863d0d3641f437e83b7076a10ac1f787c7151e1e540ff907f14ea495618f9215853e0f7a37ed22f083e0d7c14f92b307be10b435b82f48c7b18f437e8913922641ea1a5c55901d60d2c94150a5a60241ec24489138cd641b231dd07100a2001432f8635260e244c00192c30c7641dc8238fdb01924a5c7848f9b236a156484092830d3a4ae231dd2c320ee00b4836863b0dfa4202489c051000a18d403c89130ffa411c44091bf114a4292489c05100f21fd448c92551e12020497a4897809e012c97490468ef7076c90a463b8d3a01440ef8213237e0d0c1bc90a51f36226c45085591232241c3fa88152515001631d800500eb11f44894005800a18ec239906d25aa411c1109055044a418c03a847d20ee4b7c44b88e710921dec1b852d186c20d9c959477b8d3e374c3bd842d085648bc14f83df06c24b423bdc1db245e0a24156907d0d26081c1a183b68c77001496a904704424154112906300ee01d47ed80c91e1218ec8408dd30ef60edc1da842d085648bc14f83df063e4bea3bdd071210246d47cd8699087a076c6e9834306be0d94959922f05120a7c10383df108a212c216891b11020bd447a88a50e9611943bd907aa36b1a6421e81db06a6158494088a31142239c4838849102a) (ReplayFast.packedGroup 6 0x7ce0ee81f2836306140d841b7830a06da0d7c185035d18e603592ca8aff078431c452f80ce4a621b8c06f230d0d062f9915e8163015402d8efe800f0f641ea837c800b0014838800700b61f8482340718a2e1602002c071000a11fc83b4005816200143da87a30f56418c840907f0afe46ea058c0050162418c0388f9b06820164838847f0a5d0d0640a80b1816201c41a090771f36016423f9070816301c41a080b120ed0d06038837106824b721b8cf9b208e0dc448242b58b7e0f2415a88e286e3015c1b8481586e24bf2409c031250d1f960888577803602621b8c071016311fc00340a7844641f2003c00506e241e48318577000e3e6c8da930120ee029c82a907920c623fc84080050f4a02c42a2907e816300143d2907f0ebe0cbc31d83b9022a19ec21685f70f85029e7cd9071000a1f84823822325b24204053865f0cc61994058907f20da41dc2a4875f250a1dda053d071000a088c003868d087a029c440884b259a048444d47e180e2001483c9063068245823cbc2f322960bd237ec41f22990ad6478887e825701840ef92010d4e0ac415a812a8cd30c1c08b446391d61892003c005000e0dc63d79076868301849204007800e001483c906311fe42041a092ae86c32204425434180e200dc2a2832f0ebe49b408a863b0046008420085f70c82190c08c4213844e1bf2095c21301670d741ef40b180e200143328668800f00143d7930520ee1e5c8238f67000a41c489b8f9b255e01c4002868d091641b401880b104464154003835311fa4202003c071091641b401880eb03b60014346843d068242047ed836106ce0dc410388451096211c48d8881120e1f944528815000e118c095807d033a02cc8a18f0886e3076c1b8445180ba22821b8c00500e2122c83680eb00621994346843d00e2374c3f0920d113a246c448837108a11f8614480050cca01c483d8451111e24643f08813000e4b1405a89daa0f701c46e98371895e0dc27edc0050d1a3f6c95a8102816301c4245906d006203ac002868d25b2420405888fd9fb6040c1a192b481634b648408071000a122c83686650d1a10f493c8a430162211435a92a5123641ec448867b258e0ebc3ec8a44814f001434688fd014d41f60ed907ca26f41dc2bbc00523fa00142bb9136a3fb0db48b0513780e2233e02f88cea0fb0a3438f91fc9cfb47ec35a489b88ca228c47388fb10871cd435a40b183b60014346843d00e223e447b891b12321f9440988431136001c095820708c602c414492c513b701747844797a60a00140388061248242044ed8071260a0184920908103be3d9c00290710d1a374c3cb907f091641b473e8f9b01d615849418341068608341da83b707de0c7c20d83df1fb60abc9384e7d800a01c4030924121021e5c83f81df20e2374c1b4820d04260ed41db86a707de0c7c20d907d07be0abc78484e3155e1dfc54348cf8286003403d452f8f6a41da229c031087a23e447b891b1232224444d845108a61194231852f0a4a180c25185bf119e159a450c07b0c7f002c0604371a56649aa098d29d0d69029e89b86b480e3001473e8205047a418c038805125c241c2038ce7d000a08141149047014e01c482a81df00de1ab431f8210814f001473e82050452411c0ef823d20c601c482a928f1cfa4a2400290710d1a10f4053855508ca227448d8891260e39f4002820520e21a3421e80a70aaa11944508907102a08a4823807120aa0dc42aa81df054a08341a1920502614a3e7cd836900d6083415292ce814f029c0389055000a39f41028229208e01ac0ef823d20c60da431f820ca5030dac1db477b83be0dac355820e814f39f400282050452411c3bd8f9b000a39f41028229208e08f483192412102029c4edc7a320ed029e73e9289014d04be0ef821304220d7414e40a79cfa0014102823d20c6029c7b39071087a08a4823924121024a044508907102a15840ef86b1127e126c2a1804513b6084410686410686117409780e9004a023c08949dba0e2001473e82050452411c0389055054a0a9c784907d09c62aa2053c0051cfa081411490470ef639f40a580eb00520014838868d087a0814114904703be08f4831807120aa490484092810ac2227445092831236241c3f28815025e0d0c109820d0d4e0a9483e8f0909c6276c053524183be4902946c8eb118724744615287887619949464823904610a2102c205120b4c0483b4901887a4be23fdc28105e91bce152922e8a7f01bc8c44205800a0814977853e840b14fc73e930525c200148b082050a7e1bcc7cd806d260a39f41b692bb2605081629f86f31f3601b473e80050fee1fec480891b11ce411c448884903b61a3c102834323663d9c014890500da46cc7b380050d524694238907f20da198c47ac53310f310ec22946f39cfa1bcc94493028de714fc00287f70ffa1fec48d888111ce23d447e88491202411c0ed868f250e080c93c908106861aa48d2878f20fe1d6c33186b510f241f4379928f08764ba2480c7fd110223f4982853f00e2415400281df00de1ab4480821108e20dac153906d210241f4332868b26171c6c35a53038a7e39f403c802d25d14a8e0ed82048dfb076c34786fc8a7f0014951853f0aef15dc8b0453f800a45847cd8e7d20e2014498280050d1a10f4951855508ca228c4738849113a))) (q (q (ReplayFast.packedGroup 6 0x3f5a187c031061e07aa974c05706924a8a970c8c511b54b7634181f8a5b30bec20f837ea5ab00e4030929aa5a319e40fb4fe39fc64492967d1a711f21ad2966c0330ce24b1c18792cb91321fa40f552c78a5621e2962c22f25694aee14181f2842744d41098f4aa573036c81d52b58ce207a48bd88788427084c86e80cf20754a6e350867924e34bfc10881f90dfa07da836c68503f1204e23c910e842744d47a59271216241d4895929b221e226c44e917d04263df483684930922121c894912510264402952c68503ed41b689a906ca53744d49525271a53644941098f7d226a3d2c9389129091a4404018852b0926120488d910f114222748be88790cbe19c48428039255f09ec0fb52a588f641b2938d271253744d47a582131efa122c23f8491092a4404887911b225200c4450889d22fa469c8f184af24d6095c13d9085043a2232939c03903e5084e9399125042611fc8875299a34e0e3c0f54213806e4a3c10990b0a51f018403d4213a4e6449424a91290922446c89a8f4b00aa1a3426d920d114a0d842a9805f1f9a084c87d92a725131e94896528580be01ea93cd1a703d549ce81d927322361ebc2499128a4e744d40688f4aa4e31ebc892522b870e0e041a48beca30f151408b516d8f6243ea8b3c7ad2259457e01986670d6a23e48be91a723de07a4257825724f544d601a88e4a1031c6c895507da1ba0ab49174669806621e40f585210cd141b67a5911b01a240ea823c68f208d3f8e3d5912c9fc31a3c11482029fbb1c347eb88910036457a7edc69900b60a3426c89169faf1a6402d870d25c6080a7cac2b70d4e465a78ac2b712113c4e210837e9e1f1a3447c88f722fa47ac8f184f524193c2e02c89009e0f15647cc4f0587be113e13b86c3089d3b6617d83369dab1aac1084d2f84a21972058c0b1123f018494b419f833e15845d0491b851e1bfa407c54908b9113e041825481630014058844f230d187e351891e8beb45b48f9444f81624202081c69b25c902c66978eff000a187c785849508fe122c78691351e0e3c1405892971e1e113c48d87b11e063f6c3d88f031e1e4a5c02f8ed9002600d47748d751daa0524018810323c615844478f150e1a1a8c3d28f13234a4b44407926b01320ee42fa907e889f19944258733089d3c3e25784b324d60a04787461f9a5e3ba4002858d0c3e3e5478392191db215640aa863115713e5624080631e1a1e8c8c68f149eab15647ca4d2f9eaa12540028fdd000a3f5c26d8f550902125490c80d120da18c430e8d2e9faf3d54240907d0009113e44f88bf113a45f422785050a4218542d64f55800a49c490c92792456001493991670916001445088a506c2227402a80d11fae3e047aa8035252e084c00a8fd524da1e947f14f55a2fa3d5401891e3095e12cc7f052838966478a93cd271000a3f7423f907ca4e700147eec0d11fb949c600287af22cd48ae0688fd0a433017c94b520f8e8a47ca7f0cfe1240b0a0493552018dfa0eda8fec05f248947ee1af8142a3c3015c10951d7865e152a8e2c41b086546ee352918aa36b1ecc8275187920e3ba2493c053124d411e7888737208d45a63998f08a2cf03447ef51618bce13428afc343028545363378878a28704842324fdba54e3f6a89bc665014d42068408004a26b1a3c34c9072a10303440698fd2a0ff0fcc0cd507d81a23f6283dc41d035d41b68368fd8a0f314ac7cd50778d3a4ada488c91120ce410c111904ea0eb018448650718c2206c2836cfdd0ab23e02831cdd10ba9415620f9166a08f47ec7844fdb8f4a3c4a7cdcf090cca00c447c917d10f13d9e346920c9e23014c145868f04053c2633286b49ba74ab44484917922e212a4edc91b1e0e137483a492791421a641458916923f45bc3c4491d8c22451248dc4db09b23c4248cc5e70c5d245e4528361040524464889059043e412a488c22704724102486c2a712131a9c108490781a2036c780490580b24a0a47fc04f24e523f61f69134814f1a3c05348f18d224ae2473c0472455239602e807a863b013c18e48e38ce62422470c05b25b1237e02d929a915f03c490c488d83b247120a2c1690289028e27880a2832305f40c841a182fe06820d3c17f034d07b60ec81ec83d707640f5419382fa064a0cac17d032906360be818c831f05f40c7444f8876113a22ac43b08a906a60bf81a8834b05fc0d241a382fe068a103c1db040d08060ed820088cb10f4232420383b6080a3e4c7b90f91118621e846081db22340764837911a20da415c88d1055207e446881e90172234405488191e222ba3fec8810ff9228e47388a280ff243403f48ad921a22b2427c90d109d201e486880690d3245c434484d922e213243dc91d10f51ffe48e87fe91532474454487d923e21f2438c91f10e123764838926917f244445f45bf91ca16fa46dc8df0b7d21fe47085be90fb236c2df487b91ba16fa1e4c87f0791203643e83c88fff21ec1e440ed901a03b203fc7ff00fd228634c805b09b6483244dc05525a918ae2d2862a9123016c966421583be085228fc4490a3d212e02d920e908f182c8eb4815846647823f0c41b22d103de0c380f684ab078412a421183be0842107c1df041d12b622384ac83f707740fd41f983ba07e20fac1dd03e907de0ee81f6841b077c106445d88861172182c1e30609) (ReplayFast.packedGroup 6 0x6742af8003005a24148808559090644922afc4ef04263b3c34c843d009e076c13f8e251c5201e43fb87f522fa47ac4258f0b08ca44942af812509061f9c88084a526654c8e13f82131d9e0e0c45180791e1600b499d9124869301d49888f1521623f341098ecf04fe43ec1c0815706914c3633c807504263b3c8f987430e8a446c06c90dc9e2b019c78a530b8ca61dda95cc7af22514a4e01492c6a51700fc0fb52578f6a11c48925215a3de462692b884aa2cf010c98246698ce219a2895c613228940ee33c91f29fc719d48f94f4b87be246e3b1830492071a14023927091eb084437e92fe91cf197c342868311ea440240ac0430d060cd40fc46378e6a3c22229c02d00f110b632986430eed03a619681f880eb084c7678453221e03a4026804f1f9a42c496f8453221e084c76780e9009e42c4356804b1e9601347e68049085a44a403a90850cce239c895868904fe389c87d863721ba1c7c94582110d6a107c1b782af11f20f7c8d3888d102a095c7be803d252518de1098ecf01d2012c7a5804f2162012437940e981d210b48948075210a199c473912b0d1209fc1098ecf00f20e0c47d930a81d3084c76780e9025b4ae488d40e988a6443c1098ecf207605ac23b912480eb114c887827f04263b3c90a8f7d00ea3d2c02580e925f644940668477223503a603a8f4b08a6443c895842d22521a2413f87f507063f8c48188fb21ba1c7c78486b5220218dc48d846f09ba446a03ad2151efa00fc0ee88e708a6443c222842d225209fc1098ecf010201a401280e924360674983918900f21fd4386807522ce155409a812d1f9946261098ecf009a013c7e690b1026a4622983c21326463b3a90ac453221e420698690811e95459e03482131d9e03048c582890d5a459a840c03f088a07740348081004a03c41098ecf1c4e486c06084232076035486e929524293f8e1098ecf009600fc216912922561fd43868fe321620a4c7f048e788a6443c1098ecf005a4404237931e88a7084c7678051225610b4894868904fe389471488e7004e010401e91011efa199484086b51f3623ec295838308a6052c03c5303a64601e2840c42d210244a28b3cfe12161239e1098ecf11ce4c1a7f1c42d2252389c13d81f726061a0c8b390fa91cf44ac21691290d12084c767808120764ca488d8fe3267a00ac0168029210a44047be84c9243e120c473912500ca3c2c7e6533da256084c7678051085a44a4344903b1fc6483427084df08ca4ca488d827f1c4a38a499e8f7d02ba01e43fb917d234e4ccc88084c9243e48ec12b83fd111a066c84285f10d0a117299ed12b085a44a434482131d9e014481d8fe308ca483427084df2652446c040827f1c4a38a499e912509064404999917d11f21c6c78453338cca4cca99ec2131d9e0144895842d22521a2413f816b1e1601e47e687f50706019407788fb01823f5c85881df054a009486e84430e3e3c24880533b890644027f1d3292236084c7678051225610b4894868904fe229445187fd11f63f8c03c816902a205740b590fb1f9a3df489280ef24da44b4331930a9fc710b489482131d9e00ac0168029210a44047be86850992117424185491fc504c6344871d09b204c2216c2131d9e10b486e80d520754ce633892c6a66f19c48f781e9095e095c91d5335808e4a6a999c87923de177c996c51310ff12ec456887ea5231a4c94853058cf24ba619581f8a56319c48f74813894e1b1a2a7c2fb06fd10b61098ecf085a009c0159305210910b698f932d0a9e09fc1098ecf102642c421687f500f110b68958693085a43ec2a7827f0e1a4ba41018fcd05120a4c7a58a4980ca48ba409d31f265a153c13f912b04263b3c2978f4b00f21fd48f5889b1025153e1098ecf009e012c858852f1e9510b698f932d04fe084c767848f224a10b40138041007e00f488090851efa19c496388990ffa01e40288812885b4c7c3a7848f224a4cb413f912b04263b3c9588f7d0052293c24284792202443c29580510d22292403c854f0fea19d438691eb0d76483435086f908594cc629592b4a5634ac40cb81990f854ac698f903b265a09fc958532f8d26080a958c2131d9e389c50a88af0192073c7a58a45252a494421592b0a65b084c767848f224a05ac81d532b84263b3c0b4903aa653084c06b8ecea64f17a43e1531fa2364c3e1098ecf2573035c81d442d840642c213fc2131d9e389c95c8009263e44a401f9085043608b411890b121ba43ec350852f025e3d2c216827f261e4c963a782f4a647057481d532184263b3c0b2847d22494c7e1098ecf046a00fc84248f591ea44b298ed31b025e19040fc81f7063609b414e83df06c6083298dc279064e07ca98cc6ad04214c5e13683dea627019c94d52b984263b3c95c9085043642c411690dd046a4c4c8945307a60e3d2a98ac15120754c4e2979311a61a3d2a987c0cd22354c361098ecf260f032481d52b984263b3c98690fb257242c41148221260d4c361098ecf046e08f4983d0dd22524c1613d92d0a573084c7678e272606437411d92b92252446c33c81f9065a44b424787a722494c0e95d827b03ee49943208643063604bc14e8013041e09541b183dea5770c9c95d530191ee210a97ec7370d690d261a48a42a5f300e40fb4131826248328bbd1ef22ee1ad2977c05d0102)) (q (ReplayFast.packedGroup 6 0x4d2e1228268a6931b8c26853478a2621f29a2c5eb0c5d001e00382bca687100426591c8a6831bec14c51498df645243e451af8ed64c8c8d78262a67f1aac107533d88360bba99dc3f50f8544f630684170f0644f2995c06704194ca63b487c0a6470fa40f383a306314c8633f81f6a63f02dc3fcc2990ff213aa98ac7c10f864c2e33d930b0ddd4c461f78432a27b04a43e4913d03514c3e4308298a61b01ac10653078cfe07d2430c83510c1218e2f28862a60b0f1c18a530387e610ca0cac8591052065297bc41b25730ba421a528984d64a1e8d78318a4af166c29c52158da204628fcc4010f85476e1348317235f21a442a512d90a6219c896518787820c5a8b6c0f90a6d453625184baa28f144c2c88566a277183c317512d84d20f1c18b51298cf64bc2892c20924951b5637086d50cb938a61ff8e28a23717a43e0510f894612d2880c35721f721d441850dd8d4e083a858c5eb0335421603382c0a103086c848507d8c1e18b2464c82b11913f362fb82810f85239e1f882e511cd3e5628b85829efb128c2754ecf80ce0092714c5e91c4f1b943e14e25a33a13aa491c6a30f11157605b860b0f721bec27588b511721fb443d8837124606a42ae87c894931b2425d47618ec21dda48ac0fb032124162dc84ba91ff043c0cd48e7883610d246cc5eb20fd218e307886291af04040ca48638b4a18b2406c6a1041d1fe643188b88ecf22b441347478d0607d2331cae3149e06e45a8463f895a175230ec8091031168e20c83af2275129605582cd034e476c1a8c8071065097620f80b305890766027869900f247e4232412581de00f48c3407f83b210f43fb87f5234e1c348f581e911224834232825d04b20d441a78125101a1f9c252807e8b1301948a3457d8d32080a2afc77705f64bda13fc0f10609084e0338f94825b151442040758d1e013c7f08075254503d642e829880eb0be4206829910be2032001c075262203d41098ecf000642140158f152162013c13f812d223611e423784772252440489283491efa157c1448fe1108a45f48d3803d266d157e98880f509af01a4917412da62201a403a82131d9e036483e40f584263b3c096910f0abe084c7678003210a00ac13f8589107207a412b88f70afa01d49888f1521621a64247912909ae03d435a45898afa443c03a93111e2a42c434c82131d9e013c13f870d04060a24987911b091e44a426b870a8afb4494887931f257201d41098ecf00064214015869b0e861214880857d111e16248de912c8afb01d49888f1521621a641098ecf009e09fc38691eb04063c2c1448a491f99157e1098ecf000642143388667220244a4242812c8a4f13ec280921489af000c842866704263b3c015807526223c54858804f04fe1c443a386b521ba23e447b91a70e1a07a41668fe081eb0b7486e82ad05dd000e07a910f000642047be44d3805a05bc123c57d0b11000e00180f5221e01d43529311231615541098ecf1e2a42c4027827f0052091c88084d3225211e423e93212236449403c852b0ff2236430e85a289a7084c767802900ea4c4478a90b1009e09fc34786650692449423b85750b52446c7e6814b00f2245446b434980524bec8ff9286848f03d488780470d0a11cc23881f9225244943d5912d065a495c87d40f5800601d49888f152162084c76784d71efa00a41a480f5048e0cb489685270a62134a293c2131d9e00a4027827f11321ff49814247848e44a415cc679007e07e207ac34904263b3c26b8f7d0052091c894867900ea1a6c9888f1521621a6400181dd009e09fc713800d03f20c6c1968327225a03d47e6814b00f21fdc3fa917d23d614c478591010912449207ac023003603d43b3865d0d8a0f7c15c81ab018d0d261098ecf09ae3df40148247225219e403a93111e2a42c434c80031c4e43ec1a4816311fe0a242af801b001a03cc06381f903ee06ac1fb85268abf01d49888f1521621a641098ecf009e135c7be802904fe43ec0b180790fea47ac23285550e1a22441a183490006050a298c5332299135e123912900ea000c1098ecf26223c54858804f04fe010c98290fb069203bc29887f52656135c03c453181de01d49888f1521621a641098ecf009e09fc38691eb112211941a185550285091e1098ecf00ea4c4478a90b1009e09fc123916d0a623df40218815065644b40fc86630d0a440401680790fee45f443c876b148114c68b6824700ea4c4478a90b10d32084c767804f04fe00a403c87f70fea1c3410182890a620cb4944453184263b3c014917d11ce000c988863f03f1149e13983de89af00b4269d101010246c2123c247260e3df2123c8152511000e1098ecf262201947e6931526220194034910f04263b3c9869129069201d478a90b10d323f34027827f0006446c269832b1efa00a403c87f50e1a080c0758891081a084c767827f009e0cac7be802900f21fd48f5884b09ae1fdc8d7832d225a0c1c0828527048d134e0018213262201a4986800903f21a1424d424784263b3c34c843d009e076c13f9311014a01d43788e251c520c1c195832d1efa44b4014866300f21fdc3fa8383235e1f9c38691eb11f60414101884b25fa14c412384d30532218c2df400380ea4c4478a90b100d2443c34c82131d9e013c13f80651f9a4c3489493231092080c14488910186) (q (ReplayFast.packedGroup 6 0x367c6af8d9d11c635a26cfc953033e36646cf88e31c09367e4a9819f1b32238c57c4d999b3e35646ad82191abd067e0cf89531b523664140867302061d2c35d86a107ba060c1eb8189030a0bbc162927f81323706004921a9b33368c9e28d991aca355c0688d509b33370493f80d11b3136360c181891b194e0e680937d8f9e34e293fc005046a38626f0cded043637626e6c7cd1a713726022927e9b474e0c6d18d689b83360c11a8d74833f254c0cf8d57033e372433f827d1b9a123c9ba8dbd0f4a37026e6c48f1b5a08f46de4da19b424df26e4c19f091e36626cfcd9f046208946e44d9f9bc2086c6e64d999b4e08d46de419f91364e640cf848f1b3e36649d882350192360a9d8c0c91ae9381670282351b992be611e8af89b331d346cc5399833e123c3a693831b3309f417a8da91b314e0e9c18deb0436375a9c1c229046a37229bece05045237826d4c27d0cfe0f442e393750f81067e24789531ad2067c6ad821d1b4a35620cfc48f12a635a43a68da51b3a35646af819f11370024640419f8906358401984771ac6061c0c28d9f121a49046a88d6b1ade226c271889d22fa4ac4257850f0b5204fc0cf8d549b4b00fc6f24da39ab608746ac4da1847a08946f54d9d846608f46ac4af99ad208c46eb495392a62be46ce4d9f8312061415280bc95f30f5c1e88af9086536760c18185244136661eb83d10865363614080989b0f060c0c2894e91c71a8447149539b0e254c6d486a111c6254c6d4806115f236ac9be93b092a72be46d6821f0432254a6c3caf91b5a36f4119823912a7369c9d78daa929f254c4b781cf129d254e0dd81c512a53206265921c95f30f741eb85c70ba2363457c929700ba0184031805f057636646cd8d731b3e088c10b828b1b42365c08191670872368c2468d871b4a15442718d9d0a6632029bec28527052be66c693af15f248646cb4af9a6fa4a5c6c683dd03060f5c0c2805d00c2018c02f8d731b32367c10e8da10206368c162829309c62d9453681b915f14df69d78d8d030e06146ca805f027e04f41b683691b4e4e649be53af807237929ccc5cd0ba2120424a85809b1b00d46c653219a4a1f346944d938e9619cc3774d8d80f636344728d9300c2383c1ee83d726421d2c08182c527030a041775321a7024c849be80d11b0608746bb5381800a35d40688da6a6fb36a410e8dbca643379c10e8e189b1b383c6c9938100f60174030806326424df424a811b0b9a17442c191d71b1a085c058537d820619cc031806100ba060c0c4937d0d3a1aec90e86e701314e067079399275e077c9c0539980c24e029bec5cd023617442c583d707ba0aec6fb8d791bea377c6ff8e01276e0a4c2b08c82a6434df49905381891a4e04990cdfd2732377a70fc6a30e11364e243807b0922124c23d806123ae36346c98e0f8cfe0a140fb4d938ba2171c2a685cd0236160c6c98e0f26424f7c6ea821d1c3d4c86709821d1ba1383e6e7821d1c1d364e6c9821d1b15379613e93209b1b17442e3854d0b9a046c2c18de91bca378c6c693df8ab214ac0a78ab0a3ff47fc97d53dd8b8e0f443e140e98d0603a29edc88f05121c3410148f391e607a29ecc041099248729ebc3dd07a2060c0c4809b013e00fc14353d5807a02629e9c2c505dd4f460c3818903be01bc01253cf850e174c0c185c70312027c04c804109a14f3634f86baa78b0a949e253cba7962e240dc8a92a797072c0de8a32a79318340d3538580d24e12063c009018d4f1e33082290d694f160c481852787019c06353c1a442355a9dfcbfd0f9e30829decdf71c364a446f353bb9bee13646fa53b98df644f29dbc4dd09b6385298cc06f26314ed64428428a4ff061c0c1927ea76705642ac81d8a70700e49c153b19b4e08ac6d652e78d7e4b9a9d7c1870312110c01d8024a7570f741eb93aaa75b45d48d653ab857a4e129d4c6a10d754e9e11682371b994da60219368a74b1cfc97553a3a2ea0aea9d0c5410f4a35b29cfc04b08ee36029cec05108c94e6e35f9206a73308746e553978886111424e51d7830e060c2e385d10226475c08853958b0a462a9c9c6650cce37cc0238dcaa71f0144118938ea72308949c7c16f00f14e368ba8d70a71335f49c48de4a71706240c29389856e031a9c3c187030a058c0a58dcd1b2e0da409e428d851a0a3c1458dec851b174c2e685c70ba235dc14691aca70b06240c280c6a707061c0c481f703ba191c0125381a6fa12349bfd37f042e08b46ad537f9b9208846ac537da6fa08bc1118dc8a6fb375c10b8deaa6f708bc967d2cf11194de608f81a2a3bf17bc1fd91dea6ef1ab40378902a6a3075c9a85375865a07d29b9c6d30dbe19729b8c1e103be0aea9b7c5dd12294db601e92bc827304d409c802484d7142437185f30a2e169c22b826b0a9644bc8ea536b8a2e169c2a65369866a12c29b3c443088e13429b2c5db22994d8e36e86d10cb94d863b787730cb94d7e16b807701cd4d762108613027606ca9adc5fb0bfe343a9acc64d0c821dda9abc5dd03a24d4a468c4e70fda23429aac421026e06ba135c6b708ce125a133c26b077a099a9a9c3ed03254d460e881c715994bc639f92f0a69f144c2c98538a57b17dc95e534b87ca0b2c9a5534d8bee10043e051f98bee47e2258c68303f50b0e2de84b10a6d0afe16183d5057d) (ReplayFast.packedGroup 6 0x36400293391c2d353e97d80d91c2d353606c8e0a8ef705ec23c8d4d02f600fc01e804107b64f742e385d108fa153406c8e0b1b22385c6a7852b02061dec70d8e1d0f8e305a187c671061d353e7058d91000a380c9668e169a9b05ec23c80d91bcd08160ee803f004905ee0bd8dfd01aa36f20bdc07307b64f740c1818902f6353c6c58027005a00ac6cc8d4d014211bc14282049b17353c0bd8d8b1b2e366c6d38d97088a4f449c580411b51366e0bd8d4f1b16365c2228d9b27a201046da4d9b82f6353c6c58d97030e06246da91b108de001470d8df71bce199c6cd4db5a2ea36a66f980cb1af5365e9ee8d99001248726c5cd4f02f64f746c5800900d232046da4d8b9b16353c0bd8d971b4f369c6e791751b51373e9ee8da187ba0f5c6d04da7a7ba0f741eb8df71b434e8c4a94d979b1619946a7817b07b6365c6ef8df7009e368401e8d8f069211dc6fc4da199024f726cbd175019635dc6cb8d9b809e029a6c5cd4f02f6111403793d1007a366c0658d8b2719366e03791751af203246d54d8b9b4e11149e8803f00de19941ed80cb1b2e3684344871f11f223ec7cd91a7070614ac6c5807922ea366a6d3c44527a200fc01e806f271635c46d38db59bee36a60658d7e9b4f0f6c9ee8183099611dc04f82571b4e012c06583491bf1369e6ba93311b0135c66c780cb1ae1369612b809e9b4345d46cb92c11af1366e025939f1afd365e2e985cd0b8e17449d64d8ba70e03fc0f54d4f9a9e002406c8d73819a463a6a7cd4f243a4f740c1818901b202646cb917b1b35353e0bd93dd03060624013802d005600a46a6867d099a11740508471050a37546d48d8a9a9b2be46e7417b80e64f746a6817b1a9e009c016802b005235cc2778da50306062405082851b9e362c33e845d0a86127a6b9c07307b64f740c181891b32028414282051b9e362c33e845d090615246d08dd49a9f01cc1ed93dd030606246b980d90136320404c8da704ae0a1444c8d4f0409369e25791e31b3135ce9ee83db001200f46d38dd1095e35cc8be91e301b236626d3c03f007a00241ed82571ae6469c44680d51b4d35ce6eb8187030a1fdc44e8079019603546da868d08ca15548ba813f1ae2052c6b94dd783120614028804f00964e226e8c183013d05ee0bd8df49b3712bc26691e31be5365e1ed93dd04ae0a144468dca82f701449ee81830312365c1ed93dd030606240bd809b013212bc2668257050a37cc8f18dcb1132353e3f4888c82f71a346a783db02f6060c020803f272637cc6e58d9b013e095c4468839107e47ac8d4920d08ca47bc251860309ea4cca6cdc0411be64e4c34683db27ba12bc26591ef1bee223c78791eb1e1213ec9064d4d80e64f746a68df51bfe01446e880271b3537460c18189013632046d2c4cd0935366e3468d4f07b64f740bd8183008200fc9c98df31b9604c46fb84cb013e095c4468839107e47ac8d4920d08ca138426f93329a9b4f742e985cd0b8e174406580d91b3635348d68e1b1abe32026cec88d23da48326a6c68d07b64f740c1871f1a9a366490e809f004e010401f82571b9e199c9674d4d8d1a01441ed817b030a00b4960866511f223dc8be91eb23de483423284af09c2137c90e93330012486c6a64d9b87b64f740c18e151c22132c64093d9013e009c01f8e0904ae374496091ab1119366626584cd1c15365e013802d005637cc6e584cd050a02826afc00922e90c7634c831c92a71afc352873f0e110f6e9ee83db0d2e254c57c8d5f1bfa08d46e54d5f847608b46eb49538d2e254c6ae8d6915f208bc6ac46978d2e2be601f8e0e8d2f19cc4a985cd0ba21a5c3508af91aba35641158d5f0c72355435d81030e9235ac3bd8d651ade1f1c6cb847d1ac6162c6cc4d979ade1e7c6b34af992a61a5c57c8dcb274e1a8431c86730d76040c3a4877b1bb237743e38d9708fa1e7c6ea4d979bba00146ec8d970ba617342e385d10b16418c6ccc56109b234ca57cc231045a37c408187990ef70f741eb877b210a49023ccce010c721a8433986bb0e921cf46ff87c70f3211f43cf8df88f3337fc7008d9b0b9a17446fa858b277615846994697a6fe377c6e5821b1ab90f6e9ee819f15f20f6c47187990d2e36646ce879f1bdd367610d879f1bb936666f4821b1ba91a5e3cc86970de2238c13e8de500121d2c1ee83d722ea4f4a3ccc74b0ce6225a34bc10311c60f6c339819f1bda37847108e2d044a09f470393750f3238aa2c0c67327510f6e3a586732752254c2c08d551ab6067c6b3874b0ce617341eb83db0ba2225c2c283851ade0d4c2ad8ce5020635ac67386f519ad16064a98d5b1b3a16046cc80431bc916060cf874b0ce6061c2e685d1030a225c34b91d7001204fc9e685809b3b254c6ad819f0e96367434bc9530ce6225c6b786971ace17342e884730206358c2c084851ad6016c2ab8d6524de136469988a51a621bdc1b0877f040d36764a98d53033e359c3a585c70ba215346b0852b12a6359c33985cd0ba2225c6b786bb02061a7c6b58d630b02155c3e38d3e95f34f746d28af89b1b0a04265809e95f3067c4a98af91b3a01046c64da98a9236863d58dda9b3b368c2e685d1093a01bc35692df24824e5257cc9531b4a367457c8e049b3b357c6ce8d68833f36940cf4d9f9b4235a46ad82271abd067e0cf89531b32))))) (q (q (q (ReplayFast.packedGroup 6 0xc49634d6b81e647ea0c0c041253d03b60c080ec9acf0fb44c446f380ce1bca6b2c033256115f602d857c9ac71a0c9ba4531806214c247fc5f111fd358601f92ba9abf088c7884d5d807a4a5237fc41d12390a3e27187190d220a3c35e86fe86b719fc1ad48e1864a2382407c681101d356e22293d09ab3011c95244c787ea4c9a260c4c70982480c3e14d55a60a098a6a9c5e31046064a6a8d36d0139353e2f3850b0c5135361f282db085132062f093529313178c0c9491ba3a6069248bc1a706a20392480c607023e06922dfc4a30bbe16fa478c2bd0582020476748d18aae3b8a296c6ed23910d6e01f828503f50d661ad83c106b10856356918b0c2608540d943118c06144c4688564820b14b4188810491c303c448d489b809e3f82334d17d234e19a2407c045101d1dee019867110f11cf639e877b047608a478b477b9e4e088478e473d9c6a38dc1118e3e8d173c0478b821b1c6d08160c38189040915ce2b9878c8cc71afc35287048ba3016c098428da2fa478a0bdce7d0405015e0bd828d00ae35946ae85d101a6354202bc5d100ae05ec1468d6707b64f741ee818307ae132c34582bb0cc6358c22293d108de009c01e803f1ac2354c6ac809f0a56095c95a4663851a1cf42e883d70d164dc4331805708be1dec0c38189272e009239ed3dd0ba20f741eb868b05821cfc0bd828d0996015c6b383db15f212149648d591ac2095c01992b50a523f8c6b6468b8cc61a2c8df868b03be198c0bd828d0ba2354402b8d671aba0f6c6b4873d1ad60a3c38f86891136358c22293d108de00f46b090791aa5226e0c3818908be138c4cb80250ef7010424e473d8d164f7435393a48d17198c0bd828d0ba2354402b8d671aba0f6c9ee8d5b0516014c3458d630afa212445188f124de35ac6b7873f25411a2e6ad8d5d08de36846b08d6b226e11e46b4466391364f722e8d3dd22ea0024640817b051a45d40348d6300ae359c0328d5500ce356c34c85cd0ba2160c0248d5d07b635947ed890111c235ac4528d6f06c21a8c4488343234a1e9c6b6428d8cc6061490d803527ba353490e84cd0ef606240c1809904ae12bc64083db1aea0a346b94663806a015c9ee85cd0ba2018c030805d00be160c640921d1a9a133405881890306026412b921d095e4f746a683db0ef6353c146c6710519160633880331311015e02b847f0b01015e2c0844502f60f6c9ee81831aba11dc23e84711aca35a46b087370cca015c9e88027007a00fc6a98d59131235b433d866311f24b0435a8d6b0d161afc903875f1add198e8be91a723c635c42578da480af11c46b0847d1ad2357423b8d650e6e356c34790471e12354447b80690e1a198c352938523160a242ba820300ae3552331c069275516062c083db0e7a198c2458491006a245c6fe8e131c32357c8ba80d31b05357e030805d1bd6249c6c14917922e35349ee491787b64f741ee81830b9a0f5c2e881890132026c12b84af0db61dec48b804900c2017402f8d770576387c2c580b10cce0a346a7ce091c16378c4938d7a922f060c0c4809b095e026412b89170cca0a348ba8d72922f45d46ba484380b6245a146c03305191dee6e58df300661dea331c73d0b0205ec1ed8183030a35746b18d691086359439b86631aad210e346817b1aba120c4218d60931314c418892ca908719949ee84cb07b6060c640809f007e095c6ac8d71234e23e4421473d8b0205ec9ee873d131235746b18d691ab6016c6a793d90e7e358489b8d6a9a9f05ec4c485811ad24f7424d867d008213349d0845c931326249ee473da7ba1cf44c4c0351a9d1cf6388858102f60f6c9ee81831ac635a4346873d27b2132c6a78d61013e00fc78482571ab223e48d38d708e7b35a46b1868d03be0f6c9ee81870306062424d8d65088619f402084cd004a1174050804900ce150c12b82851aa2354c6ac84db005e36722c0c17b07b64f741e885c7092a123c6ae8d631aca160439e86b71ad6357c26c81df131230443e392151add16060bd84951aba123c1ed85811af2357a6bec69900b61c3490882029af31a6c97993dc8b0316049ee4d7787b635e49ee8183031202641428d769af3174c2e685c70ba237b470d8e15124e46b26bbcd731aea35c441c870d25224ef40698d769aeb382c0698d7a9ae700140698d749ae300cc33881e89abf358c6b28d6b1fb6356a6a7c18303120264373809a9a9b060c0c4828501311e66033921a82f74f740bd81830312026c37680988ef70f6c9ee81830312026c04c84af04ae0a146e58671051b47bc8bd81e882f70a343bd8df5001205ec23c8d731bed1dee004803d051a363c01f8dcb008237cc01393dd02f60f6c028830f1be21dec0818ddf1bfe4eac4788d788ef749043cc428d801205ec1ee83d7051a1a843bd8d5f05820842187c30f02c649f441f477b82f60a3435092e527b90a3614693dd02f6040c00493ab019635da146c77b001205ec1ed93dd03fa013c6a68d7d1a9e4eac1468d710fea1c3494882030d3238526b8c03d004e01e40658d7102ca36026a7c7491a9d35f6020877b1a9a01cc24c4d4d8ef64f740bd83db091e040c6a64d4f8d36466248bc699122d35360fe80092756032c6be8d7f1fb636123bdc17b0ef611e423e803d008235346a780d91b21353e027803f004e0f6c6a787f722fa) (ReplayFast.packedGroup 6 0xa1a7f7c3711bc63d5e7fa8f0f9d9e2ff41d68a989bc7378c5fe82d118e93b966a08abf16760e642cf85e11baf05e430e818e86e3239c1b8477387ee375c14385c7065a1f121b8c77306e23b9417593989dcb0fdc21a83d5255e308437293968ee70dc41d7900508560bac3b98f0f21ba4cac10693a900d63b940d78f5704fa37fc0558e3717721acc37b90369eaf0dc4802842b075e3c3c995820d00d606bc175877327520fdc3df832d25493c3e1b8900505d60ebc77293a103fe1c2c1fb8d731fe20a048ef87bf1fde0cbc38a8f571e1e2afa9c2c3f70a5a47e43df832d244909d61fb831b04e94cfe73b821d1d1140168029184a3db03f49a7500586e20ebc1fb83d5083a477c2968773255e1b941ca8de9200a437499593a920063bb47ff871b1c6d40161ca8ff71fce47b49c29005267e47a29c2c39520063f9c12b83071fee40147e991e9043600cc44b86bb0d3e399c803929709261f1c9c2805d192a3ccc6a55005865a0cac80285331eb14abe1fb92af0f7d0dc63f08370a6f3193c32a8704a67f0fdc8f9810303e20a1a98bc39917dd0dc61b88c21086e3f36175939686e34c5c1b84f0f967603f46a04ef9872e0eb45454ee5992a1f2c6494371886e0fdc21991df05d60f4c20c8ee506e24cfc995820d1bc24de4035926704fa4cec2e185c10b1637cc7e68f0f1df14e8e03b8ea88ee70fdc3b986eb0f7d4e8667587cb19d14de63509378a73f0f4c219539998424e5e3e58c1ea64f1a74993878a872b0b441708c9283df01dc08e83951f0a07bc7345395846e08ec110909ea7134e24418434d97fa07f463a84211992083c99f932b041a3784350806b069a02bc67f53938f06048473053918a26246a9c6c77d19c50bfe4c582fea7170bec1bd5389903605da13ac27507bd4e1e0d9806522894e167f38fd31fee3fe44258671113a469c0f6537f9fce3bb41499002a6f31aec1fb81f10cea0ce2831c807103938be03b83951cd10d367179063069a3bf2772cee518d62e045459195815601dc1d68eef1cd201749bc807a9dcb0e5c7728fe903fe29c403b811d1cd23e1402f919503dd4de600580bc9dcb3b945b55375a4ee4a129b8d371046208947e853719cca0864731536f91924d3a993c6450d754b2637c8d369dcb07fc9934e2f9c5e3b7411e8ee483df0fdc02f807b03de4b2283cca9920f23322842c39721094d960068142a673082c15e533385820aec353933180c24bfa17fcd970e021c0c17f5327872e3fa298bc41d07ee10ca987c01301354c1601b833ca5fb01dc60652e58846452a6cbc6e11b2d453e2c9914ea59f04741ab52cb8c1a4762964c037066d4b1e7678fcca58b215c41952bb8dee4c3a95acb5b1bee30a2958c24907f61b9417387c5255f0cb414352a59be637fa950c82303194a7e96d8df6a40f481c59d52958d461e4a93ec4fb24ad49be27a8d34a4af376c2ddc0ad22810d3e89f80ab069e16ec0d35241a5b6262290ad155023136861f38d271b42354a908c50f1a2e402a903c3e719d234942028d52a40731746408d40a3f71acc7ff51ed991607fc66f51d78fb2352a8e9c4fb01c546c637191c8a35b2f540558b4ea35710246ed51a5849e0f7a8c7c883227e376c69b517b9b561bf21a7c17f227e216c1a7834a9bef18346fb4e379c6e324a8bacad301562bea8a0d15b106544de3f78858a14b104c0d342fd830e0bf48a54e2d817638b2842cf212656421a83cc3952051418e777932b1fd140a60ff8fe89fc74d2c7f0c857104d3f6e28486e70ea13f360618df31ddd3c4e91e800924753c4603582109e1f16b43da8ef69dc7041c08580249c570b9c6cb8e2a9bbf0eac1c98a8a8bdb17b46ef4ecf87520eac5264e7d827206ca71bc0ab176d34be32090a4879f0f641e783dd1a5d38b605c8024940b0ce419d804303ed28065008a050cb9369e69a8da7176d38ae12483f722e20b0414381df0102019c9eb81ef24e2452c32782fd00490bfe1fb914b22c60bfc32e4e2191fe341270fc84708264c3a1a7c295069e068270ecaf9067d386e16f82db178d385e15e8e030581385612782c49c2340a4002821d1fd5383e7758ee9043a3be2697d1631a5e0f7a705c409080a2e02704c2d305b630a2703c03f25a137f62038dfc9c0b019c9204e0380ce4bfa700c19b007a48ea6ffcee91df208d410e8e311bc23baa6fec40518d537e617f83de9bef02ac0d347a39df23bf43d18ef68f1f1914320878e9baf0fdc6eb4df39be632140568b6a9beb301c4c48ae09be702ac0578ba29be306cc8a28065018137be03d849a9bdb45042144deb87ee0c6c98b4de9808211726f3c01b0285378e16f82d317a93786030820c9bbf115c2684ddd810e09526edc0ad0c16069a6ecc2e305b631726ebc2871bab0c6c1ef4dd185be0b8c60f4dcf89ea45326dac5190a95204e12688129b5310240d34da7815a069a6d2c42107bd36862038405192a1bf46754d9d807e4aba47fc3f911fd173e2e784d09b370bec7894d9987f2066a6cbc3f705ce07c46c8c249050d363e38087030cb9129620984a4898317cc2604105805e04126c5c68f278d0b0e2d982c29b0b013c9c84d838bb2495a6c0c033258935fe34692fc842b01bc10a4d7b80a248326bcc4f126c935de0e6936e9aeb181c9bc4d7387fe3f3248ac3eb122935be01992b49adb)) (q (ReplayFast.packedGroup 6 0x182c05684fb1bc14fae40d8830826f04dc89253e985ae2ff20f0c1e103be0af277ccef917de0e6452650fba1f60d5219dc337067607da9f3c05d24354f96157924aa7bf02b427d914127a54f7609b813300490d3e1a7806b05754f4e2078dda8c3b18745e382dd183d187616b82e118b90d3e16082bb0d4e4bfa14cc1ed05320d3c1d782ed0c394e167378e65043a398a98bc00901813b3e9c2922e8c3b07b414c8fef1b5a027c6d683fb0be646c4126c7c11bae09321a7d31705320fec0f68fef070e477c6d6861d013e4c3c8d882ef086a399c20e834f1d9d4c5e1db8298a61f4a5c01a801301313b3e9f28a5e9a77167c69d4c8b8d921efa30ecafb185229c45ea8c8b00ee03f4640861d1d9d4b1e59e8ac101fa350a95ac51d0ba948f63e78c429c1320c46d2c81b02e525de19d928b066d0cee19b868306750a660f68977053247e43648da51a26325462f840715820eac6a6888510a64d2a6d2c7cf12ee36943e58d109bff10841be4da592ee31d40f68c43048a0a6462883f9236233d467f87f9882a02bc37d860909ea128c3fc4c5585f63692628ce0927ba31d24bdc245200125de14c83f9248625dc96381ed27be25dc14c83f924864f4c4bd80ab08324e8408e83991dde3e14032923c92f72b043e58abe92ef0a641fc924327be4d343b791f923be060c0f691b118a210cc16691f9083231544bb8bb9146e25ec5c0877f26c60e6478992b521823c848b58dfea56b1d2c5a7926b15f2499a6ffd0bf21820a4c355908698ab106484091f90d924d340558c55086e1d2c95e93691e2637fc98b8eee98ab02ac12282cd158237dc417883310a6201c42f8267261e0372628d0810cf62d6c62f8a5f18aa4ad42cf88331062217c40d93e70832157c2188243058e480462853e794be30dc08e839902ee4f9603b8bc6a7bf0a648ef83f924862dac5388c951916167c9f28431058e29c45b5841727be2f529f2c41918d6047496583991062206c0b993e381f24af29c8c6070b264e4295dc0ab257637da9f0c835079145263049148924b24943e453df80ee2dac6428df31bb64f161a880dc90b7216c9e253d98be64f629eec2d3059a310a9ecc6e30f890a660f683fb05321f042f9809ea7a70bbc21853d19fc209a29e6d00116554f1e6fb883310be4f169008b2a827b019409e53bd875a01dc0bc53bb96361f3c59e429985324ede8eb82ff9bae0bfa9d8c1ed013d475e1fd81ed23ad4eb63e78bb8a757310c3e78c5ea74f31d49d2c7cf19294e160049250a68333fc900c415015e4d0214cd20105314c462f09310a67f12cc6b2531181fa167c29e530f9582293420a821b0529480e1d681768277184c09d81b6a403107498850018df2387a14cd20120021dd41f781ed2102475c96392a50156091416683ed2406352c6a185e1190223f4410882710b6215c14c871704d1480e6fb882f10121f2c901434fa1020d3c963cbb9255f1f2c5db434f869e4a9659e87cb16750d3e12282cd07da0d3c4108c8124061f2c6a1434fa27e0d3c6fb8ceaa00348043ba9001191548466f991d31909400657d8c81104244fc5b58c95082e4002900c1ed240231743e58c5ea40f1e0428985910252159a900c1ed07de475e8d8809ea38f471c03c51a985aa0b3462e51959fc2098a842c1ff210945ee1199090a103104c20a8bb8a0f33a2c73a82331d254016122885704c540066f993c89fdf3fbc16682d1178d3fbe5ea82d718513b3e5388c8b1c5f167c0bc4dd78f9e475a48dc4f5015e038a1b8c7810a2607be303891a83db07bc0f68dd705020dc26ebc3f7257a0cbc715437187ee0dc43df4dd18c3a05e21b8c3f70a5a0dc26d0c5e120090dc61b881ef03da1dd46e882c7070e0fdc3e185c71b4137461c38bfd15322c6c68280770b3e178407e8dd683db07b40f783711ba21b2402b92009ba307b412481ef06e21dcc20f83b683db07bc0f68dada57a0cbc9a641ed83de0dc46f181ed0dda36b46d583871b4136b65fe8a9900ee399c41fd297006a4c3a126ca991b5a2c6a0f6c3f70f7e0dc46f181ef20020fdc12b8307065e0cb47ac82871fa600bc0f0824d0cda07b441c883f23d646a49c28775002200d402093611cce3fdc34392931ffa16b42aa8467273a3fe26d6c32f0eea3d6407e8d04869b0d3482c90811d490d3699f8229046a41020f7c3f70a5a07bc14081ef069a0dc47878dd11b5a1bf417382c71d9e452c71783f7257a0c947154ecfa3f23fba717d211240d38ae2fb82810f8937461a681ef05ce37426f0c40f122d0d360f7834d1c5606146f082fb25653786715837103de0bcc1638ddf1bc238bc5fe4de186e207bc1798ddf1c560b1c6f08e2f830a1b941fb852d23f236826f0cc751c5e33246f090289bbf377c77c8bfc869b07bc6b9837103de38ac1a68ecf058e3fba81bc5e107ce401607e8190869b10845fe8c75069a41e27f7c3d707ee14b46d0c7cf1b422cf2715c371258e2ff454c8c75232a2e3a6e8c37105ff401468841ef86e23fbc0f7903705fe1bf48bd8dad1aae08dc7678bfc85ff3fbc0f7903706e238bc6ef8ff51b5a39a46e882df01b21b9417f900b0a1238aa717cbfd153238bc664503784924a5c02e8061057507be7f7837107a6108c20f81ef1bbe3fd416f93be83df0dc45fe8a99199207bc5c750058f96344a7f8c3d90646) (q (ReplayFast.packedGroup 6 0x355413283c7062a322c4324d5590a2322e89f8da6909b500473147ef87e6060c30e82ef19164efc17b8e3707be3c043618ddc84833554133885510b221343f782410e664d7a6aac7270e5a09049d8935e99170bbc9df934081eb07b442d82ff0c3a1f2c1fa80f5167631741f583a303ce50746928989104e209442b88691aaa099c3b48c8aa83b03d462e81e716760fd42f991c90f821b243b4826710aa21a499180fb157d4fe6378873aa7c349947ea52cf87c60c5a965c3e307ca30ba43ad2cb106221d43bf92cea79b103c20b8ceaa78f09141f487fea77f0fcc91b52cf85f20e3496753ab8df613aa2b8c64d0ae144066608bb719d22afc9fc82f9082e1dfc08e9100a74f44dc134539990ce0c5a9c6c00b0036045a9a0c7b903da31746498e3719822edc1f4824521024f240bf93e0a5934af49b68116a48349046ed52af87fe0f7a8bcd131123537661f58dd923ad21b600e8017017916d600d801501810d5e1c6835686970fac0be886510da0d2c41485b512293d5e8bc89149beb0fac07d8f57122903d66108df501ea1f3c5fe40f583da03d412482e5255d4aee1ff86ed064a0d02957c3ff272e4a9637283250f7d4a7e181837ca47b1dfc9c651ad8036003404d4fcd8036026a189c38d062537d607a81ed1f9a2b845f191ad18422d3c1f593c9105e20246fa8fef87fe14b27e6cfcd277d2cce07f8b329f9b10747e68fef01e93f366108fcd01e913ae25184f509d537660808dd8a423045407e8f5aa35310747f7c3f1086937ce37187bc9b4b10142058cea81eb03d49df4c4b815a35d2438c5e31b9d03d69cc941901e921be8bc818c90b71f2c660426384160b1207ac85b01ea2bbc5ad8c5f1852104c0f68c2f07d637dc41788091312312c2f987cb10de4cec91e40f590b607b407a826318ea2dac6328409190a376c89f887084c703d4628885b04c62b4c6d28b3c90e3220c4384da5882609149e3426390b603d4628826290e30e7c6a6426383da21c41318ca3178f1f3c66142639fde09149a082631a2620bc6fb48719fde07b45b99341171d03d657083f501ea46c442d8bd507da07b4840887116e632a4661929f131121c612282cd2102098c4178b4f1bee308207ac85b178e03d44384bc785ba46a464940f590b607b407a8b73198231941228cc308264aea07ac0f51926216c1f683f5178e0f0c6d2826910b21fbc9084bc796d649f464240f590b637cc8408bc701ea4b246a54bc7848a216c8408263105e37dc957485b978e4eac5e38c51254a2bec58d8b3d03da2c141cf8407048a353442d8882a54b2f1c9d38bc703da4a9466181ed0f9e328a07ac24504c603d2952cbc718a23fbc9529341848a098c44283ed26814a965e38c51048a3fbc131885d25494d061cf842884c7202413185b526a54a969a08d128277108409d4fef880e10546894bc79fde2f1a8bac75f26b21e2a7f7c41d230a0fd47f791b1058e2f546108c07048a1fe46064fefa54a07b45f18bd51fde308412287b9082a098c42e941c9b4b1b2436591c918f90c2e1fa843284c70fb40be880910a61ffc0c6830b04c521c65698afb22ea09149e68b3a86ab103c438913f06aa06840fe80a505751f966d28824879300f43f2425984b20f22a0ed20118190a6e33f829aa7db082415d53b78cf207e29d8c84d10094bf611a90ba853700e40fc429785360f0c14b52c790ce0c52701c6a11c05475e1f585e1020206428e2c037022141b6023906c9eaf209443483129bc30ba49094dd9a2f20c5a6a0c00d002a01ea192c287053300fc96e424d803a003c04d41ed849a36b40f683fb049a0a641928d4127da3c3c7fa941d05e9350620f8ef8849b0c940f691d71a820ebc6ec82f5276217cc1fd824c9a8307b48eb861d238a3d5a19bc03f007a0cda192cd4105fe0c9414c8de108463be61fd8dad0865350614c9419064a377c1fd81ed1b5a50749f68ff4864b0c949db4977a34a027a192c1ed064a4c3c14c9419013e17cc1fd93a123be47243e08d4109960cbc9638f5d1c8e13ec97e432585320fec6f084231df250640f6809f0be6061498789771cd24fc497e84fb2016132ca0287c5064a4b1c7ad5423a8424e3467554218efe1e046a3541fa5b6359aa0dc0cd1ccd4fe655f92cb1a9537866f083fb03da4fb46ef941b076e4fe47fa941da6da47e48d8874d24d648ec8058e69019a3bbaa0dcde103da4fb41fd809f076e46c49fc540f88364afa6f0d1c51b5a07b41fd809f0be61f040f6829928321dd4a07861d1bc1506620d941785d246128d2c3fb236125de8d28976a6cb3b949b2809ca82b1f3c505541387ca09a2a08cea10e663a926f0d3a10f963782963c7cb258d503e6a08ce8a81b486c034805d0935502e0048112a7ab477419d4977a7aa25da937c717217d1e6616087990579345e68b926f1a493b960098009013937865dc8ac1184234dc03b8de09a832cec9f88d411dca03f455f5409803e004404c54078c1a105c0d2540587f61dd42f787c4a793105c9e4540387de4bdaa00c423252e02ec02f81aea7ff0cec01c83369eaf0bd47ab53fd87de4fee1d78432a7f3377c17a8ff4a38b0a641f791c4a7ef193c3518e1500494bf697e8aaaa7eb101421453f3900e4d7a9f8cabf00ee307a9f7c6790cea0cf26eccdd918860b7468853ed9c364fa69f48c429bc3) (ReplayFast.packedGroup 6 0x51a6114804f02f5519e156870aa8cb015426d8f66a5c3144c970934ea8c722cc503546180a200a40b18078a8bf350408b52e983aa1892389c04325d11b3e35e87130d9d51761b082068f2300b494146cd8f221b3219ac33506b5516e3558788a8b319949764dd39ba6482aa2bc03f04f648eaa2ac68f009e23dc47d870d23d60e0c44884650242114a4d9c9b30efa26b21cdd3510735514e3208788a8a30fd43e0544f84be07a2145c05304460a2c0bd544d896619ac906800123dd512e33c827d03e905ee347817aa8934e1411a82291fa1511e3068415108e1bec41a8924a88b03f43f28da0a8870fc41758434a883073c4c4497b816e25eaa1fc611083a06caa1ec11d23b20e34704543b805a19ac43c483b84be08b441d4299865a0a62a1cc27b1ab150de13d8e06a4171a6490554359d6250ce0aa8e589fab3f547f4821b1cd150c60f383a1209d50be3078f94a85b08dc118905aa8170054a05542b831e22dc31254298bce4aa4314542787ea1efa946c5d90bf64d3c946862486ab10741aa52db922a4b6c480542587ea46c2a0ec0b71c49400605b9000a837019c8df41a9882e06a22b4c77d0ad138ae1ff8e2aa40f181c90353f98bc6063a9c7c02b271d411e1119046a72b07049ca4d4b881e352a9f9c3f324854cde33a93a89aef0fac6bb407f80b601fa03ac22900e94c562f493149fbb01947ee522b80664cda478c1e111e144b61f4912c8abb105c2ae50ab823648aa6a9c3ed1aa5423e117821721553a46748908e9b4f16846d353f18036044a9ecc239046e08ac74053c587960dfa9d8cea1043642329d5c5ff0c0217ec5da53a181ae034472153979d8a03247a15395881224029a0c06b2489429605590a49faf004c00480989e8b13347a24e7d9cfa3f5c71880d91de91b1e11a821b2155094e12986c6a62f0fec3e25307842e08b474752138bee1f12840c3ef24253ffe04383de9fcf399c7ff82291fcd31560c28c549bef3b8c0cd4ddda10237da612cddd05be3092944c5f71c01463e750822521190ce633a8679067144a619793d8a2031dfc5854ba98b2a166c5d44ff187ee3fc2848c3fb26c21f12847d057211e086c7515081a72a420411182391d1542069ca8e93043e3aca83cc11306753a4683c8e91042e39fa83cc22d04424122814c67f25f13f5e73e80cb01a639aa063c00b018d3d1633e8de8956316845584f31905a069273eceed28363fea558c5950b362ac26eac3271ba9290e5218393148938de71b8f311cfa087411a90789e6338dc11e822720f139f673c8229208538de71b8e7d043208c483c4e7da13e086c7594e37a0ce412c1128e809bef37dc8439091047a3a226fbcdf71d4a089c74d4df78452089485d4de780ca019c9c54c2585b62d025decbbd184a0b441668bc0984b309416b8bcc9bbb2d1c16b8b549baf088c2be4da78b2a29725dec2db05a60b7c5de4d558026379a6a5c607025206a269ac6590c8e1dda692d34d225247e268bc387086534462f791d50f81324e3b58dd89917166408f8e091201317608f9388861f00b4187483b80f220ec0f44c1f9e621ecc7a24bb980ca04fa5dbc01b001a02721b9cabf02790c161b983049677002c98b4b33807201ea55fc01b002a02f23a3c747260e1ef242dd0570f5e4162182c0f30eca0c1230ed3f3104d03d655f80f50c3a216c56081d3037e344c4268bb890b7187462f8abf01ea352c16e8ac1257a03e48fc86c9269a1da420081d3037e344c5dc9243070e36b4610885b19852afe30e80f5167a07245604a078c1202bc9d5490f8bde1f0a435c3eb10d5235e0f38bfc90d7178446b461d8c3a0bfa42dc1e710b5219617793be8c3b1f2c07a83f5246a2afc20e81c9086610d459d83871b5a0b1c9a691f91ae64af466087690d92317407c861d10b70fa4944480b9fae20e21cdc39b039e0714569439b963606ec5c743558c2639f207ac1ed01ea330c6108d4b05c221ac5dc83551a260f8c204839b231e10a21aac0f510d6352c432885b1fde349c28091f90d920fcc0c18bb918420b845038a0b03da330c560807707422ccc12482e508360f7c17b809301ce2004405890f06aa33ac18088f10d664fe21aac11d06a92cce6108ac100ee14045dc82e1192a4204055891701ca16e42d78803115212ea0b8c17127d60682435c2ff10b62134432c85b01ea352c61082e103da330c59e83eb1fde349c2808989104e201c07380771581216e07a8d4b1842317c0f68cc3158209060f382e100ee0e8412040f583da03d442d484d9ae64efa07acdd70f9603d23f7c21d1d8114b60558916872b10546fb435d81f62cca07ac0f5183e34443f78395109a03d41f8852d183e0e8c9df8bb70c1a105c0c180f507e207b49f89101083210c4432824907be0d7415d80a51a2e245a432cbb7082e324c71b93c51bed21366b980f487170e2c81447ef81ea0fc459d83eb0a5a34944c48821227e1fbc91b8bb7082e2edc07a8df711ce324a3f7cb3b07d603d41f8852d1a4a26244138807058e0b94649891b1a690e5647383948c3b307c0f38c5c862b4cf421940f583da03d442d87cb23f21b249a6876905fe4e5c30e8c5d07460fa40f387ef27420be418a886b10ae099a3f7cc5d03ce07b49a6874723f210643f78c5d03ce0fa41d186c903da1d1c3b4861d27e221345db84170c1a)))) (q (q (ReplayFast.packedGroup 6 0x3fcc81e82931df9263679590970526437a4c0c41d2885243e20c94428143028417580111faa1b94a129427121e0fc4912832d086d24ae1f68da092230ebc2a747938f26416c83482371d051e4e3c98eb5045a42f23c9d42d04563a9a32cc417120119566b583de888b2444222822b045e085c84f4445a7c608648bd4315862a10da1ebc7d707ad028622280a1284a008c1eb81fa8c8f191c4c0902d0c9f138c77a4647a692260426c84db1df511160118f708887507c9e440bd84560012050c6550c8e02f43778011003e47e405043d78f9a284205ecfd50022007c05040238bd202f432786470022007c01186bb284a38a405040238032008c2228011088637ba011c4c70d924ddc1fa8933017a051c9a486470cb2189c8aa83d707b6015c219874d091e18ec0118dbf1b7a1c6c4c64023828e008c00c85a9092204fc3c991e5125526069a48445203a3bcc496c4dd20451e4e0e481bb125902f61f9819b1faa4d9c0a386470cb224cc4df93770c1e18ec9818419017a28444f3899d135a26044fd93b9136102f60a389bf0c4e006400f8933017a4d243c9899713423ccc4f54793937e183c49980190c8e051c32c93770c764c0c20c8627003e02f432786590f264d244d9911d1e9a034481e5367828e191c32c841b260618ec9bb49978dee1bd44cb5307800a4c1c9d85349a69207ec9b39379003e38a42009409a36235429b3d34903f64dc49bc850b26ce1b9ca044e93845a085c1178e92a5eb4bd48a75043a086413c1108e78a7c7421c10e90baa6e3004400f809a8587144c07e82c310f937b66f69394a6934d244e749378b3a24da4e7c7db0f9a273a9a4c6550c9e1c3ca0c937893ff4d342a292bc936726cc3bf878113fd4876a2e88a4a3eb03f49fc514d8826069e8a081a69eeb0b948fa4f718fae07ea7b5c1631ea522de2ee88b69c7b0bec19d4dd19b4203f46e84d358ed2269a487c3ff134e1b944878d349c4f0ffc3e148b7839a22da70fc5dd03a223f2505c21b0009270e37191f8916f189445b8d76905b20b4312495d81f605ca296c4130a5907eea0a89c303f625747ea80f4940317843b5915093e310048fc898ba362262a4d3c3ff0dca1efa4cdc3ff1c4d111e2f9844693171b946a84943a3ae232429c4533848a02dc70f444989e645320fdc6590c8e193c32a81fb14021f2c50541fb8a66062c0118011022207ec90e89430a66269c71e864f0c8e0064008898b03f20844224899b1eea3dc410b8f6a9337191c32c8777132717bc2a8c6e5267507ee90e89430a66062c0fd4449888611243b4876b0aa227c20fdc647002207ec4c9899b134e38f4011898b03ce0b240888f64a43b062c07a82eb2811250e505841b282e250a6c8c6e51b21250e32a864f0c8e19643e58a008a670c1c29981c912853f56008801f284a027478fc6e523f138f671e93e312b938f64a180fb039214ca2a8c5ef0aa1149629284b4939317bc2a649bf830617dc8aa496f85f60ebc4b4c41906f5258627588b3104124fe9b88fd4926f073407e942a897f07443124447888e110c9a44147a8fe18c4499893f092612fc0a349338bd2111c2249482828f051c4f38019003e02fc4c080ad0bd224fc32a864f0c5a1c14508860f290e3bec4e487c726ee41dc77e41478c62141c2f4801f0c5a18444c08961038a10046a889c91ae6051a25fc6310a0e17a4008801f097e18b4308809d01360ffc6b98147126606fc0e9896e926724b40e28936828f17a431686110c1e008c00c84350832051c49944bf8c62141c32a864f097e1c142f4893f003200442238449003e487404e809b0baa35cc8fc934d0c1e184413b9077017e38f44b490030f8e401a4b4c01f003202fc17182d5137e265c4b486f5015a3bea4dfc445004600643cc88e7083e26fc0a3946c897f18c428385e90caa193c00c8011088e112400f921d013a3c7c2ea82e305aa1c1430889cf134202fc25f4f1f8bd224fc2228011088e112400f921d013a026c2ea8d73269a183c7fc8ffd13fe41dc2ab90069e373c7c27184d91e353c7e85684db1e3d157625184f50ab9520e0c29482a90f1f3c5084987939e111c2248d87038a17543088986a8ff143431850c58c22277e2f4862c935b2604055899c92eb141c3184961930206ec4b0493f888a0064008844300f61272499c019003e50fca4380bf0f1a24cc49f89ad12ea277ca3f81bf015a3b5a4b5d46d1f1924cea439489126625ac4d9811f218952263c090c5024204a449650c59f623e4c0678ee686c70d8c8625487888a11242c1c60f0b0544ae20e912aa3eb106c8fa544f8c2217ac316466d8cda513aa42c25f1ae1520e30885d4a90317040cd547f823a04844ba547d8be61f024dcc9e713d61f4c4dc547b88464512a3cc6f520594d9e2f39366a8ef03f47af54758a4a21f2a39c0ad27913ebe41288c50a6d14ce0f689a688ab14cc22a483b8cda20ea1b1d0d30ac23eba059c36301652f7e320864b0ddd2b7e07f80fb15bd2b6e5ef8adb01fa2902792c04d1e49450e38691eb22864a8aa38c6670d693c960158157046201e277bc3f325ed38f67928e3d1cda032c77b4e3d81aa033c71e4f259e4a3a8c0648ffca8df06f40e58a28a8db51b47c4855b204951b62ac85571f2546268c4933ea8a300cc43c53778bd251426adc0471ab64ddaa35c5551fb9) (ReplayFast.packedGroup 6 0x103c43a4829882a4522252c1c70949196e20c91848c2f1f5c32d424d8fae09340e38617284a196e3e68c228c2f185c30c85dd0bb2196c41487db15b920a620091f92362132c60a89ff204d196e7f786170bba176438887dd0cb60bd45fc8add13fe3ff232dc2e305ba2b7404b8bc0849b176c3e68c08803b410c10b822d1d15005e00e80170cb609344a288290802262a4c1c38905f24b3a4bec3ff1b21196e007801d0cb6509404d8949a84a17dc2a88d508cb7005c32d80f4928b47e41264829905203d2436c2cd015e387a414c86d10522712436c7dd0fa2272a32dc7d70f9a2832328c3eb1311005e00e824d0802005c7149408802f4d8c12684012532005c32893668caf0cbc1d94651849a1004949841b1ae64a641774017849a4a4c20086510cb64a644be93bf1fd6106c3c58657002e283416a899e8caf195c32887070cb61e2c4368017802e1f2c94f894490db21b40ef8983133e25240df937e92fb0934200929926cd02fe20f8384802f005c00e80bf13c61f2c4be89af015a1dfc77e49e38f96278a9b3c9c50f96272a9b1c7cf0fb2283275ed32301564502746ce8d043a3af29b0c51312854d3e30881b2a69316a4318437182520dc26f9c5f31be5425e1658d529e57166484b48298faa283212cc82904b13b6e2fe92e89bfb1f6c6fe43539e2e3cac1a98edaa27b1bec05b913ca64718040e390a4a10f088c7404f31a0863a6c10d90868b3b16747984fed8e9a18c20b0c15f1c8905160a2816102d605b47254145828a3ac40af8e4c828b05140ae8f769ea73fb4991815102ba3d4a991cfed1c9a052472e529f837e25f27f6c16102d605547224dff82d205447db41e388264902010c1df002e00840f1813f1bfe050a7efd449270a3fb410d8fdea3a702b48e9529b8f060d5a18bc769062d425e303811f212d4a66007801d1c5246c404e424d801e007404c8fef049915762ef855c9b230b9c6c85293830610048b14feb83063faa062c2cd01894a1e300860d0c1634da93cc11f1dad49d672a922582b639b28ffc74d00093fae20c83f322c5282e5058feaa2ab107c162435785f20d5a84fc41f0492060c1fe83df0602023404980249efb13cc7be4ce9858237bc15d41e1858207847164cdb8026002404d4655883a18449c3943f0dfe06141fa84c7230a10cc2bf865486e316441b84c9d85f64492636c423123925864b089888b77376c27c85ba9873108c84f485590aa332c3e78cec90ab33a45c18ced10aa3be46d6841b151a10dc63682c71ae630e412291551066217c8ff4855a69a17dc1f9819b11c203e43b491f90d92060c64e8855086610d41ef92b3070e0b1c1218c3907d22fc413481e7250d215620d8c6d193a17dc1f9819b01f233b49a6876923f21b246748b8310aa30e47f78cd3151a455441987ed140e336a42ac3e9048a0b34134885510d24c8c5f851ffa402336a2aec17f0ab947ee1f985eb23f6066a674c9af257a47fc8fd8ce8a42f1dac29c51ff8f9a33b28fdd43f1ff21bfa8ead3d126ad407e9a7901f120145ee2cf83ab288945560df8394a13f184448e80110365425e0e084091c1338240d2509187f61f02834d41d108d250e2f081011285416e08f9390a03f231441848f38056086c02788f32545407611092909177141445d8f669ff3020401e80109fcf17a4308840103364db448e81b3010200427eac6a30f861afc08c4f9b87723fd27b8c02f0d6a3e6c47c80ff24f114ae338852b28a13d368178efd019a39ca799d3a1272d3cc60e6947680e3183c03844b18c023cc43124283807e0a0c19984b09dc701047a2845d0d021f122c4c6c1010a12b2008c0110b110d5600883549bef00446fb4eb580224242688c0111a2139be0088ee29ccb00449ee4e2d802238b21e7c011079d23c600888f09bdf00449cd46d580221b526c7c0111b1d04e600881389b7f00449b1426b802209aa6c3c01126e535ae0089360821b00440864c8f8022485a60cc01123a9046600881188cbb004432e40258022009256fc68f009e08c40158adf254630641cc80789833199c94c87f695bf013c33382310056211442491a7070607ac1d2807895b70a0491d47fb8e961fea520c043253528a68ff929294233b541bf820c93f703bc01b866893d700f491542938d424cc2029c29300a605ea4f3c68d28e1273e395866b0066097c9bd49bf937e273c64786f51921273e37d86f91a9126fe6998c830dee34c24dcc69d0f11063e07e818e866f004420f824905f61bf417e8189066e00946f393ec9367079c1334987930e3e14734814b1eb5261e8f38e4b029239624a7c94f148a0e7c520494f874a0eac5ee493395be2b6a0deca29148a06f450a48ab8b3a164c60c4647802219fc9cd420580220812223c00d24e907ee3e687db19f1051e3af929e80473f9c0118e6f04423fb2011c23b0446399200fc561203d006646288aa8023008c0fd80230022361c0a385e91266261c8aa894f0c4e00643e580232499006600f8e29088e3542008c14700460064008801f126626cc31380bf0c8e26e47148447013926ce2f489bf0c5e141c9b84647a692191a327d02d0c9e40724d8d13f272907ee4e781fa861f08c418743d78ac23fe2050c2e100ee0392011c02303f602841eb4911883224424d6c3af236d268617091fa933b106c1729170932f)) (q (ReplayFast.packedGroup 6 0x8dc80340a7805e11cc81c402b805e40e40158473204900ae017903900e600ac116821b200e3fcc29781e8805700bc81c8489206a014422f802b014e3fcc0988f9328da056403c87f70fea469c8f58f0b08c21a4481e81811dfa136c26b41818a5e0adc80392e70cda000a098c0a71fe600a4017903900e612147a681df1ff1029e017903909ae00ac0179039091240d49d98f93019a3bf40328180805f00a4053880f207e00bc24180e8814f1324017d02f005e3fcc0668efd00ce04c403ac0d9200d00be0398029005e3f9403a84830a8640d2017c0a7005e00a2053c029202a198456f90071fca09ec9b480a68cc340548558483063904c601480451b8a04c411e8235202a4c747f241318262243481e41318d0a409403986b10262127c09890350052150e264880f124d04c602880290a86120c81781310cc23d14001468588e2410a074c7ab206901d681780751e9900be3428712805300bc80a80290f6240e2023c68d139e4092017c02f200e011ca1c8fe4808f254c0238ff3005e401c2458e73005240e4333823501d2243481e8471090640948178051026103a64a980671dfa033407440478082011a074c483205d011e0238fe5005240e40748e7313ce1e9481f49e7805240e44a986810a821174264902f00ea1742074c48b12a5011e02380e9207e00a43d29038939f1a3c3448ff3207a01bc4864953a06a00a4147c7af207100be147848b005d06ae06081ab1ffd1eb681a8953206d00be0149039051e40d40178fe50f5a254e21c89268f5b1eb481c49278f5640fa147c28f1ce515be3d89014851f00a481c802f1fca0c740238483206a1eac3da903f01d24052017c28f1dfa00a481c8f63005e08bc4a980030ade23e48d3888d04ae0104266923a8adf01fc7f99039045e15bc81289e70e3e249a2b7c07f1fe640e4117856f0d5a0adc35f870e92a701fc7f99039045e00bc395866d234e23e4a388689124f3c5481e428f805240e41478fe50cce08bc0658e7308ea121c812902f28ca4a746bf456fa07a1a2438f9470851f1a140238029207237140658e73124e01846ad9271204a1a9c02a903d09c63d9c44f856f15f20a3c0014927819639cc01490391fe6357c42488a308ea4094a328487205d1eb681b90348ba3033477e4029805209862468e72805300a403981e9890a3d32014c02900ba019c7398ff304c23f940ec80d909ad00a60f485d11fca11cc812802903b350dc80340298ba23f942468e731b8a4cd47f982211ec6059401493b303b23e4c2aa8221009e01e47ee87f48ba3135c2e88ff30a5e401c2468fe68ba3060426bc485205d09862468e73043600ac03280691f2640949d981e9891240d20c0c07520721234739821b08e640940c08555241622941b0857d051248ba0c0c07f200e01d481c848d1ce6086c0158473204a122481a93b31f2606047b180ef009e37140f487f500f23ff46ae9245028610848b141e980ea40e42468e73043600ac2399025091240d49d98fdd1f25060603f900700ea40e42468e73043640d4027867725f61fd48f5884b09b2483c81e407580fe401c040818100061ca403a8e73043a1a3c33386b511ee4bbc493407580fe401c040818100061ca410e8667014a370c6e3802b1b1651a447c88f70512469c386888d03d6098412d80750ba2135c81240a78f5a40fa03fc1e92036029c739807f124f11d481241e983d2249c81741e983d23bf40538e7300fe409410b848120721a3c39b915e924f029c739807f08f640920f4c07f204a029c73980d308f640ba053c0a7124e40e2053d143203619c4027807f204a1a3c4e781e9014e03640018289207a254c817514380fe4094237831c924f01fc8128479063b036481741e9842e1a3c44d870d245501fe03f81e91ce6249c249902e83d30364817802b00fe085c242901b0ce20c7441c888f019607a46b28efd04ae12bc8a4431d8d32016c3869291040640f414487430e1501fe81c86670d32016c10b8dc31b8e484c739802b24561c3418e889b1dfa0a2404080c100ca3e4c8a1807f00f148ae0158667107223dc0f482dd0d69484e3338699042e4c048c1c70d25de357c77e4927842e249c77e91832072199c6bf92ef11ed460e10b89271dfa00d49778839111e48ac246901aa29348ec9b6809e912708f473946cd8f5a4052199c4b30d7a1c74344866509b20ccca2686cd11391b3e40a903e86671af48c14323a0ea40f480a82331fca00e49d780032156122c248901b205e12cc3d6903f102a4b7419983231ec64ffc01882572506224c36750ab8f6a40d2821c7af206940de3da9014a04f401c2978f4ca03b0c3c7fc8f629ffb05940ac8f631ff23e4a7f5c4951fcf03647394f778802484a70fc5ab0a1a18a2123c02d048d37de0068009028506f60de8df7158a51bc5a34df78372070456e4d919eee052c7584ce9883e0f641818ce88ad318142b4486d89f221b21b8c40f06e1063e2f0818e940304045004d55830a4b9222ac03108a91b3e33086ce92f70b3c4bd44a58c021292587c04f2039283601b928480e3169403849e3a5263f9a4e5c1cb206d26b620c89ac90ab0f9ca2041a98c1a06a21e7c3d5079d204e42a8b0e8b1313142c446db8db6204a03fc21700fd271635593f6935f0fd498a499f9aaa4d924c5c1fd215525161fc8df690eb) (q (ReplayFast.packedGroup 6 0x3b481f852925ae091c6b7888f1132056438687e30fd2080c951875d03d60a449e3887306ad03b60158ff3001e405405a91671fca40f401080030d7a00a480d866b0d26076c21d80ed0c9a1d6c35d87e30e9e223c99f902e81db0cbc3bb854726760ee205ac021000600a480d866b00563fcc03a804f1ec628a410d94371fc900860158ff30042086c57c8fe4804340f403a800f202a00ac7f9804f0052406c0108fe522ce3d8c51492fb0cde1fd481f870d065a2c3ca259006804300ac7f9903d00ea013c014901b00fe19c48038a291ec60084817874b050200f499284cb05de48ec20d8e150139008603a802b1fe6013c014901b0ce228a47b1807f200e1d2c349828100424f6c177407580563fcc014901b206a01d47f2807f0436401c247902f016a40f423e902509b2210c8c4828900061d2c9c040b5a06a00ac7f980751fca01fc803848f205e086c014901b0d36040c3a2920f0006190c99f847d111e35f48124075816a3e4c007901500563fcc0278029203600b48b38f63029650dc803822100f21fdc8be8074816b40d40158ff3016a03b47f28679286e401c587903d23e61d0c7f5902e81db00ac7f9847d204a003c80a8029203600b4338821b1122123c1a1902f076a03341838efd03d60204032880a816b40d423e902500563fcc014901b108a21248be88a3109602d47f28d6509ea123c81740b5908a45f400790150052406c8b38f6300eb14c414c903e801f00ac7f9804f0052406c0168dc31b8e08940078fe500ea2114424917d0706228c6c28079206a058c0ab8f631f2603bc23e812d204a40fc905884b0cde180c8f792ed0946177c29192f480eb00ac7f98225009e00a480d802d00ea223c44c91eb0ffa361403c903502ae02d47c9847d204a51ac9054075801e3f940158ff3044a013c014901b005a01d4812847d206a11e496b902f207e029c31a866b0406000c14492e7207a2c3c0ec40a78052406c8f78d6d09663d8c19a800280eb003c7f2802b1fe60894014901b005a371446f857d11223e4c144834300ea22943fe8d8528c240d47b1804301de04b481f866f25da148408b83210662029c05ac073091e3d32053c06503560dca03ac02b1fe6089444883450afa0a2446f800f1fca482c425807500064b9c81e8b0f0df61be4803874b184501d6301804f0052406c01681db1b86371c335943b23de144c2ef84a300ea236c3fb88d31b0a159a03ac4a30c063e4c0ee8029203610ec6e18dc70a2611342ef88db11a6159c6b68f6300ea010c3f3807d016a004477e400f80563fcc112804f0052406c0168dc31b8e19c41878f63001e1fdc3fa917d234e1c348f58d650ef635c40f585df06120c34010902f08f240942be88912416212c12283470a26180c25182b480eb145407685be80b33fcc81e8997265d0086014901b1aca12bc0158ff300fe401c99f8003007a2b6c2e8400f80563fcc027802920360c3c7b18225070e00b40398d851e4a40d47c980ef08fa40942478f4d203a003c01086690aaa2274905402b8052406c0158f63123e39cc0988fe50302401c2978efd00960164187901480b3029c0c090070e9e04c47f28059123e39cc0158f630c7201d424793371f26225481a903f01d62044082418182623f940538059123e39cc014901b00563d8c018822d08f24094028883b0b02000c81f8749266d04c648f8e731b8a50dc80380cb1dfa00fc98940a7923e40bc73980d9204d016648f8e7300563d8c0b1814b202a18e47c94045892a40d2017d075207900ae015802f1ce612542409035141a51b2017c02f00561a84014901b1b8a124c739802d091e11e481a902528da014431c806b1e224054520804502de3f942698079207e1fdc33a91a7014e1aea015c02b22ce3f9402c8131092639ca098c07511321fa4053848f266e40d43d3903e814f00a480d874f0e92401c001822d290901d631c8f93009a00a480d86710066029c03a80030e9e401c116848f08f21434976883b206a161c4554075805201d480d40a78052406c3a48075891e4cdc81a92d7207d01660178e7300c2154a017d02f02623bf4297807480574054015902508fa1ecc81a402b805639cc80a86a108be00bca0d91bf1e22083c77e8f9326aa055c7a6848f0b0e29bc51a80b7155100be0158e7300a24054014901b1b8a011401780671e2a290481e8fe50d22119444e917d234e27aa017c02b1dfa00bc7a640459b8a08c411b8fe5200e010c96893b705460c848a5402f805639cc02890150052406c2479035005e118444e88a522fa1ff496b938f207e20547f2402f89c640f415380cb200d00ae5068061237e1a84998841f1b8a4b547f2803703be3e4c1bf8301004a124c240902f204a016401580811df900ae014901b09b6118444e917d267e034c00188e3200d00a6014903900560982014c02b1ce600a4506802f008a3fca017c02f005639cc245903528da3e4c0c088a506c2029c7f29025005208748f08dd30f5640541a1903f065e0ed2022c02b1ce600a4022928e830300ac739848b206a00bc812868d00523c2c5068f92814f00a4367802b1ce6122c074402f805611d4739402b805200ac7f280a71f2607740178ff91df900be0179039090a04c6066902e814f00a40179039091240d40158fe522ce40540b7811b014e161ca3694371496) (ReplayFast.packedGroup 6 0x23e48be91e328b223dc8f581df0cca370c6e3800300721cfc81e86890096409423b90351ada3d8c90d8ff9042900e600184ef00563fcc0108e730052406c016802f01963bf4033800f207223e48be91e3095e516447b91eb03be19946e18dc7007240f4344804b204a11dc81a8d6d1ec6143c040921b007a30e4060404b8bbe35ec9ce84e109be4cb201cc6a7056e4baa017c00f20721cd4017903501da003c81c80292036008473986650d6a1a348128477063900be076800f207200a480d92c1207a00ac7f980211ce600bc00187b5202a00e4025804d1dfa3e4c1b482128073003c81c87ab207e1ed480a80211ce603b4014901b06923d8c01c8fe50d061c4a01cc02d04be20ec2cf8d80805f003c01480210b1a128424e873f0cc500ae0108e73001e40e406c902f0056409423b904280570084739800f20721a3c014901b01da00ac47b94550e1a47ac7c98d5f273a51ac77e402b801e40e4076868f005218dc80d4021801e40e40109007005e3fcc03f8fe5005640bc24887ac8057029c0018021200e00bc7f9807f1fca00e40ee800f207203b4014901b0056411c8128efd01020d6c142806324f649442678944814f003c81c802f1fe61a3c010900701da00a480d86650e561ad414588f911ee3bf48be805d25de0204812847b205e4a0c00092e302f500be0079039005e1a34812847f00a740d4007828e805f0084803800f20721cd401780ed0052406c00790390cca1ad48bb88f7095e47ac029902f0966000c053847f204a519477e915f24f60a147f240a78052406c076800f207200bc33286b500a640bc47c917d0042401c81a87ab207e029c7f2915f01a63bf2029c0292036003c81c866511f245f443c852111ee47ac076849108f640d481287ab1ada3c2c81f8f631f2627ec07788411fc900be00790390052406c01880331ec63f9440a8af9207e000c07486cc804303b4014901b001e40e43328021000604ac8178729096600bc35a917711ee009c01880330e1a3d8c7f2827b24e628341958f93202a4784096402f801e40e43478689005e3fca010c00f207204c49d78fe500a640f483a8ff30042003c81c868f0e82041481f87ab206a11fc812946528ce3bf2082c7410d7e00a480d8033001e40e433d873301da00a480d800f207219948bb84af05021bba029c02920364ebc7f280ed001e40e43328689020a00d48af8efd00a604b69478ff28257003c0959038820b003c38d903881db041400180ed025a39ca098d02f0257124482140ed82563fcc00790391b8a08ec11e8235200e40540768fe4825b0414001812b123e3fca095c00f207208a410e82231ce63f949d79006820b003c81c8105200e08ec111822f047239cc7f98fe5202a03a621c903f001e40e46e28d61025640f4096902508fe03a2096c00f207204b4817849101d104b6007903900520ccc80d41058052406c00790390cca04147f98229043a089c7398fe5202a410c01c843908fe1244472903f204a40bc77e84b328ca22748be827b24ca11541958f62820b00a480d800f207204147f282351ce6410c83a847f092240f48128333205d04160968dc5020a00fc98e412d801e40e480a83231125041600790391b8a004c00480611ce608f480a827b263607cc0fb831b0c82190c14e820f04aa02ca076c67f04fa37940fa800b00120c9c18d812f053a192c12a80b30419013e014901b001e40e4332804f28ae2b6c2298fe5007a3dc47b140b5865a0d6a03ac4af00b3003c81c87a50e6a1c9c38d903f200e000c81e867b25e2003c81c80292036095c13e8fe5046a35c2027c04f009a3fcc96f8f92808f003c81c8289054e226c7f94045801e011c81c402b801e40e4014901b0cca35fc8c188f6804300a480d8033001e40e410e868f0cca2274451917d234e23ec8f1877b111a07ac78484af0a42095c36583070ed61c44001930b207d003e0158ff300b23f9403f9007001e39cc0108f63006e239477e80292036124c240902f204a228426d889d231245f40018d65095e4812010c02b1fe601647f2800f1ce600a480d8021202a08649668044804300ac7f980591fca01fc803800f1ce600a480d8021206a14ac44791eb0926120481790251142482c4258efd0aaa51b426c805d207a4a146a088cf027e0ab40058365035a37c202cc00f1ce601140078e730902409401c802b1fe600a480d805922ce10e47b1903f0a62223c8f5920b250a51b202cc7b32029008600784951ce5003e0158ff30052406c03a8021001e3d8c02c8fe50cf202d4110920f200d02d6014901b00563fcc03a800f1ec600840278a290cd603b202cc04f0ce2086c514400f804201d4007901500563fcc8b38fe500fe401c3a280b500b103b60818002816b19d4907405980fe401c10d8029203619c42c6804f005a371481f852925ae091c6b7888f1132056412b870d0fd23e4c0f580ef007a0c1c088811705de065c0cc828905560a842a5820107be14641a1827e804301d4007901500563fcc027802920360084001866b020a401c05a80ed22ce192433a8fe5207e086c96b8247111e05643868f931ff20162082c075001e40540158ff3009e00a480d822100fe28a47f291671ec503b681e802100061af4014901b0cd600ac7f9869300ea003c80a804f005a076c21d8dc31b8e02d48b38fe50436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c07c8f4500521da419944b7880217dc7714311887610f418884b721fa3aec264c063252d12de2aa8521096d0c4625c85210aaa0cdc21e843f0992054406b80c906222782264c337087616b480c44bd8c0a1ee421d8e0d2032054418644b98f9a0d1225bc3370b590d161a2833703aa28221a2c34512c50d660ff8358868b10ec22085f7080212dc2fd85d9068a231c46188ad11d618948fc86c9097227644e18a0f09ee27a225cc43b087e12f225bc33714110cfe0df833e896b10649fe44b388324fea242c60f268900e6307803886b7183c1ad44798a162462186c441087a0c32101c3fd011a066c0498202867f02b419f44618686118221cc78d001d0d1e303834723a24e521a2d16d03350cde19b850d068a10e450743458fb20d1219bc631068a16342d583370f9e11e44a544818ed6250a23cc34513ea10ec22085e101fa3ebc4e54337866e10e44c2807512c511d68c3842888c31e343c1800e88731f3c1a2430d861a23342b243338efa10e41994455915a12f21abc8c91b410d161a28357066e25b4308844d8bd218ba1abc337069226144b983571c5250944b28971050a50644b344398ac60f4e46588c086af0d2419b87cb12fd0d1619b84ef0a0e14342f48357098e1b241a48971130a0d144b943498bd2184431685a90ca90d163dc8609068a05f41e94345866e0d14304843b087a10fc4af84390dea177c1a443458c1210ec21e843f03e625fc37a8345097110e619b894d12ae18441b7c5ab0c590d5e19b843d087e27344da89b7138e25b430486f509ca22d41ab85e30bbe25444dd85ab289d0d5e454843b087e12da1a4c4b5068b4924272433786ae141c277836f066e10ec4e689d9069227a426383450d9222d445484b8867f10f421f860b067d0cde204833706de10f421f834913d20d5c27780ad067f467c6ed433786de0cdc0e289cc866f0cfc1b789e9069225d431889d909de0d1445a88a9066d0dbe1b783570a0e14343e589d686df0cfca3f84af0c1a10f421f836f089a10e427388b5117222a441b93c9037e071419b8934889b02b421cc7cb13c90f4e220843f0bc621fa1c1c50d22750dd64f9810f13510dbe1b784f509f6275a1b7c9d10a0227921adc5e723210d5e19f863086ab0f9c92043498c1618344f44345887a10fc05684e6867f16342d485ab069224f449d8607088210f41a28563119a0cfc2ef85e1127224a4200894b0f9646c44a343498b5616a42c6835511860d24303834711aa20dc9ca835b06ae10ec4e693770ed20ccc98880f911b2258a1abc607068e235441b811f06ad0d6e2d485ab06aa230c1a4858d0c0e0d1c46a8837023e27d41abc1bf280d0d264f6835706910d562d585a90b1a23341aa85af068e27b41abc5df13a60d5c4de87cf13f90d5ea1289fd0f9627e21aac5ab0b520d54305860713b90d56466858d02fe110421f834713da0d24460887d0f7227f21a4c58d0876110429b80f901fa4af44ac4347888210f408f8564868b1df44a5433f888217a4461843b0a6a1da43b5909112610cde21d84c70d9212e219ac3ef24110cce29d85b10a790cc619880af01562e92198cc87015a2db2193c2731ba90c8e03b817720c6039a190d4050eea387218ec2fb25160cfa187c249079a0c04143803f00490c3621f844110f50c263be8562856b1b5c07442a387260e641c78a78852300f47e68112851f18440d581b2851710049444285848a0b343fc426b839e178c47e42618ab6155c7d9425f804a0234088424787a64592112c05b0447487442542159f663eec2ab8fb6802f005c7fc4213802e3f52101c0171871080600b909e83e7005c8fd41eb802e0cda008c017002107a600b835483bf005c4a241dd802e3ad20ecc0171a2106b600b8e6e8357005c7324199802e27120cbc0171c59060600b921482f7005c36a4139802e363a098c017027104b600b8dbe8257005c1354119802e361a086c0171ad5041600b810c81e7005c60c40ed802e0462074c0170cb9009600b8024814f0b4c0e78a1880ff1bec2994079843e08ac73a40758c224d12033c781001d01663a591f880a70fec3bb404fa0d63adc10d90a0809b3f8c6b3404b8bca387a023c77f001d01163be800e8073142c317402f88464aba015c15b02ae39b2014c5f30f8900861ba836f07bd003e00790390ade003c0148021005e126c817802b200e406c739802d01da40e4022803911f223ec8be838323c61e4425780030a02013c7a64039801e00a4017802b200e0114817901b01da45a481c402f8052406c076800f207200e4812868d005e45f447c8f09008e141c38887d701e900be0079039004239cc014901b28b200b48f185df095e00e4812805101da012c03c868d0cca370c6e380470d6a23dc8f5802f273a128c289860311b6234c8a387a502964b82023c0211ce6003c81c802b200e1c4438d8059207a20e438680470e15012e00790390072409434680290042406c739802d01da1fdc1c1917d234e23ec8f180751e1100e623b8052805f1a346bd402b804239cc18e802b1fe603b40108e730052406c016802f01963bf4033800f207223e48be91e3095e469c0ef8dc5007252147f28081243600fc06084231c5a487c04e82af07fa0f7c07980f1290206ca01cc4ef00563fcc0108e730052406c016802f01963bf4033800f2072) (ReplayFast.packedGroup 6 0x10740c183f50516354483d8083133e0f7c1af8432861b21340a3c6d7028e0c340e281d314690c365c681bf152d0a0e09c8754828f1a24353830d068a17a471486e313861ef48d883fb0796142c318862f0b1a172c2fc84d11fae0a0c24585410d02486c73e93590eee1224329875f0ea21c3c00782a70772051c71b84e117da292c5f0893328790d1634485e90d4e0d14186c6890d4e38a418686d70d9e110c16d856f18922bb45ac8355189d110e5c68cfd015a110a367c6d70daa33cc5c686cf19f91b5e344861124b21a9a221ccf318822c645c684431a1d0c3634486a71c520c3426986d505b61f3c62d46d58ade1f3c31c40bf841602fa31ccd231a662ed427a9256861b1a243538e2919e633f41868b8d0d9e18e45fd46cf8a66343a366c39d01f64a8235ac39f1902324c40483c12769115e28384570b561262186cd0f13c6108418646a78d4e1ad43e78d488d7b108c4f146b58fb21a9e68687cb1a1d1a263448d0b0f9e351a349d2c507291a263ed86828d0b45e442a46838f9a343a0f0c34112fa00fc0f092dc8cd70c04959466981260092331c6cb04d1198637586d901d1197692f8f5a8c93343c3bf8cc68c730b7c16b8c408c6f35243bf8ce4871f0be41c78c928afb15f462d46358c6a2f1416e8c1a8c6b0b8416b8c588be32fb43bf8c1c83270fac0c945d1838e13fc75e458199b6486a186c30d198d15f63bf8c348a6f440459c42798a6e2da40578ba084db09b413c83de89c313845da45779a461dfc667453389ea02b42994543815a150c1dd927c8087010c0fc456f881610245da42038bd6080a014c029238d159e01487e68acb1dfc66b456387fa133a298c1bb0a61152e2bb813e8a8f106c1f8824926121f822a1c60b12c114f607d80fd19690786211818507ee09241738d971bf202540f0453b8a1a3bd229bc0ab015a320a29ad3c906a2037a299d141279114c605580e31002200c89f88a9120a4292297c3f9099d14ae173824907fa108c0c28d971bf2024c0f0c13905fa0782294cce30f1a5084007452385ae50c228ccdf90f11145627f862489ef071c0ea8a3489cf047425844e58156104c03b82d1122d13863bf8b7e89bf137c61382d717a5137e16682d11789135e48893411359134e3089258899f17ac0cd803d08420a3c040891c897b005c95e445582f60c3a220c41b230910fe2fb8550887b182c37c80b7108e46747be443b8946211c05b86fb1c490d1628591c286670ee41c04311a4ca3f4a186c78d008d00a61a2830d284a0c443e689d900520ccc99d85ef08aa10f2014c31103a200a2199c0290622177421d843f0d921b94199443d86221f341869425284e4cec3b485ef088227d41759443087a10dc1ea89ab09730cb489c445588aa0c42220c0290622177421d844113b227d44ca85351192359a0ecc3f503b111562cd87cd13e90d1618887cd06890d1e35c8758866f17bc07987bc861b0c341884333932a359c22a882686230cdc18889c10f9e2822188c337141200a418885e306662752188c33714121ee4014817d088210fc1a3887d10422504014833703920c421a3c337068e282221ec029088212021e2c6c10f850cfe07d83a522a50c4648a84b880530cdc1888a0906220cdc4ad8029067e25e44a08599078a27da19fc337062225041888337097a0cdc188843d13aa0cdc1888417067d10f6188843c884f1aec33a86731eed0c4601487cd0b42252a184c6130a2e17c40c181b125a604c2014c0290f9a0c42014c311061200a419b89f7066e109c25ec7cf1381109e19b8427128112e60f689a4884f0cdc2138979082e10f44ea833f93c213d419f443d866e0ccea128332884f0cdc1e2c7cf06ea27021a3c60913c10c4619b8a0906220c243ed87d7068e17c421d89cd141e4d341ba9425130a252c0e1907f13fe203c80c43478fb60c44184843b088210fc4e689f5269a0dd42ec8769130a0d1c29a817f0c02230443e843b087a36ec6d984711b6d0dd6309912b083a4af400b81b2868f07544a54311805227f2184c337068e256a0bac423032e06ba014c02912960cdc3e6894080530c241a38029061205d4186c7db06e905d608d811f078a10740d781b30b8241fc01e8081016b4efc20e83f3030647e442689490afe0bbc1ef80f1032d00a618485fb0052110421e8565119a235440f8311068e0c341e2841d27e64efc1c382c7269a47e44268ef9257a1da405a86c901f205cc0ba861b084e268c8968990884f4af49a6843b13fe152425e906f131e26540f389aa878b1f344c2430d80520c241a381d506190dd63e689cc861b10ec95e830d269a26ec4ff854920310c3621e84410bf6159446a881f257a03e40b9936d23f24d34200843b0fba0e742138375138648c46d98db11fee0c343a68619202d0d1e3e68962862310f422085fb0aca235440f883702fe0d1c0e181a5078a0c342eb85db062225444aa94250fae257a188c1c3034a100c18881a2868b1f5c5074311838602b44db907f07e603e468b8172861300a419b895b13de282419b8605088210f44f083111242234c18443118c0a1df419b8311081610544e0899928320cce3e58a0286234af420085f1066e10ec21e87c90dea27fc9a687c314061db42a4812d21fa1aa487f4029866e0d1425c895b06221814290843b088210f42fb8401096e)) (q (ReplayFast.packedGroup 6 0x23f65578a75108e28ea47dcb2d15fa1bec59f47e396ca1bd45b747ad838e1eb228dc5170a35198e16e866289cb06fc272426b85b609aa190c3fb0641029e0e980a68e571cc43954145828a1f8a2a6c3fd0a990cfe1f5833e844b1a64112433588320cd2147c421051d11862aa84608057054c01548d58822235247cc1c5235502d605180b491ef0b9484048df8512421246dc59725192356090929a919f06ec92045bb838e16ea466c3ed23a907ae1fb81ea897f177425f48c783724b6a461c3ff0dca1f123dfc7db0f7e1f3467c410d87f604343e047bf8f7e2306278845489cf103c27348b99ace311a273c5a109cd22ae2038a27154a425c53147bf8fb61efa451ca531ace2862450c62511de201c166891a8f7f07ec22a85fd0bb613dc3df85a125d11efe47588a90f7e47e43648d788f7f1efc0fd489b8f9a31e244cc7d718ed1efe27b87bf014611541a985fd0bb6168431288eb1012359c3e68c4690ff03f465047bf8fb61efa43dc7cd17251efe05181d5152229a43a9ca5715260a1454e47278bb6200c40388a911de12ec2dc86248e471bdc68044558f9a340a129c4ab04a50cb6124845484eb09d419687be86e721fc00241d7a46e0dca051c0a311ce075a287c7cd1135140e3e68afe841f083c86e86a10ea5075e7f781d68973140c6e641d781460fc443d81d7086a1074287843707e210d420c83d5076a1b9425c89a68a1f030c30a86170a1e1c9c44c8f411e461c8c168889091371f5c56141d781460bac39386150a1e075c44d84511dea44ac44c489b81460bac39386150a1e21ec1f881d71b7240b444d80c3083a4d74219932b076a37ac449861691370bac77a912b06620a0438a902a91330cc43e881e2912b1f5c5dd481190221aea449ca0b1cd521ee0518893018621ec8d4487fa11e21fa449c70b112620fc21f80a29127028c43d870b07e2075c21b94431cfa0f5439f82870532269a448c7cd192d22367808f27043a3c5a43fd08d043a432a43ec419237121ee05182eb0e1511561048455040a0f7a100cf750412080243cc0570d924f5a22ac30304161152425cd1f1976194459b4849815e2d2a422c6f514d9210e9ac86ba9077177449b48398f9a305a40fc517139120560ab8fc09023119c34e85869017170495447fd8bb609345a447f5893e126433b91f28fd308e411e8ea08fcf3cbc85b80cb1d5d15369168668806f00ec01b854c8f4b2c240c78a8083c71e9405581e28f4b2e9c0578b6e8ebb1d748c782370f4907a659d841d0c2606140d981e9011215b23f1d2691c8e39a40b38e6c8fbb48e439591150e3e4462395c7190e56445a3e4c18723451eae03b87aa8f6b02ac0578a328f5b180441693228f570d3474990871ce91e9610f8e8e818f2afc06381168d4f145c35341e3815a3222051cfef0f46075c0f187db0dca266c8ef91f90bae07ec27f87cd163e3424681859b0bfa189447488eb101222a405141e38f460ffc37289a703c60e3e12482e70649078e3ed87a30dca47e40eb81fb071e1f3458f8ca718f2340c5c983eb03c50e3e3d186e503ae47e44cd85ef26ba1f3458f8d09194e0e3c66647a38fb61f343eb8d148f23168454e478b89f2140c68045cf892e00ec24f45c38b86173a3bdc2e305a60b7c5eb471b8b422a921e2c7cd1a890efe68f80fd154907762f981dc814717740be85fd1312128c9fc83bf28ea028a0c0c3c50301146e1ff85c30a361f0438d87c2805f09240174761830e4ad23aeceaf2136088485b475b8db210b47bb474f8eb60a8e151874e8eb70a8c1d5839f14ed1d3e54183a519311d261cc8be88e870bec1c247278a0613e427f8d188d1713e434545858a36161231fc01b0a3a18fa334c08d0cd11c6e37587768daf166c2d08ab68adf17642b746d58b42166c55346a787fa170c28e819b0126045a345c4ff1a35192e25686530c961e2a31cc3d5270e323a09ac613084645140d98135032d15be2ed8d1e83af15bc0eb91cc8ba31f3456b41d78ade075c21f861503aa071c923923483af15bc0eb81c70fae3c7c5c8456f8ade0c561ba83148adf075c0ea84f78f9a2a7226fc5890dd61d821a9c7cd163d0c560e881d504f31f3451340b5828e0fd418689a7016a378414c897c816b3fbc05a87cd1a462ed46488c1d05a2174205ac30d1302051a059c0b50bee060c0a383f5257a0c54a0c94250aa227c4145933b269a020c36e936904f210648dc8435086649ac31d874d0e96493c059863106a613dc2b743539fbe1e8c5a680ab17a509e62fb8147062a154495e934d26d202d4a128ee5248a27c4041933b051650640c183f511c20f7c3c684df24d6083413c86390d4e1a2c1a98bec8d4f1e343a6842b0e963ccc71b84e1037e292a31cc147283209e426f8403284a003c31c8eed1dd63ba476b8e310f8e1d04215821b1316404a18ad36d257a17dc0a3818307ea1a9c99d934d0cf60c546d683b5083210d4177830d01ea1b549a1863113fe0494936863b254e4d64078875f025e0e1236ac1830516354437780830d7e0972367c6530c961e22353c1470d130fd46b98435086e1a0620c8dad076915be55c81bf176113463e68abc88870054004811686ab00dca2f430d8fae1f346a440b5828e4db42fb907f083a0fd4186808f08663be405a83b5035641ea1a2cab11a762ae2186c30d028e) (q (ReplayFast.packedGroup 6 0x70c08f841709611a2e1ba81cd0ee613fc34547a581f61f923b9c59706191a2e9d5830d112a176c0e1811f0c4a12c447583bb082e20244c489408d071d3c1d98f848bff048408f8b788bfb416c3ca901e8b3b079c164900485870df4180813e84eb23140be82c2839b07341ba82750b3a16dc0ea935b0b4247e436485db09fe189447588a91af211522dbc401030610749f98ef9051635441da907b01064c222cec1d5039a09d43e683750166165c27f85db27561894477880711da206c41d88e9227e2d4c6258c10861f079c3458625096223ac1e092c684eb07541ba81cd0f9a0c3c2cb85fb0bb616742db85970bf6176c13a87d08b3b17ec2cb85db0b3a16de57984ff0bfd16762cb85fb0bb6253440488eb0d161892187c5db0d06316c59c8d670b42209c40484ff0b6e22b44758d3f0c4a17bc2dc8a49267509d640488eb0a29083e173842107fa0614124830e839b167437291f9041e07344c08352841f167405a899b0bde269c3b486e523f2083c3e68b1f1a1203f446088da841f0dd430a899b0bde16b455889a70ed21b948fc83ff030a176c175841d086e1f342fe85a30ee609d4124820f107e3a4457285b7107117f62ed84ff0bf618944758809109617f43d2459d933617bc37291f906ea185455885ad016a25449a8895d023e3e3422391dd0f9a2c7c2ce8d0892a3266c2f783750c2a16b455886e523f2176c3e6895112c62b5c2db8bae92c71b948fc895106ea047c48781411f190fde1fb8c5492ab01dc901432187762622087c2fb021e0c8229ec53d160603fc5984945a13608a48774199849e066428c46e1849e25822e3c6fd03d6171c958430f861e46e4370817b02724ce245cc7c9022d0c3e173824908420ff40c18287011a0cb41ef82bb01760c3a41dd35f00ee2d7c1d6811f02ed1f466b3818f23be315a2fec0ff11b501161b680448b771d048fc44e7a6da48fc95e44bb8f022e12231c121023e1df45c24375811607ec4b1808b062b1f344a2426b8f9a2a92045c4ff01161e8c27380a306ea027a045c08b12c6259c4aa808b83aa022c18a84e709761f3430984230bb609ac8fc86c912b635e445488eb0b423b6a135c46312b24514052826a8977022c05188b681170754273831505d24efc2dd87cd0116176c36b84bb165e17f42ffd2e911de201c9af8ae48977176c6b384bb101234b447589368b77139c18a82e9277e028c3e68c5315e617f441d808b18ad118e12b85db0b76118c45c45bb8bfa17fc681408b8c2606142f7808b26761b4431f44e789ce16ec3e887db145d1f462dd84e7062a106c51d83f50fa24ae451c49658fae1f6c54d45bb89ce143c27389650146298c4b18a9d08120b6c2dd8aae92cb139c4b2850e92cf1f6c54e496589ce255618a87d5283213da3b0ca611ace2892129c761259103ce2008d51049e2edc0c1841f20aa25848dc820b25924d34096825301e51e4616b89b289cf0754273895d09ce258c44a44e789ce2552231c8090f22118a4aac0a3116e13fc30085db0f9a25949af8955100e477c47786d70c4925963ed8c0092ab0ee403b895524d639a245bc7cd0fb6311a273c963062a180405187fd09fe176c3e684e712791ff6493841b09fe22dc0c191f9269a1b2433d86ef04a20cd43e6893b0ffa1f5c61149278f9a249a45bc3f50f9a10cc4a083af1276168445b4963a8320c524b0c41f2411245e381891692bf1f6c5c8495d8f9a1f6c5c948b991722c7a4adc7db1a0525663ed8b1e92af253c4aac3a124c5254e4598f7c8ee71b943b94951839a070c56b494d922a359c6194949875e23da167c2cf048a104c25186f9263d22563e68894928f4af41f9818308320cd43e492c8924307343dfc7cd12810efe3e68a74862b0efc3df8315124124a60e88a2692430efc49487cd124124a60ea83be9243071c51d47278f8e40ca1dfc3bf1122176c39348918f9a31fa393c3bf0f7e028c3e68a75124230ac27f889115fe47e4364872726be2f62448c4ff07ea359c2db88271012323445688eb0bde4ba43e185b914911ff616b935f226e26ca2d7c7d711210efe1df85db0f7e24a41ba86190b5e1f345528b9d09ca1ff2494c5db0bba22863e68b248e371f3462645b789fe12ee07e883b031e16e42db8827104a22b446284bb125214e21dfc7cd0146228462687bf0e361a2c12282cd0f5a2e741ba8b2526a6233441288090d922314475933b284e18942f787690b6e347c1df8538924f1f5c63048a18f9a1efc4a384a51292228451d8375144d22863df87cd128e12944a68375124e22845d3494d8f7e1f344a489470b422cbc450c4ff0bfa22824a4c947059a091443688cd0d924ceca1385ef0ed225224a5c1e714a1252655784ff1ace202447586d70c4a16dc41288c51a5a03f46c149478146298c05184ff0b421eb45af837515e6251c4a4891b18a525261688bca928f200c39388090d92063c99d85ef18ad25163eb8d28928704741cc8e0889fb10f455744f189e213f46e649418fae2cfa49ec7d719d924ee3eb8cc492531b244944939a7a2359a49bc5fd0c4924d61f68dd09263285c21dc285143d04ee52d843b1455022e1fa8613083a061428b91df0bde1f0c3e085d50da212b4044808b02763d2a494c769284d249e2d08a3a9243168453a49178d6e1d5a486c3a512b9241616682d518c1) (ReplayFast.packedGroup 6 0x29645358245059a031450e8aa5024e21749008a9e824f0fb4091c85304d21b2426340c583e62a7c518807f154900a61648029018a048c51586110dfe17a40f44123818a048c1fa85e9098e049c51686ff287e470c3a681d6824f131c36482650875048e26386c9024e09940918a2c824f284c091d35d0ca903160ce860d018a049c26386c90246228c410913f0ff1048e20b860d0245049e306819d018a105c30684c70d92048c4518a19147e209c1f683db05ae215c49c89b304860cd45324123848a02ac16690a5105e20cc4048853100e217c6b3826701ba0a5410d8a1480530b240f9802900fb28ac5168285146500a66a8808300fa3b945db81f31e262364164860d0d26464c062803d07e6060c8fc934d0da248c49b488e100520f7a062ca5314b613d409d4029818a24bc5368a67015a14cc27a8ee91dae3bc416b8535024e048c0198028818b3b9414280c508564a5c6c99267148d1a4e46c803d07e610649818435075e045c201d1f913fe3fb2164c7a5033a0b2455781e30d26298c53a84f50c16100c16681a68ff329b49e98a668f4b0b243a9c1f314751a4e0ce83f3155e078c21a8a7509ea182c163914c8593131c5318a75144e1b24132c3ed048a0b3449c404d842213f4714821109fa013413282c8873f093c6a8426584ca295c1cf868b85ae29121cfc265153a1ee452b839f143605f46b3882b0a1a18c42d485ab028e2a5430285130b7e2a4a1cfc265153a1af451785331525099613287cf0bd20b6c1cf82db07ca1af451d84090fe610a4441913f11f22aba342c76f02590e7e5138d67104e215c1f28a510fe6354c1e1941311961b240f38684859704b43e1404d842213f402682c995221f3c552404d8f4a1d4c16582c9059617a43e78a27115601341cf86c90d0b45fc54042cb89a60b2c5318a2b072a20cc3f68a0714b50b2e12282cb0d0a28ec3fc8a328d0b47e4364934b10a244fc1ca88fc8593296c50b82d30d0909963e78a62842313f4365941914e21b2c27e826505d60fc421f85511326288c4d385d715661da4164841d08620e1c0f68a7d022a064c1f58101104a21a418c9359149a0b4466d92970422392410d8f6c859328dc175868b14fa168c56082c915151a2e4c98ab3087e288c8eb868b1041099627e86cb28321a4c52f8a71048a099451b82cd0d9613f41f48aa1149a079c46585b71445099652f8aa104ca1a4e0f68a7c85931dfca238aaa84cb29c41f482451582293416481e71196288c8fc86c90d260992465d1951acd1d861428aaa8d972a643e78ac08d1744fc4238aaa89fb13f407a44498bc61b2c6b38767089113f63b9876111ce23b427e8aa3144a29cc56184c70d92232c45a868a9197178c45488ca89fb1d8447385e909fa184437f81e98caa07a431644fd89fa23ba476c76126ee131c1409185086e10646d688ed15862a34230877f1576003c431917491db1d8447388ef03e613f23b0c8ed15861d845398a611546236e1428aac8ec323b455184c726ee19ec37786c30d7e2f7c36483f50bd204bc51287610bc6236a477c7cb154923b62f483f5098e2f7c9bb867b0dde1afc361809f03e604bc27e8a6b14622a7c4bd8a5889fb13f43e58a3a89fb1f2c27e412f8306106c21a84331dca380409782c491b7209c45688cb9b9e2ab23b9c77311832b0c426c7cf15350c961ff87c5280a0c92425cff1064921161ff86eb0cea1f1241dc3b912c20eda3e9ca2f0fa628ea41cc2e314891f463e8884514e91ff650d8a95020229e23f9c3a914a11f964a783a324c51f4637c86f7155d1e9653487cf14e91dce3ec87cb153914c62f185308e3702b4556468b940e2ab227ec4fd14e915be3ed8cf286471e9448a43158b621fca187c121023e2dea087c10f039a0c52087c1d5039a1a2c38d81cd0f9a1a2c187856f06ea348c2cb85b10bae2e7408f874b19aa043c6568619074a266c6268c0905ae0c8a3a5c40f0f0207ba187c1d5039a1a2c38d81cd03f61f340e68b9d0d1610042fb87c306ea348c0c18615061e32b48ef8d1f0b5a0dc466a85a3066a0ebc174874b0afe22440558c1e861f1f340e6868b06ea348c5ce811f0bee266c62684010f821da42cb85fb07d20e941878c088e3707ec2dbc43f0b6d1a2e0ea868b039a1dcc38d81fa896312c4410471b8b2e07341ba88a10f9a1c6c3c6806719a91c6e8ef8d1f0b460bac604871b075a01dc49a47738d1607342cb88a10f9a32b46bb80fb104a206c9de8c088e4f1f345ce468b86ea0734278c7cd1a450f161ce83e3085107363ed83c5039a1e8a1e2c1c3030a073420e83f5078a4fcc42691f9269a4af49b6867b24761bbc0d786c307be0d7c47044b19196453a1e2c1cd12420dd40e68773078a176c18689270f7e17ec6b3880911d613c431243c586ea07343eb8773078909d6410827510490f1605a85fb0bb613fc97488eb10121efc48a818f0402477c1e242018f9a24ea0e1c1cd040212c43d1868b03862252345c4ff06ea0c343b993ab0bb61894474913f06ea4eac44a890123b2104c49e87fd0b5d12c60e6868b04021e8c1ba830d23f24d3433d86ef0d7e194c5ef85f70ee6176c258862306ea18543c4907f001e47043934201839a1a2c1ba87732756176c05984ff0f4612c40ea862511d244fc44a89011aea476420980a5127a08042d744b1912a)))) (q (q (ReplayFast.packedGroup 6 0x1866245880a83bb190432181dc8c0344bc38245d9a3ee2ee22d8c2dd179516be3be8bf28b2f08dc11d900e8a1f108c1a781ae89f30b6c5e444bf80f62ccc9824211860e022c10883fb0fb6506436544b98aaa1e34919800e8507142448b8119068e0a0a186cfc10ac2440a108c30d042217ec183808b09f20b9428789270b2e21743df85dd26ae202447584bf0d2612e22cdc2fb07de0a744b744f992ca1b64087430d8f460c1c0458423257d0846183808b04220fbc97b830d06ea043c3eb8aba861b0c3410883ef060e022c2f9912b0f820fbc21181850866495421a44f18f7e233449344b389f23732108c1470db20dd20e6c3bf0422022c0ea86230c42186c3d6833a8117022c1df821110a2073425943718f9a2adc1b88a8e89670cec28791df284a0fbc2cd84b30aaa2ac42fd932309e220b22cdc7cd09fe2a92278c555156216c42ed85af15090cee3e68a3a84db0fb449c424d9ed639720e6c85107de12cc04583bf042221440e685550282047c06180ab1dad073625a810f23be155430a85ad0282165ca128f8d02421f5c5c141c384da0cea045c0b5049a022c0e183bf04225094278810f039a129452e424d861a022e12684af011509362cd81c3077e0934a128374849b071c1ba87b523be02ac16684130c024294419885f24a6143c36a85d90c32139412646d58daa01fc36b45d98c02429489f88e90f5a1a4c3908dcc8b37070c108859a8adf15bc37d86f9177515be2b78ba68b371c9ca1288948adf1bdc5d241cd839a28d20e1c7db0ade17642cd821103862a5a2b7c5d90b3615ba2ecc5d90b360efc0fd80a3094a22da2ecc7db042221ea2cdd1a5077e08443eb895f0fb6477c68385d90b361e2c3d6474b8f9a32322dad45b271516be094874a877f16bc1df8a650fae226463345af877e1f6c63143bf8b6a0efc2d78899a84a043a43bca1112dd16d644c91a50fb6226a043c5b5010d084643b82110b5d22663ed8898913729a40e68c7090ef084443b9425021e0efa43bc21110d71f6c44d48618fb62182108c211040208443ed8861284a043c432c7cd150121863e68ca68b6f50942db4087810e00921a3c509068d1c8e37d87228c931df43244761940e2c5236cc3fb0db1084610888510ec209e442ec41d1df11d861f7810f23621d843df48518fb60fec36547f9848a0b343fc47d38df2340a3b0c09710c91b2e36c810f09ed08463ed86cb0fa6477c3d287cd10da074408783750bba05f430a8aa5157a2a7455b8a6309461d84175869314a216b447482d11bf608423fcc78310511f4e43687b587f63fbc8d889268d971b2c3e6810f155d1e96087850e8d971f341fd8fef239246c43648927120a1b2a3b0c5970b1e2ada2cac5950b362cc23a9c57d0f0230ea383cd230f02335236cd1b10f451b2e12288cc8d2713e449b4591881216421e3c3e90bc6232c1e38df483830704214460384523bfa2c8c1c11bd915767af8f4f02b2391a2a0c06d027d14a635180e889fb178c6fa44f380120442093c2f9024d113e37587711eed0c962f78324885703f42f0936e86ef105c3be905a864706b495e43158a82202a0b9c0fb02e60c541914359875e0bec19c86bb27521a744d643458c12254a0ffcc9519d607fc61040678a520d143c6806719d50c5618a8816868b1e3491e800e859f16641a24277802a002483c425184a245ca05bc0b70df2352c430925283d30eac79541dd8dd20772093c39d22ae0f12079d20723a2352a063c781072e04a4903887706b101f643588c9140101369ac91bc8053144c2c88480803300a409380f30032183c2d489de80331954026801900fa28c40dd80c7143901f6026801900fa1844025407d84ee0134a0c8e2900fa07a2164c7b514da02b45164277809a0064063c9ff28fd006600c80c7143a06ec32a8a30818f00640638aa48033013400c81e9283238a432a807d84ee06ec03e4277926228620f4c65504ed00660598019018f07cc0268ef7018602cc71484c7176e113c96489471b5a1e3421b877d24d61d34799401991b203e455b8aaf0bbe131c9bb86c90ed2373c00c9150809b01340f48aa4809b1954063804d05910a563e591ce809b477c4ff8631009a35cc8c2812f886e10641da404d81664ddc263867b0caa17a41fa8d5117be4bc4041812f009a0a5420c82ef23090a563e58294818f195406382c9a39e1f2c13bca27037628ea063c0b311b219549bb84c7059235cc47386d904ee10dc4a38dad0f1a031c9ac84430e0e465c16787cb14722ad4539855d15590b3e5618a8f14ea1e0416a898c85934ddc263867b0bd20fd46a88bdf0dde020c35f812f009a1f2c53088db14e50136561875314c6013453a429594722ab4539913d151907a63e58aa281e7049c014877303d203cc133c60f24b109962f5838281e738a42f48a9309a62a745488a57050a29a427a8147244228bc0c1840123f227c414580ad176e3b94041877d027e09947a18ee70e7e04a40798a8284cb084c3c6837722a907a63b981270052134c3e781e88423180c9a341e9838a28ea0ebc7d3147104ee0e28a9c809b013455741278d9604ec20e80f5154250645389443024d04ee36580290c6603d45509419087e29c4093ca5f0ec22b02026c4f30c160b3a014c4fd042238a4026821109fa506401440c585ae3f844d940298052) (ReplayFast.packedGroup 6 0x23ae0458b7291d3022c5c748df81162a6246dc08b19e9235e0458c2e919b022c65448cb811629f2464c08b196d230e0458ca2916f022c66048ab8116330a451c08b151522860458ac09137022c5114899811630da44ac08b16b522460458c429117022c526488181162f8a43fc08b17a921b60458b4e90d7022c5f7486581162ff2430c08b15dd21760458b1a90b3022c59e485181162c82425c08b160920d60458c209047022c609481f81162b823f8c08b180d141604585048fd3022c59547e7811633623f1c08b18191f6e0458c7c8faf022c57d47d5811632123e6c08b18e91efe0458ba28f5b022c65747618116344a315c08b1a4d13060458c948897022c62f41cd998a29fc20b8179160e32c46ed882f101222a43b080f901fa32e40e6808b0a2e33042d2860f098e1b24315881f09de112c2608cab0bc6443a0e6ccbd0b3207323b0d3f919563fbc61883ed031905e6658808b198a105c53f8761198202b46ed88331062201c40d87ad0b12236407c80df01ba13bc1638631086e16341c381788f5b29fc03b8be48b131f3c65242538b12094a3b0c1bf14fd1d2e56b8b39272a289a391c7230e961d8410e8fb90ab243923d2c3b9129e24cc0de8f5a8f4701b402f849a8ec342642ac8fa28e9743d410e909c8e4741947839060851f164c6e840b981720a3a31fc83111a615a21adc5a906b509d62f085930c0e09d431f42c1879e0b02349c59f1285198e41a860d124918fe0dc818e8c4b0f9c41189ca8c4319e435d46178bd6366230ac7cf198917ee3e78ad68bbb01a48dd401fa8da007c00745dba50e36a22e8c08b2759171e0458e1a8b43022c62188d7194516760458c508b2b022c965458f81164fa228ac7e701a6036471c45039e4242dc0688ff489ff17dc07ac08b01e913de3e78bba81eb266c07a44b390a6198a252c08b178d11560458e2083db022c0f6443ba0e206cc1e58e00871f022c05680ab19090dd6045942286a7022c9d2433b82521e0c773432d9e66003a17fc2cd048a20a213cc7cb172109ae0458d36844b022c07a4201811633fa0fdc5f71186083c470802e816b1c8c05a41d18b5a3d7a0e3c2e3184505ee124841f237204e41738249083e46e4428820b065a05ec143410f8dca0e3c46140b598ee1bd463940a38e32474a045c61501160bfc05191a5021e022c3d140a38116028c430408b838e07ec05a889510ba1efc0e8808a838f07ec0e3808a83f702d40518200839b047c6588be50dae4fac4aa40b5816a500c0e640b5a84a043c43280a38c2a028c05a82fe83ab0e7444587f1230e0f12062c0ad018902d63eb80a30f4a3fbc493861703ce0c1c05a87bf24ca4d0c2598004818b047411240b581460fd43d28617014647247f786c9124e03149ab40a3816a07ec05a80a3038e07542db833a816b028c91180a3060e02d413581d110fd09aea2182eb07aa18fa05ac0a3283202d408781d10b8e287421d8a18816b028ca1292228147028c3d1810f016a028c7f788b6816b028c05a81fb9386043c3d140b5814609ac2ee80b50fb6168427b40b584d64d5c40488eb0d2609e2051d419014621ac3ed81fb016a17ec05189a70dca266c7f7876923f2175c2f7835306ea163c3f18b130a2a23a4459876086eb2c5c6788651104222cc5038cfa86a72c7c3f18d0886230e2442541fb814621ac05188b707d20b341228311138647e40fd86c90bb609a442c88811b9e09e2188c0a3116e09ac436827992b61f5422a426b86a61f544ac40a3814609ac4c9843f134e02d43b485030fc61d2a135d4250146224427f826b060e09e493291f90fd20b5c0f391ff062109e6a12809e84d71f3461540a3a84a09ac4c98551087e269c2eb8769016a17ec051898104f213fc1ba86510b2a1eb42e843759042202489f88eb26462ea4312427991421f8c3e68d1e84d75094087827906ea16dc135833b09fe176c2528da70f5909e6a12810f04f20fac13586510f9a209c528859d14c509ae087826a8a6f188429b487f8f9a2bca1a8c0ad0347038c1a881a2832744cc0c9487b80be04fa428c2e722e1212e1f193f4905b0bb43ab47e98f9a2f623f1c58f26c11f4e1e693c4862f219c18b4173874a05ca3dad361156d1e8e3ed84f68f171ff4368887e8e4f1df43c08ccc8da303ec07f8b168adf15bc3688b6c8e0b1c8c3e9455d9ea61572003c41f000d070620481c086b30fbc1ac46e187b2212a36fc60b20d106062e581808db317848f643478dbe0d1a36bc1bf18950bfe3d182fe805f061401743bf877e31920e6c307039918fe1ff92a4830317140c04187830e18fa36ac34311bd1b462b787e28d970bbc21a46b59f86444c2ac91068c870f9c16d86b48c471f3c57946218efa1e04588461ba6ba051a25dc77d0975171e0ea892889a317dc8fc86d102190dc63a691f8863f43842b090f28313062437042118fd2432c11b8ec081170c7c108830701160dc44a4896509730b9c2e3437184220c7c25c80b4863f08447f7810e84230c7c30d810f06ea0844183808b0fb6477c1b8862109ed0dc626883710675188617485a28c37469418f45f3883e08243a144f1882e103c547431f863e1e92023c4b90f1a2a240238abc863f1e8c2f983fb0f82472436483070116186c163841b08663be418f84f104860f7c1ed86168c370c1c045940f0f45)) (q (ReplayFast.packedGroup 6 0x373c168866d0fbe237441e46338fd208940d094250d060894a0c86328fd30894a12820d8316027a0ffc1ff041a0fd497b9425039218cc341c1f3013d18ce44a88ef11d623b449c8245059a0fa48fc934d257a0be41c686c90ed203e48ed41ff841a07240ff420d887e260431941ff87ea4bdc0ff88ef269a27c495e8dad00264da421b8553041a21bc02c8e3683ff0fd497b942503e61f5c1e3885910a20a143f441a1844a1a0c0df81a1283207b4a1281ff10ea1dfc1df94470f5907fe4948935072a20cc3f68a070fcd06860df9419132207b44a98925132a22ac0ff81a105f20e3487d4991823a2492341c991023a0674914822503da250c34183b324ee265c32e895913e24af400991928cbb062c07d865c932f12944614995815613024c8c9250f9e249a208c3a50111096603b88b6831b104418987b904b206321e4c0fb07923d624c7c3d927c918e60f68651118504ce2108c55036604cc31c446388c648ca4c6c0030c97192c38c871721a121fe08f812116f90c3e43f830f199d1916322945284a30aec12882be874726341d283a31115263644083ad1195258e86a871721ad1e2e0448b5103ce2d720e0d13f11060702368c78b0da22c02312c08901f6258a20ac4150c4a3e640ac8e788c4b056c0b78e56882b3e7483281571cfd102e0e58624860b169403883051f29101e20387cd082a1d82203c40b080e13024c5c3bf05a6230a4c2c8db05a61f6a464c0fd119125fe47f91ca92f71f3c42c46e992f624c215ac6e9056925ee42a89288fdf1fbc10d8fa702963dba3f7cfa102963da2301cfb51d5e05648764235846a38fc78e821b1e1908d611a8e35043a38ca11ac2350c051b1e36390a7043641ca363c2350452411228dc0050d8e1fbc74740b58a3602d468a4979a06639c40ac8f908e870ee43a1474987561d223a1c957130d0cce3a18332928b2514757426184c243aa4b9c5570ab23f2a4b8c5e910891e9608a87a492df3e440a58f6092cf047c68749658f1a003c2f8c5f10b5f1e042d7487f861e04745cc455d9ea615723c2c16f1f1915762ae8785029605947c647859cda053c72a47058f962e4a2e2c7cb163d146e05a870518f111862e287848043008498642538a3634841298d2912ca33dc43f8461096a334a43fc96717361d8e0df80188a37146c43f93208a3716a4990425392ca33dc00c932104a6046ca1f8b9b023e04746908cd30c1e10642f49377267619ec4b785a5135e1ddc473851b0ebe1d8c2c59319070925be990896519ee094c08d8019287e2e6c08f887f1a41094e0448d2900324c844b38b9b082e094c59180fb07d606e4a03882f1012368468e88631a4225b61d28c8a84a7259467b932111b203e469489671736105c0448019074a094c69081bf1915094e990896519ee17a499d860f10c6094a4b3d32112ca0d2467b43d387a6453a366c3e70d9925963e78d2883d303f40f44963811203fc59a493b8a2e147408b487f8bd241f2430c4b501111bde2f490908cab1bdc37c8cdc8c9319243938d0e8c97437c398911c8acb1df42b2457b8af6192c2ea462383960f9c8bd43c78c4621841e390c5158d188e49d8861078e2b1c3118ae710fe218c32a487f90c216a443f495f8afe0f7a1b7c5e506dd0f1e1e3893b95e21f2c57941a58c1a105c9c481a4878f06741e3893b142d0f1e4308863078d24ee56381bf15da047c57486d71062206c2cc895515b121fe43083c70caa2b1a1e3ca1715d62bcc0df837715da099c43040c5878e0312437c81f03e621b21e3c2e9044906561f6819504d103161e381f312720894175893b10fe24dc03b81bf03da0efc93281e71cc64a5c01a9285251e23940318f811fa23ba40628fd8878f0894175893b10fe0b1c3eb893703920eb40f683bf03ce0f1ca1287da8627072407d886f0625257649f91bf24cd039e07391310319256e3eb887f126e072403b81ed077e03ec1d088b79eb639a46a091c48967200c1e183bb096509368e983c3274d058e8ef808882c3261c0b181611ca9058e0b191e71e9d059e45b824d02de059c72248b79cb23edc0b28f508c034664300474d823e04845c1472b8a161d62367d1e51b12355c0a58d948cfb154c9ff43dd837e2d4a02bc20500ad0f465f58c0501e62d2202bc3dd07a2015c36493ce89434af4a1283f30bee1f0440787c326da2edc93583b524da10648c280590e9a128233bc87f015e1f8a30ac78d272516de4c0822483e716dc0f9425587be0e14367825483e707cc11245898a120892189c2f901f60c4a0c9c5e30a02064a296c2d50a59130e1228829040112b633b867d0eb1113639587dd0e4a1cdc893435da096088474041799eee10047824089916e05e45ba81850c2217a430a8ca50caa50fc37f9377098e11344ef88630ada022421684c3095907360c5921082f305e458381bb198a07342c4408b81160d724acc08b277507fe04581fe8033022c00c40678116019a45dc08b1175254e04593cc92a3022c6d2494f8116377a4a6c08b1bc5250e0458f0e9283022c705493d8116297a49dc08b185124e60458b6a926f022c53847df81161f7a49ac08b18d524c60458b0c925f022c64d492981163342493c08b199124960458cea9243022c5d5491581162aca482c08b19bd24060458d0491fb022c6a148ef81162b4a476c08b1701) (q (ReplayFast.packedGroup 6 0x3c600c809714c20b5c46c80f9096a25d453f85ab07d2079c8d78ab4811f006404b81f30bd63bdc01c82c90166023c5478a5514ce091416692331051023e00c8097096a49940f98ef70592030c28585eb0072023c5318a511502079c0028ee90162035c719408f896a106400c850b0c6217ac01c80b303e63bdc061808f012e236401e83f303061df42d58443022e0d5491f80f1065a3b5412a471f8032509455646e99f7243d40ac8eb2889b11343ee89630fba1c7439490d88d073c9c75280cd219519b6356806f0c1e462a28ac0d51cf9140e28a85028cbb118c72c416185be058232bc65717860b6c5fa465785ae0b7c61e416185c20b4463b414f828a00620a6c14f029a0582319c96f1ce1187630e816b02aa397a30ecfc702a23b1a099c3b902660eda0b3d0f921de1c9485d414f82ce36440a781591c95130e3b68db482df130c0b788148baf1ab4350849a8b8f15bc08f89be8b6f1f643e589671725134e2db84d3216d16de39b871f21e116b69c583228a632d1c600837717f113f6754821b2129056e1d684fc829b05340ad81571c9913f61d58bfe89a71c7485f44c39d7e056c72d44b18a0e44ea256c5e9010d0a3629f92c30575000628288bb117a000414643bf8b3224320fdc1c903da1eb40e481ed03f608944409425119a178c0c584f5095a235c4c9941902020efc9fc80af05a244ca256c1c90c3a4d4a0fdc1c903f51176256845c894b2d5452b8c4706ee30fa250c97f03d911562698286872f184448c432386460eb41d4839715050c8e3a48a4284b701b48dd41af8f9e22820d5c7cd03a624da0bcc8a1026f1f3c46f4087859e07b404384b52451021e17d81ed07f6021c144818902f204dc191825b239505e60c280870dfa0fec62a81ed075e472c95e822522520e7a043c421030a0bec0f68087075e472c95e832f02f1021e0f6808726da1152043c3fb18aa108404381af010606aa22ac4b52395021e6f38086887f12d4185c41909420c2a206c4b11b410f1626d9022871f03ec4b6435385aa0d4a136cd53078609b21c6c6e70e550e2e14e905487130bcc10182f486eb1f6401343538a0214c21a5c55d00310cfe08f811d17d90c4e08a810100323d6c184c309074e0e84461430990ca0e7444041018116226c46581011229022e04588c910950be617d841910ed0b3e11282878e22009a12dc0c50b45009e11280270032469400c942511be096c16d8fef1279096e00c825b1386226a12dc019284a237c45188cb07120be41f184050dc605f40e78429110a0ecc8088daf0ffe096449e825b27c109667f7801883cb0f8c1f5885c83430c24448418d871e24e405787be81771f3c135409b85a60d4a013c0270342026c0c681e50bee03d412c892711d222443b080bb118607b44bf84550b3e4af49b6877f020e0a1c26187cc850f04d40cb878d0b5a3d1a05dc30724ca249c1c688e911220ecc14387cd0b422194781807701764a5c73c4287924e1d843bf84c284b309641ce81d303da08941d989c305163bba12cc1d303f707b44cb41e5831a009c11291cb03da07940fd84a503f6472c12c893112a21b3212cc1fb12f6472c0fd84050d9907ee8e581ed124e224442e88c307d2168418941e5a39607b40f2892710ba230c1c680fb0762096443241e5a39607b425291cb03da0e748ac82e71bfa0f14442880910ce269c4cd8fef0ed217bc374808b1305063601381a1044a0b1c18c91cb031a07ec16f82d3050e0794435428783da22020f2c28703ca0b3c40f428785f2101437283ff12fa0a1c19f87d683f71b941ff91cb03da249c474885d11860e3417c81fb0f9a103416781e5050e0cfe121834b1a6a0cfa167c3eb062507ee0f0897d11b6079427e418da39607b416781fb05f2171c448885d07d205f407d818d0ec10c6627f813086131f3c22541fb91860b6c46b412783f64af204dc0270342089404d86e523f2472c0f6894f0766049c7fa80cb1cd200d4033830911d604d44c54309a396019c0f683b3129e032c7348035014a092c309813503620c5c32e82d30fad092e2e888e8824f07b405282e712b602bc3d680670f7e184c0d887e70fc64c341c5409b804e068404d91cb03da253c1d98225261e39a4066900b0a12027a04dc09b058e4d343b48127014a4af49b689430496195c0f688ff03a624043b089270efe167c1848135062f080405787cc86131e348e090f68497250c95e83b30496051c1ba878d2382166487b424ba6da184c18484e70361049e44a88e911da489c4a083e5257a07b407c812711d5026e04d889511d223b4913839105b607b48ac409b8136092c8e580668497092c03342cf924e0b6c44c424b828e074c06792bd0ec2249c44880f90f06092c461838d05f223541f48873062e4d32125c8ff0f1a0b3c2d690d28263171c2c7409b814a026c2ce8131239607b44a191588263029404d8613257a4db40d880ef061204c4964808f03da074c0ffc7611122080446d82850f99026e309947a804f068411281ff03da08940d081ff0c6610fc4d385510ed2175c01385b711de23ac7ab833e804f0894319843f05d610dc1c385510bae264c4d38769284a21e4a0c81a103fe10944768929125e24c44828935083a194407d83eb1bb22084413882505ee22cc40388ad10d24abc18c824b01361f9c013891b140e) (ReplayFast.packedGroup 6 0xd3e06c80db064639a206ac0d501b63aba0dbc423069e06da018c03105c60b7c5a840cf858e145473e80cf01b638ea2a5c2c70a1d145616380730a2914ee71483c68a531f2c5ff41c78f9e071a25cc52905c60b7c25c452989f202b4018c031172113e65fb82e11a0112e660780ad16a1129e163844089072174014890084ab030c04088e724fd030612a81c50181114e34283a6887f2b741688af488071f3c5e543a397ba0b8c16d80891c522efa1b3c3250dca08921b0c24f049202620edc7650f11045e3bd84b881d71e043be8cec81af035c16f82e105ae311206bc0d705ba0b8c5e040d789f22ffa064cbff17ee1bd460040418082126a060c1cf15a900c61708b46800b001473b803120ae035c0189057018200c482b91b501d6416434e803120ae372c00c87a720ba19d43af891301d2142408c84a70eaa17b406486c506ce157a075c0310d62216a064c75f22d500167e980c9000a44d448340c98926032206bc16b1fa50326018885a81831e7c82f4031815200c42488e7708ee414c028848320a214ec82c80c1005a199422980190fee12bc29440c19fa603240ae815108063c02054c54b0062124473b853b20b208f4827834d1c0a10fa018c03101ad019606180c100ca50fa018c0310b5202a2018c03120a611fc06b40318062164429d845f093602a689a80b08063169c2c8853b08be126c82c868d20a2001489a8f0100aa519444e88a506c200d4947904103b601ec6a080d103da017c08b83a31f2e3d94827803101d60ed42b383430152081a2c8c48b01af39dc06b80048a97417c29d879d20b114ee29984951ced14ce06b848f000914a68be91ee81af035c7e9443f9e0203247e944039eca005c7cb43dd80320ee44ab904e871f1f2c3ec8cf886171f3c31587d91c52094a130c1b9071d06a626e84d90c7e06a210ac21504c2438c2b090f684c3156413041599cd240340ac8f8485d70bac7e481511d910bae007816b02aa3982174c4471fae152a142c141088e491471e42659ab22be48b040c5800a02c406280d7019a3ba2062ce6301a238ca03fc59912a90166a1282eb013e031402c81ed05d61c44185802680b303140f982eb05d22edc935807f00b2023a03fc07f00320bac7728bb705d207cc78985eb018a16e403b8b4b070602cc09f927880ff099417582e903e63c4c062807f09ea02bc29d426580320bac9358bb705d207cc78980c500fe0b1c132828500b22d0a142c533015a180c5ec426585d649ac5db80c505d22f4402cc8d926ee100c02c92c910820cbc93340c58032099406281f3037e1efa132c0c503e60bac1748f1324d6354400c8083037e099405981f3174e1df42018371128e1e3479940c583e601fc17580c5087e00640df8b41050a0f7221fc1f305d21d8c5a140c585d614a406285eb176e3b9400c926b037e01dc1c182e903e60bac09f843f16d22dbc30a8b608a53006403b80af03e60ba4061807f09ea0bac93583711c7501fe17582e90b22006430e80af0a5207cc061807f037e2d2403b8b9d24d61bec2dd8e4080ff1874174852903e6030c2c880af00320bac163807f00ee16e203fcbc3169201fc604461d8032164417582e9013e300c0f980c3172a02ac301459185d60ba40628bcf0b222bdc0f98b63018631ec05680390c0701dc0df85b9a4d638c22c8c18b0a530bac04f44d38a52134c5c54529924214a45d68e290a522eb45ab942528322e5c5b38baf050a2e7a294c7cb175d13ce49f880d24cd0f961f2859089e31d7c29440df8376037a269c7cf175d037e05684f501be2004401913f10120c861908dda897312e40b082d5179912e60b08bfe86a321943e7883483ab182c1a8412987c60752087c4b9021d03c609480f082cf134c0b3428da3420a3217cc3af05f113b642a86388397072c36644e98c3a25e21cfc249073d130e36887fc8963073c32143058c1e0c1205cc0b918d912b61e686e08303174c0c044858bde130a1f4c6a10c410436256810c874f1bdc0434391895a4c5a1b1c3a7073a0e445ed4355802a13ca19dc4ed0b7213a20b7c16f0c050bfe91481ec859b42dc85e87292175014e3e180530f790b2699d814684ab2c740dd8b90848b0d8c2ac85571f6104a64b98fc50ac2448a00fc01f12d503ce7d583630ab64322078cfbf2212156c88640b7893a127c283880e811f023c4248b42811f02ac0568bd08073006401c84cb098d00e605b87cb01e202dc047834303e600e451c8485016605043c181290f1a3f0a01cc0f1016e023c1a18019012e07cc2f58ef70072030c16480b302823b843c18129146628ac17f8a2c81e307cc1f980f105924bdc38d8a3881e302dc0478019012e07cc2f580f1147228cc5158ef7007228b43fc80b281e302dc0478343003207cc2f584b101660504023878d246604a406b833b27ce398205bc08f003207cc2f58a3b016e13bc0798ac31dee00e41648631016616ac07840f3816e13ec55740f181e62ada05bc08f068607cc51d84f10032025c53185eb07e623640c184c726ee270c9a1913b11c22b0c55780b302820b740568129016e3eb47708a750552257a047c245151e106404780f1003213ec04b8a631df249949a18a8112960012122c7cb011d03c604787cb155d023e38f8019011e2a3452780f10486106446c803d07e612d44ba85ab1171))))) (q (q (q (ReplayFast.packedGroup 6 0x3cd2098c8db09ea080205dc09b011600648e581ed06120ee4805809f017613d418588da817702ec100409b8e22016404d411783ce0012045c08b00b21434388809b8cb6009a045c08b0a1a142404d8117026204d60e98018826314340f6850900320c240458f9b06e2026a08bc4ef10ca236c1008131003201dc09a83170f9a045c072413590ca01dc0f6820106e204d447480ad1cce4f9c77641358772108c432807711860e8474d8135041e092489a9332826b230c432889124e6148a098d229010e04c4093926506e216841ee4131803213bc432807701c30c5c0d5820111b6038408bc80128c61d8204dc50d239614340f6808b0a120064184809b013e3fd4173883f19b609ec917895d0cee3bba04dc50d03da0ee2045c09b0a1a0b1c045865b0261022e04d808b0a1a045c487894c822f0924163841f11ce00bc3cc40d584921e6204dc50d050d022e37885090a1a13bc04d808b0032045c0df80d4822f24e4168886c81ab035416887db0faa0324260408b894e022a06ac7f10fc620d4064c4a30191026e04581f30a121434167890f013d022e39f85090a1a026c3818701128647e48e5808a819318240568e2528e5022e0f6801923f20cdc08a808b01730ee47ad409b8a1a026c28685090b3a261405c850d0f9a080439f8761140e22d440484ed23f2217205cc4ff2395029e16d81a080fb14ac0ba8135133d017602e8eab01a63b1202ec0cb019a4342018c03105b60b7c2014031805e309406b8131177a005c163803100ba06fc03e82d700ee30fc2f491df185a255c1dc8747022e4d348fc87710eda04e4096820b088a1a74003407d883e2fe4600841723be2f741dc807d13864d348fc87710eda04e4096820b057e0af4003898f0f0e111c91d407d95ba218c130814680bb1a2c52b40318062017416b8a5680bb2914018c521005e309406b8131037e00c429881b6806300bc61281bf0a42035c09882d7094a06da017c0170842012401880c9017201f416b8077005e035c4f183c701fa0eb42cf93bd1ba220641f0880923624fe432b402f80fa0b7c06480a7040600bc714805c805f032405382c701aa17a401783ff02dd03560648e290d9201f417082df014e01240c280170dda1bf412980890ca2209c06a84f880fb032401880a70092005c163814f00fa080c56e81850bd200bc1ff86fd17ba475c41388ad02b605be25687c482b709240c286fd257605ba03ec14f019200c402480d71782056c56e8c81104e22b42f4819717ba01f40dbc267028d065e1fd91a50f8605be5fa86c910e22fda0adc0c90d7a029a0a7c2db0806029c0c280170dfa0324053820305c602e401880491c522b8c044839d0bd200bc1ff82f72652376205cc0a70032180c05c8a4505b6078451e40b98192029c00c801705be0b5c52b809501710326064888b05be237a064c04903da04c40188521014e005c18480c9044a083c40f83b9039903260f682df00ee0894461820f03ca21749ae828f028d00c60538049002e032416f8031026207b446f8225041e0c24461807710ba03ec1dc88b68063032416b82df0092005c2108031187e295c8ef807713c630b44ab83b9022f045c1e3413d93121d9c4384031814e080c12480c905c20b7c0248017030a38a41ff86fd0c0600c441d815b011201dc08bc0fb116d03260538049002e10840c282c7022e184409e8bf913c62b740a782491c5200bc37e832525762ffc60083a30dd62fd41f58ce91312029441084f901920d120a7c04b01ad04f616d8403022e38a40e34117814e0b1c098882304920d9a053c94d177a38a408b40938b3e3742024c017009225345de8563014e10fc0e485148093005c02481312396083c11240498c22012400c84790c0501260e981c900621af456e82d70a7500c606b820300b9005e00b80490a0e143400c80d7022e024c0e981c9037e017410180308127005c024850d022e035c12482c7012604f430881b6827b0edc00b80490a1a024c25c83231ddd024e1db80170092143408b85070032024c0a78423226a487c01e934f1bee16a40a24093802e0124286811701ae141c00c8203012647dc09e803111ca0c8c0ac848f0b523e147348597067d053e00b85bb00910356456887080bb2b741708b1c809301742b3804880bb0c648e540498092253c02e88e51cd2005c2c4801900ee2194171802680bb07b402481310126253c89a8095007a053c00c8313130e169c6fb4049929a04c412482c700ba159c024405d8a1e48a2024c94d026209244a7801705120b1c2878eef019639a423d849309224dd401a92972012403c8068f85251e012434685591fd211949568dd6802f005c4a68131129e092402e854b2452159c77780d32015017600b813101aa159c02e80932395035689a80d480bb005c098894d07620bfc21182fd032d005e00b9297076e0172067c0cf01a61ad4186855b0aae3ef2067c5b9019e156c2b08f38819f234476f405d802e01749a481470646164200bc5ed0b5218541db80cf069e05bc00b81448c2b17b42d4860f0032353c30145ed876e17b2301c60305be0b8454d45ed869e051c19185ec8c0720e452740d586460d3c06a900a8b231e342c88f3701a643ca2f6c78d0b2243ca2ddc5070b0116e679e8f470ab23b9a2c8c5af05be1c9a2b3c1ed0761145652282d114d1) (ReplayFast.packedGroup 6 0x4ac05d4087844a021c22a4127844a128403e4125914200641129425026d043e3e4803d022100ae0158e5c821739549128158820f16647c640ff81fe05ac6ff40ff80e605640ab878481071a248fc80ff00b2089404184cb0c62041c99e8ef9076a4c0a083d2bd0bee0fcc3e0854500b247e433d8183096a10644a38777024a1b2c1ec82a10afe1d7c1c5408381fe016434483f303060a2c6a88d250106041c20c930304ba1b2a083c0ff00b24af434485f707e6354404187c10306238499e83de820306fc2b740ff886e1a048c2402793861004388802703060a2c6a88083020203fc8fc4101a45207b400c89430b3a07fc0c685d10bb616540e040ff8dba107c8dc812d0272098a07acd09120238a43e58d0681e70ffc88d87c30cc21d7c2c240e1856a0e4206ec0590869029e2f482ca810f021c05340b984ae0f22053c0b9014e112c0bc876103a607b4455894303ce20d2053c0a7044a037478f81aa81bb05e405c876103a607b4455840709820b4c0e540a7844a029c2f783ff021d02e60bc8943005e06dc8e581ed077222dc03b87cf10c900ae0158eb0814f089403e808783e60682042c3e31032206c433888708e9011e02585a9030a011c3e78a96808f00644e191a5003215540c285ab011646c471486e324b20f341e58df308c245843089359085a4adc24487510eb21c3c15382e924420e14023407d810e265c053807d050e021405c84830c35029e04391cb13864b2427f8bb680fb049c0d7807d050e021c04280ff014e04549ae81470b260742053c07d01fe270c2fb840101ea1f048fc87690d92029c09488b10f9e18ac2ef8dcf04d502e60178085810e02141cd89430202045405c4085a57a4e344f8407d8f9e23f2033c2eb001d012604383f911fe00bc00c81bf03a62d1c5c383ad0bd63b8c02481fb249a38a42688dad24d62e2435b85d709ea2512024c02f011607ec9264031848a03ca017c02f0062270c112403180ea4d0c017c02f006203840f64031805e14bc0188067009207cc00b81f306463fd2024c067006204c40178617021614bc2f5801903e6060c024814305ae02744cf8135010a15b2033c02f0a5e0b42018c02f0c2e042c083852f07f218440f981b500fa0bb4099802f0c2e041c0f9810b0a5e06d403e82ed04f6012409884f3036500be018801903e600bc03380dd00ee06c41d881b3036a255c7fa41b583e60e220d9c5eb070602cc2d784388363019c21089e281bb04c430881f3005e06c4210891d0366513c052811b0b1a0374402881b05b205da0d8c3b11cd20d8c151406783e600c400c8309036a0ec417880771cd244d494b805f0362184c03342f1836a07cc1ba8864836b00640f98309006206d41788e6900ee0d42178d13526aa4a5a0dac1f30771050e5de923b18d900c60f980490062012407082d7097a012407082d7026217ac00c81f3036a31b4267819b1aa20bb47728bb70762050c9c685a502690b660f9895685af17ac308843a826b04d485c816b1d3504d60b4816d1d4504c690c913520e1038607081f3024f074c0bc40e183e6237c04381f310ca01dc024858f06121684932800505da50041dc8e78809304c40f98049026a049c04b801900ee074c0704127824e089209ac131012e07cc09a886482630b5c04b801903a6025c00c807707fa17ac0cd81f30c2204c426783b70646513c16c8eb90b52192216cc5a90f190b5e04b801903a607cc6008e290a510b460f983b6826344d450681b081c304c407041b7836e06aa040ccdb235a04fa032c08100c90b3e3be870684f3179c95541e783ce0ee49f0425989ba136477941738372047c303859904c203ec1d283bf02e60f0440c87952731083e1d583e4840311b429f837c83f71f6438241e58ed20e9a0f0c7cb1a05073e13c8b9282bb19343208bdf00a503ae075863682a33b440a8815d1f9e3dfca0591b2839b03f407f8ac8838f206c1df41b781f607ea0d5c95903430894a1280ba832f016421b4185803250940b741758f96012a0b7c04b0f9604ee025884d044a00e40b7813b239d05be460804b044a00e4512813b14722ab412c947314c220bc404885319022ad49bb84c70eea1b240448791149d04ee1a4822481ab092420f86fd117102be172841b01a9012e0918a9d02de048c54e813b147602bc21088a113c6289c0e78611003246941338d4f1be6012c5408abd0b1a1da43da40af914200640578ac30a1604ec1cb8a3a815f04ec51d80af02ea108c0918a9d114218440c281cf036612f45134185827628ec0ba88a1030a1af4513418582462a741f382e3151e10140c28393085106160918a9d015e2abc27d82e3014a456c444417582462a74450813b1476184400c81751c5246944e18a6300962a0451384b1156d05d656188a10032141c0918a9d14ea0b4c55787d10e1613ec86782f1012e289c0e7902c815f228409d8a3b0c22048c54e80190bce31b43178a75155e142c16980af15861c2c0ba87d11e52073c1788097144d05d609d8a3b114231b453a8711155e1f4438580af1df504ee09d825914c504ee557813b02462a7420488f9227e220c3f98d4c82df1f64561413b8276048e00c8aaf04b2298c0b78a3b284a2b0c4508039144e0fb40dd82dd24fa474c1e18123100505be1a488a082b70f2c1bc411785b2045a0a7c4d909b6)) (q (ReplayFast.packedGroup 6 0x5b41b14073811601cc00c812b03da01cc00c812b06c6022c0ac8aa705a604da039c0730f9e0dc45c4407384ce105c0b5807305e20dc40a387cf04c20d9c0b14371825a01cc182416b80e60bc4567826700e62ca41bb8b270f9e05ac1828b1482c72e2467d837719f905660398a1f00320d8c2c68aa9030a144c9e58481234a29ea039c07301bb270c00c4073811601d4039805902c60fcc06e841902b205043c68565016621fc7e180db1f6101ce3e78131011607b4039814686df2cbc696802919650d9e8ef8c9e86c7022c084434183a6072458a41598aca10e20aac10901fe05641a0815509261ebc7dc434181fe056408484930f5e403a0acd43302b10a2e145884306810d6e26d8edc86a3340c6238b1f1a2a112467c434f89ba3cb21a4c4d909c63cba1a2cedd1e5e0c3c27a887e867f105c3318658862b1b1c18a43138626003a19bc80b02650c963c686a30f121d941bd4321825606c20cdc14d03350c66229828684eb04b418241a5826208520b1c13103d901ce0398075171101ce3be8599023e06fc1bb940719f620c40b691df269a234c3f58c9f0ed215a41d287b708be06943588073093d03ce15083191a72058c596808301e5058e18c82a109de04b40b181ed1a61058e18c82530bc60a8400c8d390f720c845d28275082e34ac463816286430c641508d3904ae03ce3e780f28633140415087cb1a350a8627a82a0862f03ac00743159d1a39ea189c3d71f050c3620e814082a323ec0a8830b8f962cba0a8c6f50df22bfa0a4c78d02da18cc0a885f10fde397c0a48e50861312240844305a84a154404f430181662ce217fc3b90fca39a217ec0590ead0bde095813685e306fc0e48ace85d715c4491411d9442047458542d9883e094216bc12d0f850476090811d15a10b4e37183151be505ce6998b2f196605cc02542d1a062155c81042cb8efa012a060c0c106623bb215ac2dd188d0a8e849821b1d4d02ee05d822d042e3a52150c4fb04a50a6e43888a7116244fc415832081e703cc12984fb19dd03ce28084f51a01009e0798026814f029c013428b92e2009a032c065004d0a1e8c08026808f011c013426584ca009a133c267004d09fe2c1802684f319b401340b7816e009a135c35b004d00e601c802684c74584013425fa236009a12ec38d004d095e1a48026849714bc013424588c2009a11bc36f004d089630b8026842b0e0c0134207899e009a03ac075004d080e4ef802683ff4d2401341eda276009a0f3c975004d07466368026839750a401341c191b2009a0dbd43f004d06d69bb802683671bfc01341b1a386009a0d7c4c7004d06ae714802683434974013419ba4b2009a0c6d25b004d061e307802682f3189c013416d8b56009a0b5c5e5004d053630880268287141c01341378c5e009a09ac62d004d04ce3148026826317ac013412d8bd2009a095c5e7004d0426318802681df4b0c29f82be81ab09e4013406b8fb22a4a034ce9f1d12016c34c82068087009c2f3869b0c0100464318026801b009c2f583fd0336010c1fe8249001a107c3e48668801b009c47383b90406003402183fd252e00440c192ff0e9e193413f829d0c82025c2a680191bd201a404585d68087009c021844311ce0044104874f076201bc00682030b5601c2006c02707fa17ac0cd802700220034004806f00d6110c49d85a50b050036334801107fa060c00680150a3a042407780d5004e183c35586ad0b15035606a92fe80d301a40a34129a162009a082c5a9004d018e03191ba8087009c1fe90b080230044021802704060414013803526ea01ec2d480630d4e160a082c027006a239c1d9874f0406350403d806300e216ac96440698f1a05040348fbb218217fc171874c80d3050432480eb08c60b8c7d44043812e010c03480271c520ff42f585ab096e041421393590f81041601385ab07fa17ac0c1849b0c4e446c26f91f880d3009c021801111ce0ecc3a78097040601a4038c14702821e3410a4069804e38a42f58069108a4c9c408807109cd01a6013860f0bd6060c24e84b700e250bc2bd80132335010e013801111ce0ecc04b80190406095c2f58069096e11cc238845b08de41b471b913b07661d3c0a381410f1a17c402186e90d1e428a034c0270022239c1d9874f012e0064101825700d21a1c320869f0d521a9423381470282010c23b85ab26b238aca0682be8087053402186e91c6e10542d786671f763ae4851812111e501a601381290022239c1d9874f012e006410185eb00d2183c23481050eb6061c9644105804e183c2f58183089e145c242936b0baa03a4255810480d305040344129804e16ac2d4918b002a4b22093c549093900469b692bd11ce0ee46b9801082170af42ee82ba8057042c07f802a821703fc034816d02150236391823304323e9203cc457004d01a60ac80ff2869004601383fd011a060c124841f23720af415d801107020dec18080d504be01a41828922803b007400281271e61007600e823700f1049e10c82311d1101860308908824b111414d8ddc81773a0c110904c8137136426d90bf1e2a3c82043c759004640a48f4407da112086c74e4027844a026c03e8087044a13fc013407d824e0ee409281b7010e48a44a18f5b007a049c0439229128604940db8f5b24be3e1403e8147023e092a03ec22500fa) (q (ReplayFast.packedGroup 6 0x418410d9098809f00d419181430062010c03b813b00a243c406686b31e6a43e4a1b86f3009d014609d80510dea012a028c06b0275010e1798143095e3abc75b84d90d2200ec906889f117e1c84282403b80b6015474582a51c7100d61918035002e050c0188e9b216e00ec85f80770a0604ec0b387171c0642f457c801c8077050c85b803f216a00c474d84af0fea041401d8489008642cc32f86790f1e00b48f7801d2182223c04d869523d635ea01dce9b00a242dc0558ddd2176191c04d82cd117500d61918143006200fc0b08e9b216a42dc01a90bf1a5e43748f98ddc806b136403b80cd150e1b545364031828604ac0d8826b006a017c0188143007e04ac6a0845110f602c406d806105da1b9c04b92210076248c00f8619026d00ee0a18031006a017c22880db00c20bb404b922100e600fc13d891f007501860a18031006a017c22880db01aa0d1c12e8061010e4be45de837301a2223206dc2fd00b2018412e8347010e4be41b980d101b6223206ac23b1fb620b2058d425028d017e0a1848d011900d60a1810901aa00c4245805f028604ac09b880b006a2be4947938123d1017e2458031028604ac09b880b270200c40a1812b026e09ac06a84510916202c57c8035251e04640c2810101621c2c01f8373088a0494178805f044e087486b4125a52e07041f992a704bd04661799221024a36b422240f18efa078a06ac49503cd023635b86b90395017e4ed82171e363c6426e90a88063050c09581ed28024f9c0788031011a122c24a8d4110f6017c0a1803f006a4a5c947811905ea0a0406a4119828e01cc08c875105560c941c0832302e2067c1ad8fb4833f158418f84db1e6d05c67d9846321d5046608c87410d5e091c892878c811b00c40a1808d091a03c409587fb066d03c602f803105ca106c981930e811b00c46a0887b00be050c01f812b092e173c94780f105ca3564046822c81e300fc018805f1a8221ec0a184970b9e4a3c22c81471b3a023202fc143021200c402f82e501064c3a02fc1430062122c06783b707721bf402f40cf8ba6067c131405f80620ee48d282f48077384470784db125900c60788219007600fc0a1928f00f623942458459057e017c09c81b3028e033c0b88030819f0afc0a380cf02e30b6494a40f1843200ec01f81710286106c119928f00f62394245845905063dd402f81f704a2161c058822f01e218d2119c41b043200ec01f812b251e01ec472848b0506017c1288587006208b626682c8843311040a1812b0432202c0c64219a26a0862113d08b09b2425210cd297028600fc0b88497020a247c10c83b7057e04943d189230be5086648f817115f21112092c3b902490816910831282e3050c2468171008644d415f82930d42107c1604171825619cc0b840438272010a0fcc2bf083e0af41ec824f22ba02fa046c723011a08cc11390491eaa4112046c1f9011a08648578559214d07e684190730ab23e7a0f8c625027506ce09581ec807f13240d9803f03ce050c082853f0a3611c40958137029a3f7ca0680d10469072e09581ca836711cc34f8143025606cc0e5c0e9225e1b4c35d41b388fa11cc0a18673039505c64058136826708b40b84129a4423f7a01fc03f08e2079a011d221004500fe162824502521904233846b15f200fa07bc14305ed00fe389814304c6170c01f8205095207e40fb802506360c9c07b8365061a0eda094c14304da0b14122812b01d219fc40582631ac2174c099810523164b0c0d9853f025209cc7ba883a8253358409441b38256050c162824504da03a433f880b02660414961918b08fe358498c81b30253499419581291fad06ce0a1867f04da09ec0f883b904ba06cc39e8709089a0cc2136c12b04d90b160a1812b0d3e11cc33c80e904db2be489742658cba3ae2122c1e708fe041429f8ddd028609ec12282648477022c17e422d8a360d34749873706b905c63d5813a815702ac9ec8005046208cc75240ab815639e4002823b20cd02ae0558eb3045e3a6a055c22d25f9024e2ba814080230064041801103922c92008c019181232b41d0808300ee2c9407d88b704ae239c5ce8019070e2c946048cad18fe01dc07d83eb0156104c0b8811f1a4600440498d1e841f504439c87351d8107ce0df800e83d319ec27841bd837a25920ecc537037605ce25d84e082b30f349cf412f88360d8416240c7835e1b0c0ec4085937e1e043be80eb0caa31ba03ac6fd01ad00e603a8039165e0724557403980ea07cc01c81bf174d01d60c28085033a020c59780751a5a15542cc811f02da3e340a084b519660fac0b9407584ae2e9c03a81bf155d01d603a8cdd0a42020c25a836e80eb01d4042c257174d01d62aa83430f1a1e0400781bb01062cba039c07300ea01640ac8d2d010a32cc2d18cdd04ce34cc95f940f083a322460880c7174d0216183807500b204bc03a8059230901d60398d03041e01cc04581e900ea2cbc039804b03a60eac1b1858d035646946f98c5319661da416d80fb010a4ef460841e980e6012c107812b06c6022c5d3826d165e04dc0f68d3303d20b4c696426d9386083e136808b00ea00640398363035604146818c53174e02cc16d820e84db0d8c0b68019068201cc1b181ab020a340c68d8b2f18a634cc1d582db06de09b40b5c6c9050d01ce0cd807282b3) (ReplayFast.packedGroup 6 0x1b62018c7b10f521ecc01f8043035e06d401890770475010e02880190756010c02a816d00ba4adc354808b0ebe248c3ab804f0f7619143bb878d00e6016c8828e132216137402b8f3a80b701cc045875f12461d5c02787bb0c8a1ddc3c6805b222e386427180571e7d016e03984db09b2016a02ed34d074e04542618f7880b719143c6808b0ebe013c49187770f761d5c7a48e2300af15fc62a8961018501560459111224201cc3af92b712461aa488f84d9221101463718df3009f1d7c045892320ee1d4201fc051007e013c00c403f8f621e84028803e80a7046c0194051870e065a027d1a50fc900fe01f80438d6e0c643f2403f825a022c007815302be05a409b8fcb1ef63b340a691fc805b0c8c01d87cb074a1e843d88267011204b414383fb005a1e1c07686c318aa00940df803e805b0fec016820703e60092016c12d030e04dc016800e807f04b40c38137026a003c2b587870302123c6de85d480770eac1d68c00806b10842da8d9a80670f4c36c40318d7e07a2016c08b02de07240e985c5163900960e781fb09ed008e0da8146800b17ec566400383ce00c401f8003000a013a00ec7cb002b07240df8ad6800b050c00284cd035d001600180310642007400a80050266356404b8022800b009400e8015000a0ee41db8321020a051c01f8369250200b40198225040900ce03a8160805b060c02b9221041205846d54025803a00141dc84590c760ca4a3e401d864211640018031007e01cc012801d1c6e368c09483150a360edc1dc83f909b608d4061813912c20a7c3ab401d805a000c00e402d88b205b40958def00a500960d58d58803b13343a8400380b6050c244802d002a00ec00283b7000600c402885f50086015400e836b0bae4bcc4c6401d802a050c018803f095e4c1c00e802502c21b240194025806a02a41518717004901460218105005a051c03b82ca808717d401680050772050c24480150076000c018803f03ba4ea4983801d02c23aa474f84d9016a05840a1801500624c1c01f84af00861b24019937c805b04140a18489000600c401f84af030a01441ac878d0bea00b402e85d7237a038202ed30700ba01dc74c8e87042e3aaa02ec0eb05c201dc7548717006501460b68050805b04144dc816d005a014602681b4805b0d642fa8105030a050c2448003006204ac0418137029a202c0a088e305020954177812f065a00f407581d902921c844494003805a2be4001402da86e1b2433c803100b61aec1f491f300a2050c082869d005a0ae4703864b008606141ac899d010a4e8a02dc08b09120232028c67900621aec1f491f30286041434e80430572381c1ac899d01d6019402a805d1c8500b633c87110e321cc41f491f302863b0c11090ac800719e41ed8143091202341f48897286e0ae4703800304e600b4170810501d60cd4021402d80a20154028803f0e22016c02f8061218e424c86a8143091243348618299005a436c337852680bf017c00240618cfe1bb40fa8d63074d017e03b818480b7014411481430e664232028c03115f23a9a027c143093500ce38884ef0932126c02780a900fa19c46b28033111e47ac15192f30d0e014474f85271d11014610d908b044e35ea027c10323e63a9c8498679043614ca021c005050e0ee201dc5d30d2e098a01ac731017500760a18015006200141dc83b7083e0bec8a5803f093600747039307051212641a184af01ae02a403e8d65111e1c34034805504361cb4849402589fa02a200ec031007e01e40a18499000a0edc1dc82fb083e126c3398897070a147c081801525e604ac26285d5029a07e200ac005076e0ee417d82f3083e0f6c3cb40058062050c01a800505e60bd400a801d0612367c71b86fd20d9007601a800505e60bd4018803f00f2050c24c849b019e1bf41454015883e050c018803f054e082c10486db012203a422c80950932033c3358024800b00ec01a8015028600c402a82e1003a013c78a8503046208f400283e90d05007602a82e1006200fc00e820b0412015c021849b120602aa021c3e925e61e4c002823124de42da00ec41f1bba007400382bd0cf21a741e74015807600d40a180310e1600546ee875d003a19e435d869d008646dc210807701b2033402a80c30fa23ca2021c01d0572377200ac035006200fc03c814300864ea48df941b002a002402887e50a05014617d93ef06720fe408940438e1600d4018803f0286126c0558d5920da13341398091012e11341fb93c302c2030201dc035006200fc0a1803b0fca010c028805b0fea041402f80611a5e47cc1074061828600c401f803500761f94028805b0fea041402f804f1e2a0bec20f8209056207ac02b83df07f2074406b92211ccd017e17d82f3054e0aac491837c80b7010c3f282fb00b60bcc17a86fd1aaa060c9e0405b80b6017c3ae82111d420fa405e405f89b21c9474f405b9d5208ac11c821f1d0a3b2c1f48e9680a30eb41d48a9280870eb409d403b806a0d0c018803f02863abc756803b1d6e010c26c8e9b0e4a0b7c680403b9d5a3abc01d804f1e2a140a027cddd2076007201dc2f3055a0a9c144803b1c723a2c26d8699044500d601a82f305ea013c01882a704f617d471b404f806a0bd41918143006200fc0278ead21c243a4028805580ee04ea028c71d0e2e4394873827d11c6)))) (q (q (ReplayFast.packedGroup 6 0x1540c3847b00c302041a58115065e0e9a02ecdad0771016608f810680ab477c1dc40498b9227242438144808306140db801b08c6395403b85f080570554806401da42e14e40f2808880371e3400d800f030a0074090811f0392020c565401d8166072408e401b830a006c21c802b01060072015c0590106473a00dc78d0282006c7e18fb101b2034c73093e71dcd006e0a0878d030a3ec40a1802b1f96006c73084910f5e3f2200dc083003500ae249848f00cd006e06585811dcd005e1678576800f0124a0c800680270a9c015400780260ee400381ab12ed004e0cd800701164884084816d008e004c3d2807705fe06ac9874013800e022c0ff922100e6012400d81410bb2005c00987010e06043201ecd4110f5006e0458007021207fc910807300364f9c23f80410646402c80484db1ddd006e01e80070116042402381ff003601240348987083e005c96c8c9d0016126c35592b700a900f6003808b0212011c0b681ff00360124a05855300d2005c24d8dc90dfa00f202ac6cf12060cf2020c049083e4b6464e938b28b61d7c25f402b854a14fc009401b803611f41b1401b800e01cc045819b24420d8c24a801b00261d1473e401b83360d8c24a8007008e04140b686b71b8247dc2ec811306321d0a009c64f04b20f1477d400b870e16b43f240078016012400382e713863b92005c013076e0ee417d8049000e0b9c00589c3005e06948c5918d017e2edc2a04013801600bc0988013042a005e024841f0a7e005c2ec825b048e080200bc53f0092107c199924b0d52076a009c00b13860064017807301160c8c009847f020a15cc049814700c216bc8798fbb09ea0c3a009c00b0992270c00c802f034a00aa003c131000e085400b4007809204c4005801b0026085429f918d2376001a00dc01300160124036846b00de11a40778017083e0c9419940138016270c02483b7083e004c0378469073e042a009c3b70092002c4e1802f0262085420f801b00b9002e00583b907f201240d2806b00ca04c4009818903bd006e2ec8447027e0da415d801b04920272005c0490116002c48b81a500ca01ac009802f00aa010403887e500ea1f4c2ec844700f6140a03ac04900d60194017804100e200344e1807506fe0c0c0534071805e060c1fc854f11ea0a1202ac049034a022c0058917256e4d32005c1a500ca01ac00989c3005e012404582e700e2002c1dc87e500aa0a9c020807506490106161833280170124173806500d6270c017808b252e002c0208075976e04fa020c2fb07f2060c024829d0665002e1fc81830c8a002c0d6831d013a41dc020400b8016006c0cc4071834a01ac009802f243501960a389c3003200bc039808b076e0c8c0a0878d00ca05c40b68071014a4f9c03085af07a213d48794071833e0d1426d8fb480d7060c024808b07960f5420f883b0646005c15482ab00a9004e4e1804900260b9c77240138116042402481a5002e08244e1806b0116245c0c1816d00260ccc19283b9073e0fe428c4013938600240388049034a005c1048013005e060c04585d90f46056c35c817b1dc901c6045845c802f051c01783b7064605043c680172182118c7d4406b8092022c48b8009138601c470b806b049248ea038c209073e0af2035c08b076e0c8c02a4069828e01840de402b828200aa032c3b7064601c2024c363011601a403281ab05da1d64024802f0dc6027a034c6b7092a00b40328049005e022c0d5831905da0ee4767850280cb095c024c04900b210dc096918508320ed46d6830480930d8c0b680652442270c95e89f100924e32032c06b018601cc045812d035607b4176814700d20bac032406b83562ef2034cffb1dda137480140658186003c0788eec80c30edc191878d028201dc132405f8c0e047c2cc80fd0bc217f41dd803f288a1e6c206405d883e462c8c6828d07b202fa02dc073181d015e3c6831680ab01cc02a90e1069243c202ac14f069e43a2029c0731a0101465d9877d177500f601e93f10131013e2bc918c8077351468a89cb167d00d662e8d7480674e0c3ec81e08063318416d8d14805b00c41338033005a04ec1d6839917e100b601980310f9600d40168772806b048c1d6839917e500ce01880330f9600d4091935d075a2d4c01a80330f96048c1c3841926060eb45728031006a00cc3e58123075a09ac20c838726ba048c9818015182206bc364829b181100d60278033806600c401a802d153500d6018935d02760eb45a8813b070e106498183ad15c604ec1d280890b460b1c17d83ef00624d741c384192606473c1d68033006a1ec41ac81af23be1b2460a80fd0bc200ec5eb87e1179209dc495867d032a2084121913f066a501c0ab8d6880770a241ca82ef105e3fbc40493f904a500d668a8123075a308a019c3ab0f9e012a018c0310066014409d4033806a00cc01883ab073200ec3e58cca806b00c401987a90f420e1c0288055075600ec2088d0d0c0a477c1d38d070ede00d401281bf06ed00d6686824b006a014c58e405580a200c409d40518066013e3e5803b0095010e3ec87cb180100ce01887a90f420e1c0c283ad07320e9402184192606218412b87cb030a307457287cb17ce2d4c8ef8607023e00cc60b4043830a010c676808919ca204c302825723be1d340198ce080871f2c5f9403f86ae) (ReplayFast.packedGroup 6 0x17042ae84e90f8e003c322889701060d5402780b70369002600284190056004c0008179030e061430f801f04f2018c8dd83850aba002404188ae8057004c0088187029a01140a04013800205e40c38005030a020c009802b24c2045425a878d008211ec00f402b800a020c0bc8187030a053422391dd007a0512009c179030e00140c2814d0026111c0a08049096a497a009c00502b205e40c381850b82172407f802b24ea00dc947847b003e25a43c640018022061c0028185029a000408f804300ae004c00787cb00a1004e08d80050022061c0c2814d0c3e015400980c30b8e0cc477d4013802200140c3861f00aa12d420c88e7008e05641bd8013086d011e0a681870c8a0dac44b8b510f1607d406280471fbd015e008814d0f962e9202ac4fb28f1010e0028187029a118c00d4001802200140c3814d000200863be801a800300140c3814d0b9a106402180010bb201547188e7d01060ba41f88547256609bc13d808f00420d7c49f4055830e053401e40018086000472a4047829a4f9a000cf8b01e612bc0a6804708fe3e249f3849509163b5c7c78f8709b61ccc000404380860422023c005020e0612021c005030a01dc041816d096a04544998187029a3d747a780cd0bb23b4a008c187000a06140a680110072010c0038bbb00ae12d4044806101062cfa021c005030e02cc13a8d48807301cc69c4011830e001400880391a650046002818509f601540218047023e00440ea4047830e01b4180401185c2004403380048023061c002805500220b5417080430e22053400d80710c3e02bc5ec404380aa001402183ef07e601640344043808600140a681870022006c20c8047075e016402a8005010601a202cc2e10b61010e0a68005030e004400d80550e221734163808300ca01a41f780430b360d6417d83af0c8a111c236803d27aa281471e816d024d01560088187000a06140a685cd176a006c02e805516be020c56b8b5308920fb403b83ad173a0a3c00184d30c9a031c43e4055800a1c4402c841b029a0b94124894916ee0034087805480b30534061870b0ade078c77d401189f600140c28059015a0044035806d0dae20cc40380a1000a0164008806b00da061436b88330fda17e40378fef181101c60028185008601845f3406f815a0a6c05184ea80db061c2e082c91fde1b2414d8d2280d7001402c80ad09f6061c03581848023016405684fb030e00140c2801100d70c0436b8833100e0284033c08315c9004602c8779030e00140c2801105ba316c3a98061008630ca008c18b002201643bc84fb030e00140c2806b0086019c03080b918b501ae27d8187000a01ac0c2401180b21de427d8187000a06141638083002201a4021806ba7be075408f8ce680d302b40c38005030a01a41808ae51612166403b83a1006901a627d8067030e00140c2806118b6090460e4067830e00140c28cbf023e0752032c71105dd00460028083058e016405687790e22061c0a682e501861c2c77d81510df20214008804318d1004618380ad000a064c7f7801080c31b5c08f81c7106101663bc84fb030e00140c2814d176a1e045c2804316ee017402c82c701062b5c07d83eb09f600140c2814d01ce01dc5a9405d87ea001202cc14d030e00140c28779176a1e045c2804316ee0e9420c859900aa03e4023805916a6045c03b93bd05c21acc5af881d100e213c072823f014a03c40fe8f7480b305348b389a116a501560c38005030a05345da859903822b5c07d802909a62d4c0b682e11ee5011e21880048087001420c8187029a173448884d705f60fbc1d784471db2070c217400b85ba49f2002c047001601cc056800b008e053402e80048017002c02380ad0065002e0218005801600140168eee8017053406191f71b82002c15982a5056e0abc478400b8016061c0a685d9008e00141c0805900aa017691081bf01b901560058005030e05342ec838100aa061c02e87cf0c910176005800e80b3002c0c3814d0bb200140a3805902761d3407591f11f7501663e58054808701540a687cb2499002e0c380050f1a05342ec80c30086107c4c78059057a4e2c0038dc123ee002c47282f5001a04444c38772808700140c3878d029a030c00386451b8201542e6820b04120a9494793a924e202ac02187cf17fd01660a680c3030e1e3420f82b706490156003802d008e012c0df80550096061c2cc814680ab061c0a380470096047c02a8077006a05dc05688171362340a02ac043184500960038024808f001c0a68024800b053402a805d244201640bc806100ca00140308059029a011c0eb4005829a134c0028187028e1df400787b9029a17e42e0817d0f9e178407e802917122dc41fd83a704261da41978f6125c213547ae406580aa053403084d300ba48840c3814715ae2e4c025802907ce2ddc0f2803e80c3053402e922100aa061c0a380610096047c0328b1f0e9620c440d807f15c901960c3814700be3424696840907ce09843ec88cf197635148d28d1e80c301640bc858d029a01749108055030e051c3be800f0c7a1f3c030811f067e058c0d48f8a80c3011c3b940598212053402e9221030e051c04581430032018402c802480c301842498065029a01749108187028e05041b6800f0f3a0b42030c143029a017402a818700c101960a1814d00ba)) (q (ReplayFast.packedGroup 6 0xfbc92180090102502c922800b11ee0be4003400b8012020400083ef248606d40208007256e135a004c08104d60a42003c01b000605ca000c003000200bc01240018002001c2e28056800f1f3c3ec80548003002c0038147000207243e587d9001200340218d09005200fc0f28ca6801b00043e587d90392062c0464009801607247f78009002a1b2409e80328017001c0a3800103920f841f583e707da1f2c16b825f194e311c3b487750dda03d400a842b23e9001e082807c800b04b403c400181020724002800100d2001c40c880923ea3fbc027400780020724040806901fa167c9de801e8003001409680810392002c03080390bc2188c4e580290ed6046c4128147118a041400380008017001404087cf1fde0e9c143804f0ed21dbc2f188550cc22094462806f000f188c2cf80fd0a721b6408d8511028e0414233827e800b02040e4818b000a01a42f0859f01fa063c41288c5000e144c0a3826b013d0016016808103160f9c3e7806f007600c402c840b104e12c41e1885700c205ac1344003800a00440a1804f0006003c006800b00ee06ec040801727f2208489f94730045004600181bb001e02b400880131de9005e002800d000603f400b4013808e009a008c047033a000c0c58580801700b40028003001e037c02781e70b1a010c135800d037602b401a80651ba23fbc1f68062800b1f2c001800f0022103c00580051fde0072002c00303760034008800f0c16476427d80ad1066201c05087cb000a3022008c7cb000a00440228015000a000c0dd800f035e004c626401d801a000c135804318b600f462b40138d920072008c7cb000606ec0068005001e13ec056860b1fde0024364801118fe104c37c82d509ca211c29686df200220bc41985b30b7a0ef4404885f0fda242c0c8829706761cec0b2814b1ba61e740f740119fde239c00a400d82ea021a002c0030376003c01587150e5e150a001c00501060034010800d0006003c044819d00ea021c05680770a6a0152001c19d000a003403a802d001e0154a398831103606d4010808700ee000c3b6876f00ce022c717400d801e02b427d87cb009606fc0068833100e0284572400d8f960014007804b001a2c9436b826b0601003602581bf001e13ec056860b087a2bfc47383c705ba069c25980e2800b00143ec87cb163e060c09887cb0fb2003c27d80ad0c1606748fc934d0cf600340ba81bf00220e3c21e8c790092107c03680310ca61b04361805f0abe068c28b85b6801b0034008c13126860132006c7cb0fb23334040801923f21b240df800f27a620bc45487cb0fb20e3c0088d08800b003c305817f033a003402b808700f6014c03593d3105e20dc454807323f2004c3dc88750d92022402780610946477c03485df000a14942df405380e6014c02d8013833a01ec043826b0086004c059405b80ba003c0ce807b28e620cc403808701124d7c00f405380e6067403d800f1fde0124044804f00fe0322006c02d001e071420488f90f9e20cc89f880711063534006806b00aa01647f78049009e01c4042891a801b1f3c02a81c5005a102400788f9227e220c6a687cf00b247e49a686ed0d92013c029806f0eea018400680850621014e00788f9105e22a4008c5df1b9d003e008800f010600ca007c30b001d00e63e7806e802b0e3c027401380d20ddc039401181020044009820d0072005402540398376063c2cf826b0071004e00987cb1a5900e601981850376209440d803d01fa4ef4605403180620b8c15a40118022109401940119fde0064013808f00a6239c01c80110c1a139402d408f80121b247f787cb0066346c47383531911007616e83ed049a002a003c007003900c60038030811b001c1a8403b800e00ea045c00703e1022600382a0804f001c07940018002009a020c0070081021e003813a810b001c3bd4081800208da03fc007016901f6000820280f7001c92640798002063203ac007239d01ce0038d1480e3001c64b406f800e3512036c0070ddd01ae003881280d3001c6834067800e2cd2032c0071a79018e0038c5880c3001c044405f8002175202ec007188901660038c6080af001c58e4055800e2cfa028c00715a9013e0038252809b000409b404983061bf4006404780020bda022c00101ed010e00081a0808304b40ae400b8376002a00ac7cb002900f60dc805e806f001c026403380e600ca015c1bb0535008e0038c228043001c571401f800e2ffa00bc007182900560398aac802701cc695401180e6321a007c073165900260968e26800b103c3494001800200140c2814d001e002400a400f8002001c0a682950013020c00240018026005c00381870b82000416480230cf600140598011030a003c004816d0a7a1ddc08a916f0f8e3d82004c005030e00041fa8009083210d408480b30b8236341644013802e00140048419000e061c2e080010592008c33d83f50b9a187c3af8777086a10cc0b6810906da493c138801305dd005e00484b50009002600381870002004400487cb1a61002600381870b82000416486c901660044002814d003603ac29b84e10536105c00b800b1fde15f2000c0070022061c002814d004200ac0008179030e00140c2814d0012004c2cc8f8d0b8e40ca009c00511ce004c0a1926a8027001425a81790022061c0c285cd0b96) (q (ReplayFast.packedGroup 2 0xc269800100120704002800b001a003c0288ac9158a1acc3b580771ca600dc727400f800600342cf8009000a07247af8e4700ee04145a28029169900360018001001207040e6400b896a0002004c0090016020408a400b81060002004c00101060204004800b00020ebca0591b3036e001a005c0450002) (ReplayFast.packedGroup 0 0x8a0064000825700fa000c0008105000d000e040800104ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34262 : (runProg 6 (evenMask 217) (s34262,get4 s34262 0) p34262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h70 h72 h76 h80 h84 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R Z7429 u80 80),(R u1 Z3 1)⟩,⟨Z957,Z4694,Z957,Z957⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5372 u84 84) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2386 45),Z6486,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3613,Z7544,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1137 70),(R (R Z4990 u76 76) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u100 Z1854 100),(R Z5559 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3813,Z7761,Z478⟩,⟨(R u93 Z1292 93),Z5116,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2046 8),(R Z5728 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2817,Z7083,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4240,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨Z2236,Z6142,Z2236,Z2236⟩,⟨(R u60 Z3009 60),(R Z7293 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z7455 u80 80),(R u65 Z31 65)⟩,⟨Z995,(R Z4915 u76 76),Z995,Z995⟩,⟨(R u93 Z1591 93),(R (R Z5411 u84 84) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2454 64),Z6638,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u70 Z298 70),Z3647,Z7584,(R u70 Z298 70)⟩,⟨Z1178,(R Z5024 u76 76),Z1178,Z1178⟩,⟨(R u100 Z1870 100),Z5601,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2605 113),Z6821,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z522,Z3883,Z7820,Z522⟩,⟨Z1341,Z5160,Z1341,Z1341⟩,⟨Z2136,Z5803,Z2136,Z2136⟩,⟨(R u64 Z2848 64),Z7107,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z745,(R Z4420 u127 127),Z745,Z745⟩,⟨Z1427,(R Z5286 u103 103),Z1427,Z1427⟩,⟨(R u60 Z2261 60),Z6270,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7316,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3496,Z7489,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1015,(R (R Z4939 u76 76) u84 84),Z1015,Z1015⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6744,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3707,Z7641,(R (R Z349 u72 72) u103 103)⟩,⟨Z1198,(R (R Z5050 u76 76) u127 127),Z1198,Z1198⟩,⟨Z1951,Z5643,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4103 u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1359,(R Z5193 u84 84),Z1359,Z1359⟩,⟨Z2176,Z5843,Z2176,Z2176⟩,⟨Z2870,Z7148,Z2870,Z2870⟩⟩,⟨⟨Z783,Z4535,Z783,Z783⟩,⟨(R u29 Z1473 29),(R Z5316 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z6338 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7370,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z7513,(R u65 Z117 65)⟩,⟨Z1113,(R Z4962 u76 76),Z1113,Z1113⟩,⟨(R Z1787 u36 36),(R Z5505 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2523 49),Z6777,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3738,Z7697,(R u8 (R Z376 u6 6) 8)⟩,⟨(R u8 Z1220 8),(R Z5083 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1994,Z5689,Z1994,Z1994⟩,⟨Z2773,Z7060,Z2773,Z2773⟩⟩,⟨⟨Z578,Z4176,Z578,Z578⟩,⟨Z1390,Z5223,Z1390,Z1390⟩,⟨Z2209,Z5990,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z7198 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R Z5346 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6406,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,(R Z7406 u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7435 u80 80),(R u65 Z19 65)⟩,⟨Z979,(R Z4707 u127 127),Z979,Z979⟩,⟨(R u29 Z1556 29),(R (R Z5389 u84 84) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2396 45),Z6534,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,Z7568,(R u65 Z233 65)⟩,⟨Z1148,(R Z4996 u76 76),Z1148,Z1148⟩,⟨(R u100 Z1858 100),(R (R Z5565 u103 103) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2576 49),Z6806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z3824,Z7776,Z492⟩,⟨Z1309,(R Z5126 u127 127),Z1309,Z1309⟩,⟨(R u100 Z2068 100),(R Z5737 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2836 u103 103),Z7087,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4284 u84 84) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1414,(R Z5260 u103 103),Z1414,Z1414⟩,⟨Z2240,(R Z6174 u80 80),Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7298 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7462 u80 80),(R u1 Z37 1)⟩,⟨Z999,(R (R Z4921 u76 76) u84 84),Z999,Z999⟩,⟨Z1627,Z5426,Z1627,Z1627⟩,⟨(R Z2482 u128 128),Z6683,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z303 8),Z3672,Z7601,(R u8 Z303 8)⟩,⟨Z1182,(R (R Z5030 u76 76) u103 103),Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6825,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z531,(R Z4051 u76 76),Z7835,Z531⟩,⟨Z1345,(R Z5166 u103 103),Z1345,Z1345⟩,⟨Z2150,(R Z5813 u127 127),Z2150,Z2150⟩,⟨Z2852,Z7114,Z2852,Z2852⟩⟩,⟨⟨Z750,Z4455,Z750,Z750⟩,⟨(R u60 Z1431 60),Z5292,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u100 Z2273 100),(R Z6298 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7332,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7494,Z88⟩,⟨(R u93 Z1070 93),(R (R Z4945 u76 76) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6752,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z358 8),Z3715,Z7658,(R u8 Z358 8)⟩,⟨Z1202,Z5060,Z1202,Z1202⟩,⟨(R u70 Z1963 70),Z5658,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2734,Z6867,Z2734,Z2734⟩⟩,⟨⟨Z566,(R (R Z4118 u76 76) u127 127),Z566,Z566⟩,⟨Z1368,(R Z5199 u84 84),Z1368,Z1368⟩,⟨Z2182,(R Z5859 u127 127),Z2182,Z2182⟩,⟨Z2878,Z7159,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z788 8),Z4540,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1483 29),(R Z5323 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,Z7381,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7517,(R u65 Z127 65)⟩,⟨(R Z1119 u6 6),(R Z4968 u76 76),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u100 Z1800 100),(R Z5520 u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2527 49),(R Z6782 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3758,Z7701,Z406⟩,⟨Z1236,(R Z5094 u103 103),Z1236,Z1236⟩,⟨Z2000,Z5698,Z2000,Z2000⟩,⟨(R u126 Z2777 126),(R Z7068 u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z582,Z4200,Z582,Z582⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨Z2214,Z6006,Z2214,Z2214⟩,⟨Z2946,Z7211,Z2946,Z2946⟩⟩,⟨⟨Z906,(R (R Z4647 u103 103) u127 127),Z906,Z906⟩,⟨(R u29 Z1505 29),(R Z5352 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6422,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7439 u80 80),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R Z4720 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1566 29),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z6570,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u70 Z283 70),Z3633,Z7572,(R u70 Z283 70)⟩,⟨Z1166,(R Z5003 u76 76),Z1166,Z1166⟩,⟨(R u100 Z1862 100),(R Z5576 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2587 49),Z6811,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3854,Z7797,(R Z506 u76 76)⟩,⟨Z1327,(R Z5137 u127 127),Z1327,Z1327⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨Z2840,Z7091,Z2840,Z2840⟩⟩,⟨⟨Z694,Z4343,Z694,Z694⟩,⟨Z1419,Z5264,Z1419,Z1419⟩,⟨(R u60 Z2245 60),Z6202,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7303 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7468 u80 80),(R u1 Z44 1)⟩,⟨Z1003,(R Z4928 u76 76),Z1003,Z1003⟩,⟨(R Z1654 u128 128),Z5439,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6733 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z314,Z3679,Z7625,Z314⟩,⟨Z1187,(R Z5036 u76 76),Z1187,Z1187⟩,⟨Z1925,(R Z5628 u103 103),Z1925,Z1925⟩,⟨Z2628,Z6832,Z2628,Z2628⟩⟩,⟨⟨Z537,(R Z4071 u76 76),Z537,Z537⟩,⟨Z1350,Z5172,Z1350,Z1350⟩,⟨Z2155,(R Z5824 u103 103),Z2155,Z2155⟩,⟨Z2856,Z7121,Z2856,Z2856⟩⟩,⟨⟨(R Z772 u80 80),Z4500,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5298,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),(R Z6309 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7341,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7502,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4951 u76 76) u84 84) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1735 u36 36),(R Z5483 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2514 113),Z6760,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z362 8),Z3721,Z7665,(R u8 Z362 8)⟩,⟨(R u8 Z1207 8),Z5067,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1971,Z5675,Z1971,Z1971⟩,⟨(R u126 Z2762 126),Z6879,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z570,Z4147,Z570,Z570⟩,⟨Z1377,(R Z5204 u84 84),Z1377,Z1377⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨(R Z2887 u128 128),Z7177,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4591 u103 103),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1487 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3272 64),(R Z7398 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z7531,Z139⟩,⟨Z1125,(R Z4974 u76 76),Z1125,Z1125⟩,⟨(R u100 Z1846 100),Z5533,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2532 49),(R Z6789 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7708,(R u65 Z440 65)⟩,⟨(R Z1251 u72 72),Z5098,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2032,Z5718,Z2032,Z2032⟩,⟨Z2787,(R Z7072 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z586,Z4219,Z586,Z586⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨(R u126 Z2989 126),Z7224,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z927,Z4656,Z927,Z927⟩,⟨(R u93 Z1528 93),(R Z5359 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6450,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,(R Z7419 u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z7446 u80 80),(R u65 Z27 65)⟩,⟨Z991,(R Z4907 u76 76),Z991,Z991⟩,⟨(R u93 Z1580 93),(R Z5403 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2449 64),Z6606,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3641,Z7579,(R (R u70 Z294 70) u72 72)⟩,⟨Z1172,(R Z5007 u76 76),Z1172,Z1172⟩,⟨(R u100 Z1866 100),Z5587,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2591 49),Z6816,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3866,Z7808,(R Z511 u76 76)⟩,⟨Z1333,Z5142,Z1333,Z1333⟩,⟨(R u109 Z2115 109),(R Z5792 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z7098,Z2844,Z2844⟩⟩,⟨⟨(R u70 Z715 70),Z4403,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u60 Z1423 60),Z5279,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2252 60),Z6242,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),Z7309,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R Z7477 u80 80),(R u65 Z64 65)⟩,⟨Z1007,(R Z4933 u76 76),Z1007,Z1007⟩,⟨(R (R Z1658 u80 80) u128 128),Z5450,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),Z6737,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z340,Z3688,Z7636,Z340⟩,⟨Z1194,(R Z5042 u76 76),Z1194,Z1194⟩,⟨(R Z1947 u6 6),Z5634,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨(R u100 Z2666 100),Z6837,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z556,(R Z4087 u76 76),Z556,Z556⟩,⟨Z1355,(R Z5182 u127 127),Z1355,Z1355⟩,⟨Z2159,(R (R Z5834 u103 103) u127 127),Z2159,Z2159⟩,⟨(R u64 Z2860 64),Z7138,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z778,(R Z4524 u103 103),Z778,Z778⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5306 u127 127),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R Z6318 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7347,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,Z7506,(R u1 Z103 1)⟩,⟨Z1096,(R Z4957 u76 76),Z1096,Z1096⟩,⟨(R u100 Z1750 100),Z5495,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2518 113),Z6768,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3729,Z7678,(R u8 Z372 8)⟩,⟨Z1214,(R Z5073 u84 84),Z1214,Z1214⟩,⟨Z1983,(R Z5682 u103 103),Z1983,Z1983⟩,⟨(R u126 Z2769 126),Z7054,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z574,Z4167,Z574,Z574⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R Z2892 u128 128),(R Z7190 u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4619 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5339 u84 84) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6386,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7402 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3589,Z7540,(R Z165 u36 36)⟩,⟨Z1132,(R Z4980 u76 76),Z1132,Z1132⟩,⟨(R u100 Z1850 100),(R Z5541 u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3794,Z7719,Z459⟩,⟨(R u29 Z1255 29),(R Z5107 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2039 8),(R Z5724 u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2797,(R Z7076 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z591,Z4235,Z591,Z591⟩,⟨Z1406,Z5247,Z1406,Z1406⟩,⟨Z2229,Z6122,Z2229,Z2229⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨(R Z933 u84 84),Z4679,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5366 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6466,Z2382,Z2382⟩,⟨Z3355,(R Z7425 u80 80),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R Z7430 u80 80),(R u1 Z5 1)⟩,⟨Z959,Z4695,Z959,Z959⟩,⟨Z1553,(R (R Z5382 u84 84) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6502,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3614,Z7546,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1138 70),(R Z4991 u76 76),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u100 Z1855 100),(R Z5560 u103 103),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z480,Z3818,Z7769,Z480⟩,⟨(R u93 Z1293 93),Z5121,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),(R (R Z5731 u103 103) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2820,Z7084,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4250 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1411,Z5254,Z1411,Z1411⟩,⟨Z2237,Z6146,Z2237,Z2237⟩,⟨Z3018,(R Z7295 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R Z7457 u80 80),(R u65 Z32 65)⟩,⟨Z996,(R Z4916 u76 76),Z996,Z996⟩,⟨(R u93 Z1593 93),(R (R Z5414 u84 84) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2455 64),Z6658,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R (R u70 Z299 70) u72 72),Z3649,Z7586,(R (R u70 Z299 70) u72 72)⟩,⟨Z1179,(R Z5025 u76 76),Z1179,Z1179⟩,⟨(R u45 Z1873 45),Z5603,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),Z6822,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z524,Z3884,Z7821,Z524⟩,⟨Z1342,Z5161,Z1342,Z1342⟩,⟨Z2144,(R Z5806 u127 127),Z2144,Z2144⟩,⟨(R u64 Z2849 64),Z7110,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z746,Z4443,Z746,Z746⟩,⟨(R u60 Z1428 60),(R Z5287 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2264 u36 36),Z6278,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u60 Z3060 60),Z7321,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z7490,(R u65 Z69 65)⟩,⟨Z1042,(R (R Z4940 u76 76) u84 84),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6746,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3708,Z7647,(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,(R (R Z5053 u76 76) u127 127),Z1199,Z1199⟩,⟨Z1953,(R Z5646 u127 127),Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z6859,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4104 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1360,(R Z5194 u84 84),Z1360,Z1360⟩,⟨Z2177,(R Z5846 u127 127),Z2177,Z2177⟩,⟨Z2872,Z7150,Z2872,Z2872⟩⟩,⟨⟨Z784,Z4536,Z784,Z784⟩,⟨(R u29 Z1474 29),(R Z5318 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6341 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7375,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,Z7514,(R u65 Z118 65)⟩,⟨(R Z1116 u6 6),(R (R Z4965 u76 76) u127 127),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1788 u36 36),Z5510,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2524 49),(R Z6779 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3739,Z7698,(R u8 (R Z377 u6 6) 8)⟩,⟨(R u8 Z1221 8),(R Z5084 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1996,Z5693,Z1996,Z1996⟩,⟨(R u126 Z2774 126),Z7061,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z579,(R Z4187 u127 127),Z579,Z579⟩,⟨Z1391,Z5226,Z1391,Z1391⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R Z7200 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4634 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5347 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6410,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3318,(R Z7408 u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7436 u80 80),(R u65 Z20 65)⟩,⟨Z980,(R Z4708 u127 127),Z980,Z980⟩,⟨(R u29 Z1557 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2397 45),Z6538,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7569,(R u65 Z239 65)⟩,⟨Z1154,(R Z4997 u76 76),Z1154,Z1154⟩,⟨(R u100 Z1859 100),Z5567,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2577 49),Z6807,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z502,Z3829,Z7783,Z502⟩,⟨Z1315,Z5132,Z1315,Z1315⟩,⟨Z2070,Z5738,Z2070,Z2070⟩,⟨(R (R Z2837 u103 103) u127 127),Z7088,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z671,(R Z4296 u84 84),Z671,Z671⟩,⟨Z1415,Z5261,Z1415,Z1415⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7299 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R Z7463 u80 80),(R u1 Z38 1)⟩,⟨Z1000,(R Z4922 u76 76),Z1000,Z1000⟩,⟨Z1637,(R Z5430 u127 127),Z1637,Z1637⟩,⟨(R Z2483 u80 80),Z6690,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z308 8),Z3674,Z7606,(R u8 Z308 8)⟩,⟨Z1183,(R (R Z5031 u76 76) u103 103),Z1183,Z1183⟩,⟨(R u109 Z1917 109),Z5621,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6827,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z533,(R Z4052 u76 76),Z7844,Z533⟩,⟨Z1347,(R Z5167 u103 103),Z1347,Z1347⟩,⟨Z2151,(R Z5819 u103 103),Z2151,Z2151⟩,⟨Z2853,Z7116,Z2853,Z2853⟩⟩,⟨⟨Z767,(R Z4467 u127 127),Z767,Z767⟩,⟨(R u60 Z1432 60),Z5293,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u100 Z2279 100),(R Z6302 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3066 60),Z7334,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7495,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R (R Z4946 u76 76) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6753,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3716,Z7661,(R u8 Z359 8)⟩,⟨Z1203,Z5061,Z1203,Z1203⟩,⟨(R u70 Z1966 70),Z5659,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2750,Z6870,Z2750,Z2750⟩⟩,⟨⟨Z567,(R (R Z4119 u76 76) u127 127),Z567,Z567⟩,⟨Z1369,(R (R Z5200 u84 84) u103 103),Z1369,Z1369⟩,⟨Z2183,(R Z5865 u127 127),Z2183,Z2183⟩,⟨Z2879,Z7165,Z2879,Z2879⟩⟩,⟨⟨Z789,(R Z4550 u127 127),Z789,Z789⟩,⟨(R u93 Z1484 93),(R (R Z5326 u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7386,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3568,Z7518,(R u65 Z128 65)⟩,⟨(R Z1121 u6 6),(R Z4970 u76 76),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u100 Z1801 100),Z5527,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2528 49),(R Z6785 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3759,Z7703,(R u1 Z408 1)⟩,⟨Z1242,Z5095,Z1242,Z1242⟩,⟨Z2001,(R Z5701 u127 127),Z2001,Z2001⟩,⟨(R u126 Z2778 126),(R Z7069 u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z583,Z4208,Z583,Z583⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨Z2218,Z6014,Z2218,Z2218⟩,⟨(R u60 Z2962 60),Z7212,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z907,(R (R Z4648 u103 103) u127 127),Z907,Z907⟩,⟨(R u29 Z1506 29),(R Z5354 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6426,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,(R Z7415 u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R Z7440 u80 80),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R Z4904 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5398 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u70 Z290 70),Z3635,Z7573,(R u70 Z290 70)⟩,⟨Z1167,(R (R Z5004 u76 76) u103 103),Z1167,Z1167⟩,⟨(R u100 Z1863 100),Z5577,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3856,Z7801,(R Z507 u76 76)⟩,⟨Z1328,Z5139,Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R Z5746 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z7092,Z2841,Z2841⟩⟩,⟨⟨(R Z695 u6 6),Z4352,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u60 Z1420 60),(R Z5267 u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2246,Z6210,Z2246,Z2246⟩,⟨(R Z3051 u127 127),(R Z7305 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R Z7470 u80 80),(R u1 Z45 1)⟩,⟨Z1004,(R (R Z4929 u76 76) u103 103),Z1004,Z1004⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5442 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6734,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z315,Z3680,Z7633,Z315⟩,⟨Z1191,(R Z5037 u76 76),Z1191,Z1191⟩,⟨Z1936,(R (R Z5631 u103 103) u127 127),Z1936,Z1936⟩,⟨(R u60 Z2646 60),Z6833,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z550,(R Z4076 u76 76),Z550,Z550⟩,⟨Z1351,Z5173,Z1351,Z1351⟩,⟨Z2156,(R (R Z5827 u103 103) u127 127),Z2156,Z2156⟩,⟨(R u64 Z2857 64),Z7122,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4512 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5299,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6311 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7344,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,Z7503,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R Z4952 u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1736 u36 36),(R (R Z5487 u103 103) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2515 113),Z6761,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3722,Z7671,(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z5068,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1978,Z5676,Z1978,Z1978⟩,⟨Z2763,(R Z7038 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z571,Z4148,Z571,Z571⟩,⟨Z1380,(R (R Z5207 u84 84) u127 127),Z1380,Z1380⟩,⟨Z2188,Z5962,Z2188,Z2188⟩,⟨(R Z2888 u128 128),Z7181,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z794 8),Z4599,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1489 93),(R Z5334 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6370,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3273 64),(R Z7399 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z7533,Z141⟩,⟨(R u70 Z1127 70),(R Z4975 u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u100 Z1847 100),(R Z5534 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2549 113),(R Z6791 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7710,(R u65 Z446 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5101 u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2033,Z5719,Z2033,Z2033⟩,⟨Z2791,(R Z7073 u80 80),Z2791,Z2791⟩⟩,⟨⟨Z588,(R Z4223 u103 103),Z588,Z588⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨(R u126 Z2990 126),Z7231,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z930 u84 84),Z4659,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1529 93),(R (R Z5362 u84 84) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6454,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3341,(R Z7421 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7451 u80 80),(R u65 Z28 65)⟩,⟨Z992,(R Z4910 u76 76),Z992,Z992⟩,⟨(R u93 Z1581 93),(R Z5404 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2451 64),Z6614,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3642,Z7580,(R (R u70 Z295 70) u72 72)⟩,⟨Z1173,(R Z5008 u76 76),Z1173,Z1173⟩,⟨(R u100 Z1867 100),Z5593,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2602 113),Z6818,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3868,Z7810,Z512⟩,⟨Z1335,Z5143,Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z5795 u103 103) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2845 64),Z7099,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4404,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1424,Z5281,Z1424,Z1424⟩,⟨(R u60 Z2254 60),Z6246,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),Z7312,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R Z7481 u80 80),(R u65 Z65 65)⟩,⟨Z1008,(R (R Z4936 u76 76) u127 127),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5453 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6740,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z343,Z3689,Z7637,Z343⟩,⟨Z1195,(R Z5043 u76 76),Z1195,Z1195⟩,⟨(R Z1948 u6 6),(R Z5637 u127 127),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6841,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z557,(R Z4095 u76 76),Z557,Z557⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨Z2160,Z5838,Z2160,Z2160⟩,⟨Z2863,Z7139,Z2863,Z2863⟩⟩,⟨⟨(R u8 Z779 8),Z4527,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1468 29),(R Z5309 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),(R Z6323 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 Z3202 126),Z7351,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7507,(R u1 Z104 1)⟩,⟨Z1102,(R (R Z4958 u76 76) u103 103),Z1102,Z1102⟩,⟨(R u100 Z1752 100),(R Z5498 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2519 113),Z6771,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z373 8),Z3733,Z7679,(R u8 Z373 8)⟩,⟨(R u8 Z1215 8),(R Z5075 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1984,(R Z5683 u103 103),Z1984,Z1984⟩,⟨Z2770,Z7056,Z2770,Z2770⟩⟩,⟨⟨Z575,Z4171,Z575,Z575⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨Z2893,(R Z7191 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4625 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5340 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6390,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7403 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3591,Z7541,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u70 Z1133 70),(R (R Z4983 u76 76) u103 103),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u100 Z1851 100),(R Z5551 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2553 113),Z6797,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,Z3799,Z7725,Z471⟩,⟨(R u93 Z1281 93),Z5110,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2040 8),(R Z5725 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2807,(R Z7078 u80 80),Z2807,Z2807⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨Z2231,Z6130,Z2231,Z2231⟩,⟨(R u60 Z3002 60),Z7281,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z934,Z4680,Z934,Z934⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5367 u84 84),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2383 45),Z6467,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,(R Z7426 u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3394,(R Z7431 u80 80),(R u1 Z15 1)⟩,⟨Z960,Z4696,Z960,Z960⟩,⟨(R u29 Z1554 29),(R Z5383 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6510,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3615,Z7559,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1140 70),(R Z4993 u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u100 Z1856 100),(R Z5561 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2558 113),Z6802,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z483,Z3821,Z7770,Z483⟩,⟨Z1304,Z5122,Z1304,Z1304⟩,⟨(R Z2051 u36 36),Z5733,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7085,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4251 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,(R Z5257 u127 127),Z1412,Z1412⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨Z3025,(R Z7296 u80 80),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R Z7459 u80 80),(R u65 Z34 65)⟩,⟨Z997,(R Z4917 u76 76),Z997,Z997⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨Z2457,Z6681,Z2457,Z2457⟩⟩,⟨⟨Z300,Z3651,Z7597,Z300⟩,⟨Z1180,(R (R Z5028 u76 76) u127 127),Z1180,Z1180⟩,⟨(R u45 Z1886 45),Z5604,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z6823,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z528,Z3885,Z7825,Z528⟩,⟨Z1343,(R Z5164 u127 127),Z1343,Z1343⟩,⟨Z2145,Z5807,Z2145,Z2145⟩,⟨Z2850,Z7111,Z2850,Z2850⟩⟩,⟨⟨Z747,Z4451,Z747,Z747⟩,⟨(R u60 Z1429 60),(R Z5288 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2269,Z6282,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7326,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7492,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z4941 u76 76) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6748,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3710,Z7653,(R (R Z351 u72 72) u103 103)⟩,⟨Z1200,(R Z5057 u84 84),Z1200,Z1200⟩,⟨(R u70 Z1960 70),(R Z5649 u127 127),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2720 113),Z6861,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4106 u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1362,(R Z5195 u84 84),Z1362,Z1362⟩,⟨Z2178,(R Z5849 u127 127),Z2178,Z2178⟩,⟨Z2873,Z7152,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z785 8),Z4538,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1476 29),(R Z5321 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),(R Z6342 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7377,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,Z7515,(R u65 Z125 65)⟩,⟨Z1117,(R Z4966 u76 76),Z1117,Z1117⟩,⟨(R Z1789 u36 36),Z5516,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2525 49),(R Z6780 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z378 8),Z3741,Z7699,(R u8 Z378 8)⟩,⟨Z1229,(R (R Z5087 u84 84) u127 127),Z1229,Z1229⟩,⟨Z1998,Z5694,Z1998,Z1998⟩,⟨(R u126 Z2775 126),Z7062,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z580,Z4195,Z580,Z580⟩,⟨Z1392,(R Z5227 u103 103),Z1392,Z1392⟩,⟨Z2211,Z5998,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z7203,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R Z4635 u103 103),Z883,Z883⟩,⟨(R u29 Z1502 29),(R Z5348 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6414,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R Z7409 u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R Z7437 u80 80),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R Z4718 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z6541,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u70 Z281 70),Z3620,Z7570,(R u70 Z281 70)⟩,⟨Z1155,(R Z4998 u76 76),Z1155,Z1155⟩,⟨(R u100 Z1860 100),(R Z5571 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2578 49),Z6809,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z503,Z3830,Z7785,Z503⟩,⟨Z1318,Z5133,Z1318,Z1318⟩,⟨(R u100 Z2073 100),Z5739,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7089,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4300 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7300 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z7464 u80 80),(R u1 Z39 1)⟩,⟨Z1001,(R Z4923 u76 76),Z1001,Z1001⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨(R (R Z2484 u80 80) u128 128),Z6694,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z309 8),Z3675,Z7608,(R u8 Z309 8)⟩,⟨Z1184,(R (R Z5032 u76 76) u103 103),Z1184,Z1184⟩,⟨(R Z1920 u103 103),(R Z5624 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z6830,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z534,(R Z4056 u76 76),Z7846,Z534⟩,⟨Z1348,(R Z5168 u103 103),Z1348,Z1348⟩,⟨Z2152,(R (R Z5822 u103 103) u127 127),Z2152,Z2152⟩,⟨(R u64 Z2854 64),Z7119,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z768,Z4492,Z768,Z768⟩,⟨(R u60 Z1433 60),Z5294,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6306 u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3067 60),Z7335,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,Z7496,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z4947 u76 76) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,(R Z5480 u127 127),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6757,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3718,Z7662,(R u8 Z360 8)⟩,⟨(R u8 Z1204 8),Z5062,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1969 70),(R Z5662 u127 127),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R Z2755 u62 62),Z6872,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z568,Z4123,Z568,Z568⟩,⟨Z1370,(R Z5202 u84 84),Z1370,Z1370⟩,⟨Z2184,Z5883,Z2184,Z2184⟩,⟨Z2882,Z7168,Z2882,Z2882⟩⟩,⟨⟨Z790,(R Z4551 u127 127),Z790,Z790⟩,⟨(R u93 Z1485 93),(R Z5329 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6358,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7390,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,Z7523,(R u65 Z129 65)⟩,⟨Z1122,(R (R Z4971 u76 76) u103 103),Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z5528,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6786 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z429,Z3760,Z7705,Z429⟩,⟨(R (R Z1248 u72 72) u84 84),Z5096,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2002,(R Z5704 u127 127),Z2002,Z2002⟩,⟨(R u126 Z2780 126),(R Z7070 u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z584,Z4211,Z584,Z584⟩,⟨Z1396,Z5231,Z1396,Z1396⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨(R u126 Z2978 126),Z7215,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z908,Z4651,Z908,Z908⟩,⟨(R u29 Z1508 29),(R Z5357 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6434,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3335,(R Z7417 u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7442 u80 80),(R u65 Z25 65)⟩,⟨Z988,(R (R Z4905 u76 76) u84 84),Z988,Z988⟩,⟨(R u29 Z1568 29),(R Z5399 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6586,Z2435,Z2435⟩⟩,⟨⟨(R u70 Z292 70),Z3637,Z7574,(R u70 Z292 70)⟩,⟨Z1169,(R Z5005 u76 76),Z1169,Z1169⟩,⟨(R u100 Z1864 100),(R Z5580 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2589 49),Z6813,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3860,Z7803,(R Z508 u76 76)⟩,⟨Z1329,(R Z5140 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2090 45),(R Z5749 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2842 64),Z7093,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4367 u127 127),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1421,(R Z5277 u103 103),Z1421,Z1421⟩,⟨(R u60 Z2248 60),(R Z6234 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7307,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3465,(R Z7472 u80 80),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1005,(R Z4931 u76 76),Z1005,Z1005⟩,⟨(R (R Z1656 u80 80) u128 128),Z5448,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z6735,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z316,Z3682,Z7634,Z316⟩,⟨Z1192,(R Z5038 u76 76),Z1192,Z1192⟩,⟨Z1945,Z5632,Z1945,Z1945⟩,⟨(R Z2651 u36 36),Z6834,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z551,(R Z4079 u76 76),Z551,Z551⟩,⟨Z1353,Z5174,Z1353,Z1353⟩,⟨Z2157,(R Z5828 u103 103),Z2157,Z2157⟩,⟨(R u64 Z2858 64),Z7124,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4519,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5302 u127 127),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2300 45),(R Z6314 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3072 60),Z7345,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3530,Z7504,(R u1 Z101 1)⟩,⟨Z1091,(R Z4954 u76 76),Z1091,Z1091⟩,⟨Z1737,Z5489,Z1737,Z1737⟩,⟨(R u113 Z2516 113),(R Z6764 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z370 8),Z3724,Z7673,(R u8 Z370 8)⟩,⟨(R u8 Z1211 8),Z5069,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1980,(R Z5679 u127 127),Z1980,Z1980⟩,⟨Z2764,Z7039,Z2764,Z2764⟩⟩,⟨⟨Z572,Z4155,Z572,Z572⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R Z2890 u128 128),(R Z7188 u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z795 8),Z4603,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1490 93),(R Z5335 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6374,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 Z3274 64),(R Z7400 u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3575,Z7535,(R u8 Z147 8)⟩,⟨Z1128,(R (R Z4978 u76 76) u127 127),Z1128,Z1128⟩,⟨(R u100 Z1848 100),Z5537,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,Z7712,(R u65 Z447 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5104,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2034 8),Z5720,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2795,(R Z7074 u80 80),Z2795,Z2795⟩⟩,⟨⟨Z589,Z4232,Z589,Z589⟩,⟨Z1403,Z5243,Z1403,Z1403⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨(R u126 Z2991 126),Z7235,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4671 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5364 u84 84),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2364 109),Z6458,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,(R Z7423 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3436,(R Z7453 u80 80),(R u65 Z29 65)⟩,⟨Z993,(R Z4912 u76 76),Z993,Z993⟩,⟨(R u93 Z1582 93),(R (R Z5407 u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2452 64),Z6622,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3644,Z7581,(R (R u70 Z296 70) u72 72)⟩,⟨Z1175,(R (R Z5011 u76 76) u127 127),Z1175,Z1175⟩,⟨(R u100 Z1868 100),Z5594,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2603 113),Z6819,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z518,Z3875,Z7813,Z518⟩,⟨Z1336,Z5144,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5798,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7101,Z2846,Z2846⟩⟩,⟨⟨Z724,Z4408,Z724,Z724⟩,⟨Z1425,(R Z5284 u127 127),Z1425,Z1425⟩,⟨Z2255,Z6254,Z2255,Z2255⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7313,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3493,(R Z7484 u80 80),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1009,(R (R Z4937 u76 76) u84 84),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z6741,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3690,Z7638,(R Z347 u72 72)⟩,⟨Z1196,(R (R Z5046 u76 76) u127 127),Z1196,Z1196⟩,⟨(R Z1949 u6 6),Z5639,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4099 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1357,(R Z5186 u127 127),Z1357,Z1357⟩,⟨Z2162,Z5839,Z2162,Z2162⟩,⟨Z2867,Z7143,Z2867,Z2867⟩⟩,⟨⟨Z780,Z4531,Z780,Z780⟩,⟨(R u29 Z1470 29),(R Z5313 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R Z6326 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7362,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,Z7509,(R u65 Z115 65)⟩,⟨Z1106,(R Z4960 u76 76),Z1106,Z1106⟩,⟨Z1763,Z5499,Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6772,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 (R Z374 u6 6) 8),Z3735,Z7680,(R u8 (R Z374 u6 6) 8)⟩,⟨(R u8 Z1217 8),(R Z5077 u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1987,(R (R Z5686 u103 103) u127 127),Z1987,Z1987⟩,⟨(R u126 Z2771 126),Z7057,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z576,Z4172,Z576,Z576⟩,⟨Z1388,Z5218,Z1388,Z1388⟩,⟨Z2205,Z5982,Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R Z7194 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5341 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z6394,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3284 64),(R Z7404 u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z194,Z3594,Z7542,Z194⟩,⟨Z1134,(R Z4986 u76 76),Z1134,Z1134⟩,⟨(R u100 Z1852 100),Z5554,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2554 113),Z6798,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z472,Z3800,Z7734,Z472⟩,⟨(R u93 Z1286 93),Z5111,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R Z5726 u103 103),Z2044,Z2044⟩,⟨Z2809,(R Z7080 u80 80),Z2809,Z2809⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4238,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1408,(R Z5250 u103 103),Z1408,Z1408⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨(R u60 Z3005 60),Z7285,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z936,(R Z4691 u127 127),Z936,Z936⟩,⟨(R u93 Z1534 93),(R Z5368 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),Z6470,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3359,(R Z7427 u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7432 u80 80),(R u1 Z18 1)⟩,⟨Z962,(R Z4706 u127 127),Z962,Z962⟩,⟨(R u29 Z1555 29),(R Z5385 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6518,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,Z7567,(R u65 Z232 65)⟩,⟨Z1143,(R (R Z4994 u76 76) u103 103),Z1143,Z1143⟩,⟨(R u100 Z1857 100),(R Z5562 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2575,Z6804,Z2575,Z2575⟩⟩,⟨⟨Z491,Z3823,Z7774,Z491⟩,⟨Z1307,Z5123,Z1307,Z1307⟩,⟨(R u100 Z2067 100),Z5734,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2835 u127 127),Z7086,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4252 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨Z3045,(R Z7297 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R Z7461 u80 80),Z35⟩,⟨Z998,(R (R Z4920 u76 76) u127 127),Z998,Z998⟩,⟨(R u64 Z1624 64),Z5425,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2466,Z6682,Z2466,Z2466⟩⟩,⟨⟨(R u8 Z302 8),Z3671,Z7599,(R u8 Z302 8)⟩,⟨Z1181,(R (R Z5029 u76 76) u103 103),Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R Z5607 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6824,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z529,Z3890,Z7833,Z529⟩,⟨Z1344,(R Z5165 u103 103),Z1344,Z1344⟩,⟨Z2146,(R Z5810 u127 127),Z2146,Z2146⟩,⟨(R u64 Z2851 64),Z7112,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z748,Z4452,Z748,Z748⟩,⟨Z1430,(R (R Z5291 u103 103) u127 127),Z1430,Z1430⟩,⟨(R u100 Z2270 100),(R Z6294 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7328,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,Z7493,(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4944 u76 76) u84 84) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5463 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6749 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3712,Z7655,(R Z352 u103 103)⟩,⟨Z1201,Z5058,Z1201,Z1201⟩,⟨Z1962,Z5657,Z1962,Z1962⟩,⟨(R Z2731 u125 125),Z6865,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z564,(R Z4107 u76 76),Z564,Z564⟩,⟨Z1365,(R Z5197 u84 84),Z1365,Z1365⟩,⟨Z2181,(R Z5856 u127 127),Z2181,Z2181⟩,⟨Z2876,Z7156,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z786 8),Z4539,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u29 Z1477 29),(R Z5322 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6343 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),Z7379,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7516,(R u65 Z126 65)⟩,⟨(R Z1118 u6 6),(R Z4967 u76 76),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨(R u100 Z1799 100),Z5517,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2526 49),(R Z6781 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 (R Z379 u6 6) 8),Z3756,Z7700,(R u8 (R Z379 u6 6) 8)⟩,⟨Z1231,Z5091,Z1231,Z1231⟩,⟨Z1999,(R Z5697 u127 127),Z1999,Z1999⟩,⟨Z2776,Z7066,Z2776,Z2776⟩⟩,⟨⟨Z581,Z4199,Z581,Z581⟩,⟨Z1393,Z5228,Z1393,Z1393⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨(R Z2942 u125 125),Z7207,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z894,(R Z4636 u103 103),Z894,Z894⟩,⟨(R u29 Z1503 29),(R (R Z5351 u84 84) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6418,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z7411 u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7438 u80 80),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R Z4719 u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6546,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u70 Z282 70),Z3632,Z7571,(R u70 Z282 70)⟩,⟨Z1158,(R (R Z5001 u76 76) u127 127),Z1158,Z1158⟩,⟨(R u100 Z1861 100),Z5573,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2579 49),Z6810,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z504,Z3832,Z7789,Z504⟩,⟨Z1321,Z5134,Z1321,Z1321⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5742 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7090,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4311 u84 84) u127 127),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u60 Z1417 60),Z5263,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨(R Z3049 u124 124),(R Z7301 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R Z7466 u80 80),(R u1 Z43 1)⟩,⟨Z1002,(R Z4926 u76 76),Z1002,Z1002⟩,⟨(R Z1653 u80 80),Z5438,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6732,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z310 8),Z3677,Z7612,(R u8 Z310 8)⟩,⟨Z1186,(R (R (R Z5035 u76 76) u103 103) u127 127),Z1186,Z1186⟩,⟨Z1924,(R Z5627 u103 103),Z1924,Z1924⟩,⟨Z2626,Z6831,Z2626,Z2626⟩⟩,⟨⟨Z536,(R Z4065 u76 76),Z536,Z536⟩,⟨Z1349,(R (R Z5171 u103 103) u127 127),Z1349,Z1349⟩,⟨Z2154,(R Z5823 u103 103),Z2154,Z2154⟩,⟨(R u64 Z2855 64),Z7120,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4498,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1440,(R Z5297 u127 127),Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R Z6307 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7336,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,Z7501,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z4948 u76 76) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1733 u36 36),(R Z5482 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z361 8),Z3719,Z7663,(R u8 Z361 8)⟩,⟨Z1205,(R Z5065 u103 103),Z1205,Z1205⟩,⟨(R u70 Z1970 70),Z5674,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2757,Z6876,Z2757,Z2757⟩⟩,⟨⟨Z569,Z4124,Z569,Z569⟩,⟨Z1374,(R Z5203 u84 84),Z1374,Z1374⟩,⟨Z2186,Z5907,Z2186,Z2186⟩,⟨Z2885,(R Z7173 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z791 8),(R Z4552 u127 127),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1486 93),(R Z5331 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7393,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,Z7524,(R u65 Z130 65)⟩,⟨(R u70 Z1124 70),(R Z4973 u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u100 Z1845 100),(R Z5531 u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2530 49),(R Z6787 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,Z7706,(R u65 Z434 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5097,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2030,(R Z5717 u103 103),Z2030,Z2030⟩,⟨Z2783,(R Z7071 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z585,Z4212,Z585,Z585⟩,⟨Z1400,(R Z5234 u127 127),Z1400,Z1400⟩,⟨Z2221,Z6022,Z2221,Z2221⟩,⟨(R u126 Z2979 126),Z7223,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z926,Z4655,Z926,Z926⟩,⟨(R u93 Z1527 93),(R Z5358 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6442,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3337,(R Z7418 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7445 u80 80),(R u65 Z26 65)⟩,⟨Z990,(R Z4906 u76 76),Z990,Z990⟩,⟨(R u29 Z1569 29),(R (R Z5402 u84 84) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2447 64),Z6602,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u70 Z293 70),Z3639,Z7576,(R u70 Z293 70)⟩,⟨Z1171,(R Z5006 u76 76),Z1171,Z1171⟩,⟨(R u100 Z1865 100),(R Z5583 u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2590 49),Z6814,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3861,Z7804,(R Z509 u76 76)⟩,⟨Z1330,Z5141,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R Z5791 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z7095,Z2843,Z2843⟩⟩,⟨⟨(R u70 Z714 70),(R Z4392 u103 103),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u60 Z1422 60),Z5278,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2249,Z6238,Z2249,Z2249⟩,⟨(R u60 Z3054 60),Z7308,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R Z7475 u80 80),(R u65 Z63 65)⟩,⟨Z1006,(R Z4932 u76 76),Z1006,Z1006⟩,⟨(R (R Z1657 u80 80) u128 128),Z5449,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2491 49),Z6736,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z320,Z3684,Z7635,Z320⟩,⟨Z1193,(R (R Z5041 u76 76) u127 127),Z1193,Z1193⟩,⟨(R Z1946 u6 6),Z5633,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u100 Z2660 100),Z6835,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z555,(R Z4080 u76 76),Z555,Z555⟩,⟨Z1354,(R Z5177 u127 127),Z1354,Z1354⟩,⟨Z2158,(R (R Z5831 u103 103) u127 127),Z2158,Z2158⟩,⟨Z2859,Z7126,Z2859,Z2859⟩⟩,⟨⟨Z776,(R Z4523 u103 103),Z776,Z776⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5303,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),(R Z6315 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3076 60),Z7346,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7505,(R u1 Z102 1)⟩,⟨Z1095,(R Z4955 u76 76),Z1095,Z1095⟩,⟨(R u100 Z1749 100),(R Z5493 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2517 113),Z6765,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z371 8),Z3725,Z7674,(R u8 Z371 8)⟩,⟨(R u8 Z1213 8),(R Z5072 u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1982,(R Z5681 u103 103),Z1982,Z1982⟩,⟨(R u126 Z2768 126),(R Z7053 u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z573,Z4163,Z573,Z573⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨Z2197,(R Z5970 u80 80),Z2197,Z2197⟩,⟨(R Z2891 u128 128),(R Z7189 u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z797 8),Z4607,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1491 93),(R Z5336 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7401 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3578,Z7539,(R u8 Z158 8)⟩,⟨(R u70 Z1131 70),(R Z4979 u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u100 Z1849 100),Z5538,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2551 113),Z6794,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z455,Z3793,Z7716,Z455⟩,⟨Z1254,Z5106,Z1254,Z1254⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨Z2796,(R Z7075 u80 80),Z2796,Z2796⟩⟩,⟨⟨Z590,Z4234,Z590,Z590⟩,⟨Z1404,(R Z5246 u127 127),Z1404,Z1404⟩,⟨Z2225,Z6118,Z2225,Z2225⟩,⟨(R Z2996 u124 124),Z7241,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4675,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6462,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3352,(R Z7424 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3439,(R Z7454 u80 80),(R u65 Z30 65)⟩,⟨Z994,(R (R Z4913 u76 76) u103 103),Z994,Z994⟩,⟨(R u93 Z1590 93),(R Z5408 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2453,Z6630,Z2453,Z2453⟩⟩,⟨⟨(R (R u70 Z297 70) u72 72),Z3645,Z7582,(R (R u70 Z297 70) u72 72)⟩,⟨Z1177,(R (R Z5021 u76 76) u103 103),Z1177,Z1177⟩,⟨(R u100 Z1869 100),(R Z5600 u103 103),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2604 113),Z6820,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z519,Z3881,Z7819,Z519⟩,⟨Z1337,(R Z5147 u127 127),Z1337,Z1337⟩,⟨Z2133,(R Z5801 u127 127),Z2133,Z2133⟩,⟨Z2847,Z7103,Z2847,Z2847⟩⟩,⟨⟨Z729,(R Z4418 u127 127),Z729,Z729⟩,⟨(R u60 Z1426 60),(R Z5285 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2258 60),Z6258,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7314,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R Z7486 u80 80),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1014,(R (R Z4938 u76 76) u84 84),Z1014,Z1014⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6742,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3691,Z7639,(R (R Z348 u72 72) u103 103)⟩,⟨Z1197,(R Z5047 u76 76),Z1197,Z1197⟩,⟨(R Z1950 u6 6),(R Z5642 u127 127),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2708 113),Z6856,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4100 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1358,(R Z5189 u127 127),Z1358,Z1358⟩,⟨Z2174,(R Z5842 u127 127),Z2174,Z2174⟩,⟨Z2869,Z7146,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z782 8),Z4532,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1472 29),(R Z5314 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z6334 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7364,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7510,(R u65 Z116 65)⟩,⟨Z1108,(R Z4961 u76 76),Z1108,Z1108⟩,⟨Z1765,(R Z5502 u127 127),Z1765,Z1765⟩,⟨Z2522,Z6775,Z2522,Z2522⟩⟩,⟨⟨(R u8 (R Z375 u6 6) 8),Z3737,Z7683,(R u8 (R Z375 u6 6) 8)⟩,⟨(R u8 Z1218 8),(R Z5081 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1989,Z5688,Z1989,Z1989⟩,⟨Z2772,Z7059,Z2772,Z2772⟩⟩,⟨⟨Z577,Z4175,Z577,Z577⟩,⟨Z1389,(R Z5221 u127 127),Z1389,Z1389⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨(R u113 Z2921 113),(R Z7195 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5345 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2334 45),Z6402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R Z3288 u62 62) 64),(R Z7405 u80 80),(R u64 (R Z3288 u62 62) 64),(R u64 (R Z3288 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3595,Z7543,(R Z218 u6 6)⟩,⟨(R u70 Z1135 70),(R Z4987 u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u100 Z1853 100),(R Z5558 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2555 113),Z6799,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,Z3811,Z7752,Z475⟩,⟨(R u93 Z1287 93),(R Z5114 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),(R Z5727 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2810,Z7082,Z2810,Z2810⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4239,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,Z5252,Z1409,Z1409⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨(R u60 Z3006 60),Z7288,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z941,(R Z4692 u127 127),Z941,Z941⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5369 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2385 45),Z6478,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3366,(R Z7428 u80 80),Z3366,Z3366⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34262 ok34262)

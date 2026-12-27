import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 9003056033251550101540) (lf 57349)) (node (lf 100617059377319) (lf 131953475846196) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772246155) (lf 1107970729612066824) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 891820487754678284) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188989885655097350) (lf 13087653934) (lf 1108015258624950320) (lf 1188989885655097350)) (node (lf 1071961176664227982) (lf 86866653675550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 13288824864) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 8559964871516177481748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283283) (lf 13086867528) (lf 1108015263993741420) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 8855301941074556616748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1071971070926241872) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986913369) (lf 8707610882799672016918) (lf 7986913369) (lf 7986913369))) (node (node (lf 119307280507029) (lf 864774696573861912) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575599) (lf 9298167919530025418806) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 108860778348552) (lf 6510223393) (lf 6510223393)) (node (lf 3424537) (lf 1098986069003108384) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1044943976342028326) (lf 1597579)) (node (lf 128105521160357) (lf 639048) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323589) (lf 1098963530625744908) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 8707538820807587446798) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 14228414548) (lf 8707800052675719594040) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1080958479844114476) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1062939682415673380) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194609) (lf 9002749779680795328532) (lf 7584194609) (lf 7584194609))) (node (node (lf 47832447049751) (lf 1008923977362178134) (lf 9076843038133824847960) (lf 47832447049751)) (node (lf 106115288719529) (lf 819750794927980590) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687640) (lf 1108016360619688046) (lf 123159866687640) (lf 123159866687640)) (node (lf 729145) (lf 1098987170796830742) (lf 729145) (lf 729145))) (node (node (lf 1269907) (lf 94568603549726) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 1135012667535769664) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 8781532959386884407304) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1071975465952673824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 1062950674377408560) (lf 11074084997)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 698140415546802196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623227781164) (lf 747675606690611214) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9961593105864873598982) (lf 1135014319085289502) (lf 1098987173883838532) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 1135007172930797622) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897046) (lf 13288824880) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986913395) (lf 7969876226739257507860) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 131951596797976) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 9297978767246163886132) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 8781316786604770230280) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 15973728446) (lf 972867685371379744) (lf 15973728446) (lf 15973728446))) (node (node (lf 53330676293663) (lf 12886278208) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734143692805) (lf 1135019264605536332) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 8781713103371979554824) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 828752495148138532) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 810737553325326360) (lf 135253218738224) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 8855211861385427648542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078755400) (lf 738675561106538518) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368016167116) (lf 1044943974731415566) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13959790728) (lf 1135014320024813612) (lf 972891882009591888) (lf 13959790728)) (node (lf 93696104730989123407855638) (lf 131952670539854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1062957274601717828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 9003056024455457079316) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48930482233367) (lf 8264916047727113371672) (lf 48930482233367) (lf 48930482233367)) (node (lf 8389107757) (lf 9298239976024551850036) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 108860778217480) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 129749620228128) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 698136016694919176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 9002893903664964468772) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 108862791614502) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 123157516910646) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 85221546655756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1044943974597197836) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325703) (lf 12214362166) (lf 8560172056890246201400) (lf 92919001325703)) (node (lf 62126769446957) (lf 8855355976573503766558) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 129752774836256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 828743699054985236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 138551552344136) (lf 8707836094666878156880) (lf 117110136283269)) (node (lf 31339772813337) (lf 8265060173910305767468) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 1062968269717995608) (lf 5973385241) (lf 5973385241)) (node (lf 974905) (lf 972859988790083606) (lf 974905) (lf 974905))) (node (node (lf 101715094446217) (lf 8855301930079440338968) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292319) (lf 954868679756546112) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 1062924286098276360) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 127556637229088) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3342691) (lf 8560226090190170095654) (lf 1089541)) (node (lf 1044936279962468516) (lf 16107044936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306960629957) (lf 85221680873486) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 78068547059726) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 15033720928) (lf 9002983986652628320312) (lf 11610988683)) (node (lf 31339638464533) (lf 918829992770109486) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 91269867372582) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 828743699055116308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279848181766) (lf 11275534360) (lf 9076897081329353392216) (lf 84023517546408279848181766)) (node (lf 106115288703129) (lf 7822284274044454305838) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007699) (lf 6124958618387998687240) (lf 1007699) (lf 1007699)) (node (lf 8389566573) (lf 8707800033984021921814) (lf 8389566573) (lf 8389566573))) (node (node (lf 86441664234464075638292494) (lf 10603790366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953551032) (lf 9298113881832055013440) (lf 12953551032) (lf 12953551032)) (node (lf 1876131) (lf 1062958372838277128) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1071984262045827104) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 972885277557686320) (lf 13221601413)) (node (lf 59926672416781) (lf 131956428636256) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 85222083657748) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 108861181001742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222791) (lf 107214598897718) (lf 8707800059272789360708) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 963875884648546368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 129752774836272) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 972886381096009748) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 8264852997332330070040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 7896071253637961613364) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 675614714117668872) (lf 8389402717) (lf 8389402717)) (node (lf 1024065) (lf 91262686642208) (lf 1024065) (lf 1024065))) (node (node (lf 303139) (lf 14362673238) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1135030259721961550) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 7231763265011608305676) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 972867685371478052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 1008895936929988632) (lf 1071971067906097200) (lf 10134610055)) (node (lf 61026184060967) (lf 9297942726354516951070) (lf 61026184060967) (lf 61026184060967)) (node (lf 16175079633) (lf 108862054252566) (lf 16175079633) (lf 16175079633)) (node (lf 9298226494919463764140) (lf 8560226076996030562318) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 107215269199936) (lf 1098992671576195152) (lf 14161191059)) (node (lf 105015777091735) (lf 1135039058768003184) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 114362498113616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 82466593570838) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31338296188949) (lf 7084333434206809341976) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685058221) (lf 7822284278442500816950) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 1062924286098145288) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 882806686598234144) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 105564793733166) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745221) (lf 738675560167014408) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 9002758782482003574796) (lf 7449944167) (lf 7449944167)) (node (lf 3408201) (lf 1062958374717325348) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1107976775717486630) (lf 1335429)) (node (lf 8486322024707295297670) (lf 112163071557696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344237589254090412032012) (lf 828747552983023628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 8707836057283482812428) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11342651529) (lf 1335368) (lf 936857586492899384) (lf 11342651529)) (node (lf 1369155863667154990) (lf 8265105202209998159902) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311307530437) (lf 747687708499165220) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 972858889278324756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 117660831105102) (lf 8781713142954398154832) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 9298167914032467279916) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 1071984265065775208) (lf 5973286937) (lf 5973286937)) (node (lf 958569) (lf 891820488425766934) (lf 958569) (lf 958569))) (node (node (lf 828746454143238280) (lf 954846689524039704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564831) (lf 918839882334961728) (lf 1564831) (lf 1564831)) (node (lf 123709958062288) (lf 891813890416377864) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178789) (lf 135253218738208) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 882790748645785614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 1071934784021987342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758734477) (lf 16107044931) (lf 8781713129760258621496) (lf 13758734477)) (node (lf 64324987297813) (lf 864790095776448564) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 972868789379727398) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 1098959680723877908) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421443301511) (lf 100065759117336) (lf 9003083094431732973676) (lf 87421443301511)) (node (lf 864792845495992472) (lf 9298023799943902789678) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 9002650693891923230728) (lf 1810635) (lf 1810635)) (node (lf 139104597278908) (lf 8707908120375079010326) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 105014031999119) (lf 117658348077086) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 8855446067257749012544) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 7969930263337716285448) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 1108015258624950304) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 1098986069003108400) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 783718704742776862) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 882790749048438804) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 1062927584633159694) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14026924173) (lf 123158389915744) (lf 8707836088069808390212) (lf 14026924173)) (node (lf 9002857884217955877012) (lf 11274928200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 108864000450616) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 1107994369917370388) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551422750854) (lf 864783497632940056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 954862082686779444) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (node (lf 794689) (lf 1098969576328445984) (lf 794689) (lf 794689))) (node (node (lf 1400995) (lf 95669054717996) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 8855446078252865290324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 738667307118886924) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 1098968476816900132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 1062968266563715120) (lf 13355901063)) (node (lf 61026049777679) (lf 7527091324072197799966) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 90170355646496) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 8707908115977032499214) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 1008913531800387648) (lf 1071975471858434136) (lf 1220629)) (node (lf 135802102669463) (lf 7527082324569524437036) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 130855172530286) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880279) (lf 972859988789952534) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846101) (lf 6715425574329711493144) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 963870381587365942) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 891802895299936264) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 1044936275599491104) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 131953073193006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852041) (lf 882790748243132424) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 936825693676109836) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 8560226089090658467876) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 7969876236634862157862) (lf 1335431)) (node (lf 101716168335497) (lf 123158187999296) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 972862741059141644) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033582760) (lf 9076861010750892507148) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 13624254603) (lf 13691805772) (lf 1071965575314260024) (lf 13624254603)) (node (lf 12282405043) (lf 864785697729937452) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 108862658273316) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194665) (lf 1107966880112705556) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650343447) (lf 963886881576763476) (lf 9076870055333542608976) (lf 30238650343447)) (node (lf 4362543129) (lf 8264952088618760306734) (lf 4362543129) (lf 4362543129)) (node (lf 123709622493337) (lf 1108015258624950299) (lf 123709622493337) (lf 123709622493337)) (node (lf 7852597305) (lf 9002893895968383074326) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850651272) (lf 8265105198911463276568) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543137) (lf 9298077853035035983936) (lf 4362543137) (lf 4362543137)) (node (lf 827459) (lf 7674728314962298044424) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 1098992666072973344) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 108863999639600) (lf 4630683653)) (node (lf 15772000427) (lf 16107044942) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 1044920335231418382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630630988) (lf 7674584203072756809742) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 25840603750411) (lf 16913031292) (lf 972886384317235268) (lf 25840603750411)) (node (lf 134702322573477) (lf 864791195288076342) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 1098969578946330662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587536) (lf 8707691946493453205524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879239) (lf 10201186328) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 9298167915131978907694) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 891794099206782984) (lf 1826971) (lf 1826971)) (node (lf 16577847487) (lf 9076861016248450646038) (lf 16577847487) (lf 16577847487))) (node (node (lf 999903581552459918) (lf 11544100908) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 123151745400904) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 8560262102494514708488) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 891803996690628644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 127556637229104) (lf 2617319431)) (node (lf 846771849111306380) (lf 1080956280149770270) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 1044920335634071572) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 891820487888896014) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114358739894408) (lf 878307491996762156) (lf 9003056050843736145988) (lf 114358739894408)) (node (lf 65424767508519) (lf 131952670539848) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 108864805756996) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 8560262109091584475156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301653) (lf 774702703623634968) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 8265096207105371308084) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 9002686722688942260232) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 13287948320) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599370608674) (lf 11543314476) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 126458200121538) (lf 9298240000213807661152) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241445) (lf 1107962482066194444) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 8707691955289546227748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188963496369373188) (lf 1597608) (lf 1071984262045827120) (lf 1188963496369373188)) (node (lf 855780147877691534) (lf 7896071241543333707806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 101163324604448) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 675621310113693716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840614172431630340) (lf 1135012667535679552) (lf 1099005865715728488) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 135253219041398) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 1107967979624333334) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 7084369463003828371480) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309039) (lf 1135007169977630774) (lf 4228309039) (lf 4228309039)) (node (lf 6510338081) (lf 747672308155727880) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 936856480001851424) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 1044920334828765192) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638257831) (lf 1098955282677366796) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 9076734923155465437220) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 9003074047650059616292) (lf 90117)) (node (lf 96218610196615) (lf 138550545711156) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053954476615417994) (lf 698136016963354636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 7969876222341210996748) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188989885655097348) (lf 12080930868) (lf 1108016358136594480) (lf 1188989885655097348)) (node (lf 35737416622125) (lf 963857187447832606) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 114359611818016) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 8707538824106122330132) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 123158389325896) (lf 1099009164250611822) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 918828887084433452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1098992668690514000) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 882787994900496406) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462601) (lf 7822284261949826400280) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 9298239977124063477814) (lf 12953575583) (lf 12953575583)) (node (lf 106389051217826615441096736) (lf 936823494652854280) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359007) (lf 1107993268392067104) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1062958374851543078) (lf 1335443)) (node (lf 128104447385737) (lf 14227767368) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 1107970729880502284) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8781325797102559870990) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 14227767363) (lf 8781587028970692018232) (lf 1155085)) (node (lf 16308920467) (lf 1135001675372658732) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1071946881670430756) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 747678905225494548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84022336846697872777953286) (lf 1135030264486920288) (lf 8781713147352444665944) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 8264961095818015064110) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866671256) (lf 630578717843881992) (lf 123159866671256) (lf 123159866671256)) (node (lf 7047159865) (lf 1107994370051588118) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 95668115193886) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 7896161332227578953792) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 936857583271673864) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 1098997064119549984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1071957873766367280) (lf 13221568645)) (node (lf 26941055131685) (lf 123159664394326) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920488879339945998) (lf 85222083526676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 7969741115451901263886) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480971) (lf 94569275613228) (lf 1107994373138595908) (lf 10671480971)) (node (lf 134702591025301) (lf 918839888374759488) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 114359611818032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 8707745989688981749780) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 138548666662936) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 7527136372163099492404) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 9002677715489687502856) (lf 1810525) (lf 1810525)) (node (lf 135255903944894) (lf 1062939679260966944) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 53330676293657) (lf 1376328) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 8855392030659290234956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 9003074032256896827400) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 882795691481890852) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 972891874627551280) (lf 10134560903)) (node (lf 1062952877763625100) (lf 9297933719155262193694) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132506252353741) (lf 747682760361295894) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167084) (lf 1062958373240930318) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 95668450951214) (lf 1044949476047650896) (lf 1204243)) (node (lf 101717107957911) (lf 1080981569588297814) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 1071964473856475204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 9003074038853966594068) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759301641) (lf 8855211858086892765208) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 864791188845625398) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 936823494652723208) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 130849266073632) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 123156845821996) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852101) (lf 698139315229851656) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 7969732107153134878732) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 936857585150722084) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 936839987327270950) (lf 1106053)) (node (lf 127005875364007) (lf 131953610063926) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 738675560435449868) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161865) (lf 1062958373106712588) (lf 7584161865) (lf 7584161865))) (node (node (lf 10268778629) (lf 12886237248) (lf 8707746009480191049784) (lf 10268778629)) (node (lf 1369129474381430828) (lf 9298077834343338311710) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762089264516544363790356) (lf 130852286480416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 882786895388737556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 810731505810817156) (lf 112163272900684) (lf 8707908152260916215888) (lf 810731505810817156)) (node (lf 3825655861) (lf 9298077842039919706156) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1071975468972752984) (lf 6510288969) (lf 6510288969)) (node (lf 7986815065) (lf 1044917583901753366) (lf 7986815065) (lf 7986815065))) (node (node (lf 119307280490633) (lf 9298023787849274884120) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564855) (lf 963875879145504832) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764496) (lf 1071931485487235080) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522847) (lf 129755660517408) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3178857) (lf 8707800042780114944038) (lf 872488965)) (node (lf 1044928033423917192) (lf 16912449608) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 738675560569667598) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 108861180870670) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13758472331) (lf 15033172035) (lf 9076770962947600744504) (lf 13758472331)) (node (lf 64325255864357) (lf 95668786544686) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 882796796832153638) (lf 134705007206549) (lf 134705007206549)) (node (lf 7583965233) (lf 936830091722620948) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421443301523) (lf 94568200896536) (lf 8781713156148537688168) (lf 87421443301523)) (node (lf 101716973658265) (lf 7896071250339426730030) (lf 101716973658265) (lf 101716973658265)) (node (lf 104576584825608356753915930) (lf 639585917098639368) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 9002947939163911618582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572614550798358) (lf 112160789856286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1071965572093034504) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 1099005860212703264) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 1044942872669356080) (lf 11074183301)) (node (lf 59926403915789) (lf 138553498501216) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 828743699054944276) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 936826793187737614) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353871) (lf 112161461657676) (lf 8781587035567761784900) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 1008911880922333248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415315) (lf 130852286480432) (lf 135804250415315) (lf 135804250415315)) (node (lf 1108019665060905138) (lf 1044943975134068756) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900690) (lf 783718704340123672) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 6789077433839769534472) (lf 6241820749) (lf 6241820749)) (node (lf 8389533761) (lf 972868784883023904) (lf 8389533761) (lf 8389533761))) (node (node (lf 319523) (lf 15033761888) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 1135039055815114830) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 7969633027961332547596) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 1044925280483147812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 1098992666072973360) (lf 11208351879)) (node (lf 61026184060943) (lf 7084360459103108497438) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429430988) (lf 936833944711200790) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007367613317292) (lf 8560262105793049591822) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 918841539252813888) (lf 1107999870830952528) (lf 12013723795)) (node (lf 135802505339063) (lf 7527055302971760164908) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 118760544624728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 828744798566613014) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48930482233365) (lf 7822203197156533583896) (lf 48930482233365) (lf 48930482233365)) (node (lf 16980091061) (lf 7896071254737473241142) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1098953083653980168) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 108863999639584) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 11677532206) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 747682759421771784) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 828739301008605196) (lf 7986815079) (lf 7986815079)) (node (lf 3457353) (lf 1098987171736354852) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 891813892429643814) (lf 1597573)) (node (lf 101716168335525) (lf 12885540928) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 882790748511567884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582820) (lf 8707908114877520871436) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 756688309476966532) (lf 589891) (lf 972886383511928888) (lf 756688309476966532)) (node (lf 1369155863667154988) (lf 8855446048566051340318) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 134704738771155) (lf 90170355744804) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211025) (lf 1044916484389994516) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087049461892) (lf 131954482479182) (lf 9003074071839315427408) (lf 954862087049461892)) (node (lf 35737953542169) (lf 9298239971626505338924) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 1099005862830047336) (lf 123709622509781) (lf 123709622509781)) (node (lf 958553) (lf 7674728322658879438870) (lf 958553) (lf 958553))) (node (node (lf 972861642219094152) (lf 1134990677303214104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 7822338327135587500096) (lf 1581121) (lf 1581121)) (node (lf 123709823844560) (lf 7969822176946659196936) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195173) (lf 972891874627551264) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 9003074048749571244070) (lf 2483134469)) (node (lf 3154485291) (lf 131955086458956) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 108862054187022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 1107963581577822222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 16107724912) (lf 9076861034940148318264) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 98967321378868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1044926383417786406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 891813891221684244) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985504407) (lf 105563317338136) (lf 9076870070726705397868) (lf 100615985504407)) (node (lf 833265998702641304) (lf 1135002771931119662) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810587) (lf 5534689829625983565832) (lf 1810587) (lf 1810587)) (node (lf 139104060407996) (lf 8781695096670051434518) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 855771350710796430) (lf 123155906297886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 8560226073697495678984) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 1108016358136594464) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1107993268392067120) (lf 1105927)) (node (lf 130304812884133) (lf 819747501761806366) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 108862054236180) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 1098956382188994574) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026924169) (lf 131952670957680) (lf 8781623064364780814404) (lf 14026924169)) (node (lf 9002857885867424645268) (lf 116559507521608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 936849887965347896) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 8560226080294565445652) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 92369177870360) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 1135006070465953844) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 7969669054559328321544) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1107976775717404704) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 98967589650476) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 9298239993616737894484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 76969035431948) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 1107975676205858852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 1071975465952673840) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 8264961087021922041886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 91269867290656) (lf 16309199059) (lf 16309199059)) (node (lf 110620845065368920025317422) (lf 8781695092272004923406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074117) (lf 1080969474624847936) (lf 1098997069622706264) (lf 46730922074117)) (node (lf 100617327796375) (lf 7822230229749414133804) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 134153707094043) (lf 5973401685) (lf 5973401685)) (node (lf 16577880247) (lf 1044917583901622294) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188937) (lf 7084360455804573614104) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592311) (lf 7896125297933001785398) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 7674584199774221926408) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 1062950674377408544) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113757855906) (lf 138550143057966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 108862054137864) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 972854491231944716) (lf 16040927463) (lf 16040927463)) (node (lf 3359055) (lf 8707800041680603316260) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 8707745999584586399782) (lf 1597575)) (node (lf 128105521160359) (lf 131954281152576) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 1044920335097200652) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033566376) (lf 9002677718788222386190) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 11476787339) (lf 1335374) (lf 1098987173078532152) (lf 11476787339)) (node (lf 12148170899) (lf 94569274867756) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 936838892849070116) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129722695761) (lf 738671705970737172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 1008922877850550356) (lf 8707908156658962727000) (lf 47830836387863)) (node (lf 106115288719541) (lf 8855247898978539700270) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687700) (lf 1108015261108060268) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852466233) (lf 936857584211197974) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269787) (lf 9298167903037351002136) (lf 1269787) (lf 1269787)) (node (lf 4362477601) (lf 954868679756595264) (lf 4362477601) (lf 4362477601)) (node (lf 876647) (lf 7969876220142187741192) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 1107999865461932064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 936849882931986480) (lf 4630814725)) (node (lf 11745452171) (lf 16912449614) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 1062934733740933134) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 7969732108252646506510) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 43433863667727) (lf 918841536971112478) (lf 1044943978355294276) (lf 43433863667727)) (node (lf 103916265447589) (lf 100066833006646) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1107976778201088038) (lf 1761367) (lf 1761367)) (node (lf 132507124990160) (lf 8781478922788425629716) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 100615985488019) (lf 116558433779736) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 9298239972726016966702) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 7969660047360073564168) (lf 1728715) (lf 1728715)) (node (lf 16510730462) (lf 9076897045045469675542) (lf 16510730462) (lf 16510730462))) (node (node (lf 8191210140077751713934) (lf 11678318638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1008922871206674504) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8707836055084459556872) (lf 1990819) (lf 1990819)) (node (lf 3309873) (lf 7674593222366639472676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 13087473688) (lf 129755660517424) (lf 1543626759)) (node (lf 1062952877763674276) (lf 6420241643651337650206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716465226540220488) (lf 1062934734143586324) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127590605) (lf 7969876223440722624526) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358739894408) (lf 918828892922937388) (lf 8781713136357328388164) (lf 114358739894408)) (node (lf 30239992635415) (lf 138549740404808) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 936856485035114564) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 8707836061681529323540) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945346069) (lf 7527046284777389129752) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 9298113875234985246772) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 74770012176392) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 114354578391072) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 112161729380396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117661100425350) (lf 10402881584) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443613413) (lf 738667307924226060) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 891820489365291044) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143286557491204) (lf 11544059948) (lf 1108013059601662000) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 8265006123018195828766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 107762541953056) (lf 16309182611) (lf 16309182611)) (node (lf 16175194287) (lf 6789077440436839301140) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645083369476) (lf 1135014321366990912) (lf 1108013064970485864) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 7527136367765052981292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 972891879123910736) (lf 53332287348761) (lf 53332287348761)) (node (lf 1112522164304265398) (lf 738672805482364950) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84628054252200188107210772) (lf 8264961083723387158552) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 8265105215404137693238) (lf 4228309023) (lf 4228309023)) (node (lf 6510321697) (lf 891803994811580424) (lf 6510321697) (lf 6510321697)) (node (lf 3277077) (lf 972885277557686304) (lf 3277077) (lf 3277077))) (node (node (lf 10846928735012479320070) (lf 12080234548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302231115) (lf 1062934733338279944) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 7231952416195958210572) (lf 16577847527) (lf 16577847527)) (node (lf 3490127) (lf 8707836070477622345764) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 9076861023945032040484) (lf 155653)) (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 698139315498287116) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 936857583540109324) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 12080144436) (lf 891820490707468344) (lf 10268778631)) (node (lf 62125695688749) (lf 1080950779504295966) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 118757658394656) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 9002686729286012026900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 131954482479176) (lf 1108019662040252532) (lf 117108257235077)) (node (lf 1515577) (lf 1080958476085690412) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1107999867945271376) (lf 5973385289) (lf 5973385289)) (node (lf 974953) (lf 108861717872662) (lf 974953) (lf 974953))) (node (node (lf 119307280507017) (lf 7896071238244798824472) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581247) (lf 918839882200711232) (lf 1581247) (lf 1581247)) (node (lf 123710025179345) (lf 972852292208689160) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 114362497499168) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1098987171870572582) (lf 1597587)) (node (lf 128105521160329) (lf 14362001480) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510062301325) (lf 698139315632504846) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 738668406630514702) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206988890263601156) (lf 14362632278) (lf 9002947957855609290808) (lf 1206988890263601156)) (node (lf 8929043885775664726162) (lf 864786797241565230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1098968479434702884) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161873) (lf 8707610881700160389140) (lf 7584161873) (lf 7584161873))) (node (node (lf 84023517438318590189256710) (lf 1135039060579942512) (lf 9003074076237361938520) (lf 84023517438318590189256710)) (node (lf 101717107875993) (lf 9297978763947629002798) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 8707493781512778776584) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 7969930271034297679894) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 12953567420) (lf 8265096213702441074752) (lf 12953567420) (lf 12953567420)) (node (lf 1990885) (lf 972886380290703368) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 1108004263508508704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 108864805044272) (lf 10000375941)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 738675560972320788) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 8707610878401625505806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222795) (lf 107213927809068) (lf 7969930296323065118788) (lf 11745222795)) (node (lf 134702859460773) (lf 105564391194688) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713788950) (lf 118757658394672) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 6346391613663047041048) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 864790089736650804) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 675614713043927048) (lf 6510321749) (lf 6510321749)) (node (lf 1024113) (lf 1098968476816801824) (lf 1024113) (lf 1024113))) (node (node (lf 10625756967207516225560) (lf 1376334) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 97926681115941660810297348) (lf 9298113888429124780108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9076861008551869251592) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 108862657396772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 918841536568459288) (lf 1044949469739221040) (lf 11208302727)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 85222217875478) (lf 15101206733) (lf 15101206733)) (node (lf 8855504637150434525356) (lf 1098987170259959822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 1080971124630487086) (lf 1062963874557165648) (lf 1543675923)) (node (lf 135802102669491) (lf 1080987067146436704) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 1098986071620747332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 9076861015148939018260) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945346057) (lf 6641611576436974796824) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 7527136373262611120182) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 972852292208558088) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 134148203610144) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 131952938975276) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 698140414741495816) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9002749775282748817420) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 972886382169751588) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 972868784883105830) (lf 1138821)) (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 1098987170125742092) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11342520453) (lf 12885450816) (lf 9002893914660080746552) (lf 11342520453)) (node (lf 11216124835161333678124) (lf 1080950779504345118) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726248130400632852) (lf 134148203479067) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 108861583523860) (lf 7584211049) (lf 7584211049))) (node (node (lf 954846693886673028) (lf 1080976073842098252) (lf 8781695128555888640080) (lf 954846693886673028)) (node (lf 35737953558553) (lf 8855392013067104190508) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 1098997064119549979) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986815033) (lf 891813891355901974) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428007061) (lf 954846689523990552) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819226783) (lf 1080969471201968192) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095064) (lf 1098953083654111240) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178785) (lf 130855172161568) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 8707836071577133973542) (lf 1409359877)) (node (lf 1044936279962468488) (lf 13690847308) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886822541) (lf 747682759824424974) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 972855590743441422) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 15033983072) (lf 9003056044246666379320) (lf 11610988677)) (node (lf 64325255864341) (lf 1008901985317683246) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 108862792491046) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 1044916484390125588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834835) (lf 95667712540696) (lf 9076861061328427384936) (lf 100615582834835)) (node (lf 106115288604825) (lf 8265006131814288850990) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827037) (lf 7969633025762309292040) (lf 1827037) (lf 1827037)) (node (lf 139104597410012) (lf 8560262110191096102934) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 86441664369572614550798350) (lf 10603839518) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 8855401031261475225664) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1098987169857306632) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 1108013059601661984) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 1062957271447273520) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 138554572243056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412361) (lf 828747553519894548) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307900154029) (lf 972855590743572494) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 112163273637964) (lf 9002947964452679057476) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1080969474960392256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 134150821412912) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1062958373643583508) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 810740302104395800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 8855301945472603127860) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 7231799291609604079624) (lf 8389369941) (lf 8389369941)) (node (lf 925793) (lf 1062940778772611104) (lf 925793) (lf 925793))) (node (node (lf 1351843) (lf 16107503728) (lf 1351843) (lf 1351843)) (node (lf 1026937276964839618) (lf 8265105231896812109908) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852564549) (lf 8559928838321111941132) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 1062939679261065252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 1080953530968047640) (lf 1107999865461932080) (lf 13355835527)) (node (lf 25841409253391) (lf 7084369466302363254814) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1044920335768289302) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8707836058382994440206) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 107215269249088) (lf 1044953874094162008) (lf 14161207443)) (node (lf 101717107859607) (lf 783720898397323308) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 127556637646952) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 882787994900365334) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 8264925054926368129048) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091053) (lf 8265006136212335362102) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 1107960283042938888) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 936849882931986464) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 112161863598126) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 85221278351368) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 882782497342357516) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 1107994370991112228) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 7674674288259443916838) (lf 1138823)) (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 108862054170636) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 9003056020057410568204) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739467) (lf 1597512) (lf 1044943977549987896) (lf 1006739467)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 828752501791981604) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584210993) (lf 1062930883167911956) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087250813060) (lf 138546787237955) (lf 9076861048134287851600) (lf 954862087250813060)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764505) (lf 1071986464089030764) (lf 119311441764505) (lf 119311441764505)) (node (lf 958521) (lf 8560172038198548529174) (lf 958521) (lf 958521))) (node (node (lf 972878684850667668) (lf 7896161310237346398232) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953509409) (lf 7896125303430559924288) (lf 35737953509409) (lf 35737953509409)) (node (lf 843877) (lf 8707691939896383438856) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 1044949469739221024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 9076861025044543668262) (lf 4630618117)) (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 6125057700878335901710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 16912769148) (lf 9076897063737167347768) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 954862088324022324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 1062940781927301158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 7969822183543728963604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171548823) (lf 10201137176) (lf 9076897092324469669996) (lf 118208171548823)) (node (lf 864792845495894168) (lf 8855392014166615818286) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827027) (lf 666607513789169672) (lf 1827027) (lf 1827027)) (node (lf 1139544861982818492) (lf 9003056025554968707094) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 999886538786652302) (lf 131951999451166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8707800026287440527368) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 1108019656671526944) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 1597475) (lf 114362497499184) (lf 1006706695)) (node (lf 130303739076749) (lf 864783498035593246) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 936833944576983060) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 1107963581577953294) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14026907785) (lf 138549740724348) (lf 9002983993249698086980) (lf 14026907785)) (node (lf 1499191) (lf 117659019165768) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1062950677531951160) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 8707800032884510294036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143619768341) (lf 1008898685709058072) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295240175770) (lf 9298077846437966217268) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 8559964864919107715080) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 101158828245024) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9298167937122211463254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 108861046652940) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 891813892295426084) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 1098997064119550000) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 7527136360068471586846) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 10402267168) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 9076861011850404134926) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801155093) (lf 1080969471201927232) (lf 1062977068696698984) (lf 46732801155093)) (node (lf 135801968418967) (lf 8264952087519248678956) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 134153707413620) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 1062931982679539734) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233353) (lf 7822230218754297856024) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592303) (lf 8265060179407863906358) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 1107986671322202144) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745161) (lf 936833943771676680) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1044912086343614476) (lf 16577798375) (lf 16577798375)) (node (lf 3408207) (lf 8781587017975575740452) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 936857585284939814) (lf 1204363)) (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 1062934733606715404) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 6124994650483552600078) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 639043) (lf 1107994372333289528) (lf 13624270987)) (node (lf 16308936883) (lf 918828893258481708) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 972867689868099620) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695729) (lf 7674584206371291693076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 1135023662652096579) (lf 8781695132953935151192) (lf 47832447000599)) (node (lf 101717107974313) (lf 9297969756748374245422) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 1108015258960576620) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 860249) (lf 1044943975268286486) (lf 860249) (lf 860249))) (node (node (lf 253979) (lf 9298239960631389061144) (lf 253979) (lf 253979)) (node (lf 96716463925156082222497824) (lf 1008911876090347584) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843843) (lf 8560172030501967134728) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 1044953867785797664) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 972878680487821360) (lf 9463472261)) (node (lf 15772016811) (lf 123159530176596) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407095882) (lf 1071941932995690510) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 110016382146554406048989228) (lf 8781388847497343172622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879698046982) (lf 107212987547678) (lf 1062958376864809028) (lf 9961448981879698046982)) (node (lf 134702859493557) (lf 1008906383364194358) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 101165472088112) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124957392) (lf 9002839851673342902292) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 7084369478396991160372) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 8559955857719852957704) (lf 1728667) (lf 1728667)) (node (lf 16510730430) (lf 90163174998048) (lf 16510730430) (lf 16510730430))) (node (node (lf 35736342749209) (lf 12080971828) (lf 35736342749209) (lf 35736342749209)) (node (lf 46734412161093) (lf 1135023662652096584) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 8707610890496253411364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 878296495538143256) (lf 130855172161584) (lf 2617368583)) (node (lf 1062944631225090188) (lf 7084324430306089467934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078771788) (lf 1071941933398343700) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104127590573) (lf 8560172033800502018062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13959807116) (lf 918841537910636588) (lf 9003074065242245660740) (lf 13959807116)) (node (lf 34638307581975) (lf 1135019267558703180) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 972885282054144068) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 8707908119275567382548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619768329) (lf 7822194189957278826520) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074925) (lf 8265105214304626065460) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232471756) (lf 828737101985218568) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3482023) (lf 118753161773088) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 11543363628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126457193447558) (lf 107762542403652) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676933) (lf 6789140486433576091660) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 7674728330355460833316) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188989884648439812) (lf 13087637548) (lf 1071986461069115440) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 8855301933377975222302) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 107760394469408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 891795199523733524) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 112163272884296) (lf 1071986466974711916) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 864785691690139692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1044949473161969744) (lf 5973401673) (lf 5973401673)) (node (lf 974965) (lf 7674584207470803320854) (lf 974965) (lf 974965))) (node (node (lf 84122774184073) (lf 8855256894083166552088) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 8855401025763917086774) (lf 4228243487) (lf 4228243487)) (node (lf 53332287299617) (lf 8707610875103090622472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 1044942872669356064) (lf 3162391) (lf 3162391))) (node (node (lf 10847144907794593103878) (lf 116560312827956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772262603) (lf 1071941932593037320) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (node (lf 3539279) (lf 9002983975657512042532) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 882796790993518630) (lf 155659)) (node (lf 100616656707719) (lf 12214403126) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 698140415009931276) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 972886380559138828) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342520455) (lf 12215148598) (lf 7674728341350577111096) (lf 11342520455)) (node (lf 62126769446959) (lf 7896125284738862252062) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 127553751547936) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 81367081943060) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136316053) (lf 138546787188803) (lf 8560262142076933308496) (lf 117110136316053)) (node (lf 35737953558581) (lf 7822338316140471222316) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 1044953871208480856) (lf 48933972287513) (lf 48933972287513)) (node (lf 974937) (lf 936831191234248726) (lf 974937) (lf 974937))) (node (node (lf 119309428007063) (lf 8265006119719660945432) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 105558351347776) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 1044909887320358920) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440927) (lf 118760544075808) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1107994371125329958) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 15033172040) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323533) (lf 698140415144149006) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 747675606019473422) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 14362001475) (lf 8560262128882793775160) (lf 9887797121270128132100)) (node (lf 1482805) (lf 95668786495534) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1107975678689460260) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584161841) (lf 9002758786880050085908) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546404981246148614) (lf 86871619387416) (lf 9076861052532334362712) (lf 84023517546404981246148614)) (node (lf 106115288703145) (lf 7527136368864564609070) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 6051171642093026263048) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701))) (node (node (lf 18144022421519) (lf 105563719991326) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953567416) (lf 8855392024062220468288) (lf 12953567416) (lf 12953567416)) (node (lf 1876163) (lf 1044943974328762376) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 1062977062656868384) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 936856480001851440) (lf 11074117765)) (node (lf 59926672416805) (lf 138552827412566) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 747682760227078164) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 882783596853985294) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 95668787241006) (lf 8560226106682844512324) (lf 10671480967)) (node (lf 134702322458773) (lf 954868685393788992) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856315822102) (lf 127553751547952) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16577880275) (lf 936857584076980244) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 7084261376612771282968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 7822284277342989189172) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 6051207670890045292552) (lf 6510321741) (lf 6510321741)) (node (lf 1024097) (lf 1107975676205760544) (lf 1024097) (lf 1024097))) (node (node (lf 1297089473536073752) (lf 14228455508) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 97926681115943859833552900) (lf 1135023662652096590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 639588116121894924) (lf 7047258149) (lf 7047258149)) (node (lf 3473719) (lf 936838887815643172) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355786375) (lf 107212584894488) (lf 1062963868517138480) (lf 13355786375)) (node (lf 26941189316623) (lf 8855220868584682405918) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948557) (lf 882790749182656534) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368015970476) (lf 1107994369514717198) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 107214598160438) (lf 1071971073811923024) (lf 10134659219)) (node (lf 105015777091751) (lf 1135030262674980960) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 1107993270875504708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 738672804677025814) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619751945) (lf 6715398552731947221016) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980123837) (lf 864791189248278582) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 1044909887320227848) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 135247849455648) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063557) (lf 138550008840236) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 85221278220296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 747674507178983436) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 1044943976207810596) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1098969576328527910) (lf 1204357)) (node (lf 8486322021408760414342) (lf 12885491776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 85221546786828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 1107994369380499468) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92919001325701) (lf 13087801408) (lf 9076680890955053170744) (lf 92919001325701)) (node (lf 1369155862660497452) (lf 8855392005370522796062) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400518164) (lf 135250333057056) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 936830091722489876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087250813074) (lf 1135019269370642508) (lf 9003056057440805912656) (lf 954862087250813074)) (node (lf 4362543159) (lf 8265105209906579554348) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 1062977065811017832) (lf 6510288921) (lf 6510288921)) (node (lf 7986683961) (lf 8560117995003019984918) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007049) (lf 1008889885857742872) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 1135012667535720512) (lf 1564847) (lf 1564847)) (node (lf 123709958095056) (lf 1107960283043069960) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244321) (lf 134153707094048) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 8781623047872106397734) (lf 2483101701)) (node (lf 1044936279962452104) (lf 116561923440716) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132676) (lf 85221681004558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712109) (lf 1062927584633028622) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13758472325) (lf 16107462768) (lf 9076843020541638803512) (lf 13758472325)) (node (lf 64325524299813) (lf 1080959579355742254) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406084) (lf 936839992360697894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 1062930883168043028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118207768879251) (lf 98966247473176) (lf 9076897090125446414440) (lf 118207768879251)) (node (lf 864792845495992488) (lf 8855301942174068244526) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 8707502788712033533960) (lf 1810643) (lf 1810643)) (node (lf 139104597409980) (lf 8707836062781040951318) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 86441664369572064459407374) (lf 116558836432926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 9298122889031309770816) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1107994369112064008) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 1099008059235991584) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 1071964470836232240) (lf 13221798021)) (node (lf 130303739125925) (lf 774711505488019486) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 828743703551475732) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 1044913185855242254) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722761) (lf 123156577935456) (lf 8560262135479863541828) (lf 9597722761)) (node (lf 9002839869819446395028) (lf 1135012670488936512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 882806692436803640) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 1098987170662613012) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551489900678) (lf 819747501359153176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 9298023803242437673012) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 891795198718427144) (lf 8389369933) (lf 8389369933)) (node (lf 925761) (lf 1071947978161569824) (lf 925761) (lf 925761))) (node (node (lf 1368227) (lf 16912810108) (lf 1368227) (lf 1368227)) (node (lf 954875284410613892) (lf 8855401042256591503444) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7852564517) (lf 9002650696090946486284) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 1071946878650023972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 1134996726496591896) (lf 1044953867785797680) (lf 11208417415)) (node (lf 34637770711055) (lf 819741998432305182) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 1062934734277804054) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 8781623034677966864398) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 1008911880586788928) (lf 1062968272603676760) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8264925065921484406828) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 129755660902508) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 108861717741590) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 9297942723055982067736) (lf 48929945329673) (lf 48929945329673)) (node (lf 1135012671898681516) (lf 8855301946572114755638) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321375) (lf 738665108900970504) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 972878680487821344) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 123156980039726) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 828747552714588168) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 108861046784012) (lf 7449927719) (lf 7449927719)) (node (lf 3440973) (lf 7969930278730879074340) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 891820489499508774) (lf 1204359)) (node (lf 128104447402149) (lf 117660629778496) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 936833944040112140) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542568) (lf 9003074034455920082956) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9597722763) (lf 13690830915) (lf 1062958376059502648) (lf 9597722763)) (node (lf 3691421747) (lf 783720904437121068) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 882795697320525860) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856716849) (lf 1098959680723746836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 138551552344142) (lf 9003083079038570184784) (lf 1237015)) (node (lf 3825639449) (lf 7822230230848925761582) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 1099008061853302892) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852597337) (lf 8707745990788493377558) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667656) (lf 8265096191712208519192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543153) (lf 8855355995265201438784) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 891820487486242824) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 1062963868517138464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 882806686598234160) (lf 2483200005)) (node (lf 11611234443) (lf 15033172046) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 972862741193359374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 738668407435853838) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 16912449603) (lf 936857587298205764) (lf 1171471)) (node (lf 101716973740197) (lf 1135006073419169844) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1071947981182058534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990184) (lf 8560117993903508357140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834823) (lf 112160387203096) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845361676440) (lf 8265105211006091182126) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827019) (lf 6789068426640514777096) (lf 1827019) (lf 1827019)) (node (lf 16577847519) (lf 9003074039953478221846) (lf 16577847519) (lf 16577847519))) (node (node (lf 999903581552459926) (lf 138549069316126) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 954875276826345544) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8781587002582412951560) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 747687701318516772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 10939990040) (lf 118760544075824) (lf 1543577607)) (node (lf 130304812884109) (lf 92369580523550) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 972862741596012564) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 8560117990604973473806) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9530605704) (lf 783720904101576748) (lf 8707908145663846449220) (lf 9530605704)) (node (lf 31339772698647) (lf 123156577386568) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1071957876786708536) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 9002947938064399990804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13745439023113) (lf 7084324427007554584600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 1135006070466002996) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 8707538817509052563464) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 107756703318048) (lf 3219847) (lf 3219847))) (node (node (lf 10773132750418740527108) (lf 105564659515436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044231) (lf 9298239994716249522262) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1062926485121400844) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 7674674287159932289060) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 1376419) (lf 1062977062656868400) (lf 1122313)) (node (lf 131403384938639) (lf 864777995108745246) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 101165472088096) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 9076870019049658892302) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981044251920580612) (lf 1080971125838446656) (lf 1071984267951456360) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 134153707151476) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 1098960780235374614) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092911641) (lf 8264952076524132401176) (lf 48932092911641) (lf 48932092911641)) (node (lf 4362592287) (lf 1008906378532208694) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 9002749773083725561864) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 108864805044256) (lf 3178773) (lf 3178773))) (node (node (lf 8412526037914533249156) (lf 12080185396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532535098593321028) (lf 972862740790706184) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257863) (lf 1071933684510490636) (lf 15638257863) (lf 15638257863)) (node (lf 3440975) (lf 9002947946860493013028) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 972886382303969318) (lf 1335435)) (node (lf 101716168319113) (lf 13690830920) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301381) (lf 1071941932861472780) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 7969669057857863204878) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 1597518) (lf 8560226100085774745656) (lf 13624500363)) (node (lf 12282388627) (lf 954857690277511212) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1044925283906158628) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194641) (lf 8707601874500905631764) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650327059) (lf 1135023667417153620) (lf 9003056061838852423768) (lf 30238650327059)) (node (lf 101717107974297) (lf 7084369475098456277038) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311374647448) (lf 1099009161364930670) (lf 119311374647448) (lf 119311374647448)) (node (lf 860217) (lf 1062958373777801238) (lf 860217) (lf 860217))) (node (node (lf 1302683) (lf 11275583518) (lf 1302683) (lf 1302683)) (node (lf 106115624304824) (lf 1080969471202017344) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 8707745983091911983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1062968266563715104) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1044936275599491120) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 131955623329876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423588720623630) (lf 1107970730014720014) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 110016824881924623630434348) (lf 9002749776382260445198) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9961593105863866925062) (lf 1134993975838007326) (lf 1071965576119566404) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 1080963977402253366) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 107762541953072) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132506990739664) (lf 891820488291549204) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 118209782145171) (lf 123155503644696) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 8264961099116549947444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 8707529810309797806088) (lf 1663131) (lf 1663131)) (node (lf 16510599358) (lf 936838887815544864) (lf 16510599358) (lf 16510599358))) (node (node (lf 53328528793625) (lf 12215189558) (lf 53328528793625) (lf 53328528793625)) (node (lf 42336097181701) (lf 1008923970718318664) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 9002758795676143108132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 878297595049787416) (lf 134153707094064) (lf 2617434119)) (node (lf 1062952877763674252) (lf 7527046288075924013086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473473078771784) (lf 85222217744406) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104127393965) (lf 972886380693356558) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13959807112) (lf 1080971124496269356) (lf 9076861041537218084932) (lf 13959807112)) (node (lf 65424633159703) (lf 116559507521614) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1044942876092203076) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 8781695095570539806740) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31338296188951) (lf 7895981166252251250712) (lf 31338296188951) (lf 31338296188951)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 882780298318970888) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 127550328537120) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 116559775957036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 698134917183275016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 891802895568371724) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 8560172045895129923620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143286557491204) (lf 11678277678) (lf 1099008059235991600) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 9298023791147809767454) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 13287817243) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 7969669061156398088212) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235091) (lf 10939383880) (lf 1099008064738984044) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1062963871671484496) (lf 5973401625) (lf 5973401625)) (node (lf 7986913385) (lf 747680004737122326) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462613) (lf 7527136356769936703512) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 8855446061760190873654) (lf 12953575607) (lf 12953575607)) (node (lf 6510288929) (lf 882780298319101960) (lf 6510288929) (lf 6510288929)) (node (lf 3277079) (lf 1062957271447273504) (lf 3277079) (lf 3277079))) (node (node (lf 10847144912192639614982) (lf 123157382692916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 1098963530357309448) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 8707908128071660404772) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p32790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83e0e7820ea57b17dc95dc5d70c2d01ee0189203241e01ea95cc6fd1fed0b6600e80b4810717c416c40818c3e1992000c0810002020a95bc2ef041d4ad61d6803107894ace30f8680a37f05fc8df52b18d5a17cc34052af84821992956c0a301c14a861d992a0a5571ab434052a9a5021982953cff123563f8a952c3ad00620f149018483254a3fdc1618e9ca41f483c3ee52a580620f14901847f1fee175491952a3839617c416f81fea54301341e9529b805200c4016929aa53f0e442ba873ea53b020403e8157005200c494dce9d1fba128c94cc3b30bae0f4a90dc1cb02c60b5c90d8080a52f099c0fe5295808a47ba949c391252315d40db528f8016006c2f084a107a54a360058017251712941618110a5131c147fc52878df617ec8ef52858a6e10ba266c4d1099a1502941c26903f94a062d986e0a4070eb42e68481078913a61da920289cf139c29a84e8a4ff01cc8ca527d8a2a49ee23884e4a4f31b0c2f085bca4ef120c1e252758bc21284902514b8766452a939c15d1e7d49c616f925ca4df00bc0158de0a4db20843b4526b830a49a603180928603180403383de85ff0bfc1a48300824b016c0d38124a4cf175430b51f3839247ca92ec1cb24b949960e5826703fa02f4931c7a10eeb21043ba5261801e002c0a3525f8016052292ec5ed00be07fa92dc3b507b149660e580e502b20b5c0ff81270f46495e41e877e85a701b41ee42cf85a60d0c16752558aa215ac2c5480b80e6202a929c1350ae61392928c4d307b1493e2eb8612a49b14b4925c38b0e7d1bae0a78e8902de3dba0a7c16d02f23a420a5c14f002e052a372c0e7021519ae37585a50dc9199e33585a30ccd49261a0874097531b443698ba8a48f08cc13952458bca07e2921c2f705e208a2920c4990a8148fe36186e285d71b0c2f086e283730d1c1a0856f03710b9617582e506a908461c4838d042148f61c382f8a47716ec013523981ce052291bc383074520ce3e9883283b70724019824b03b548d60738110a4671b0c3735231a0ce41a43429064a45f0e0c1d25201867e4804424515f833e457c2a0522d839e48ae30182108b270d141a583a48b23164c29685908f8b210c3e2522988e61b2a913c1d1046e009a912d13d065a042a16cc2d903fd488e1c0839ea16b0ecc1e8800d080542ae85a87190e2e42aa85ad0b50e4644a2853c7030e02429a910c34706a6096290fc1cf0bfe16f290ec1cb02ba0b7c03c921b83fe48663d98760a42f03b4266847ca42b08642ff80650419484e049806101b9484603e87938f26483e42387628f7321043dc520d8c1a07f4905c7b31055482642287b4a40f213c403c843100d48161d9920380860f4a900c8530f99077e0e4917303bd0f0e1d683c2a3ff07240ed4e7b82ce05740b98e7aa3fb321c62c816702aa2fe40318c6ca3f747ec5f2815517c547ee0b3815d188147e62f98612a3ef0eb42e283e5078547d63628540a3e70aa42e3803703b947c636f8730a3df039c08651ed8aea0e443a0514f8712453a8f5c5710df21cfa8f4c73d05de0a028f3c19d06f604640d551e5833a0df405d81aca3c71b6c36b85bc836f067c0db51e1870a15b439f85fb06ce1554399861f0229477e2b691dd870a1d028edc4c323b31d6c3c351d78ab61cca08ac7310e661b0c2ed85bc821f043c00781148753073402085e30582087c0fb43a787520d041d34757809a0f3a3aac0090eae1d528eac62508050f8603883e08f03210c3c043e1876a137c30083e0a3a70e3c3a151d18bae0f328e7c5d9042e18528e6c5c703b5472e1da91a8894f0e2c39e4497892e129c2a051c98c02471e36182f10df547161508354a3870ed42fb83dea383013408851bf81ce05328dec3b5235946ee1d981cd009e009a8dcc4710a8146de11a82588ef3211c3bc4839908a20e261ecc3d0a8146d62f2804f07a11f8e41087e2a367211c3c951b18d861bea8d7c2a7066146b626a83daa35717dc8d251a989aa0f7a3cdc04b058e04423acc7590f3502860d180a0a34f0ed41ed51a5876a0f728d1c5fd2343181413d5195876a46528c5c01d02a11e0e8c58782a33f10fc8cec75d0f11466e2ef8664a33308442ff91978c061d0a8cac60507b9464e301820ea323073c108518f81d6051a8c6c0e7028d462e4298822a31303fc0828026a30f08d413f5185876a0f828c1c3b50c0a0f828c0c1cf0c0a08423b7c8410edd45fe1b383a48fe7214c3f947e18fc21dee41e877a906f210441b517d8aaa28d28bdc6c30dc145e62a98430a2ef15548bac36b0e65204e42387dc9017181410747f990a6202a3aec75d0ff1203e41388128eb71d6c40751738fc620843cc51718fba211c416516f846a09ea8b6c5f50c25186e2ea86e30b5a184a30cc6190b42186a8b5c365073d45a6194913aa2cf07440e98354a2cb08d412f516386e645428b0c1e106d209628afc0ed036d45761db83b90a81456e279846f0919456623784c2a2af01c41ee51558532454e11a836906a90cf6139833d05c1454614b82e0a29f067c09981b6a29b1754309514b8bc20f4a8a4c7910f6721143ce475f8ebe1eca3d7c83f0f5d1eae42987aaa28f039c0135145833e06e28a1c4710965212e426884aa2831f5489fc8530f0544f6193913b86c60e7a89cc36904b544de2d985ab033e06dc09a81330df5) (ReplayFast.packedGroup 6 0x20fc3f847eb907e1faa3dfc8430f7d1f3e42687ce8ea721343a947ed909a1fb23e8c8530fa11f0642987c090032104400478f90821e3a004c8450011167e414859e8a57207c2954819903614aa40bc81d0a551f4640b852a8f9f2064295433f8fa20cfa3a9c7cf067d00263a98008a39717f492d51c98a264952169c3b505a508460e78210a37b073492251b5839e48520edc5cb03b546b61dc9216a32715b49245181876e47528bec56923c91d5e1d98756a2d70e048b54ff980e246f27fbc3b323a13fbe03891ca9fc717e48e74fdd8aa645f2077c1a101dd08fe0e8823e841b073c1064403876e100a0fcc1cd03f107de0e681f683e707340f941f5839a07d21e7c3b3079d0f561d983d4854b074c152447d877211f20f8c1cd03e106d60cf81b48377067c0dd41b3833e06ca1e8c3b307a10f361d983cc9faf01bc8c94fbb871647aa77ec07323013a761d991b49bc3108c1e84005800a3f8a41ec33306c60cd2419c47109c10f6e0958026800b1da41ed8063076a00148d68fee89bf030c01342638432202a002c3db000a1c8c38587171fae3fe47fb84df2391097612e834504c50f6e3b483db00ca46547f143db9dfa3eec41983db1fb91dfe1f4927687b71da47f180050602063c7fc83db0dfe3fdc97292b91d390f6e3b4805f1fc60c047fc82df031e001492e87a3107a1dfc1ed812701c6039474e803f251637821edc76900ce0ed425d83da906700147eb928d1fae00147f18769060220ca987c03924ed4c2e03392fb8bfa4692180c3b509a60c0296bc61f0cc14b0e2ee92c2a2ab0e1c8aa52d1854e0442423c0650432211a3d3c7d30f4d4ae625292d6a56f0ffc21a520d839609a4348920ca54f1a9c306529b808649aa946c7231fdd464e0e782f723254a260e782110365211e0e78846a4a318049284805909a2012941c2a701f149de1d685c524ed3f767ee8feea4e7180c17791b0a4df01c48c15241a3ea1504076847ca45701cc8c144a9895249028d4c1cb04e207f21e2c3ad0789455e346860c83ff072c0ff4ff38bf64aca7f8c06f039e0bdc91547698ed23f7638e80049017073c4054fc7805a05bc03f4f3f83964a0a3b4cfe31fde1da400284d32511378637f8ff690170bb440547699fc61da46f04e398bda4a5a6f0cff90c02037c03691849ae717142f486910c19326e1b183a4908f180c95b48338e1a3fe23cec3b50c0a46a23b4c705000912f63b588330c190f76419876a87a71a7430640059fe23f8c2fb83b5000a0f746b9407b83124bea002cff11fc617dc1da84bd000a211c02c8ff11fc617dc1da807b19360b7c7fc930b1fde0fac0b28fdd0bae4bdc3418fc7254e002c03683d307a238e42ab82670ed2496c26cc4dd09b11da620d84191bc249bc7f9807904921da414788210f750f7e03892d0800b00147e343d9892a1502002cff11fc617dc1da83d91ff20f7c7f78005097b455c77e4005908e072c02c85f103fe1e8c41e877f0f3a21143b084bd02ca00121efc847039601641ec8ff90be207fc3ce88450ec23fc47f18f3f25360f7c0388efd00f2054c0ab8e9d251a4ae21efc847039601641ec8ff90be207fc7f88fe325a23bf49398ff125361e744228761108e016403c43d99fe23f8c2fb884700b2072c1ef8efd26163fbc953806d1c72099c0fd879d0f46211441e87610efe0f621efc3b500e2137c1ef43d9908e01647f88fe30bee0ed40b283d8a6174c2c7f848479fe23f8c2fb83b5108e3eea92cc05f24b14c362ab84b2a61317dc983c3b507b93cfe7f18ff10bee0ed479f83dd80ce0f7279fd3071f7635cc02c8fe31fe24a9c0388efd2612175c7ee8031261a3fe42f8921d1e7d4c3603d8ff10bae3f741f58fef26173f8c2fb83b524a14c267f193071fe217dc113861687b30f6425d8005824e001403c53079fe23f8c982c5f726070ed4423c07307b920d642388348ee721143b9483b908220ea96cc2490b92103496c53018e52190297fd209051d4b6e0c392daa5fb007406652df83964b7a97dc03f01254be62eb87cca54b1e74422876100f14a862a8929d8ada163a7fac00702451f7602480da8f9b128c950476790a61f3419f46398efe20f43b3407b9fe24a9c7f192f900da38e40338d7300e23bf40398fbb00a6002c00d8fc7253a3fbc0b2826725ea01ec00082df0ec61da47fc8847104220d43ee87a50f764a5c2cd85950bde4a947fa8fdd07a24bdc20286830d5a0a447f987490c714a767e385f7253a1da441087a5252e17c49288ff8a5f301c403380731ae6014c0368e391f763f5c77e816305ae4bd47e352f78bee493a97ac1cb04ce000490c81faa5e70e141d252f186d20b4294bc1cb252d4bbe2e9861f0d5a1992976c2ad090e03e2975c5b30d0101ee2eb85d51fba01ec7fb52e9870a44f225cc1cf101505f60be8092896b12d429784b8a5cf15bc2c752e582aa3cfa07bc03501ca120c07b52e387660f4a970c5a30d014b7e0fe8291241348243ce52dd868a09e23bec8450ef94b0e1d992c2a5b7135c178814a8107072c04152d98c3a18f296bc2c3021d4b563648354a5a7039409352d18bee472a967c4750a814b362d785b1004d4b2e1da85d32587012496152c98856106c2a044d989b21502963c4d702994b162fc8616a58710b41e852c18d5a4aca95fc5370b1d01ee0b2805700f5)) (q (ReplayFast.packedGroup 6 0x2946e2908122664d7c70c935d005200bc018802d200a437c77285d925f2449c0bc93630ec200041f89365908644529b1c0a51b8a4d863d99361206a4c1488053618bde209a9aac2ab26a94d7e0528dc500564d760528dc521020154899935d22023ce48d5816300e601e481a87610bde1ecc413535da2024d6e03891aaa6b310149abc5d10785484e2f7802b24254d562e781dca6a70ff431553518fca1dac03e534f805601e2993c5f705a503e699380f8a65b449c0ba8fb0a6571554399526b8bee499a909c27112b701f490c81fc92b317dc30b47ff814a37140ab816f1e720f7c893477581823ce2131c605041903060ae8fb0814b0294880806701aa033c88a8e7512b2098c052910100ce00f499590b3031e024c112912d2102086481a80cf1cea38e43d0877504ce3ec4060932c8b33019404940a58b324cac8598219206a42040528f3900be089489685ed043e401470c8033048a20743c887b3252e39d403081fd04d21ffa2ccd34f12b64454131932b2166063c0698e75014a3ce470c908100f6024c77280410b3240124adc44504c64cac859818f12b6010c909495b9c32029479c90df075a00d4204895b1cea025402d926b269f019c880526b814a3ce470c8263265642cc0c7908100f6024c772804101ca40140e4824500121db4053495b84c64cac859818f014a3ce4030807b01263ec4772804102aa256c80240a59c32098c9a7929b21be00d4840926b0082401412e82450ba24d0c3ca876f26a244540698e75012a02929a8c445081210cc54e534fa65642cc1319081043e089410c9005225a40d42e3824526861e443ca87b30f7238e473a80d3222a1aa41478269220244cc997c4d523954cae995932ea69b1ac43095343806609148ff534180720aa40ee533d80be0b5c0ff532d9e7213549225329900e20624afc5e303ed1ae629684e484c7257c880806704c6401402086b903ee2a062d091a48d7342048808067265644b499e895f04c640140208a8115b2469430285fd206a44cc35c826901aa2a9c99285a103e94c961b49164960b02c42194a81a202019c9a1910100ce257c13190050082024c1da912707d20fbc86f91150bca4b8c06a81f703ea041c1b4924504be11c41a7922712c304bc077495f84c64014111912d224e087c992477180c6060c049445fa36620b43064263a24e098c06980cf03aa09748408e19048a440403092fb2356420488a91330d2e44b435c83ef1609098e8408e750ee23ce4031845f222a035470c8fb10066091488091ab225a4cf440e87910f2a1ecc3dc8e39052640d41ca826288bf1dc479c8e75224e117c2be8fb088bf018c22f843b0fff4cb4880445f80c64ca4893908107de1aa422f91010ffe1ecc71c934084c7098c85947718ee24cac89647719cea1dc488a91271f6215f40d3811707de44040338a8112b310ec9964771822e39d40ea91272102035470c825d1f6209140b081a70b323b943b88091031242cc1ca8a4f24c62a623b8c94512b206d492a857312c213dc4af4599812a0914019805b03920394052876d0ee200243cc859923fd3fd602d87730efa3fd405e534b8a6a162a4adc44521be07548408e1904ba10cc122840912b54d2610c8092a68f0894049534589060f129a1d1ab22594d0681a826326494cfe02e82670bda4b7a99ec69126594cee2119114a6534ca489653398bf2176499bc20f041a07dc8aa81f4a66b17940fb53338696097a998c5e503e94cbe38f912ca65b4bec899532ba6124402994d1ab22014c9e3bd8796a64b1c8c85952d180760f140ee847f25a1482e2f6920a8f871f0c170443980b23f1a219c4330a6210e291cc2770bfe464226fc0e709be48e28e6c277239945c68b88b70893f11ec36480ee87b3127c1ec412381ca0564091532386460e7a990c2a124514c7e11e85bca63b3f043868fd2a63709ac33953198b561982060c05b01814c5e29a84b0a42f17cc90b40c1834e030298ac40723ed4c4e1c58354a623155439642e385c60532987c5510961482e71c86a924154b961c892d98aea45128f0c553085d040608080ee96e300d48f04a838b9a0f12537ca6f150604645b84a6f823a046c537495392a62b5408d8a56a5730874049528d86820c0a945c5f30d754a2602192798bae0f4293bc5f50c2d49962f98616a4c70e0c0d94bb989064852540cbb924aa2a0292ec8010fbd49562b781b4a49312b48a5524580ce469a920c0672385487664c8540a42f174c3568614a2e345c48f5520ba41647aa90ad1eb0b8a00e44168813078938e602e8e38a41b17b40fe51eb8b8a18328f4c5fd230947962e98612a3c310248fb51d58bba0f428e8c389239f15bc8a240bf817e498c0fe51cd8bfe083205cc0b90ea946668ae9240a2c7015c90e50a780ba49926f0c38b23d1214e2f6920c87a717041e9484d833e4a2207bc16b01ed21160e7919890870ecc6f04841831a4a2a41fc0551c7120a634592d8904f016494b4821876649e240fc6ff214d20760e491cc829f05cc0a7481ba3c2477a0d6c19d03591cae392872a83b307240ec41d78392075a0eec1c903b90f1e1d683c68ff70c1c8b141af833a06ba0d5c19d035506a60ce81a883f7072c0fd41fd839607f23ecc3e9261d1f2e3ec87ca8f171f643c547d3904e1fea3b5c7d30ed51dc641087708fe3) (ReplayFast.packedGroup 6 0xbc126807d07e64cec3ab424d8b8e00bc2f680550ec61d848d987b3103a077441f920d03fe0a5c1ae826d04de1d9c3d4824ca26b1ffc02685c3224e128c2f292e28b871ffc02692490e2644d224cc7ff009a12648969249226a4dbc24c912d0ffe013492491350b861db481a85ed014a371473a84a325c6179480293450f3e209c8405345814a371401591b326aa077485982a7265f06340874ee58b5a4baa24cd1010bae1ffc97c807f0be6013497184991dca14dc8d5925b00e21392772c7ff0bae0134971807f0be6346c254857124b51ffe3b69035014a371473a80551dca00b43ff90b302da01e405c8f39265e17b4880935b22594cf601683eb26894cbe73a80a51b8a01543b690351dca00b43ff90b302da01e43b087b302474a5c84040b98ec21df43d9876303964cf416b80e50b3a07ec05c8122a2af0aa40eb47ff9dca1ffc8969157210103062f280c0a2af1db481a80a51b8a00b473a805500fe38e43d2926d00f2055c0b78f39224e4cbc88047ff8ffe455a932c6b1249d455e0528dc5005a39d402a80790eda40d40528dc524ca40140168e7500aa1d943dc908104ce4dec89a85d500fe17cc309868322ad499611085d924ca01fa9bed26d00f94dee2e782b100f21e4c0ee537980964d8a968c5d125a14dde2b99144a6eb01140894ff5834e3fd299bc5e5009e4cda9b9c06f05da083a9b8c049079d4cb62e393428edb01fc2ff876ca60702648c0515785220e6c7d851338f720a3a85ac5c7097920be313823e8edb4c0c88043d58b66168c373407f8eda01fc79c882f07aa38640528dc5106249b49b48e7500d24cb40528dc507aa3864417883124da42d288ac5c70bd21a4422f93428edb44cc417876d225a445480285c70bd2455a9b4c02b2637015403e5115a2661db4896868d2636449c9b4926d1062445298dd3690ec21ecc89980a51b8a4c6c81a80591e7e420298dd31b26d249b4418882f22661db489685e923d6183486f85bf0b861c8c027913521660b0410981f69017084c405536980fe3ce441780a51b8a4da4029932d80b240d400091010f3a4cb29b4c82f014a37141ea9368a16b00ac03e407f905e02946e283d51c3200ac02b807f24da20c43b087b3216a40140528dc500ae20bc899876d225a17a49b89127263618348f585bf0b861c8c86f91352166013c16081f70426420479f9034a6371db4896931b22654dc69368831216a40143b6912d2266445498dc6912101445641791330eda44b42f4860d23d616fc2e190df226a1284060c04f25c501fe060807e897b12f403e50b58eda44b42e380a51b8a015c41783d51c3200ac89985e9263601f2417c76d225a4dc479c882f200a171c85a482f814a37149b88f3900ae0f5470c876d225a0fcc88a910107ea449c1f690df0056346c2f28e9d009e105420f92e3095a128c772815700f2469c3b087b3105d4dc63b6912d014a371488083f51ff2449a85ac3d51c3202946e2802b00ae42d49aec0c100f142d60528dc50eda44b41f690df07ea449c88083f3222a0f5470c802b1a361d8c3b091b30f660774417935d26e212b420a91a50b4216ac85a5371883e126c1e687570bc23b941589134905f1db4896913300e601b4417535da34e4402417d035105e39d2256c4cf099215021eac76d225a02946e283d507e60fd41f691152202449c86f804908464d9474e83cf0b7e16842f0900508fe128c7f79135005e3b9479c82b102ae039407cc0f903b90f560528dc5095a1db489683d5200a171c89985e921021a44306926f906249b400044ad8eda44b41ea90050b8e44cc2f4926f095a4c6e936883122ad49be88080a51b8a015c02c8f39206a3ec40ba912709aa49ba256c4ad014a01f46e243d5895a02946e283d51cea015403e83d51cea44cc3b6912d0bd21d8493688391062420434891eb0c1a437c2cb85bf26364d9421d911487ab440403683d5014a3714840937100b24d729b8d133014a37147728fb102ce00043b087b31e7e4d768ca903487ab011c0e684ad22020ed4899876d225a17a40528dc526ba39d404b806d004e039c79c805700fa49b441880d1222a1a3c8f5860d21be170c1ea9134a6bb011c2569081014a371402a91330eda44b42f4869104d601f43b2926d0f7220c414791eb0c1a090486f85c3237a0b1c89a482f84e24832256d1330eda44b488080a51b8a00c486f802f200a17949b291150d1e00b477280290bd20f5489a85c3095a183421d88311cea49b404b806d00023ec48dd815d26b912b63b6912d005202946e2802f200a00c486f802d1dca0f5489a85c3226617a4347860d105e200422d84051d390f562f284ad058e0f5405881f8a6df1c5c893536d89461d5a9b5c5d726c91db63b69100a6d301f40158e18a6cf013492453658092210a9b0c4130fe2205a9aec0e71e714ce610b93389e7f17bc79f476da64e420489980a51b8a39d49b0876c8eeb20043b2476da6ba42cc9b380a51b8a420402a87610eda01f403c93651c3202543ba8ee50fff1ffc8804775a6ca38640528dc526d2437c1f5877522014da69b385d7009a4d8c1e89005080a09140535365814a371488087ff1dca01149b490df25f2449c1f885d726c94da688080a51b8a0fac3bad12707be1dd29b3c0a51b8a00a4017802d200a3b949b1c2210bb24d7e15f81f6a6bb))) (q (q (ReplayFast.packedGroup 6 0x2b5a3e8c46f0fa14f9e33d93e895af4f9c56b53ed88d24e529f4c38f0e814f9e5079397a72a11a49cb53958aaa4a727f9c56b0a2e162a56bd395141d22464d488911fe6213c56b92f306c64fa41d38323060a11a42c88517031e037c05b93e6a7d71b443698bbca7d3213c56c53e795662aec56a829727552b5e42793d515ae28aa9f2c323074d2b5e3a38ad6a7c311e40774d1d86ce34729edc3670e653fce44893db27c21d144278adb0d0644ec2aa8733070a477c2b68ff30e7d4f8e79881a71ce14f8642783670e8a2b6a9efc4650b214f6e3a68a2687470e141d151018ae247723afc37d0cde15a41fd80bb220109ce139875f08814e36363847ca25b0bb4037918c912326a49ed912d112a224440d938ca76b0d8c89d512d93524ed49ed8a2908d216440ce89d9112a224440d91df27ae4bcc94e8a2b0cf6287c1ab83630a86154439289eb0c6e27dc5a8851f06fa08cc3958fbb109244b45034f3b8dde3cea9eec0bb27554f6e49a81bf144d4f6618283a6a7af118c2a9929ca24f154489353d586ce4bca9e9c6370a9e1caa209c3fb08254f4623784f309854f3e2b5858ea79b15b49e5c4690b1d4ed69da89a8a793022c07053c788ca43729e2c36507494f0e190839ea7830ca41d353b5a5a24ed450753a38aaa0db42b6838b0e661cfc3a0864b27454d761b6935ca77f11942a9858aa77702b49dd539b8aaa4e6a9dec5f90c254eee0548026a77314dc21a53b5a5a24e4c9da836d27294ede2ee92e2a76b1d243a78a2b26ba28a29d9c1a708814ec629d8434a75f155439853ad8aa214649cd53ab86f6159c09086ef035e0b849d4c7c50f0d4e9e2f083d0a73f080c9cf53a58cf60e3c13d806b04fd4e8e2fd8114a74311d4077539f819209e29cec56b0b194e6e2b6858ca73311a42c853978e9e28a29cac74914554e4e50781c1144d4e462b480bb035d4e3e2ef81f6a71b1d14515538b83c20b2a9c4c36522754e1e23884e292bf097c12d872f015a257a9c2c5910f7f11a43df53838ad6145c2c6538187f611029bfc10705994dbe0358026a10316948404b518d9e1b445a8536380c203323d7c7af0f8d4d762aa93458cae1cca86fc21f21bd4cee32c80b104bd0b0e161866aa647467422052fd8ade453a97ac367227541fe1c6907ea5d7180492d47bf8f7e4b461b292f2a33f15a4090919f035d44068808440a4930b441a7825aa41f0e142b6873f250e17ec97552038c6e29323dfc7bf239b0d8c97947bf88ca1efc2aa83670e621ccc2ed86650b6a16dc40d5147900e122289dc381074944d62498540a25b0a5c3b351278ad6449a3dfca3908ca1efc519507f8196473a7e3c51910a315442c6484f865a0e9a3dfcfc71402282c1fd89e508ca199c7e38445149a18dc2a7835d052e0e142b6873f23be17ec18586d10e56213c42887bf0fe20acc209840f048a28a41de8a3f20fe15448d891278a261632880d19d035d1d7e3af87fca1bf01040494f2d8c024c1a735ce6b1f3a069c79650dd88061502859c04d23a942062d98660a06b0fec5e5500586fe0c6e18d913a9f8f0e9c19089cc9f6318dc57441f1809607c279cc20104f139d62ec81f29c3302ec5574dc580e2469a68ec37f264534662e89342950717643ffc04103e91ea62ea85d721b91e6e02a80788f1f05b49a0877f8f2600023b6c6810b46184a2e1c069228d12669089342867f20bc1aa42dd80d648e216dc4a50f3509be03492fd02a109b601792112659090e9be87a480ff17b402c920d03fe0a5c1bc82730f5e0cfa003c07f000e04a488041c78bda171c354860c830315b439f412980da4bea092c02d1f8e483c3bf4123808e0382073c4871505029603591cc800f039c00380a51b8a39d402a826d21be00c403e87610f661ffc3b69035024640140259363225a20fc8404123814a371413690df0062001c73a805500fa1d8c40980e70ffe048c0c69127240604940bf8f3902a60c148d980f10eda40d468c8d1d23fe07741ae908104864bd416d82dd0ece1ef415a4123800e02946e28e7500aa09b486f803100fa1d843d9876d206a048c0738007014a371473a805504da437c018807d0ec646cc40987ff0eda40d42ca85ed220244b49bc900521024d0c70c804525a2005c8d540e7a166001c0528dc51cea01543b690351f6205cc0738f3905ae0602073d101025202946e290b31f6205cc0e3826f093206943ff80e7000e39d402a826d21be00c403e87650f1e01c40a684d5224e15fc18781c48933001c0528dc51cea01543b681812069071e0528dc521663ec40b980071cea01543b6903505aa060697a9080825342cc00380a51b8a39d402a826d21be00c403e87610efa1db481a81811e720b5c90d91010bce3ec40a981a7025212ec92d418182a642cc00380a51b8a39d402a826d21be00c403e87650f1e1ffc0c08fb1224e15fc1cc81c684df1ffc073814700e24402092c007014a371473a805504da437c018807d0ec21ecc3b690350b2a048a003c07f014a371413690df07da44b42f9910124b612ec1f5912707be3ce43b690351cea015413787610ee61df47d8815d034e049400380bd04ce4202137c26d21be02946e2910107d6449c1f6912d07be3ce40188e7500aa4d72136c7ff0eda40d40528dc51cea015468c8d1d093238642e1912725f2128c8969135200a) (ReplayFast.packedGroup 6 0x460a68bcd171a1e455e8d58cee9a2f34643cc926d07da4da403e91151876016468a921504ee32d23cec029009e010c026941b19422fec62d8d1722ae34249358c6f287a01e402c8cef0f3a32d2a1ec1a1033e054c0a484d519dd49ae02b815700f1455e0b780010f360fd461d8cef264e343a68bcc1d0ec61d843b291b30f661ee48ff932d22ae16542e78d0f19aa345c677926b25ee086c3418cb5051e016494b8265242a30ea109c095014d04261a3835304be236c1098109287a50fe97d8bf2a87b1704124943b811a26e2a11c2250c31042610981090b834bec60a41098426236c1a3835304be042401492fb049233b434e85c10ec61e7c3db828f04ca508c0268c53242a30cc71c879b195a055c0b685ff232231a4a1bc2ed19a1508e29f8533086e336420683ed160517062e0853f034214e4299853d0346204c8d981db243a46ec66c840d07da0f0a3ddd26d0f754c0603b80e095e301642f694288213084c46d810928462bc42e593430f2a20dc124807701b604a46748cf50d46102c98054238212084c46d91ab0d622bc42f98533068e1cd42e593430f321f8c124802906a6097c67a853f0a66493c21b8cd9081a0f1c3678b0a95e3172c9a187950f7220dc57885d50be6092430986830c821d24149534d99d20fc46754af180522bc4026840b080a172c9a1879924da3fdc250926518aa33ec0b7879b186a04a467452658be64992578c5d50be62bc2084c2130be6092446d834706a6097c29f81a10a66068c08491bb0bb210dc4ed8af1a69a508a084c249068e0d4c12f853328761cd465294370be601dc29f8533287a1ac4084924f086d0426585924f0da21b3c0288af102122c1aa1ec53f0a6610d43948b0aa87701dc2ea943b01b604a464c543b8be64d32a1cd351078550de2f9840d0816325c9328004a86b068c0cf8277019950ce03b80d6a67b17644ac4829a3661eda109c353069a084c13d827f04ca236c014882928364cf42e591ff0f2a1ee4147869d0d1634449938cf090530d4c1a6821304f609fc1328828a8630bb49304829834606848dd9431105250bc6785431a85e3052414c68b04920a3c3db883510523364a17c60505a54cf629f85390a6614f499e942e992b06840cf815302da055c64a8c6105da051aa17c2d324394cf63028c98a4df0f7403e42138426465e0d1819f1823033406b4aeb80b23cfa1e9c05702ae4b4a109c34706a6097c46d821307a6506c5758c0b0b96010c345861d005247fc3ca88370f7218f4a1180d317be300a575c5330a7e236c0218437068e0d4c12f821307a61a2c30e941b15d6172c0ed8795106e1ee4414863d28462f7c0698c3097bf09ac1474aeb8086325c206808d15390f4ea0d8ca3183e00a40ed879924da0f4c021804d17fa317429f85390a6614f40d1819f15d61e6c0668c3c95d7059c64543d3983e14fc29984372862338a109c34706a6097c29f81a10a66068c8dd84370426338ca198c1e842714cc29f81a3034246ec21b88db00960104014834706a6097c345821307a6304c5ef8c050b924cf4606820d0bce17e46088c1a87a7068c0cf824907a610345759197019a509a8cbc539069a465c10643d384920f4c655820d0c0a33621e9c269152d084e345804b0082068c0d091bb285e0924a198bf118a2084c65582690bde0164147920903f9084e0d181a12376084c10b8ccf19be05b42f4943524de0f4aa1ac34d06a20fd466c8cdd1dfa460c3028fef09a60bf2a19c249286310344ed542f8d16012c02081a3034246ec0148c1317be30142e4933d181a085c60d85e918214cf60d1819f04d217bc02c81fd0f3e1e94409926d267a30640668c030f3630540ab8ff9180d50b629c834d0e81506ea16941b183950b612282491941509ea13826b04ce32daa13c53f0a7214cc29e8c2d04d230f290ac1a3033e033246dc34706a6097c29f81a10a66068c90a8cc9181e509c46d84370766009c2d8942ba34a330246dcc93049606840d188db081a32fc1d980270b520f42a13c1a10346073401383b51981509665582671861507e0d081a3284d4856a0f81a10346509412382491816073490a54298346067c066826512b5509e0fa81cd0b4e009aa12c34706a6097ca1048db8342068c46d88dd004d508ea11840b080e304aa11cc17081a336aa10c1a1034621f643d887d004d507e0d081a3283a009c2d891a519dd50761da8cee88bf117c40e541b848e302a90ac027076a3052608c1a3034246ec609804100962f7c60283ed242a18342438831184249b42f1800102da3044109941a8353046c0d451f18ab20dac8f853378c0a01cc99b541b858207caa0cc201064a08b2a0bc6450ca216f2a0ac5dd0bb612baa09c6250a8150460e881cf04f1050e09e8143004d503e27384eb08e2148a163c2c727e550361d983b7085d502e2a38412a813193c32185bca80f1b6436e85bc828b0e242b98145036d50162d685a10dcd500e1c48133036550062b9813503694ffe3ae8810a7fb15cc09a81b6a7f70e240a081b2a7f314ec29b84e481031abc04053f787ce3642903c54d0daa1cac9038ad6a72718842014ad788de13d42464891912226a456b9392a73f0d141a0939ea7eb024407053f38bc607e29f8c325040e089a5c3c5710e7d0a062248b8684fb0a041a5827ca7df19542174ad79122)) (q (ReplayFast.packedGroup 6 0x10410f941ea3f30cac1134cfb8ba61ab48fc4cdda89233741f38cfaa8930fac1f88cda98af22446044c4d98ae05e4626426d84da0382a21c07d24323cfa91cccaf07ce32aa8cbc059254a3cfa608cd0107ce338a136c26d24723042136c26d232e33b2a1bc27b24294abe01580311825465e91c81090d66174c1a9834d232e4ef413d4b1784421862156c2ad162d48e608486af2472174c8fc527399b20fac675523984da487e97d8cec858f012c16351a1833e22446434d038d5e4aca136c10906a606841a381a304da50b46818d172376096456c4d17a5f62fcc1f68c0a9a0750b468b8d0317e5345e136942d07e6340c6744d0b9a160fb41f98cda9a172fd41f28bf09a0b34144dd4c3f805614fc29c85330a7a487466c8cf119d6091499685dd288e108402683cd0d221e543cc8c5309421ee49368cf5051e49ac37f826504d231a467c8ff1195930861a9834d0346067c06691a105a517063b1807884db049438e942b04da17046108c3f184230461a9834d0346067c8d2860504f63042653cd0b1ae6337261bc05500ae30dc7f78c26987f00ac0d181a12376067c6788cd91ae617144168831102649b41e2800100fa11fc0a9805900ae345c6568c6918a6051c0b6943698431c74136942b024a17040848c3f034606848dd8c0b0b8a187c01585df25f61a9ca2485e70bda1a04656826504ee30cc9b487630eca204c3dc83c3051e10149574c0ba5f633622e0cc191816170460f4c0b824a04243488c2095b31774653426d824a1a9c61f812528561c743048c0b04da2b64682d1950455308e25083cc9817306460585c7005e305497d8c1f0bd218341ee8c229a0704a406d4c3f824a50ac38e81092886487c61f8d0304db182429f85390a6614f490e826d222a016402a805719e232b46198c69014a48e4176822e9a0714fc0d08533034646ec2188cd91a0a33a261fd42b0212049438e9443243e14fc0d08533034630fc67d8d03193a46ec66e84311a0b102450f4d0384da445402c80551a1632c4a1a8c36987f1824a218109024a50ac38e921f0d7a1a0c1da802b0342068c30f85fd28961d8c9368813106230fc0e685df237651342de927316e247ac07385eb1a061b0c68252738e0a1c4467386c319c930fe3829273187d51360d081a3039a46ec013804b18aa2dc4628544b805600049b4807d02a6016402b932f18c650d4613521f8d06306460a8c211816171c0178c2324da20c430685e90bd6307c61f84d323d1308e000807d02a6015c6114c21982a0ed40d081a3039a177c8dd8027182600a40258c0518420004935815318474cbc6034c218ec649b4409883101ce35cc8f58c21183e17ac2f6861f18463034361921ea4df49bc8f55443a856510c08486af024a14fc29c85330a7a512c60a921d222a33c2a25c1090d5e305467881a3034246ec341819f0bd2512463dc89118f5512601585c523d620b4418881324da0f14000847f02a6345c62981671901510e08486af024a067c1a9834d03464694302827b019a509c4f5542b833e22445f3527389a64612896c4d324e5329e2108080987f308c653826d222a016402a8d21197650d461f4d178342012c0864ab58c3e487a092cab5024a1c746634ab5824a331ca15912d156a00a4662810906a60d1c299877f28922fb41f683f3197e330c660804f009a108412c8c9318920f34250944303ba1e649368d170b561cc43345449808600fc65f8c4907ca330463a9449185e022c0cf932f18ca05540d38926a893034c661532f8342067c26a8148a25b17142e38cbf009e324a65ec1eb04b12ad6a1580290022004c6628125198e04240d1819f0b7e16842ee85df0bb632fc6498ccd156a2fb402883ed265e11fc8c483c50fca1dac3ac9355197a01f402c805722594cbe6638bed07da324ca24879903ba4d54153932f19795126936807d00ae33047f78c64956b33346498cbf068e14cc1a8853d007e312425b82d1090e0ac40468ab4a8574b34a15523b8342068c2dc923aa88f1774a22c42107a1510e25184a118920ac466654418ec201f2a1ec539069a1ab43a052cd8342068c966541b8d661862953c5ab0cd144b6632912d1951346e66188db8ba61e7635986128eff067c4488c748213236c0848cc9181e1e7465f877f009e013462480430052324c0ed879924da2fb468d8cc11a2f3fbc68b4d1b8a720d3466092fb0c021d0a68bd26b18c91dfe0218bed198a1dfc1fa8d16976f1e4c03c477f80862fb40268c49198a05bc0278c930efe076a3cec109181e332446d853f0a6614f41dd85c9081a10dc3ce824b192601040258bed1892346c66284b107d6120c5db4d1b80822fb40148d1b07861f943b5804b189201045f681a1033e00040a9815718ca052426a8cc09a370fb468bc125198d1e76299853f077610dc0848c0f199210341a3835304be276a092d1ab198104260848cef25f6042446d812517f60104650941b0f3a338460e8d151a322bc43ca87b92356343c1f2869119fe2f7c0698c3a95e3067c415c8911911049608488db0f3a338401491571a1e0fb40928cef15e234546b982d3105618143d98aeb19692bc690a827715e232d2092c10911b61e746708029183a345c650804b22ae343c1f685c518b630ec02a9369024a1d849368d090f6620c471c8cb5254e17ac68d8cef09a6) (q (ReplayFast.packedGroup 6 0x3424637806d25f230ec62d802d267a088493580b919a945ce3b98a2d823e307402381cd0342068ca0e8026886b28b45fd8065283a10d2516caf10342068c1f38cef19c201cc8dd489b888a037a2cec1a71911047e578811f17f6028c2ce411f823e30ec0519172886b06840d1944c823f047c5fd8435087634549858cee886b047c5fd84350ee7019c6774435823e2fec222853f0a66028c21a877319c2102451647739136516a2cec4450a7e14cc21a83f307ce343c67085d707a2002c08441cb87e60fc46778d0f07be342205fc2710bde10ec05f411f80ee02dc051844501b102f60e587730f6607f40fd80bd0b3a047c004525d8a2e496a91dc3f30bda42d290ac19f089a48264488c80a2e701840844cd380da485264fc00b0199327692e83c2983f01ac0664c199a1649bc66d4c139986340479f8cae981b05748cb4c0380ce30ca568cad1154e02ec52b4b71986610ec678426380e6098a43ec44908811eee1cb80790f760a4a326c0a5024a2f841d0c06d17e509b6345821384d24bfc79f4125816e035a052c10904da02944628213024a0d4c1a3834d074221f412c81e503c6196432681cd042a4b3491d85bd01a62dc243ec3a1021209b405288c5042604940d081a310fa07340208215004e4b341a9834d01a6119c5b8c27925662dc243ec10904da02944628213024a21f404692cd234a508243ec1a10346023443e48d7807617448b98d188743042413680a5118a084c04683a0919b336467683e919d50e860d081a30742231e2d385a9004d0e86084826d014a2314109835303420d1c0d188c7004e16d41d086b3044651221d0c1a30342231c01383b5021209b405288c5042604941a3834d119a02046018219042a0e84a1088d711b1300e1a9834d04f6034c5b8d427110123360d181a1118e009c084826d014a2314109812506a60d1c1208259042a23341da8cec919b0ed446680d3195a30cc6788b039c721a449048bde919b4b341a9834d0d5e034c13c92b2918f04240528353068e14e41a681cd04b202043a048c58bba010ca224213814a09b40928353068e084c0e682591186231412280d3039e30341a694111806099c46348c58b620734a2742138426029413681250a7e0d4c1a385390a6614f40cf88c50082096458189b9286e23344cf80d3011630ac44881a707d2318490e932f1939233613688c5068e0d4c0208259137200fc09288cd048a3012466cb03068e0d4c13688c50082096409288cd1826084c052826d024a0d4c1a6819f01a6022c601889107d2305460c92fb265e307c13f8c0704d605544a54b0384da2314109812516063024122932d0f2a1ee464092fb1842322c614869117bd2c0e0208c70953f067c44848c58346068443c802684272a7c1098c1b024a0d4c1a381cd0022096464f824511892a7e1098c1b04da04941a981a1068e068c43c80270082096464f88cd848a26e2109c0a528360422052c26d0212084c46680a5153e33f410e9216953f09b410981cf014a06840d18a9f00822c0a54fc0a5182e049410988cd16e217fc106826504da073ca2d8cdb0212187c29f853308620d4c1a3853d04b250ec002932d118a2a743ca803f0f722a6c66983bd0cca2a7c2ed84b696e309b410981cf014a06840d1808d1607009c1da8ce8814b09b410981cf28b604940d081a31606029410e821516e20ed4a2b4b7196e233b28b9d17307852dc629f85390a6614f466c8b710fca1d64996921c98af0f9466c40a5842602944664b038426233458180a5814a0372581c26d0426073ca2d8c13033e087460d83e518ad233629f826d042614cc0e7945b08625094466834706a6085412c8109011a512a466d42504da084c0e781250342068ca0f88cd182e340467e869116060ed4131802704ca01040029195a65a44ce8998794960733a4466c26d0426073ca2d81a103462c0c0208027076a23348ca8409182946561da8cd8919b14fc299843111992c0e092826d04265094a0f81cf28b60d4c1a38259232a14fc2998431182a33642048b0307ca33b2a25c1a10346009c2d385b50d7a1992a0fc24128960104a0f544ba32a5082a1dcc17048a0012a1bd4531825509610985f904da087408492078ba6185a63bc0f5240d235e1cd839718ed084e1099437042604941369451068e0d4c12c88d70252508629f85390a6614f460a82452439235ea1d942084270d4ca28944b04da0494084834d04f2516446b942715524ac4019824528ba4cb43ca87990ede1f8c1098b712849084e2ee804307a210141098c3300862aaaa2ecc3904ce32ca958cc9104ce30aa554c61f2561235e0929459069a0d4c13c834728a2096455485b111ae0914a27d1a519312aa6a25834d06a609e4136853f034214cc0d1945b0862513c5548026a8b706840d183b30086009aa2cc34d06a609e4a25826d024a30546068c0304ce2aa4555d2cd23492aa629f8533008610c40468aab154e111c5545457811a009aa1bc353069a50daa2ac5dd00860f42a29c245192d5146a2581a3034246ec29f8533086207341368041004e513e1da8c1519b2102444c544b84da06840d18ce9076a512ca26c1cd0082009aa25cc1704da04941a981a1068e068c12c8005048a50ec43e48c58342068c46188c5004d512612c866499a71a0c1478291048209141cb800519a6) (ReplayFast.packedGroup 6 0xf1497d8073076a2bc402385c5038e01dc1a9834d085a09fc1318efd045e0c9449a442d816e039c6b980d1198500061da8af1008a011c2e28c410c0a01cc03e800100aa05bc0b38c37286a039c6b98c7481cf14fc29c85330a7a30f40688d0080ff1e4c60d8cd5085a002c0248045008e01fc3bf86a917b650d461585c5188235cc8f58ca318ba17ac3c78d2119ae0bbc916826501ce1f7c3f287b90ed61d64148800103ba0e4c0a991ae81cf35cc07387d91a3e44b46534c418016067c4168831102646cc93683c500fa000402b8153038e3104a18932f1899071e0e38c949857067c64b8c510b8e338c2f4860d105a20c48d9926d23e600049358ccf02a650c46334bdb888a01dc06f41c781ea077203fcc1b085a01140058cd50f2601fc03e800100b2015c0a98c4718c64cbc0b78cb080ff306c2168047008a01240088cd50f26028c93688311856071c02c807e838f49b4418876310260ed405c8ca91956316c62386a90c3e17f407391eb197217ac2ed8cbb0d8616f203fc5c70ec646cc0ee881d06ba49b441887610f66066c0e3923b241a2f6c3478233049a01fa615cc97192632442e286a90bda1832216ccd50f260ed460d80b90342068c5788cd3080a10b467c8cff00fa1d8c3b088130f66322c8fb8c971956073441f802700da30aa67fc1a10346014c02c8027039a324267ccc1b19aa334c3c983b515e201dc0ea822b19fe33e403e4cff817210b4202876324da204c4188c8b23ee071c6554cf98342068c67c4cd38f260ed45788cd5183601dc05c81a1034602d412082550456334c40e879924da01f467cc05310ee009a669c0b9034602d412a83b515e2324c64886a900b217b403e876124da1ecc418883f241a47ac6694cd58f260ed460d8077017200a4018802f005a2bc49618c2299a730ac1328cd29847325c62885df183a09540fc82bf04591e4e60d80b9033e308c3c98029006200bc66a842d18f533560d180b504aa4b0c64b479399f2335405c81a319d2109c06880b51866090412a8055193201f43c9881c99f3335467c876300fa000402c805500ae30cc6568c6905ba3204176817319a133e605c853f0a7214cc29e81a3102646cc67f8cf923ee101405a824104aa207490e4cffa58602e267cc19f18f5335605c861f015a02bc02380450092067c66a876300fa000402c805702a633646298c99195a31a42e2878f2862334266accd92366204c05c85c5078a11fc6298c9901ce077467a82a701ea176c00086e70cca49b43618683106233e42f591ea99171014213842d198647dc65f4c3f8346322a611cc1b0342067c61181cf1982335467885e90d2230fc6b985c5105a20c4409926d078a01f4000847f00a6015c0a98c69028e0bb4668816d252a314a61fc0b90342068c66c83b30092009c61f8053216933be12080b499c3109c2168cda99ab02e40148031005e30fe29f85390a6614f40d1921d187e3362615c1a3186230fc6154c8b8052322a611cc231981322e018802f197e324c61fc42d1877095405a4c23995a306c611819f1122322a611c0590172068c3488f3f10a6084c3d285c5048249b403e8029016a10b466c4c1b814a30eca19806b195a0294a19806b187e02e461d8c2318363384052805300fa1d843d9920d19e209a46604c1b814a014c6638c1b196634440159442987f30ec05c8cd5184730fc6118cec99ab50cc66a80b90c3e0294034806b1876014c6768c15195a31a4015807d0ec21ecc906927104ca042467c4ce18056305266ac0b90d5e4c02664c1150a720d3439f4c2387e633a41f68c2319b132d62e283c2987f48846608ced182a0fcc1f683f519d2336456c8c3e9943331c1f68cbe991317bc79f81fd18df09c46174c5b996632dc6b98caa982f187c2fe86af0d01301e03680da905730d46358c17195e301c015809504ce20aa603c00126d2301a61dc0a500da50ca611c4211d3930760238c1c981301ac06c4c07981205746034bfb80c22fea60ec5df04aa07d2606c5f525752fee06780a4918f00f40494843801600f4052459d8342068c46341cb868e14cc33386650bb61cc2092c1a1034616d42db8026821317ec34040b9821202e461d806d19dd03e62e782b101f102e608480b918de01c467740b98b3a2fec0e58ce10212002c05c8cff010e04949b588430bca08aa092c1090b3a021c092459d816e2fec65a8353069a067c664827904ce16745284bfb821201cc677482b817a1d820e5c19f1056072c5fd803107d633bc684810900e231bc00d800b15e232d49288c89000e28b62f8916292b308844ac477384ce058c16b879b243207ea0e5c7730213072c084489b8bc2308a0e5d1571a1e02e467f835303420d1c0d1819f01aa2fec644889107da33848dd8049084628b208fd14923fd02e667780b9023e307402481cb00ce2aaa0e5c1cb11352bc60d081a3039e01cc0134a9f808a02d205cc0b9088a14cc29f842f0396047c60e80df06a60d1c0d1803d145b096c05a44358ba200ec90891fe8397332405c8ca1023e3074222835303420d1c0d1825b086a033c5fd8c89005e33bc0368a2d004e073c65a8a9f039604a46378c0d1a2928b608f8c1d019e2fec644819f009233841f38890886b14cc0d18013281a02d205ccaf1086a32d4516805322e62fec1f983e707e2072c6778d0f19c2))))) (q (q (q (ReplayFast.packedGroup 6 0x69c853400380fe000c09280870c3104960008bf2816700ec2e891fe80ff0004052807f007a2fca03fc0b90006174c9668612800750f405c4001817206840d18077000201fc09280030166073c10986b3078a0ecc9618c09004d084e05c8001016617e48f240b38172000467d80b900fe049400180b324e6511c9a640b3817204940018cf10166000403b8213078a4b0c97c80a500a6036c03484350f4a49b41e1802b005a301221acf3f19590f0e629926b18d1084e05c807f000633c4059800103421acca23879319b232b402c8f3f232e1e7c0a991b31902059c0b98c5319a221040858b1719ea0a9c64c85cd03b9000e03b8003014a01b410980da8007000400180532355000e000932701720ed403f8af100020d4c1a6827904860ed403f8af101724b0c000800326b60f0a001c0b9000600c43c98cab19b630c405f8ce287870ed403f8af10166509c1a6835304f2049405c92c306a2084c91c8cdd1822465c928830307860f9c6188c6719ce10ec216c2df16410f0e635815d1905084e05c80e70001049605c80010ba60494359878f0bee184a092c78f085a02cc03f8001017206840d1819f076a2bc496583c3004e04941098c7b076a2bc40d181a1004e073421a803100fa1d843d98f3f0252116a21ac4351955084e29c853300b2015c6578c7318c60f7c658858b0afa22a2092c3b500fe2bc4092805900aa30b2092c34d076a01fc578835304f202cc0d181a10786009c0e68125085a000405c92cb0bee4aac1094435834632443b2877f08690f0e216800101724b2c1da807f15e202cc1a9834d0346014c038806d04f2090ca138213183a095411080b5080a1e74018807d0ec61d8440987b310720f0c609859503fa30b465b85970d5610ec339479d98ce32ac6718ccf0bde486a121c5f72581084e22d821319b6304c018824288b7068c6518ce3005e10d403e82410ec602d440993588427068c34b8213048202d420287651e7e1e843d2880124da116c03e843b006230c23b2cc91195600bc9a893568427084c6488435195510b603b80a5180e01fc05980a50f3a1d940298019003602e400085d300ee3054015807d0ec21ecc06d806b195a3cfc678861f0d5a17cc216479d80a6006c6748af100e201b44154765880a029403b8c07014a014c05980010172305467d802b00fa1d843b287b31002014c67886971e7e116c656806b16e110b621686608f2700bc01881a3288e4abc64b842718751df610b8c1c885b187c3be40b399821e4c216806d185e0ed403f8af11952016400085f7017233ec66580b3181e025405f8d1a816717dc96580b3197d1e4e216806d185e0ed403f8af11952016400080b919f6332c9098c89181e1e9461f937c8eff1014677442d800202e42fb80a5259632fc3bf80b38ba60f9c3ce8cc280ff000405c800b014a012403f8cbf01660f9c66080e7198502ce3bf807f8172000403f80b3085a1e3e0cf92088ed30704493442d8bf2002c052804911b60f12059c0b300fe32b2059c07f0016029405c80010ba610b43b4861f0d5a17cc059861f0022004c3bec3470a6633223b4c02900b201f43b087b31e7e33c2216c00b014a01242e983c50d66109c46d85ab015a19921e2ccd907ce33a2059c6610166198a0e5c5d12681071e00591aa81cf17dc46d407f801646ac000c07701720d4c1a68c1b00024b0c650807f07e60fb46858ce119b2039c00580471a2e338c610827f1862066e1358d0481cf0ed405c81a315e202d465580d1048209542f68c31192e209c0179149103901fe0008c1b01724b0c650807706a60d340d18cdf07ce33b467e83b5084e01fc57880b501a2095413c945d045626ea03fc3eb1a0e33b40188353069a002c022921f18b234446108c3904fe015403f8079232e1d84659877d0c0a460c77e8fef09760b549698c6c80ff054c0ab932f18d900068d08c1b00ee02e40d18793076a01fc0008029006200bc0168af119c2308c05a824d04aa1da2000c07f0f26306c05c800101ce066c21680e7076a2bc40248c0a8337306c3c98001076a066c5788049008a011c65f8ce30d2230aa0cdcc1b0f2601fc00080e7017206840d1819b237609340028d01198632bc2e381ca833732fc65581c700b2066c03e424d8bba4d920cdccbf284e0f12073c0b919c2028c0cd81a30016014c039806d016a1e3c12a9447192e01f45ee8cab049a30c2000c07f0f26306c05c8353069a068c1dd800101ce002c029806d04f21e3c2138c17016a090412a807d086a324c95883c48f1f330c3c78cae81cf000403f8793183602e4073842d8bd632bc02c842c8bd70d4c1a68c1701a209e2216c5eb0bda10b4a14878f986a090c41f442d81720d4c1a6842c8bd702e41a9834d1952330c02c85ed085b305ca14827881cf00042e283bb00fe1e4c1da8c1b00ee0d4c1a6827b01ce32a46618ccb00b210b4023822b184231bc553442d8172109c0d081a3004e02d40e68241086a324a073c1c7284e039c02a807d078b1d8493687b31062483462d40e7985a039c0e5c05910a5071e03b80b701ce03442f48691195e016460c400198361e4c1da8af1008e011403985c500fe02e462080011892311462a8d73084e317430f94350d5e309402a84350482072a000c793076a2bc460d8045008e1714620807300fe00043b188132366) (ReplayFast.packedGroup 6 0x11bc27981210985314662882fc98df14b42584c6d8aea457262ac5f318a931ae23c84e298d31bbc23786738ace19ca186c30d1595319e030806504f130e694f91ed0aea17ec61c4c1b98362b2a61fc36903d630fa631c013004a043262ec3690dba19743974c5b836e01a48a24c599e9238a41388f6298af018c0a34c558bea1d0a629c34f04b13146301806b0419313623e8540988f176c1674c4180c605324c3c311130d30fe01e8258987b09fc13c85ff181701941074abda0e641bc3429070908b0e3c605464182320b82186c955061a2af231fc5750722211219ec57523da4a7c0db91450cda1bb408b80b70679165e32085970c7d302e33f867d181530ee32c825c986b1d2461a4c39a2ba045261bc1e7059d30d63a78bd8986719548eb4c318a5e138a616c049096130ae0e98c0e985310348434c278a5a4ee21edc23906a904c609883da984b068414d915298470c3c5044c1d8aea453a4bdc319061e25ea60dc31912a930660a181b6908b211403592d8982b16849704c09869e0d141a98c08929326640908948982706dc8af814c96f725ec5bd811b14e5304614e86ca981f0a6c0134c0b86d2454c8b3829d0b792f7637b8bdc980b09ec602827e9813459c98f8354980f0ddc1b98a7298030dd46004c0580d6083a601c67b23d930061b98b2297ff0a741aa4bfd8b4a168437d4b7196e20b425fdc8370f292f961b48be497f345041ce4bf7803a05325fad14903b92fc636385bc97df1d145d84beb813608fa5f4d29f021247b25f2c25b056e0d525f1c57507221d0a5f0c67f0b792f7637985bc97b719f49a94bbf8242159c0d54bb986d2078422d82d096e30d3c1304b21846a096a578c37b233d2b4601b937a8fb31e743ec477380b21dca555c3e522e12a9e1f2920a8bd7157c2f541258b9e0492541c35f18ed254e04493f092971124a0541a98ace06a2480c02d24d523fe1b4938a88730fd421c42e381d60b8a471c05d252d236e038932e8f53174c3d448cd86ce0e8a421c36127a521061da9250907f0e0c8e7470da1561bfc386870b215110662ef841890730ed4578482b809e4cc2413c367265520761118a829003013c8de47d98aea47b494f914f0bf61bea3cec38327f91e4e1c7867f040a45ba3c7c56f0a3216323bfc20124791df62b6924a8ecb154c23185888ce7476c0d5465f86960d0412d464d8ace046c0d545eb89de45622f4c3871e7115f6099838905f1116e1a7834303c2096a21ac27b04fe025c9b7442d80d648b2214c65f23ad0dc61c7867b0e7906b62b4873f0e760dc43369323035906ce1c881b28833011c12a81f8878b106421485408787176c55a43a1842206da1a8c04505b24dd2156c059241909362ef825303e9090e288850f09fe2efa0cdc5db2551049615881dc817f002c8d2400380d20332000c0bf0336037c0cd8001017e0d4c1a68125000650fc13f4003824a066c0018001017e193405c8243049a1acc2fc877d256617e4106821b0c9a2f845f68bfd04d62fcc5f7936b17e217e45fb83470a660d4429e83b515e201148a68be309620b245ff8483055909361218001017e000c5fb8bed0c9a02e45fc83a117fa1a442f48bf3076a2bc4126804517e22f8c1f48bb88743090c05c85ff1a05090e00080bf03362f840018bf701722fac02e8bf317d619345f6824d0bd62fc45fe824301ce2fe2121c5c507d2214a092c001017e193405c84270336000c5fb8bed06a60d340d1801b0016014c05a824104aa2fa409292c317e20fa40598bf317f21e4457887b317d609e479f824317f9049605f81248337000405f83a10006000405f8bf70c9a14e4299819f01a22fd45f3858b0afa066c5f883e31121084e1968226833706840d183b3009222a401340bf97f6000c05c8353069a084c1e2806700ca021c13c80bf0776233467d819b284e26ea05fc0b90006084c1e2806719d60d341a980b90006084c1e2806504f20214043806300ce02fc4628cbf186232ac6338c8104ce05844a540bf800602e41e192c319d2014c05c83ef186630546568ced012a33ec05f8cf0878b210c05292cd01aa4b0c8d283c399d633a41f18cd88427210c00181a10a7214cc0d1819f0426029406a858b1122320c1e18027076a240c90a83c48787067c4488c7518520d340e7941111c6099c639421386a614e41a6853d033e019c0328063010e021413c84e3154e254c6328c6304ce309a0cdc0671981000e0cd800300ce210c555419b800600040cd8bf9264e000405c800303362fe40738bf507be2f945f683b506a60d341a88be119f62ff413f843b04d646ac928807318020c0c2168bea83370494000864d01724b0c5f88bed00060ed40d18d0b084e03445f0819b15e202d45f5824104aa38e45f4879f007646cc40e419b8002193405c92c3024a342c0688be10c122fb40018353069a002c02392fb17fa09fc0cd4125800250aa001c00117e6000c05c819f024a084c05292c3078648221e2c1a1034623fc48080268787315c6744213824a210c00180b906a60d1c1a68351033e01940308279198232b46748c331c72099c35487a104261ee462b828f0bba49d490292c30482508425181f503f2087c1664213810e2b42092c00301aa02940928cc100c601946568c15190231a403fc5ed00fd04960308c028007000c676407f812a)) (q (ReplayFast.packedGroup 6 0x1124228890ca52f15b48ae5295876a0ecc1f890b69207169c2dc86e3120601dc1da83b307d647dc38a90f2920724243a38902a503121c1e3463d8b4216ac332459b91c6166c31e49c781ea271a03ec05507e601f20ecc5cb106a46cc31d81d90e4e0a9c3714c6f88e231bc9c351db8ade16328c7d18f1b01235e36f91da890b102446b448389063a2c2408e96890712142418f80a4e312c49d384b2a4df172c911458b8aa2162a91ccefd13952b6e2aa92389073013c41c9336905720ac0588e9c84db01641364ad7a4de4c321eec5ed0d520f724adc26900b2256a559c46f26522b5a36acadb15a61b54559526f80964d7a935c5c507da4ad2904c6ff000d0f7630683dd2411165e3948596a4a3070c49f924b936606f450c5249872a4cfa91ec60105a532762ef86be88c3101c2e48c9d08c148ee8a480b2a4730d9c398522d90520a32911c24723fd378e1238de2a443091c90e80b2a43f47fc90ec8290525486e2c384aca42b17848a143a185da0e82909c5f30bfe08aa908c56f070606da0efc5d103bd48361b4915307b61a020bec063007e05f226ec4dd25d5482e017807ca413016403e51f9a4fe09e28fbd093210a0fac6c851f3a0fe1a025e1c53b0a6212ba586cb0d0c6e2f0a8f5c56b270d47962ab84ae83bf077c1e34bbb802e2eea551c635154530661c18c18a28715442899142a3b70a6418f937ea37b0d9c61951bb871e1cf28d7c5f724b546863249352a33f02ec991518fa0b20fb48224c738ace31ca610c1291841460e0de918299db0dec676477f864a1dfa61bc32b186d2f6e11e8bda8f1f15443c74125806e049223dc365245d0a8e151847aa01b0d4c000862d068e097a650c02f000910d66508434817b016c05e44df80d2137a737c875037e216a48cc9190169366e6cd83e51b71340e1659367059134066808e431cde09a47264d019a0634048064919803a0432280c015001602d227bc4f70a0224624b0c0fd12c1460e1bb864c9faf3f5c2704b7196e20f3a8b9d0ab1b4945c629d85310965458e1b58734a2b31c0c835515781d204328a6c363244544de30b92770bee503a080c475020144d623a8150a18b0fb4862512d8cae263a839c26920e52fee5fd863aa15742ac87650b59b4a42ae1f690b8a15318b4000496188f22582853c5db250219a2839c5ef25bd2dc60278b70a05f0daca0387349fe3180c7f883a0815f02bc0134101853604027c9c5a90b6e19a24b0c29b12c13d8e2d092a69e9f052c0774f49869248a224ec49d22693ce65f1839107c206da77ec9c10382267a728cf5d1f263d2c7ce8e2d154e3dea614cc29214137ce50881c113551da61b492488387070c6f989a70387070c3b44df3837e24ca6f5c5dd0799348614d82d094a729541878a5294a3294452a42a187161bcc1504d1f814a15024cac50f1329346e3c181aa932b13e428189949a2f0a64989494f929e0c3c4a84b7186d201240268b709a2b0d3c1a282d09a2316b423e4d0f853603f40774d0b8bb249da607d167181e0d52684c06701bd341613582671e9d340e1358267205d3406138907299ff16b42d086e099fb07848fc4cfb9be6092c7e44cf98a1e33e25c4c50b0a062e2267cc503130529465288283149d2fde00a8bf699e316e42d786fa99df005c005811299db159c09081ae854b0e441524ceb8122037a674c19f01d606ea5bdc55923c61cc24a4c94916f519061bd864088730ab490c843899cf178c3714a9187a212d2075c0eb06a925265488948867f007414f833e85eb0bc419840eb85ea03aa649c183036d2fc62b8874096bb45745f8854096b348cc39f42a5833e459c64940eb81d60a924bbcb5912ee13d45ae41e78656079c0478226854b1b241524cb186f632c2671c19d13651dfe096877e983315cc60c4ce180de463a15ac3590569337e23783bd0911337607a8ad68c831e1c3e286408ea708cc1ae87528c830a5c184864086bf0d7c3954cdb801a00740884cd986da0d5266bc2590c3e177c3304cd59ec23d8c3428f5e98730e440cf916718721cca669c30905c130e63258c389697155c2a0841b096d20be669882f1695334e18a830b16d90a8615082fa99a308041c3916e88f711ec365442986da10a2667c0f51479332e32a872c95271d3c5494b3f86fe4f0a417c30f167d1dfe14f877e84eb09d44174cc986420e9a628d1ed253e44dc084457da80604cc628857c9973177c65c4cc1853e0d5265fc25b008e32ee2ec81f6997301040fb4cb78bb209725dfc37b177d32ce0279334996304842b382e1275206aa657c015047d32b61dc83b3095d32ae1b58c3297c319f45f04ca99b061a946c34bbb801604324c7c36b0dbe156439a497b92f632a218dc3870635261e4c385110a122eea4c3c9970a0a263a4bdc97b130d32a64bd8b6c994f17642ea82ce9523047408c8a90994716cc2d586fa994307440e7827a97df41047e0824b1bd508161648bef03e90506102827c8277050409d80269933083c0378278841f09fc13c85ff041d2ece61a8bb2992f155c8dc482f813620ba64ac5091799324e2ad91d70c9230e2648c471258612da3c0c4790a8105ee3c3878102f52fbe16485e305992ece5f78bb299171fb440284110a4e1222644ce51049638da641c03f021930de0818c3698f7110429384c298ef1d245254c738dde) (ReplayFast.packedGroup 6 0x219c226872711831d1c484487d8e8e23023bbc7771216113447e47778eee0e14224917f10cf1d1c48b47778eee23aa432c3fb017621f242fc56310ca217c4338923a2fa0fec05d8449264524862a3889890d7453c435929e9237042c25b490d86da195c397490386da4d12393c4670ab61c9a42ec85d2129104e22584128907120c74848ff8b4e16e437186e70ab2195c9ed48df81964b9246ec67b04fd22e60668cea912b009400d82f1258d21ae2d785b90df6218e1c893fc90bb36441f6908490b70a5c18586ef1961215622d88fe90531d3447b4777889223b2393c3b707664fba27bc88f037a216a273c8fd120a16d42d389090cc218c405c9296895712ac486863711bd12ae318863311b90eae459874511710766004889483970e0c9bb40f7a0b63f141258dee80130eac07b800909ce169c0ec85af09ee072c1da86130c2e1a0c35986b1044608743908fd5202640e484b9099048e0a44134922c875703dc00484e703960ed41d98721210900260e583b3076a002438e90ba801303dc27b81cb03b2169c1da801b00260fa4004809301a603547c490591cc238241d5902104ce0a2c7f3821f212a05dc431885f22d645340fc428b848a0a2c68c43ab876a382482c8f890432085484a8fe702ee0914431885d06ca0e7c1a5825880130ed40e583e900120eac84a400983960fa407b81d9076a3e2406980d50122002473043ab8e42072a07bc1cb076a03dc41483e907c6438a07bc1d903960eac1f184ab076a03da1d5c5af0b4e185c0ec8091076a0ecc0ec8225210a13dc0e58f7702ee0e9c43140f7844a1c84848407b844a185a004c3b51c12025401a83ab0036004c3b8807b1e3a3b2c07b805b01ca1ddc42a800889cf076411284e689ef072c1da872710d613dc273887911e30e5c1cc8f588c2b18541cc839b206d18567b483971ead13de48188f089cf076400d807b00261dc40e585af0b4e0ed41d9861524ce49dc23484b509ce13da481c3e9076a240a435c1cb03b20ed4435822511e20fa4481d05907363e22478c3b507662396822839b1eed21ae1da886b10f340e41cd8f6a90d70e5c1cc83b51eb11c9e0e581d9076a1c9c1f483e321c621e4112886a90f3072c39383e9076a0f8c871887910d742441cc8f848e4f0ed41d981cb03b220a4435872710f3004c00d81d9039616bc2d383b507661dc403d926724ee139c25a859109ed21ae41483b507660894393c727072e4112414c3b5076642ec1f790b68e4f0ed41d990848523091c05941cb83b20ed443c81cb203e0864849821d0e4d072e1da83b3217221e40ec886b1fca072c849822520ae43b41f285ed21c2034c06a8e5f1c0e236447141cb90521a0c1da83b3217221ac7f285d1007621e40ec80250026024482b839705221edc8d981dd03960a9c0858ec885230a4c148824504ce381c0678e5e90530ed41d990b90b5e169c41490e107ca184c876482983b2034c1da886b1fca21e40ec8e5f1052424c112905721da38e43cf91b3265a03547034829876a415c1da8e5f11e221ac7f281d904ce239418283b501aa3e1c7038395048a23dc8b588de851720a414548f1876a182c95490ec91b34524996486b90f20764111821f076a424c393c71f21d912ae2d785a70c2d07661d983b510d623442d385af0c2e07641d983b510d6234493991450036004c5fd86b1124212ac49182212672246c1cb8683076a407c878805920e512ae8a283b3076a21ac4688bfb12421acc34181d9005e1c9c10d891b072e12ac47885d111b243ba478c3b3076a21ac46887270436246c255914517f624841cb802f0d661a0c0ec90d10b962366123921d03b91c9e435914507660ed44688bfb12421ac435981d9076a0ecc85c901f21de43c402c824724763cfa255c2a7228a0ecc1da886b11a22fec49086b10d661a0c0ec92b5060a0e5c15582a90956240c87790f10e4e187447844ab8b4e16e41d990d51d82434437384ab0dc6091c9ed873306da23625fdc3b3076a21ac95488d0924707641da8fe4924307641da9056923707641da909283b30ecc1da886b11a216bc2d3861307660ed40ec872123ed076643583eb076a0ecc8a288d10d6242fc82286b30d060ecc1da83eb217a18742d785a70b72185c10d82210e26405c7ed90c100b2091c0ec879f1e7d234685583f507d642ea435cdb9228a4ad41db83b910d642d446886b30a1613f428289211236156439983470ae21502478c5c90076091c5fd922291a30ed41d992ca90d74ad494a89230e9223c41da92b5216a1444390886b1b220cb446852958a1642d28a2d2952289077e01d81dea16b0ed46d24db987660ed42d785a7258242d43098db8923f247c1de890ea583169c2d783b525824b3227bc4f7124213c448d52cd87660ed46cb52cb9b2e4aee1f48da6a56b4aec95a846925294aee95a83b3076a16bc2d392bb1b2e4b061f486131b4d4aee95a83b3076a16bc2d383f507d6184c85d52b587660ed42d785a7228a4aec95a90aaa5770ed41d990b51b7245142d785a7256b11a43095145876a36941da83b3228a0f9c85c5145876a43821c6c38d22894ac62a9940ca55f0ed41d98f7707ca3e22954c5af0b4e184a94ad295076a0ecc95452ab87da368a954cd9707c6368a94ac3eb252932b62ab8caca54f0e4464d4913a54e242c22b8912a54f))) (q (q (ReplayFast.packedGroup 6 0x244e004940892230024a0b490f8012501a485c0092775242600493a289bf002426f49058012489a47fc00923c5206e004881a822b002408a45bd801216f2013c009004d23ee1108d0a91ef46942d5840291db1ca42438bc491d3012c99c48e79ac20fac7bb48e18946470246ec1450a3d232602183ce89633cb427142eb8cd60bac25848c180b2482a0ecc1d913c51f5e3a987d6917b463418e86e4917704a406f445f8d3a172401d824708bd22b636981dc913f4fac5a88b52913311c428984ae912b0d3c1a282c8910309148ca40af801202ac057486b90d63bac6ae81571d1121ae73d8d3702aa352a433c86712a20c544a64867862e0c645584829938e26f2393c0090bbe2ad22d7c00f24bd169e00482a117c113de3819112877337cc51843ab934207044eb41d9934206fc495400980122202009c3bd219900260ec80090a2e004c1d543b5900e1fba1d5c56d10d500862b9838c803715b439d40098772006c00488e90e9e2412004c009115a07642d785a70036184c1da84f70e4e32042c3858522b900261dc800880370ee441480210ada11a400d80de80430eac2b6801b8026006c01093e723da03321d5c46901ba0eac27bc3b9002647b427b43ab88d222542b5858f0aaa0eac433489583b2223e950851e91030ee4414487da3e21472414c8ad00130024414486b8e821cec1c58cf090cf0ee44768749122d217e1c587408b6b02dc2da46e18aea47722dacd0518b1139e1718354877316d427383b9115a0e1443e43ab819e0eaa2dac3b910cd139e1dc800911590ee600991de876f0fcc6cb43b386fe45fa1d5c013076a3e14715843b1f19004e1db88ad00260eac23192b10aa618b427340138dc20ecc96883b9076616d42d38013004202d433483ab0b5e169c07083a700f61afa370c3b7115a11a41d544ab877a111c85b43b9a7aa0ece44783b7115a07641d5856d095622549ae83b30a3221ac370874907711b86448889f088e22621d9c3ab076e22b42b6846903b20ecc27b929d0722220494f45b9872e3dca1d9c89507560edc456935d03b2169c2dc83b31176318c370851f1f76217c45e833506622ee43568f7d0e223e0245ec3b30c2922ee1d583b7115a22ce23492a0912b0eac1db88ad0ada19ec23481d90036004c01080b501ba0294066929707224a7c43588818aa206dc43ac4d70a3d12ae1d583b7115a19ec23484ab10ea0e641cd903a90eb15b40ec887509ee0e4494f8895036d21d62b681d900360084435818f019a037a255c3ab076e22b423480130766008425580b526ba3de494e855110bf1d2448f890889570eac1db88ad0cf611a40ec856d0036008406e80cd10d63d6c1c8929f072e06dc44a8f6c88b32fe48c143b780120eaa1c6c0cb07190eae1d588ad0956244c25583ab115a11142da85af0b4e0edc1d98459281a10c40588663118220a222cc55b10e90eae1d584ab08b211149ca885f0d3e1aac7b044598b5e169c4828613255d0eae2558459088a4e541d5485f8b6a169c31686610aa6139e000929688b322b4255885f1166116444844ab83b2139c46488dd11760ed42b688bd1102154c2c384ab21c9220600980211102163c23280b4917b155445e83470e65237627385b50b4e198c33288c9117611949ca48c9875616d42d788c1a5ea1a02440c5b50b4e198c1db83b322ba10dc05c84ab895624944708635121d21d63a687471249139e27388ad0e9a22ca273c8b303b216d42d783b500360ecc9688681071e08d443a858708ca4a5c1a380a500020354068862d04f21ccc12d84e71fc61a848c74875a72a220227bc4f710e922f62aa9296917720a445648818e8a1d3c47d485f8b6a16bc42f487d8ea21d1c47b917f1249219e3a688ac90531d44414485f91be1a02393d2af076a3e121dcc3b50766242448f8f76804b0e3c46e40098ea2223c1c2917f004a069444783850012119c00d801300420e9c9e280b507724f94460867b019a035c0c781d88773223c97983470aee0ee42b8852103b10ee601281a510ce0024233888f12421c9c2bb91dd27ce457433688810ab900964338009111e0e142d3801b002616e41d393c522fe07e443e8575180647b494f87d90eee3fc497286b10666034c1154009911e0e148bf888f077200942bb852300110ee61c2801b0b7200849f288c1074e45fc3ec867b019a037c0c78008804b223c1c285b50b5e169c00d85b90042242c01293e5109e23041d393c522d245fc30b867b0dc61afc066866901be063c6564025911e15dc2d380250036004c2dc83b30772008442f8867021612dc25888ff0dc646f405a80a522ba15c42904867a39a223a42fc88f070a242c73788670e4e15dc2d383b5004a006c00980210a5a150c2ac855723ba4f9c39f866d019a22041b190050746051c6788327270e44dc27680930d7e160c06d862d10462094051913f0fda217c45e894b1175217e433885f23ce2322440ce6f10ce169c01280130b720ecc08586e3096a13b42c18823227e21f442f888123ce0df48be88e70c9a3eec488490b870a16d42d380130042067c9538c6d0aea11ec3bb83a722fe155c05a866901c21afc6498225066523f63c1917c91d70d141d148c1870a477439e857119e1219e2b0856311791e0e3c18582801300244604777871615d40db929f05e20e9a393c7770e4e) (ReplayFast.packedGroup 6 0xab47d692ef01ce3ecc7cd83e711810ab602c83ed055a1ecc56b40e781ce3e42213c405084e2fec7cd442584ce016464787910f321ecc9368f3f1c7207f498d8fb31f5a179c1f583e71f4a3e6c35888ef24b612b490d842508d5304e01d82671a32025405e879096e33e44993930926d6035a56bc02f288124a60678dd89183230490c8aea8e471c8c7d249258e463dd2295c54f07f614aa479c00b234d23be04c84172301235e2ea85d30e59107e1e892e3083e105446ac4910a810536007800b0299234e0208598919f0ea410f8ad691970684485900c918732cc21948b58e8a2b32393c929133e06f44e04209870e08d413c820906da1c9c48581a119811c9e1b68387046a40348e28726915f0e3c39f417b86f605ea452c039250122861f292aa9067144c41948998aa22262443c36b11ad220e2ea923e90ff0d2c49245c380da308220ec41d0b850cf61bc833c90f7316c609433f83420cfa43bcdeb16e11266019849890e315d479c486f86da30e2436c57123a632c464048618ae2320439f48578ae2198e1b383850b77324c8ee4009a522002497245b7816230ea2d4c38f06a9008e2da8c591c6209a4713401f9c56007c47983851c56007c8bf88f2803f1d34715801f27aa23ba00fc5b70b52007c2aa85b10ada4e549cd8bc51f1a3da420184cb00461cc4764872c8b6315541a390a90e6514fe2b68740873b1c147b84023804616ec2c6849d1899084e1b482c883a715bc0db41d18e9222d20e7ce091bae334c6e882471ba50736141839c82f7048463441778ab6332a03dc4ff02f5006626b852080230e1400881d10032074c00f807b06ce0d5400080a50c5a475c05a407b8b5216ec0bb8213074e21ec0e783630dc616c42d481cd10ae21a406a807b0c5a1afc7ea88ae839f21ec1d3821302ee18b42d4801103a200642dd81d3003e0d5429e85330a7e029405a80d5085e21bc43686e3039e063c98692e2839f073443b85a90b761b8c4368019033e008c0e78663028e21c443046638642198a43bcc71048e31d2438c871048e31140aa8c6090e331240aa8c6490df004400c83270652024a436c01100460624085486990d2092c1248fd090d337941238df8842705dc1d283a706c6084c46a88c30c6e18cc46588d30e8e4f5c46742138b52004401185bb042648943718393039a215c438887b10d23d941238f4490d300440e6801f10ee35dc7e88167049221bc4368de50e8e21a405a48778022007c12582471b1a37e40b380b510de21b43a38869a7ae21a2438cea11d62350c2e586a1048e00bc90f48578e5222d20e7c1cd199a3294123887a82ef00048b381cf02ee084c43b41779a6e0e9c1b185b70b52004401185bb021621fc371888310ae05dc43b832110e233c43348ee302ce370a438c88710ae0064011814710e204646ac81671d0921fe43f88a8839f16c42d483a700f6073a43fc7471169073e0e788768cc7004400c8092839f00048b383631a6e0e9c1c98011004602441909225110616a42dd86e310f621fc0bb85b70b52073c0e6900320023f447df86a70cc63e4c99f84670d7a38fc0948fea90ff05dc2d485bb0dc616c443f930720bd21fe2d485bb0dc6073c00881d1003e09146c980d5019e02d413c88a110fe215a450cee11d4e386c353933e90ff16c400c80230b7603d40aa888710fe22841428557115e1afc648814d114a1bec79d4d938b6e16a40e78e171bd238543318f930d4e4cfc2338dcf0d7a04a47064d539fb241041228dfe9a773a5c3888e929a6f0d8c2d485bb0dc6220c45a86d10e8a1d1c7d788af11524f5c7c94d3398da449c37d4213839e073410941778da222d20b5c1691a65053e0a7816b02ea05dc69b414f829e364c0b48d3a829f053c0b38eb482c305846a9815d02ce39fa6a9c1611a7605546a9416182d605d40b08d3291cf239c7c34f8d8b6e16c439f8f8d0e753f5645a863310f53e361c786809ed316dc00f8585278d05ee2b3811b02f53d5e69c8ec707ce3afa760c19d0ad23b02764c36d0cc93b061fd936090c32184368886e9cdf15b49f34e2b8e9e22ba436c86d0c6621ba704ccd31e8609147b04cd38496092479e42f986820be2321c29719a518ae3218e090e8214b429b8733068a18aa704c34106961ccc298862a894f24842534def8dea318a225c44b270136e604781e3044d352e13f891f04f1346e1c1917e9a17048418586ef06f64542634c4f318d13416392854d0f9d33c62b78bc4996308f48d0448f8a0a0ef42a5848e995b17548bd4c9397f21cfa004c0c30011320637a86f10b791c9e11a918704f24594393825898db15b41c2873e98c715c439d4c2b8aaa16320bdc1bd06ee05ec0d545278a4e130260cc36b0e61303e2b685550e7e2fe43a04c09a33e45f208fc02f00b2047c0ff424f849e094c1aa4bfb80620f9c02c943897f317ec399861f02292f8603691a697bb38e490c879a80ab01549a748338ad620ca5e2c55308ca163a5dcc12d026e02ba5bdc5631a36160a162c04704a20b149f94b519a2e1bea2e1c6210132100a004c0090b852ad60048c18938f002481749bd801230aa4a8c009181d25360048b7a8277002409d4131801204c24a5c00917c121160048844924b0024604492180122f7221ac0090869247e0048ab4878700241e141438012050a48bc0092311)) (q (ReplayFast.packedGroup 6 0x8560c382f10665082610a88d28023004410448578022232a2ddc0110b75198e008866290a7004442b483980222182418c01110d900260088008894f0044253482d80222ee2410c0111901206e0088bf89017004460740af802202ba2d3c0110b4d1de60088ab48ee700444e3477180222d72391c011129904ee008813a8263004409847178022252a357c0111241050e00881428c1b004448b45ed8022244a2f3c01112211716008890e8b7b004448545998022242226fc01109bd165600888208a7f004447f44e98022206a08ac0110229074600885bc804f0044013405f80be4a8a07cc18f2731007e01b80f880230044274888b03a215549e6801e89d3222c3a888a8897b154428f44b98ade126e2aa93ca80234b44008449986d61b9a242c3691a2d117e231858e88330e3c29f43dd88e2144c27242bb83ca2c82146c4b91fad07d635e861f0d7d039e0f589bc80fb0f747d682bb07ba3eb403e8f8303ea0fb46b683e51f363e449858fb300ce0fa47d285c5031e03547b38dd90d22437c7a3934301ce09143ca8f530f7218145ef82d31c6507f693f822c83eb0f747d682bb1f2207d403e8f8307ba3eb420c800703fa3d1c22f8f6683fb3e440fa807d1f060f747d685c5093207f46b6828d1f6a1214409860d106249b4935847f00620b042ca4419851a3ed47c8849b03ea12641ee8fad00fa3e0c0fe8d6d006212144098cb5080a171427484191f66376438f8f751ece445425e8f4700b2015c7a9880b1df10a361ee828c88330f747d685991e8e106415d459980fa3e0c1ee8fad0b8a12647c881f50c1a20c493681fd1ada00c4242881324d611fc8d981dd054e1656a0282d3263638ca274c5fd182e1abc92d846b0ad622ba0fac3dd03ea3eb224dc4991f220f747d6807d1f0607f46b68031090a204c65a926b08fe46cc2e28f9b08124c546ec80070e3a1c7c3888fa51eea3ed420c8f4703ba0a9ca028fef1df2015c25e81f58bda07d220cc2c1083112661ee8fad0d4e3d9a242cf67105a1d8c03e8f8303fa35b401883dd1f5a35cc98d8fb31c6604a47c841fd9f2207f40fa4427853e4f820fecf911ece0f747d685ed00fa3e0c0fe8e3302523ecc21380d30d2237645558f9a83fb01f47c183dd1f5a171402e885303f9109e1ee8fad00fa3e0c06a80cf1f363d9c5538e3287bb0f746b693091f210f762138f5307ba3dd47c88f6701ce3d1c2ec895887bb3e441ee935b1df10f767c884271ea601f47c18031264e3d9c3b98e32855b02dc06f407d80fa0ab47d692f907ba3d1c9bc8fa51eea4d9c38d8fb487bb0ab41ee8fac855b01f49b38fb5055a3d1c06084a309310ab6156848489331c5c7d2407d80fa3d9a212c043031e1662146c7111f5907d693f8f5280fb3e4424c81f51e8e179403e8e33084a3eb474c84e91d3a0a349228fa508e2233c492428d8bca4c1c3028f5309d2179c030804f051a2f8404984bb09aa087c77c92591ee912660fa8f4700fa38cc2128fad1d32323c6b6802d09323e442ca83f307ea030474e8f9b1f4a126c20a84ad17c116567a98d6d1f5a0b4c2ca85fd1f6516562f6895a89333e4403e942f1c650aee38f8f7483eb01f471980e71ea650bc7c8407d80fa3d1c0738484820349bc123913280fb02dc74c807d005a35b415d810080fb01f46b681f50577085441c8f9083eb01f46b680b702033d4c1338f91084a3eb42f2804f09d24c1c2fe8e9d1f6609f434881011eea07d47fc872283eb3dd47a984251f5a3a6477c82ff02b20b5c38c89671f6a49d40ca410180ce087c3b881f503ee2abc080890505764cea03ec5e5009e10947d68e99191e12640b6815702de3dd477c8fa50b2a3d4c71c87a524da01f47cd841f1f22133c6e2459590163e4224ccbdd090b3d4c213d27f1f21109674c84251c663d9c7c893091ada00b49828f5301ce3d1c02791ab018201c423f8ef902ae03943b989011eea1d8c1108779250632ea212d3271f210f761568f53260a3e4207cc0e501f10ab60738f66851b14545f040e79f22039c6b693091f5a0a347cd86a9055a38cc0948fb304d2033c4408dd8855b039c6b68f91055a3e0c9848fad051a3e6c35482671c7222043d08dd90f724b0c1478247000d0a360738d6d1f220ab47c193091f5a171c98588c51f66001c1348691048e18741ee8e331c721e7c3d088350f7218ec3a4828c87bb039c0698d6c855b039c6b682ad1c660f740698f9a87bb0ab471980e71ada0f74242892887bb3e440738d6d00ce0f941ee42ad81ce35b47c88067055a3e6c55383dda3563eb2156c0e71ada0ab406a8dd8855b01740738d6d1f2234643c887b31e7e07f69858fb281cf3e4401781fd1f060ab47d685f707ba0fac7d28fef264e3be471980e7182637621eec2ad1f5a07f47c185d1005e01647c884991bb2039c9938e32855b07f47c185d1005e01647c885ed07da117c156885307ba001c1328fb3182e3e6a0fec0591f2207f47d684251e7e38e47d981291c651096017879f23664cb49378dd92586001a0fec02f00b210942138e3304ce4c6c3b1876123661ecc93781fd000e165496193431bb1109e7c8812911823eca212c4251f4a0fc45b88f9a884b3e442eb85f7005e1f347f78e991df224040ab8763232e46cc7d992f724de1ab400340e784ce3e442e8842524de02cc0038241084e) (q (ReplayFast.packedGroup 6 0x89a375ccbf04bd058e0b18d3482e31bac69a8d5d02e23592626c5a1263131269188c4522161a448884c458d161a748864c3b84be177c12c4a7f8e8e29fa61cc1ab1042074433b8c6297431d1c5d04b318e8e2cc2610c747169d305e1fa83e91b3114362868b7a96d31d443a6874717692d8e5b48b65077a2d8a609c57127cd303e2b8864b0cba211441091d297f749848f74877879a178443b4bf99042318a270c47109c201c493d4bdf82864a4a5eec57307221cfc8f68c5d0cea20825dcc55b0ee52ea62b083fb089210fa5a8c717106115262a48a1c8a8b151450a4ad781820972540c1350ae62a0492949c78bb2184a2e8c5d11333135c94949719eee3e241f68d608f0306843c0494d808601340c9494b8472097a2d4c2350b51174619888ff1edd047e2f885d1023d247642284348c4b189448ac09d080523fe48e88ff122924a60848740923b23fc48e492183c244e248ec319062a25c248ac979062e2cf2488cba9169e1b3c5a346538722191c329883892170c4455c46b98a5e1ae2181c29906051236367848c9213438c45090b691eb241405048b7a4fe04a48b746cb88ee1b2a23cc01d08f24372097c139025d22c609c84e300ce064a455c29f19b1229e3a689b4825f04bc01348a38e8e1d3454a489d8e8e262a44bc6af06e1044600b800b0221224e4ca8c95133122363a78a44911319bc92347938f26221632e864b03a1167e4a48eea856b1b4c07a82b48b1714642c540898c220224a0c408f811e167a3aac08f0ea921ce290917090b32ffc5a84853932a14747ae481582322dea3ecc391033e0d9c37087d904ea4b5494f444b8ad2112a3f8c36d1015112e33780bb22fa467422546418c82479a3f5c55308c64b9a3e5c5fb0212483414c8ca28b67126c2d941bb904206ea331c57108e2156439687330db60d041a3883928261d02315c5e1079916ee2ea86be87f3156429f872c87631564398872d0686196c32486af094e48a438b43af88ee30420d5c6750c55023e1fc81ab11550226047877f0112009a0d5c1ab0e8e140c27c8751116e228c4538853111900261c88008875b0d2c050433b8cee37ba0ddc57108e20e440a18be3037604a427541ab87f222ac47a83f9115622742b081ab114e0eb41d883af0ae2477433183850cda1cfc3a3874d0dea1bc445b88b10bda0d9c2dd833b0e5e225c45186cd089212244a6843c8cc70fe445585430a92198c45b42158ac210fa0d5c3f9115606ac2c087cb10e64a7c8f686ed0cda1faa0d5c1ab10b222343e58873183a22241c191690fe222dc1b39237065a1bbc03e9293042a0f847c347f18f9621cc3f883f91156157c3929293253e045c1f08c7f12111f2e42c888d070a0fe4455855f03560ec48b4888527ca222409084c1102a1f2c68547f187f222ac2a488b70a8e225c42c87f1111921661fc875111551f9e06380c3004d06ae0d58858898b031c9fd41ab8356045c08d929310e506ae3f384c50356228c44988f58ea22232449c8730aea0cec3a388b68677156433141ab8762157c26088150f1606744a581bf03560cec48485470a92223444b88b70fe346f43a688b089e319ec66844c589e221cc949811707624a7c37684c510221d748f6866d25ca02dc1d787e70abe110c44e47e787f222aa278c3f907620ebc0ce85670236242c40a875b0f1613c40d5833b1032151445544f187f206fc45543f987f2229c47a91df0cda1f9c2788c6d0dda1fae3f5889c89e31fc448884f1112524461fc88a68fcf224c222929d0aa61f9c44b4809938e1df23f8c921111a228c2a883f90ada477c636866d0dda163c2c6844509da227445387eb87620ebc2b2843d27fe12fa1fcc56b123a0fe444987e7888e22721fcc8f50fce144c27683ad075e2b5c4518893122a152c48888090fd61fc449483f908221efc03b92ac92530eb44944ad78ad624765e288969223244445b49158a9623d43f384ed075a0ec41d7882715b618b436683b488bf154c2b5845e92230eb41d88910920f230444d872c91f34a4c26b929e91eb248444648bf8b2221c63a287be8fcf248447a87e727361d1447c47e791ea15ac8ef84e9070a19b48938591088a1d1434183af122a2474483860b0a0a2b5c5dc87e710e21fcc45f8569087923d69c28921273223d2484c3b112112ee61d690ed21722dc62eb8b5d98aa184a438d2e5025221c2590c56d17892b5e1d6860b089e0fda1eec56b07b92ad624e872c9557496c8d385a100160f42553c3d11131256e92d92eb12b52a0691e84e292cf0f3c1e6800b150124862b68967093624824fbc3992109271e37684be92cf1d3c458495b8cee006a4acd29310f62fdc8c0494d8fe6200a207c3cd1bd6178439643b5881e0ed4244494b8ace242c8ec91829253182c1fb45b3a3da4a7c2fd91f30c3e47b431285b307224a4c94f856f033e15549cd94130e5a457c26b849308f923ce47983ce924b0e3c40549218e9222da484c909101a130248bc8030911244e2aa858e92231b3c2a68488921f451c40c490b8762046c260411f85be047a484c3af07621f3a47fc30f06220c2c4b948d380da470a429c55910a5233e359916c9197155446087330e5a0d041b585e124660602460c4211bd516ee1c283670ab616ea454c23b0141222e1c7916e90db27dc49a80f514452186133805d03f5) (ReplayFast.packedGroup 6 0x6a426f8bdc8abb1bec286d1ed0cea300c94f8391033e1b0c364890d06aa08fc5f58a9089bf06b494f91ed0cee15d41c885771a364b9494987770c4a053426f887b236215720d4c577035a23ac0d491cd0296070c2868a6d09f63bc443e8bdc8a1b151c53c8b6b02320dec2868b8a91d706b40d4814b11d6070c50b8a6d175f23fc1988eea94db047408d8a6c91d74f540d68cdd09f6157c1c28547102a4f14475867b06e2328c5fe86690d7611142c18823227e2e845df892291d720542a388eb196906a60d681a891fb112447e42818e8e2eba0d4c54703524f540e186270a1e285c1408897835619ec9f3889719c314b432788d70d6d06a60d48bdc85033384140858299c3208c89f89a70c9a0df44f441a98a8e33740d488eb88922f7a0d4c81509f6157c65a85830cf6208c89f8923035202dc0128de111d533763a38a46996f44ec1d3834505de09ea65ac4fb0abe160c411913f17be248c8be8cb38e8e27ca630c44916f5296e533828914b52fde14389e495232fdc0d9455d8aba2ff42908a90919b09d463046e1961a2f4a273c5750722316c94992e5033e0d9c37088cd04ea139a64ac90d03564a7c8f685fb0b8931a61c78c25046a0da401293a5018a215c2de8cbd12a131866518be2988b0474377864306f227a2607c7e703652ece3698cdc970f17ec42c4b83869e0d141664b33823a1bbc26145618ea232ca0d6c561035a2e0a592c75114350e362ac94150cc508f631a8bb48397189411e8402835b072c2b9838d0359264e3a68988839715840e5867892bf1d343a889888cf31d344a041418cf2050248eca610c6e2a5211ec23d04f50a5606280c9004d072e0e585610e9a0a54451c75114f90a560e18fbb1146158c2a3875103860a545d948a38ac61d3422b4865871e15c49f4867d10721cfc378867f046a0db439a88850576257a39ac36d071e08d461288650a660004806862d015a44e439a843503da1b6438b4865871e08d46079325227202b40f6891c8ac3304c0d641cb835a072c60992f511450e8e10d86bc839706b460983a30395115e411913f23ce282a1d1d2f50359072e0df83810ae23eec39f86ed276a264a0d6c1cb035a4f544e241cb835a0e8c0a2886527aa31a40d693d5035a0e8c0a28865039602dc9688747149a283451d89e708ae0de42b083fb0cde32d21d1c1ad27aa0e8c4f6c74712850e8e0d693d5074620560df892287470e8c40a89ec94d31d344f84815970e06b41d18c690a8e3eec4328a690e8e2c94599837b089220544b74a698e8e29a2608c63524052f7e3a38a3a9767143c2c143a387462e1e9ea81ac97071d345194b798892115c51c43a3874627163a38a3487470e8c62c49938ac61d1c3a68c6117050e8e0d683a31f762194491c747136d21962b891dd19020e1431f81b703960e941d3813d107a2e1c3f34641811a08aa1d1c1ad074615c48ee866d0c821d1c4c946418ac6248a1d1c1ad1f7619041b185630ae247741d18b790cda0c9c3c4875d10ca2712320cfbb0ac615c41c291dd0e7e19b43768b790f121d745d0864110ca27ea5bcc56316f12e863a38a0c96f345f48f3874716f11436229850c970f02340f48611045518a63148402970b140406b4a638c6218d4531498d9eba3d2c1348fa083df16f4442825f04ba08e448281ef03a118a631483548a07143c285850313192d9e3a88ba0856b0c6415a452b8e4a14aa01cc03925d929de2248c9482e31a8c622414f829e05c2467c5d3119d26065b48bb285e70bcc67048a5846a17a2212c219084917362e688a492ff0c9c335433d87220cf2329c69d244111460d5836b05721714297872f0c9e17b44108c10835b1d440d642b986d6171439841ad835a0a045c8844d17090a062298280852b0a545cb8449173d0a562288457172106b63a881ad05720a54593896914ca151c7dd8b1f06f620520d6c751142225fc14a82b90ca606b240ac50f1029194e28785471f760df42b18b7b0b060464411913f0ca525fe15c89a6835b22744bf89470ae2158c2a3874d131206ac4c0917d01760fec89f81ad10461bd437885830bda0fe467c4963846e08e4201465394da45f45b346278ac2158c53b45d18506258a15cc7510ba1098694f86f10dea47b41c8819f06da194c5ef886f110a1cbc5c385590c4e0f541ed82b904c12f7e3298391035632dc48685e31071194e05680a917bd06ee1b48653196e097c0f581ed046e08e40dd45d18ba22f7266cc2391071334e3a68b2e8ba30a541c88cc103563eec94f88390dea193c1fc8cf90ba2332e1b586dd0e5d33063a68a1a997f050c0db42958ea20a5265bc65304b90a567dd829517bb1d1c50e4295926628440e1819f13d2284c502839123da4a7c972929307f615841bc83110cda1bb405b811708821fdc3e2864305c227d414a874d06d60d5450d8bdd04e932d6119828504e532ce3a68b9699631c3488f4ad180ae055c5684c818cea3202652c5590a8132562b093809927241412c4c918c220742647c74d0e8e2672640c3851071164e1b2859304b131fe11083a698e30d942c9825a98d31d1c3a68b3a970f04245c34c658e661cbc2ac940498c319045b04c598e9a1d1c526494b8ba632da44ac52d2509198695986608d03078444a91608cc3252c340442784be30ec330413f827e109a4e3c22d138e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c36b8ccf1d0d04ee9729293253e030c357813b0c2207a492144c789fa131a36dd3d508691b5e28e89771eb9196e27f8892867f0cfc65781488a4b149426043b18db60ec4324865b0dae1c5c25342a586d60a920e6c1cd13651b6e5ed83b107f21b6c33f84a68dbb1b74324865b16a2208436c83ae8dbb156c8b18bdb17721b7433f88308ee7192432d86ae80f70c6403d46f78cb62ee2010c02113dd0f5640d873e86b327bc5048c790fad0ace21a830703aa27fc4f782b311d626ca159d12d147a28dc05d84df141209cc19d8a4284e731cc8ec8cec84632a04a0041d5860e10d437b8a09052e240c2ac89ef054e24341ea865706da20bc60088eb146e26cc1fd93dd14861dcc336856901761b341ac81d50cbe096c41c82310baa1afc2228273073630220eac1d50566205c3de46f7886a0c1c153851b86da195c481890d18ca15641ea89030ab228f448686571f76493452186af0b2a13cc2ea85e30d7e097406a8a270a36496c8b9467d86920a761a7829d1a950c1e21a83070cfa1bdc3bf47b18bda1cba3bfca0913fe0dac609867b06e21ebc5218a370bea180c1fd86bd04fa111405b8af10efd1ebe0d5837127ce14b408a46f78dee1dfe60189b28def0a9c41781419396282414b8c1303560dc452193e7275614b405b802502820d1408a467d886a225c183c435060e004a1c6c3fb0fa103f6061809101fa0642183c9ef060e278a1b0c1ab07190c1e1b08c0105060c1c4ff91f10676308c51e8a4309e6272c195851b20790e361c68c391072208436b8f48860f0a0c50481bf13664b94949929f23da02dc08b86ed0cda1fec3d79246837f08cc5048307067a290c14181bf0dee0d0451b80bb0ad20fec0d287730cda19f23b9c57103561cec6f786f1104217b439787718baa1ada37bc1a504662fc43368a3707f615a405d867d933209ca19ec29727ba28da0dfca09060e0a0c1ba81bf067a26ca29fc9b3141228f40bd8a4286eb282418381bf0faa44fc8be8a3686c3278c4f78c1d13660a0c1ba8fbb148628dc2b383fb01760d8433692470f621f4c221436183560e2c3a08ce1094d0c560d583f90a7e193c1b085ec839b28dc18a81cd22f9139e0d5855917fa1dc2228c19f25ca0e4494f91ed17d62e1a19dc33b08a1137e0d584e7249a1bdc26f412f815216f40978085032d10d643e8a1883db0db411a825b22ca0e3c61281ed086a19fc33e88450a661dca105c2010efe2294192820a8b7322ac1cd85b891573d841cc904091170214013420b819203146dc802683df0e3c11a836d0022032442b88ab238a07bc105867f111521f63a78a488eab15d41c88c508b831d542e040fd81fa040c013438d8a2a11c41c6481986da198c3258722897b0a1c55643618d5e4c821afd3890ccd004e517893f097a21f41af87ab08d2449c5368891126e11a42b5849b224e4bcc1b1866b128624e449d844700250d7e49f887d08d228bc1af92e70aa21a0c28f938486bf28bc9688937127e21f473784bd127e28bc43e892709d211a495089430a9e1a0c9c284ed23be31b4979866d0dda0d8c49e856706c226444ae896b12ea0fec31b80bb0da20d7c42488178fe6110a1b0c567033a0d842a7872508de1b3c49c83fb0fa2206440b880310921d6c3ae84890e564f4420393b280271b3c009436186c224aa4ccc4471121255e83f91df18da17ec77287770df51236237848c8f574a7c4cc9398867b1f543d587c1067924c63a4899c8fa315943e845d1926217444c44931850e0a144ab492f86d6202a496c37f0cf632dc1b8443d8aca0fec223843c8ae715cc65f44bd945e4b44517893f10fa39bc49b84bd074e11a45b583a7064e13a4979929d06ae15444bf892b125a24bc49889430da208cc1bc82970e4a3234900884296d720f49794b3f9ec6481a25ec683270a11a494e8fbb09792a462a884b294f31abc3be4a7184aa08aa43ad29f279a4a4c9cc855110e9246648c925a94db37ac7fb86be945f28bc3a48932945f24fc43e93ed12851f5e1ba8307052e1f5c0df487d90fa24fa3e5c39123da4a7c0cf8c5d108a09843e549f98d5e1d0a43ec87d09d225043a78932938b431c88383eb1b6525668d282d31a1124665f088a6915708d41c388aa919b23446cb48a78bfa49fc13e43c38786180c00d487d92861d144a0482582962eba3fbc57507222562379c6f303521d44508455d8aba4a7a379d3d5035227122bcc8cd047d143608e811b14e1139e0d582b906cf16841b344df8de61abc2f68cca88af27e407a8a2e86cf19dc253424f931e1b7c31182cb049e466a0d4c75103510d6e0228918839b45040dfc35b06ea07320d4c74d037e06a450d41bf89be06fc0d6847b09cd06fe0d484df037e06a466041bf86ce06fc4534367914e1d342868b7909f6158c1b385470b06115c59f89cc8a1b06b43a68a4489bf31640d4c1ad0352067c2ba91ed253e19b437684df10fa14342bc857f25ca4a4c50b8a13016e189408b8a770fee1d6c2f584c3142a11b4652450d835a06a426f850f10fa4a7c8f686770cea300c2a388250df614341b58a170abe284c224858310461f045028c4513e9209628785470de61abc2f683f91996285c2af8a130892160c412880513ea2ecc50a48eba3da19dc33a929f0cae243464a83f90d861b9c2ea85e30d7e097406892e490fb) (ReplayFast.packedGroup 6 0xe442ab887310f50426004875102121d44004813312e606a45a1413380121d441198c20811f1e9c04741098e9a2d3207ec747140500263a88391001245a407e83750ea903f607e863f25264b94061813103ce1d1c56740098ea2002423d800902660da40dd8205021106ee004813306d2042400483910aea316c37980b108ce16dc07081e103d6024a099c1ad037604ca004d2a70012264c102c35d113900261c8851b054a0d8c89e900525ca030c1c8857518b64a4c0a682e3001226f410242a58de615dc152835d17b9146e95381ad0a3615dc152451b872215d462d9293027a02bc97280c30ae6119c94f86f50de2179c219804301c10a96152898082130e440cf91ed253e04242fd823910b1131623380b127ea146a119d29f0ab6119c0bb83070caa1b0c11986e687130a1c4e6413381620da494f91ed0bf6198207ec3890532500c18f81330afa131407e4375992a0dd2159c28317ed06ee32c8467160a02c42db81bb0181040e1598103056604d404581928a37119c0588659118616da27ac045007e035a171c19f05c615e41aa445986ee1162075c19f072247b494f92e501d64a4a273c29706f21d4c3e1438786fa4e42150c3870cf60a8443f827a897b19ec1b88c130d7a1adc5fe8ca308ce19a222cc1bd08b10c361d7830c88b70d0c946444b801e002c0a843db9b2a3dcc0b38eb881d709d407543af875e305c4e243af87c60fbc1f88d9c873b3e7c6b4816f1d2905967488e7902ca34d2186cd9b1b610a6e02683d083df35d40ba8ffa83d33b9460a86e8837f36f40ba911a8043003464f4011804210a4010801111d607bc01087cb002300449688020802307bc0f48011037e054c9288021046a0db41c7873512f6052c4a4829b18be0cd45f28bff0f2507a60df8153002207a4186833524a20a6c0f7833b08963d52179c34b19b10a6e0a5859e83d300840f7829b0cae07a45498a7a853731740f0836d0e661cbc22d865f0a5a14cc36c83db0e821cfc130c5fb03a107a60df8153004207bc008925123e2317432b864b0536098436c85c505e620e46f7834b123e2aa40f4916085e7054c928814b073a2e943a78bd083d300840f781e1037e054c11580cf01aa21dc29181e8853700840f781e1002206fc0a9836d0c96197413084bd02962fec2b88821075e0b44442834905360bcc62a8c57045512f60df8153097a14741ce8ef109fe2f3225ecef70042197432581bf02a6208403e87010a463bc21cec1530a3a3bc427a889284c3008432b8011037e04641ce401183de0084008900504c1004600891550192215a225cacb097a2b92130c1ef037e054c26f925104c10f56299853907aa50b21cecb23073a29ca1d9c14d0dc907be01092d103dd09865188a4913de26cc2258a3683df09840f781bf0766237c92543b384c20e3c010823506da0ecc065857519d24a7a1d9c261037e054c0108865076507be0f7802084c3286413089fe886b258c2a0439d96fe2dd42258b7684c306fc189843502a600841988261120615640878ccf1d520e6c2734261886a06fc0a98331062600841ce8a9310de15640878ccf04c2146a273c4e7037d146e0a9851d0cb63ad21cec435037e054c198831300420db40d281bd0766139c2ac8733103237bc37a8aa9073a01f221ac4350a360082273c1530dae27fa228c137025a16f21fcc091197106fe0df802125a228621dcc25d04be178c1a58b58856750044b087e6837f00842148021072610d451882b3120614b49f340218db600841b58c3327aa06fa1aec4df07f106fe1dc8153004206fc36d835d07f30dac8f6833b0cee15721dcc1bf00421b6c009837586d606ac601886308a106fe0df835d16da29ec010836b0db60cec8f88bab174a09cc05b8b9d01762cb41b9c3710cf61ebc301827c837f0dcc0a981be86e7008436d835d24a247c419d853e86bb1b6c26f80218042278a1acc19f06c215d494f91ed25ca19dc31284e6867b119c183c655035630cc1fc83410cee1cf42fa86b4828314040a042f9914e46920a0c0b50c1a30b209dc34305f100869ea89ff143200840a0813b02a61b6c0d58863253e47b45fe867703a21b0c0bb81bf860e28c20a0c1bf02761b6c41789b3028227ba0dfc13b0db6286460381ab105e28244d98375067a06fc52183b9056b156c32a846718660d0441c823391ae1afa09dc9ff02761b6c44b89ee839b1e04057413b84ca00840a986db03560e2c1b38c1d0276195423381771866075405582c5143209940e6923912a622e20eacc270866165439f413b9462075450c4021a7aa278c4ff8a1906b204ec36d8a0912f60cc4010855923da1dfc32786550fed008614b837306ba043c49f8ccf147a312c62782b50a121ef475a87670a3a08cc010464f83564a7c331864f10411dfe0d5929f23da17ec1fc4359943204ec92883b30db6304c1ac46d7821e333c744435982764944671897b06620d621d9c949104904ee1d9813a862b06ac1b3831482771b5c09d86db18360cdc928814512aa27fc52181ab09fe0d9c18a810f199e147475a46d782760cdc60d86db03563eec1b38315021e14747448f6f12ee224c2798ccf132d04ee36d8897027507a64c38e5082771b6c0d58fbb06ce0c5409d9251143226cc0f4896d16321b5c59b41e9927e07a41418af5161e1b5e667807a83d3)) (q (ReplayFast.packedGroup 6 0x47b494980c717fa17ec8e383b3029a14747d181f91d220ac47a0411d801213ec2af858117422f7c659929f23da4b9408e83790dda19b405b860d0c85070e9e0823e837700949ea89ed004a213c28a40ab80121572012c025015617143a881a5038606ec2bb84bb09f2075419e851d021e3a44183c933058b27d407a8a1483ab16dc49941338ea23082055c751004a24cc4d385b704661712012c7510892171427c8025015628442338cab060e27d4509854510b6281444b89e90a72283a055c4f90a8e02ac4f48897140a284c1bd812118c102ae27c855f042a284a012c449034a17140d5857b0b020094619865508ce32ac0bb89c10ae60d04183940503aa02dc50a80ab058a15d4139867b140a254c066402589f204cc0128897016e28142938a12826706944f48429026628548f883150ab904ce4f48429034a09cc50284df0aba284427c86d3142604cc50744498ea217144d38c03183a08cc27c8a130c6e112450846378abe27a44d38a0514260de48f6800925ca4a4c14b86ef0cda0c2c05b811705c218363e387c90eba203c63d45eba48a469c292c06d01ad11362af844d0a4a2dea293c55f024233b43c3875b0a4e2bc210ac54711f904ce2378215077a245a063c3a708ce031c949877723da4a7c0998677238d031e063926300c6037a2e0c0950b81179e42e918f072a25c22e8cc3d01ad07b61c782fd184a07b414a862d0cba19f4000915283f700bc0fd45cd89fe2cca0b2c16102c9131e2b284c6891b153424643c38b5a0f0a2e2c75117b915660648558846732ac11943af89da0eba281c503130d0bf605682fc87ab0d1c1ea43678b560d9a11fc2a7047d06ee15381ba835310140d445b782a61bca23cc1a108f116d60bf88bc8b3f034c61e4583834e3c2a2beccfb0492378a277c5010199114e3698cde842b114c23784ef07f6085211ec637047915e61f38dac8aeb195435d45638122506218ac361062a0704502829706164eaa10ac5630fe61fe42ba821486e7079c52d4025804a0d141b94575834e13022b9c46719d63bf22aec55d13e907064d881c1142d15760e089a48ab74284123903a8a2b1d1c4e742318a2a11c411842b3850626e2102c2b30409143e2258501231602d2253c5610aba032405793c9004d10a605d8a12853b1b3c50a4263830a4a4a127c9bf061e270201cc0e50b9a1f8401c41bb8376093c13192d118d2257a131c55b049e0da415381bb046a15dc379842926762602058c38f184a0da40588263201a16a2131c369046a02c42b082fd04be30ec14e8026849f0a9c0dd84a706e219ec28786f3035a093c2b992e9200a328c5fe866924ee1ada127c2a70376129c28786f304c615d42bc92f50ea2093a2bcc1ad127915d637989268a1f143c2538cab239a15ce3a8889c8a932ff493b450f8a1e1d442a484a71956098c15381bb0aee156c33d8c1306e20a0408d84670d76194432286af02961484778455b854e4ed40dd4549894e32ac13182a703764ed417144a7894e1bcc33c44a784c60a9c0dd85770aea4ed44af89810ae60dac8f891d70ab6152432482b90dba19fc28e88531f42129c34a814b1de2046c08c8b7c8aeb15d42878c8e8aeb47c436e89948ac308ec06283ff0156028214ec0c90539155e633809283f701645fa81fa8a9316842d186f6885f155c8f28bc30a9210ba2acc087040601d22a4c4730bcd0d768b988cd11a24aea1acc52f27610cfe34e8aa082c705640b14133a37e04ca181cabd06061a2c348911a8607448c34e911c85fb08d41b48cbc84c70a9c46f81ba847f00240dd91cd038506ee8e68751037608fc2858009128e093e3a3898b23e2137c4c1817b12f106ee11f850b037600243a8824f0de61d1c1be8cab0a92193489f88230abe32ac1ae8b66849f0d64379423f96d2257c11f84290ac108fe5b480090a1606ec12791f10aee0bf411f85d10de6156c27d838b06d612ec28e8263190a345c39987730c920cfc39e42fda3e212ec0a58577132a1474778811b02421d444bc4263897615dc4ca851d10a63bc408d85d0849f00242b9423f87160a641b584bb0aee214c63a8559131e345c3118beb047e38a400a801d0292098c40d87730b6a0bbc127426385320bf4181831d04c63d622b0c1a90ac115ce3a688a28abb037c06e8085015d14fe32886be8a73158c8be844d0f05146e045888a8a1747343a88a170ea207ac19d8bdc86eb07045ee435d86ba160c2268b8e86c7025c013435d8a162e3a1acccab05c71d4453f42a581ba4d8c07041eb8e9a2c920f3c1e7050e0a0c53041e794fa0a1452e41bb83ce06ec0f3875127aa2c520f3c1e7278200240f589a3038227a20f5c2a500120d6417181eb23e21d445958b2902f6137c58f4359854a0cec0f542e38ea229920f3c2e303ce25943a3874d163a2c6c8de86f285c7079c3a88b1483cf079c171874727aa25ba171ca690de646f465941e783ce0a963a88cd2840b274414489f083cf079c65581eb8ea22cc20f3c75112d206a459341bb8e8e2c72084c2851111002600487550211002608492e500121d440dd81e725a21f644278747156d079e94992e5022e02dc60e886316922cf45a28b430dde30841ac91ed168e19b42f593ff14ed06ee94992e5018604c4045812b0aea0e4462d8467015e0382084c1090012346c07e41338aea) (ReplayFast.packedGroup 6 0x27744ed89d3021e19ac07a8ed7088e2762244c4e9095510f673784aa867312ac19c93d713b50ce64ee856508de12ac27489e70d9e15343928c6d0dda477c336868307f60ce43e78ab3101a03d42e689d3200a275219cc3fb0aca11bc367854d0a1212ac19c819d1342484441f8117016e130c4068811100a212c3ae848d09121cac21e844101e611820b5c86b0b8a05ac6a245c582da39ec73c45bb93b618cc51a45b794c6297c3198a8a8b6b247454445b393ca304451945a9a3f6310c5f3815718bd169e7578f6102ce36221edc3db0b4e35a40b48d3e8b4f05b40b98e948b03175c2ee86be81cf0da41aa895101ce02b42ba457f920218e41e9457b99fe499a0b8c17118921a5c354912a8aef16f4013825d118201422bac34318a508360428091041915ce631925a8abf13b41b587310d9a1ccc316855f09d22e7c5d38b97175a11bc2b88b8c876b152c1da457187f6152c1de84470769157e2b5858f0f7e286a008c7bf253900260048010802700240094461801211822aec0091291151e0048ce28a8b002461a453f80122bba29cc009167114a60048bd88a4f0024525451d8012282228ac0091701142e0048a42838b00240e244fb801226ca27cc009176113c60048b5e89bf002449f44c58012266a260c009162112f60048b08896f002457f44b380122552257c00915cd12ae00489e2893f002450c445d8012289a226c009146110a600489fe854700244e5425380122b92128c00908b908a60048bc88417002451b41e5801227ba0f1c0091491070608386df096504fe20c89808197094466884f1095609442788cd10772032c1b28201027e094c1148325089904fe12880cb01c23344128825d03ca080410f85a6819713c41288cd1114a080406980cb03c610a412e40cb89e22294668820b01a60324065846b04a20ee41b2900d046a45843128201052a12f4115822d03ca3a740e0845b0b6a03b409f82a3261e19aa151ccd105461c5a09fc13f0b0a161c24e84b683830bd491f849f021e03a42a881c1095d127e24f8716897b3344255c5f31296184a14fca1b037a26d209fc10f027e147a128c8a504020a7c1b28251019e089c19284f101a211364c08fbb0893223c2c8443f8e921d3c5264439943a06f44db429f914a032442b85bd053e16a2214d2d70ba608aa1dcc23519ae45921d9c5d325ad0ebe83f8be887570e3c0c0438d86824cca1bdc06723090dd66a98247049237721b3c5e711210d866e291a7248a33bc0c942e380120b8c1b080110e922f521b0c2e30ada0d8424d888c86c31d2452342e381d60ad6004801118ed03ae15a824105c615bc07585b306dd0b8e3a7811d85c61d241b089b5149a06742b38555272a4e6c222846509da14644838a39146628a451f83fb0a960ef4229846f10061fcc3fc811d087e13040d38c7c86c315b42349399279a126c2c584ed0a863f744db8a411456114c2b3846f10061f043fc8d0b10122832186c06d23d10b8e2b687491406126c50042b58e9e002415a874914961d2417182b5149a11a42b693cd0b163f7451d866b148228ac4ad86d3088e43a2171c74f00120ad43a48b5f16c22bdc234856d098a162c5aa8b5b14da2d4c5ab895b09550ad615a82e300120044186833d80120db4008892506da155439987310c96501408a92b300350cee83f8754862b00249cd8010861b14649cd42e3856a1d3c4f242b580124fb400842a19ad63eac7d184391ea10a061408cb10e1a42b4387912e85031b3440f870d22421c6c857423f89a6318a11dc42326e108ce18683af046627141f390ce84670fcc86242158a96322a0f5cf331ce6069c7d441d58c162b320e1c711224106ee0dd8749116907062c2854083772ba43a78ace804b19ec1c78024835b2c343198631160d06ae3a28a7c835318cc3188afa82ef13cc2464133852e0c2c9ee411d947e28e41c68a3281fb0ccc1d340c78bf20bfa044c063029100961b38201064a09ec150823b0111002601293d518b20094063838501fa45fc00440fd909e44040d68c8108ce184429f400980123372063c02527aa1452055d40524cd00960f58751015600242e281ab142e0ad450b8c13004a218c1b08627134e28444f48a1317120852055c009018e03f408e8c13067602aa08ec009018e142c5a440fd8a1604ca063c0c708ce03f42e281ab186605dc32a83410b7620e207ec009050208cc0e040c7801200942c0857b0afe031c07e88631be60d8450a8a13023a0ef4448411d90c60d8450a86d3182627a44d38429033a3eec502837b052e15c415381a9280a04744eb836d0cae0ee40518c8b0fea2ea208ecfbb140a0a5c0d5811d0fea29dc3368c630de220842f68770835324341d5811d0fea29dc3368bf118c637bc1a086f10f61047640287530a52122207ec0c710c60dd417140c78012285a012c1ad130a06a45ca4009804a00249ea8c58804b1d443a68a1b0013009400492f5001200949c48025001224b489d8345074e0e0425e83710cf617d413d821b1809002601292d1004a06ec2db91bd00121ddc40a80c70e8e27cc3a3811b004a16dc8de84fb06fa19343c3875b17be113451540c7804a06ec2db91bd00121ddc4914009804a070c0dd85b7237a002407e88151246216c5d04009804a070c0dd85b7237a13ec0a984bb0aee002408e83a7253e))) (q (q (ReplayFast.packedGroup 6 0xe0407e827f074a0d1c1d3938922fe41fc006808d24c2012407080d708ca11a43df80130cce056c2c385850c1e449c24889190a8218940e5821b0aad183e129838101fa023402480e104fe41fc930846500264e248bf84690cce1efc06b8c9b10023fdc32082dd24fe155e31b87bf06be155c0aa815d0c1d18de31b85ed8bda05740ab8e8c8bdb3bbc0b38e7c8aaf1efc1af85ed0d2a3cca286c0430aad05860b0850d16e5198e8c786630f7e0eda331c6a70cc31a8487a427f8702094c07e83811936043c2a883a5068e0d141d384190ada4a745e286590c4a09e413f821911de035a1d1c3a304f5196e36884618da629021b8c5151eae3a3c2308e8a863721b44488d3a84a70e0412983a5068a0dc41d382ef04f209ec1a382f119924e249f2917f06361be4737856d178a189432c856d178a004c333864d0cb6112232ec15d1a7d196e3df861901a6169c28a86a71e6205746de4659821e0f6442844af8da21b4c5e94253874e24b41298009095d0dc6636800906e212be1d38321095d0d7e7af835f0d423e9a32bd0770d1241e21afc38122fe1194234835e8cab15540044371874e0dc4129c3210e8a094a328c6fd00f9193e2d7809286eb0dd45f7464d8c9a193c5518adc8c9f18cc3188a9c8c9b28cc7d88aa08c7318e455346498bde46a2322c24904d9190e81d8f5b02d23aaa0d6c1ad177918e644c804d228518de34c868d1b81189e70390ef081a42e2307cd410d1a34f2306c60f192117ee2c384cc8bdb3ab40b38d868bcf2b8470c8a5887df17142e683ef1b4d17361f983f121d917166d190e107ea438a2d8c841003516a614f85710cde268c0de89e882cb05944d54571935a06f450945458a5e4d2a29ccf0f02aa3ada168c31912150a6616882990669121619a8485066d131e1c589f8876f131c48488a1076d145677a85151ad114a646d85a88a2b055c74a45098c3225c20b7d08b214210246ff4165837a28420b0c50d02322a1a0adc16102ca056c0ab816f1de1056e6b2815b1a8913fe1398b9289f304745e744f3a5f6318a090c74f15722b0c5628aa515922954090875e8463119411844f18e8a28ca263c90921760f9c6d343578e9e0d5a262c8412396006a21ac353086912d629892be884f0b8c48844018d723fca19dc2370152028420084268473145c075423184721efc118801304720cec21f8a1a8763021404580d501a623d428d433b8aaa4e0c075ca1b01d6291211cc231002600249e0854509f108c60de8a1b25d227320f4c23105c507062b6834b046a08e4494818081d707a40f1811d01d61e3c4da40eb823a12ec1c981a5098e13142aa851901d6221c08381c1131e1b7c29a84b50b164efc46291d50896064a0f4c07b1281047608e84c503d20cec26281e9151e13cc2378393097603ac2b68749152a1554255836b178a1b343998a85151a2a24316857083d313144da81e9002611949ca8930823b1314263939b098a131c2aa81a5097613b41d8844508ca147c51f811d145228cc51c846f06d612ac1de83fb0e661b3431683b48763131c9ca84c480f713140f4807b141626d40de885b02f6280421f91f1147d01ee0f4807a86af1d2454a407b936a01ec27f8319071610fc497835706ef280407a8a3e86af15441c5856d037a046c1bb85b110161fc439f885f06ae0d1437684590ce6081423683b1139a150431285e8898f1d2452644c5801215120f4c1e900121d2429441e982a612ec0f4843e898315549ce44b98ad6145c61544ab8aaa30621c8d0c121f20fb46d6422981a64b92084c00906721a0c25587450452131428a8981253e1bb41c8800911be11ec97292930a72130405b811706f204243d687c50c8612bc89e84f0895700243bb89808673237c19c44899b02415c1f590448707360482b83f520b107a6972839120fe15bc0cf855510164e549cd919308ca2fa428f86250c3e2ad20a2c4ab0c1612241c18145227a346c908907f0d06477c6368441224e07a41f0889f0d4e417a255c383028a44f441f80c31a36484483f868309561e743bc808d23be31b45f48cf1224e07a42fd83e109ae168c08783cd0c260d74436889f1dc112ae244907f0d061102247d0830d464462246cdbf02ce3b7a244ccc9028b1a0c0a240fd993603f20a2d07f12ae1d540a2922f107a0e9a229cdeb15ad014606880d300a231fc73a4441a41e477a21ec74514390df66d490ef07ea0fac87a8b7121790ce634187548207145c081430b88d22c02170c4ab067213a44f382e113420e44185892b27fa1e3c0d7837c8617054c255833905c2268443a830a86fb1d144f2433993ae0b844d084ab0e9e1d244f284b913cd0b8617089d709560ce44f3874f27da279219cc2e10e92275a170c2e10617279425584e90e8a279a170c2e10956449c1be42e1895622cc0d7c4ab13be0ce417089a11cde06ba170c4ab13b2278427992110fd60e0c97e811713b645a44ea854b13a61bbc185829708a6200c3e087f905c2131c737837915d90ce64f089df067224aa1bec43d035f27442558489125606bc27489e6835f277c367854d09562764282837d033a15b49e091df27ae274c33689dd13b602ec2b4844707f611043fa87fd100a34143c58453091e11b40d789e101e2045c28b88b125f6138a244c4ab13be054c24489e70d9e11a41c293d71936) (ReplayFast.packedGroup 6 0x58c16d810d015a0b0412c834b03a510762608008824319541b681210e610f0e07480ed02b50486004856d02410b06025845d09e9056e0c9815a8243048461580088243002427484650caa0db42c287330c5a192c00081c10a82249409041c1883a0276201809d01ad0486004935d09d2070432a836d0e66192c1d785990c5a0004232889b25a204ac22284930d8a0cf444282c10786121428b8cfd098a1864284918f073604842af44858a3e1214265921318c514de24e91f5235914d606a83a904b114ae007801701251446305812a823b047457144f98b7a324a274d3950011135ea0291a4876f403430c83b7011a021c12c890512c611e424e851e8987043c8ab843522c112be35586932085129e35186972161123e2c8800886bf0d7c0954483864a186223dc01d002e033222ec0ad236e0082119c2330255115622a812a8887110c35386a52075110e84f86ab207d10c627c8ba687fb0c6456643ef881630a21dbc2230c310e768c7812a87271774902438780121d14293425184a21dd448040f781ee0df46ef82471c150df612282491fd10dc6874857921810b46168894e86bf42449fb9084835b06b4095435d82de37ec2038dfc86ab0edc095435186ba04aa19dc3bd02550c6e288812a83d345d408741c39642004a0d7c6a10d323d7a0cec39303d105ae0b587130dfa070a0b5c16b225e1c1c88f416b8e0a1c74894415b82b6004a0b1c86b02d6057c0b1417b8a6e1632095c12b145611740bd84e9141d05ee0958a2b272e1172095c749141e1174095817b10e21122095c45d025606720d2c0c11a0505ee0bd8a1f08ba1d149eb8a2882f711740d28517126a05ec4d48749141e477c7dd866d140e04643a28a291cde27ac51083870ad202ec1fd87890eba110a0d2c45d0e9222fc507419d8e8a28a20bdc45d0e92283c9088c6d09ae11740a29384825715b40bd89a9033e218c9729293253e47b43c793d7144a189408b812b0dda288450f8565271a15042aa8a2b273228943c78a2308de13b4261880d0e921b3c4258a0f108611ec0d7417b833a05ec503419d9cde27ac2b68fbb144a28842b393990a32288c237819d27ae287a0cec1a5112245f43c5819d093614ac515417b8ada069444893991f8e145c511817b14490bf61e89215079d0a36352907683db452c2f08595092e0ff41e840e7895e2802058c36918d20bf41c780b1046a07b4612829504f20cec0738203139e31a40f6828d015e10fc3a28a1a85c71d245cf42a198624e0a146cc6905fa0e3c6128295046a09e40f680b106d20cec07382030545039e42b80e684ff027c1aa4253828613aa107c0090a4d07c63a98785070d07be1c982e283970c5c50041ad8b8a0fbc2e68da4824702340914105800e123c345868920d9031611793bd044d02be129838127120e9c1d28343068a014419680af018a06b407f8105052a083c28085d0835b4e241c0917f074e0e941a18051015e03140c693990cce0cb430c8c9b03e206241a2907f0eae33bc1a883710cc622440e782e0818b0e9c1c083a5068601440578345065a326c9c4917f20fe094c13281ad1932061c0c180c927320dc430c86670396198c44881ef0cd634ec2b6858d0a5e031414686d50541031605b80c483df154498b8fc6839732642c880d101920dc49cc907f275a200433383cf089615ac0e58891039e2a6a0e5c6670c9a0df20d6c3a707020e941a18051015e0d14196938922fe094c0d684690b3e186433381930a2e146448c81cb0cc60f345fe8180839701441d3832d138506b61d38381074a0d0c02880af065a41fc12985910a2e14640c7891901be038405b93711cde18641db80c595a6295c55d827315a902be2328bc5094e164429a8187031a03ba028c381074a0d0c83f825304fe03f49cf855700a2154c2328bc5279e12d429a814b086203bc057405184a60e0407e83a5068a0e9c06280510432034c13c405187020e941a2825301fa4e7c0628371271245fc23486670f7e155c13f834719360e9c83f8051029649840a39127003a19ac05a80d7035a198c18d41ada24e199c00982210436072c2fd81ad11ce12243508e0b03de091417041ad8cce004c448886d073a120c0d64051a7120e048bf80c508d2199c009825301fa09fc1d2834506860e9c0ad85870b0a0d7c10d805104f609e414a862527421e0428f435f87020e941a2825301fa4e7c1b8855704fe41fc1af866311210dc68d191a486bf1efc28a869906bd01462ab8253070203f413f83a5068a326c1d393890436014413c40c58026155c1c083a504a603f49cf827f068a326c1d3938922fe41fc1c98561018a18dc07080b5005249840238653043646ac13d92ef25420dc47ab866902aa059c1708d571a92091c6a346699eae1454334869f0cdf1a8482a46699cde0dda1b8c89110da3a3c74386ab06e1194e0708561018a02d4023907f24c2004c32082dd24fe0e8c1db8667112214543298a6f224e19ac4368d3a8ca73bb47748ee70ca63bca31bc381074e0e941a2825301fa158413f834320fe023414a8637224e052c9d0463787020e942c88343074e147c9f092db18d9158613c821901bd155e1c083a504a603f49cf827f068641fc2ab86370ac2154c2328bc5004e4f3c29a8f4e8c6f155c12983d1079e16942d08d328c1f1bec636455784a6)) (q (ReplayFast.packedGroup 6 0x36628080d8836f13848d241838d86098207cc51703dd02860c7818305460a8415180a101f206dc191928723be02bc77241b7854631b40504189970e1d02050c18f054616441f1804301a6231422381b70546063c0c4841f01aa23241e88e9d04ba073c10285e10a7611d428d80a11a2a07bc54c43e387c603e430c43e3888e06dc0c79245075b0eb47c440f981f20a8a1d6cf8707d23dda1c4c4f1173108162a89270836f06dc0c782a32732111c22e83892846081406981ef0306114a1c4c18f05464e642b6939b088e081420f858b084e2324335861908ba443c86c833d223d081604282a30306063c9cd93990712258428d83e3075a081421f844e875b15b406a80d325f63cb49fc83ad0e8508161c489610a36107c151818901160bf40c793990c3215b49cd81b7030631bc271853b0a8a0ec406a80d30cce416421a8a51040a39ac9f18a1d03520ff43704389831e0a8c9cc8619011606dc0c19245090a1514687845d0712416222ec51101d50e262b6858b27321864876845d052a12241c489ba89130fd41fe8ba2890b063c0c182a3273206dc069845c88a729542298ac888bb18640758511133e2724229c3f51cd5113e2888acc84bf0da412f4447831e060c15182a18ad6111c79682a0888f063c0c182a30d724e0a1f1c56b0a8a12c41f1417b8a6205ea21ac2951151107e151818f27bd06de1518183031e06242b781b70692495404580d30fce151407743f7982608da095c3f702550fae1f5812a87db0fb409543e987d204aa1e0c3c102551076227812a8803111c09543fd8a0a04aa1f3c3e702550f961f2812a877f0efc09543f589fa04aa1f9c3f502550fc61f9812a87c7145c20043d58d0606ea185c30b096d0f169b8845280bb017432443b38d5a0eca15cc65505710ef624d8008876f175c9024145828a04221c8c4ab00110e1e1a683d4870724bc00443738caa458a097c0ad025d0dc62dc81bd02b10db609584891fee0e0a19ec3e302550b6e0608354850f40ec820869b207d079e0f3837314c907561448287152d05e6283812a82e7280442a8b0081071ccc24c872c809f091c2e58267051e1edc3da88350f66166a016c12b1b5a013c0b990e92136078c1f9837121f24be4767802d1fd60b3c1548a00805b020c016417389da426c0f1905f19e633dc7c783a702e60e544c485190a2e11945d38bad025628cc5cf846f0a9615941de83fb121d013e6d690f302da43a409583f5009e43e20b6c3f10255013e84d8dad21e605e40f1812b07d643042eb846500260a6c0cc402d9b5a383482f80c109463b3c01684911d3a17940278cf503aa107c1e290e921fe0fcc12486a321f20b6c30b82170442409484d805902da1eea16dc5f90be64094322910283ab16140704083a5f203042488e9d1b5a33d45a580830ada4be467a80c11d3a12445a58ecf1056085c1108521204a426c25d84d11e420b5c2bf40839b5a054c82f8cf503aa176419e8e0d06da43cc16d80c11d3a4be441584911d9e085c1108b4b005a409484d8059232e01e488187610f66020c39b910485b7417c19e8e0d070e36b40ea85d902a643041b8803105b50e1e6d681d50bb20db487981530a3203048608371006211a47f18613204a17cc8cb910286db0fac1f890c126ca43a219ec0a320be0cf474e824f01c10cf66d681d50bb20dc419e846922da2c5c882870921350cf601585d902a60b6e11b86b12206465c81282172589093e2338465046f0e1c0f141d59b5a43e41c883f507e6030474e90f321d2146421090ff08ce1a740f141718c5215020acc5b70b6904860b88c490cae3124347869b20f904761aa81290d7900fe0048655024200fc922856b0b1a00242748121007e4c1c2d085ad248a019c06a900d08ca19541b684ad0a2e144c39889630dce30fc8b08092807f002409092d102564d7418a803f0122145c28c815903aa182c08e4159801213a4968812101a60c5416d803f031e06149ae80910c32056481c8f6b1e1e395c0d3839b134d05660048121007e02449688599049d00fe1b6865509d2002418a87310b0a048406a846502b212945dd803e82b30db432a800926ba13a4232812101aa0c542c287310e66192c1db8013201a034c11b8493093a144c21a84030a6a007412c833d02b2107219ec36d09d2195400483150e6204842328585046e124c21a853526ba004c16d92d102560cf47b5860b053d0cf600484e9046e11948f8801302564d7430581ca846f0db432a800926ba13a4232812101aa0c542c287310e66192c1db801305b64b44095833d0a3e130c11b8485060a1a0430583fc846f004c11b815988ba3a4c0ac8ef28987002427484650caa0db418a87330c96161423c812105b6166462b423788f2004c20e8535046e13043938f88890b11942c2851f08f203542428535046e130421a872709961c1403e44c1811a021c01344858d021c9c7b5433d80124d7419e445d82d2057c740441d8a723daa16dc4e90452048201fc03f0986024a160c0630c9d09660318c4123a20522090c00902424e6a0e9c29504f9053e0cc814f002504860e98121001213a4232865506da161439987310c5a192c00081c10a8212748fa91ad08fa03a40c881630025074e090800909d2119432a836d0ad6107428b85130e661cc4009862d0c96000423c81c10bf6) (q (ReplayFast.packedGroup 6 0x149e5e986e125a2141a28ec1e30f7e496c44c850717a5145616980de8a171a8c344905c84c3098457d441d8a0a1a8c344904f07ce362a171c4450bae174c2ea8611046e4c441718455083a1d142848bc085c718442e985d50bae168428582e3088a0e9c4ac8225056a1ca428242e3846e15b41718401178a28ca285c237262211145e584011466142644a8bc48a0f1d245d34505a17a0f9c6d4430d8d7a0c341aa4503942e06f44d844fd853612a427dc5a1052e00548d244f182ca139e31a82e085330a6419b44e38e9e287203bc1f100ee13866af83e51acd01de1f88076885f3b1c15890e880ef01dc1aa84d509ba057421744df87ce3df226ecf2707ce3c52268cf3102ba3e9a24fc3e721cd10be7be83e7085d121621e8a7c88c30d448ea83a2889b2a645668635158507160d38ff50f1a071215ac2b521d110a688583e71b790fde1f283ed1b690fbe90c80548793118450143a3a1ea36a41f990ee82672eb453e8b9f16de2cbc0998a0087030e046dd8d9f07d236f21c0c38121a20fcc86b438187da0fac88d427f84fe15021bcc3eb21dd05b61f3816d21a10d7665382cf19fe185a184c005194200ec6cc42b5a1820f9c6d642a3860e043c4888ebc82df05bc1f7835c852f168c1e48402847b107422a8b90841716cc17086350b7506a650e81a904162c02107c515041e059c0aa8d56841f1974741420b8c6608f4519418983121cfa0f8c42f1ac507966b384851ac9050e19d8119935e06f450a4117a6e2232407040c39f0a3e241f28f768033006415a849e803313441d184df0032045c94981188033473421493d50a4e083c0f2823725a20b8415186d104160e8c26f84d10a3a0a5c39283790032151c0f884fa80330c2431f92e5252647b494f80c30cee1bb400c831b09ce343436191b11106339c3208142841f134428e844d09f64ed4214820f070221243e08d0b07ee142a226cc03046d0e061c0938905c10e0611b838109be0e8e42782a28703054c1c084d1276a10a43688843089a119c979867b068a0e9c1d180fc89a3332415144c387d243d208cc51d023213ea1fac3f50a2241ba0e1c1c309bd12f60a2814a896f070c0f144b389962ff2258d05f0e52416a255d059208a0fa482b449d86824b7224dca150676284224ccac70d9e2b3a244cda107d236fa242c3e91abd114e05083a6888f37246e583e91b9910ee67f8280886b450c89a8a90838f4f141b2834b0dd5026604c81c6885f3e541f68f7886470c8c6b0442194f219d442f441f97fa45b216dc22d045e48ac16d44178602107a0f6c1ed17350c8e7c483ed1eed07b619d8b9083b711a430c41c7882e100a072c0e502da0cf46bf40e59b060fac82340db81b60394112821b038e076c0f68d8084e300841e841ed919e0c6c02d802f07d6402482d904500b2172c9b580f7176e47fa0edd05502da3602072c31b0c320394050801308ce071c93b85f5181a174c2ea8895085e1d9428140e581ca499c2fa81c78e0e4182072c0e50bae49dc82f870120c1036e2fb80db257a499c98380e583b60fac389905081b717dc02d8225043603946bc80db1afe0cf46c193271a56071c30985d503b71c4c6c641c7844a086c6bc86830d661ac46c48d8b0bde0174138861d0f4220ec33840db97da17dc97b81c701b61c4c3838d8d03da363a06dc1c70bee0b4c06d41c7a5ee4dac99392650d66348c6958d8b1b12076c8a4805c81cb086c1f5816d00b600bc18d81c90e261c1c191805901ca411c8289053264e17548b68e470d62108482740e580b2016c01785f703924bdc0e3906d20d6330c1f093671e0e3aac07281ed05a637c42e08e4a83db4b0c02486bb0e6e07b20e3c05900b600bc9b5932724ca071c6e38df708434a9402e41c7a5ee1acc93293270bee016c2108e55185e394c26e81c703d9108602a87630ec246cc3d981db00ba41f2191d00f200e4044805936707c24dac9938ea31dfe379c72080e500ae170202dc05b1f920c8c6b783f302da0fac18d8fcb000a3f147e1936b264e499495e8ddb1c6e3f3c02a87210ec23f043d9821b00ba3eda191c3231f890f8e2b58c9683ff010c0ff4323a60e016c7e485f70c023f2c3858fd283ff0f442d0930680b7016c7e5832303fe00141f8842083ff07fc23284351f8607fc21183e2886b0c8c02d8fcb07da10866b78fc5031e10820ffc32303fe35bc0c7805b1f963f14210c3012639107e91582fe83ff016c7e583ed1f8a3f0c44d8fd100b63f2c37f81fe86473f14210843500b6107c1158fcb1ade0fc400283230876057479e443b88ca12ca191c05b1f9610d46b783ed1f86004c9b68322886b3f141808fd300b61c147e544219ff23bea20fd27f1f89016e02d8fc487c7002421084671f9a09740f185270c660b82191c1571d35094600592e283ff21047e9405ba6124c9c71b8323000a0f7c77d8d6f03fe0f9c2028fc325f24bdc74d868300b6094421d8fce83ff02dc0028d6f07ce3f0c3ee927880b721040948e37064600141ef8efb0bee3f4c93f8fb70be20b7c1f1805b24ce1bf47e8405b87be3bec02d81ff0f4a49b41128d6f07ce24047e192f91d350f8e7e987091f810c8e19185f70d6221042b943238bee0f7c77d924f1f86210493f93071fa63edc6b78031145a3cf2150d24517c2037a130c4bd0e9e28cc3a493ed1615) (ReplayFast.packedGroup 6 0x394029803107d6036c993805b043617640178e351c860a441ef87991c3a49b402b815d00f100be029805901ca00c41f580db264e016c2ec8611235e4d6c01784cf028a047c0da82690d16465c83981bd14cd00be71d8e1f02ba00ba08fc0db26b6014c072932700b617643088841028a305471e8e231cee091c08f405381ca036c993805b043608942ec85d30baa16842df8d291a4e34bc698803b05221e443cc87b30fc646940228053078e3cfc24081c9028a34b2017c02f176e49ba072c0e5013a036c993805b044a0b8c2eb85d30baa184430485a1046e1a84988851d08ca035c8d2935b1466028c00b854b02b204ac3f487ed042a1044394903482b311fc2768179096e0cac9ba819281cb036c02d821b044a175c2e986111b3e406c3d48f7f00b208dc1cd81df21b630540f1871321a1036e308823701b6016c2ec85d70ba6175430893111fb6430485e82470d421ca45898f7718e20e6c5da40db8436174c06d902300b617647dc82910f2a20dc12385d502b2409206dc0db008a039404e805b0c2208dc2c28bc50d4228ca06dc611046e17642e980db1fd2175487f80b900b2039404e805b0c22168c2df85850b0e4c447c5839b03be43f460a826507560a2c70580990a82132c5fe82d506420c740fd89110562125476641df8d2a41ca072c0db07d6016c2ec8fe50ba608941bc82910f2a20dc12385d502b243ca06dc05b044a17642e985d50b7e35c46d68da900760a443cc87e301ca369424080da81cb08942ec8d7100b6174c6d482910f321f8c123803b0baa36b4072809d0c2206340ef8587048635820efc5bf03bd090e46b86a10e520e6c5898c711769077e291847f01b5072602d82250ba6184460a8dc1048e0a443ca883702b30114350859681cb08942ea8d391b5a121c02d82250bb2174c6b88da90562091c02281de813b0efc04e40db808a0f1a04ec5d905c6001402d82250bae0c242e990e524de1e443d9822505c6368c30885d305c6176411285d70612001402d821b203a2bac0478c1504ca43943508100811f127c865405b8436089417185d90bae174c2ea86110b7e016c04e904720d60394831900b1b0641541ef8f07003e3aac0c6808f02ba3d6a047c3df1e0e419c82381c9096e210483686c10be2047c02f862f011d007e2438157003d027604e85d901b6175c217932726b618442ea85d3046e41c483a8729235e15ac9889049008a3c247268f5d24aa16340d3855315150276308809d057608da0a2d1af099e2104457409d8436174c125809d02b203440a2409d8c2208941218587013a161460a8741069a150400d885f0965056612184650c220e3c12183ab0496089410d858711ae02742c285d30b42169406888df04f24b6c1a981590a82132c37d83250a3e004c24a85ec8497184411282430b0e235c04e85d70b0a174c2d085a5086e252c06b824b182a09d415780c9015e02942a084cb0df60c741b782e48497252c2ec805b0bae174c2ea86110496011407b91df04c1092e82690511bda413c394824b0d0e2c4a04ec5a30132119404e442f81b6415a0accd891a56356c6a481a702b10aee30881e3235e210460a8c6283c721041d54145893a0aea03dcda3093e2bac80e4045808a0c9c2ea85d306e601ec0a2863109c505161218405008a0cac0098611064e0c742ea85d3067608942eb85a3075e05141578f8b17fa226408c41458bb2175c2e985d50b4246bc99391a511322eec3b48b84808b184411b85d905c6078c002814500f60cec2eb85d30baa15ac44c846b21ca103431886351c0a14542178045021e044c28b817f18d514565ad803f15e511ae0f183bf844a168428a41e3828a101411285a103c64c9c1df846b08b1139e69783eb1cd911ae1128611129611ac2e980b90bae17542d185a1113246949ad809919de486c107819300250efe112840503c6139c0a283bf00f5139e99385a1007e11665c291a483c7174c2ea800900f610140a281e3077f18c419d85d70baa0efc44c8a40877f184423541e3844a175c2e985d50c2211ac1bc80090172226428b80131f16078c0ae816720b63c7c76686950bf6336c8c090fc83c7370c6c486950736370448880af182905162e985d5028a00269888008828b051403d84050ba6184412183bf00260cc41c581e308b2138c8d784e70a063e2a273c2af05e23c7c3a5811b035511660a283bf066201ec2028611048615b427380cb182a217a1dfc2430c2216842d28325077d0de61bc8da88487184411b414580f610141718611028a0cb419080130296116429082430aba11ac7924459864216942d0860e85eb3ca47cb815d1b69078e2b685a30b4247cc94982f50e8501ee293861103c60cec11285d70ba617542d085a52622141c44c807b077f1bec157c01b0756305203dc61103c617542eb82250676149c2e993110a0e1544298856d0b460ebc1df83050bb20c7442f8a01182a099403d8feb21fe040482f407b880a078c988833b0a0e15b47e384b711320efc1578fe90e52287403d8bd6855f078c98880cb04ca15b47e384b711320abc29a872902b2040450e845917ad14d614f8f8a8a6300440f1450783c62f4c28387bf25d2039c15a45278c22078c19d840505c6175c2e985d50b424c4428e853117a6149c283911325d2039a298c61103c617542eb8899235d))))) (q (q (q (ReplayFast.packedGroup 6 0x620edc0190122076a133c591003108f611e8a3308022e7a0cac019277e024405081950b16424408b833d2109065600c903908d203540ca9085118a4a2474e9097212a0dd4135419587d2186484a40f7832a3e1c00c8195277e0244133846901aa09a47ac88c525123a747c58f8901ee09ae12e833e84d318641d642678032162c08b8f85067a3dda0cac019277e02440428591003211a406980d5261649fc98382f90486016c01181cf04ba2a5a0c9c19503260244050424b9b020fb48224245848a41241f68d84848b0fcc1f48d7e848718f401f8c4c838318840e041ff8032119498581ff209a1a1482742378c120c0c1c083f30d0a122211ac509003108762d092e2843305c41aa4215a24e0062108ca750c6229f2106c5fd03f746940f1c0670a49077e822905707d63602035c06b11d1076608486bf01be0384961830c839b17dc4ac41c988023db20e2d29902e3010c0b8403180623e1a0dfd38f19761afa0bcc619064a007c0bc40c78c2e49dc063417982e6031c30941738c32007c8b641718092038205ec1590c32007c1c7916d017a1cea0accb5d028b007c30c412b8bc648fa08fc235116e09e208dc39510f10426234801881cb23c481c40dba0922aac82b40bd8be61db205dc27f02e102ce28290e4813b154c95b408f831e4d1a03fc5f300f301fc30c405980b201e42f986b100ff007c309407980b21ac430c405980f24c2c069803b1f160164731930b20b6408c0c2806301aa01fc86f90f51c72382c46c8fe880ff4c2c81190f52616425c353924880b301e4985803b030a3e2c03180d501a617fc104808f00b208242ff808f2616035482d8e0b1fd20df484b932d072a1e543dc85110525016612e907721ae384c73880591ffe0e6c03f8211239d023e10c937280ff09141d38a5d15fa02ec1454079a6160354069807900ca17fc4268f8b1cc6416c78f81a700fe054c04880a1041a302c84b826505aa0e540e2407f9c16416c104825d06fa2514527815f0432425a03cc0d501a643d4731905b1f16382c811807f1e3d017621581cc80b74c1c2d0924500ce01043ff81f70126258428b817b076101667ff907700b6034c06a80591ce2384c12e810911be091429f826704d640c489591b5074e16e4185405b846e36f47d38467002613440df8ff921e901667ff90771f4e0354709825d048a0762022d0bd21ea0f94872403ba1de130c85e402f8d164152016c08f1b6d007e2d0801f0bb200bc113930705c600b400285d70ba6175430883a700761e543dc90e50cde011481d871520d50116123828f052609941cb8c15202a09a4851402f8bb20b8c0168005003e175c2e985d50c2216fc10e927f061200bc15a90e520aa1e5439486a1048e20dc3dc8293020218ec1cb82650c3a305484c403b8076421c8649047219a1a841238397055605ca01dc03b0166156c9aa906b048e444a017c00506120ad49aa9090805b184411b802d003e0e9c06a894b012200bc2d093070bb2175c2e985d50c22168c23293110026011402c8729075e28741b887151ea9016639486a1143a2c4c1cb8374808b21a413090c1081a3832017c5a1005a4c1c2e985d521fe174c00f802d0b424c1c38a9096805b184411b804524fe007c2e985d5001200b401786a1074e40e425888f11439014e3948a1c805f0e9c2ea85d3001216e421e402d808a007c1d386110baa174c004927f0b4600b47c585b9143a0ebc0d5823114021b4487f402d8c2211940178045003e0e9c2ea85d3001249fc2d182af075e00b43088a3324fe007c2eb85d50e52287454a87150c2a0cec28385190a26004c5eb8bfd02360bdc786402f808a49fc00f85d70baa00bc38987152125011630885a1003e271a018cd6107d63dda017d0f31b5a0fac860401f80a600bc07280db013a016c10d82250bb2174c2ea86110b4246bc8d2935b008a005c02c805d01b64d6c2d091a5235e174c029802f01ca086c11285d90baa18442df8d7d205a3c048198fbd0062007c752818d00f20a9c0ee879924da1e6c0ae8f4c80f3175c2ea8111113208da02ec6110baa174c2ec82250436016c04e80db01ca00bc02991af26b601142d091a5002e01642df805d006201e48928f371082001c5168fae80f303942df85d50ba6176411280db00a64d6c02291af0c22086c02d809d005e16848d2801700b201740188079078e1f6c3f287b30ed6238c3cd85f1000e2104797815d1f3d01e630885d50ba61764112821b00b6027406d80e5005e014c8d7935b008a16848d2801700b211fc24380791e5e047c741407981ca121c23f85bf0baa174c2ec822501b6014c9ad8045235e184410d805b013a00bc2d091a5002e016402e8031017a01e47fd8e9f023f06345dd40bd8f221e643d9926d00be1e6c003815d10823e7a03cc0310b7e22b202ecd751aae370c6dd803b1082001c02f879f102646cc45683c680b302e42df83eb1aea35f46ab8dc30076099c24083c70fb61f943d980bd0eb2017402f8095024a07746e080071a4a34fc15388ef09b24dd42a8823680a7039404e805b0c2208dc350804508ca28ca017c0e501b64c9c02983eb005e38b406d802f00b2014c993805b043617647128e27048e09b408f4059a64e174c717402f81ca014c01880db264e086c11285d3005e391427383df1c4228b44208006805f) (ReplayFast.packedGroup 6 0x70c01791fd0646036c14f412b88ce246a037c24f26ca4dc474e80492586168c15d809900de0c242488541068e0d4c0db859c81b71a9c34c85a680df4dac127937100de07cc0e193650b46026415d85a10092035406d846102ce04ac34e8275067a0424147829e82cf0354127936b00de4dc49b285a3013207cc0e18da702ea341c7ce81671db20aac254417582ea3e22037c06f26e106de12d850081b70aec06d8cc7036e416206dc2bb0776036c5f68d81036f469455580710616136493d40db85760fcc66280db20ae0c2c26c81b683e7093c172800283d7099c19082e50891078e147826704fe0aec28f41d383a60bdc07080df012e00fc05a8501234e08620e9c0e101be025c08b835500da078c0e982e3234d074e28f802f03a5078e04b803f153d074e32a806d11ee12b2017c529002500b620e802d01661074017407ba03a00b403d8aeb1b3106b67698169213d022612c87e7011106660cc8f80833b43a486083e521f106667cc83e51f55065e1508354832735446a683e51aa905fe07383771dad04d609a81e482d70b4c93f8a7101ad0506122904b20de0fac6c341398b5e056a09acf9d07d63df2095cd6107e63e1a089c24300f1041e92088d301bd040687890bf07d636aa050c32d0141016e18582e300b503fe2ed917a80e70b8c185805b02560b8c0018fbb0212469412180ff042a04d400183e100e207fc0398109020249fc8d285a10486012c0fb81f3008e035c1c6811f0041040626b927f0456118c197828081ff0404001804b03fe064c0cb80ff234a180408984f5065e0f7c0578020820304e40c98cef01ff07fc001804b0326065c0838215234e17ac28092d1065d01be10a8aaa809701bc025819280df07fc00181fd02fe0f84038832b24fe46946e2822b09b63a74289940502d5012e00181ff032e0cac196806f0b5a16842fe86010c0a0a6c11583810466012c0fc8109007e1b8c08980ff0822303c0e98be103de287409982110c6204041fa8b9482270d84089830b07861392037c00300de4692095c32100e7045c119406f83fe065c1958003002a005c00581e300e608ac74e925b00de044a080c381046e1a2c0f5406f86160aec2388141082249f401f812a800707fc0d6835102123a74001822f04560cac192832d03320e8c0378757053605fc17c80ff0b4a168428a81ef0df606a412e865f0b7a156460a873c80df07fc0d683511d3a000c115822f064a0cb40cc832b0212064c037810111be0ce48c88a1b0b4206741e6410186a23a74115806f02a20bf4006804901ae307c132810082a3112c0a883cf07860812080c06f07460d4474e81ad02120bf4014804901ae0b74137836d0c5609ec5008101147e1b4c1fe8ffc84f70e8c34e868b21ed09be15d8435086e11c418a82ea833304240ff862d23aa090c46090b303820004007800b129a464446f843502a20c2c24b400383fe0d44159803f0006346c97a8d1d06e212dc13790b30325000e15981ff06a200fc0d6810906e611841d1800d129a012402682431182177456c80d703324dcc332862323e20cbc60e82e904f6000a1b9c1ff06a20acc01f862d05f206641cc898f0c560dca1ccc1ad02120cbc7dd81ef08990be69b38008856707fc1a882b3078a0aac23342b383fe06b40848667050719341d1426f84de143c06b41ff8556016a0edc1951e21075682e868720b50276350803a80b7024404580850912027422981db0212034c06a91ab234e4c1c17c805b28021684121825d07a20a0c0ff81d515320a1455241ffa616042498382430606035402d825d03fe41dc18a864c83ff0fa40ff428384ba179c5668aaf1542111c1418c8883b7024404e81db04da195424f80a112b2180421d41dba612027207bc2b31375027623380910142027484983a7091223241338109013a03dc04881db09560e541cc844f219d0e6607b84891192076c255839501220e620cac195174d076e0ed826687332b1c19d8ac2832b0cec519409d832a03dc04880a108ce0e9c04883990139114e0488452813b0ff45634019813a006202dc05b00310abe15780188a2f45dc00c40f981f2006228ad1eb0031108621080188207040c00c4205840a0062289d30f00310f8e1f18018886b10d400c405180a2006222fc45f0031096612c80188023004400c4509a2f20062283d1e1003114169d7801882f705ec00c44e794f20062271cb2100310bf617e801889a318e400c44cf8cb20062057c0af003113162d880188987131400c42318462006225cd3cf003112de25c8018896b12d400c423984720062258d383003111062208018893f162c00c4449889200621d7c3af003112269df801887570eac00c448192260062235c7ab0031006e00d801888d3232c00c43dd87ba00620c0c1810031106620c801888cf3f1c00c4465a3b60062231cc6d003110de4198018885f202c00c442b978a0062208c89900310f7e9088018877f2b6c00c43b1a43600621cbc83f00310df63be801886f3497400c4371904e00621b7d29d00310cfe9eb8018867b1efc00c4321a39200620dcc1b900310c768ef8018861715ac00c43098b0a006217bc51300310b9628c801885c7145c00c42bb8aa20062155c56d00310a3e2b780188517118c00c427f8b1e006213ac58d003109b62c4801884d7161c00c42698aa6)) (q (ReplayFast.packedGroup 6 0x19442f919081d3042407440f7883203da080cf71073640fa07bc04b00ea02a4184833d049e04245198b2f11ca0cec59a82e5042a070c00d885f06321d2443c91b106620e4459d40ed86460e6c1ce40d1851e08ac11783a12321000e00e824f000607cc17183cd079e16942d1800f08fa01ba054c03106a208a404c4075803a07ea025c109067a093c121804b04d603446f78a33003a0c2403a85ad0b42131407585ab010604fc27383af087e02a4118813281d700747c580db9baa10347bb40d1809602b608482f700e70cf4075404b8096180c93f824f0b4200c4001807301320f3414d83d1086e010c09c40998212093c00181c3067a0a7c1d640738096180c5f1404b80620344132804b038601cc06980ac80e700c406882650096070c12785a1003a035c039819f04e20262039c24f0b56007406b891500620344132804b0b4201cc3038351079a0a6c1e8809b02b6053c178814c80e7093c2d5801d01ae2454084803101a2099402581c30b420cf42f5807301360f3406d814081370c2c15d91b880e70c6c4c6404b8212093c12185a1067a007400181ff0bd60f5c06b8fbb00e6012c0818021019a0f4404d83810282097c07b831503510346084824f048600c400e80d1000617ac7dd804b155e093c001860123750346084824f048600c419e801d0386034406980ed11be026474e822b04ba0a7c0e78aa081330cf4084829f013103b608489f081a3070c00e80d101aa03b42f582bb0c0216ac00e824f06160f5c052847107ba1504201800d040a16ac2d08be3098e4632076c27d0212093c12185a1006228cc00e83cd166a0cec72d90cf21a240648698e032092092458140d58636070a068c31b00620424127824314660074876862721de397c878901f20ae3a742be8b02815b0c6c68040a382120c2405e406f861209ac03740758b5616841e683d1092201be006800b0806347a018c0750bea006a017c69502010076155806f01aa042400e826b005e00c4038809983ca04d41f683f31ef501c62fb8078805f0074017826b0576195403780d5049e04241a880990486199c92d91a5015a05ac00b807102b60434677812f065206ea04cc06f04d603541c080d102810076127801d260605ec262801d013216ac06a806f0212028c03c83228147007404c85ab01aa01bc03a80a3073903a619e8a1a8147028c068c6a1067a034206dc39b1435028e06a824f003a070498180990b5601d403790fd01461a5419e80d5003a093c0e0806f260602642d5807521fa028c34a80d18736042450d40a3849641da03ac10900f1007600e802f821202f200ec02f0a7a01bc06a8275003a0c8c25684c2803b09d400e81c300ea00bc29e80d5014608541d884cd099603a410781e908c603440d9806f01aa093c08480da814709d400e81c300ea00bc06880a301da042c396816302b24b940b3c24f0212059414f86310871058e068824f074e0cf41cb84bd05d205241d283650a01042e29e810a82b3034497280d504ea01d401780a3003a070c29e814b06fa147c17883d907b5028e0518275003a070c03a802f01aa03a410784950a3d03a606a806f01d203440d981090d4204ae19e829e81d33604125815d1e15028e2618274803b00bc13a8109003a1b1c00d83ab1dc9007617182e500de0354068824f021246b423e81b3002e469c19180a3003a036e05480db07363924125858281b7036c0d38f1d04961a9c0ed40db9cc2392435381951cb102a61ab8484803b003c00e803f0169028e1718109015e4f942204075849e042412180a300ea02bc959831c81470424127811280eb034497280db007e093c13a8109048618b4017846d00de0354051844500ea496c19180a908ce070c2b8843902ca0a7c3a587250a9e3b044d340a98212093c121925b007e420412a82570c5a11b48d6847d01d2066c06a806f064600fc06880a30212348405481ef084e287473281ab034e3c7478c83ed1ab102a601f824f021211140e18571087204640b2829f0a061d2c392854d15063b04535407581b602a4056825504ae00fc12782750212090c017853d01aa03441718215076213343c084cb0386455c0cd857700ea058c14c82032566318a06dc24f005e0344084866701b609d429e81b9036a14dc398410b8926466206dc0d500de042412782430a0246941918275005e14f406d821508ce0f6423a81c302920a7c2f68d810d4e369a06dc02f0c5a093c13a81090cce090c28091a501aa01bc191853d08da036c258810b09360d9c07c831f07220ae48d8861f0035042e084823900de144485d40db89da01bc051824f021211140e1851f0ae204640b2829f099a152c19d841307f61fbc1da88070d9a122c1c882e1058a05541448f02805f1504000862d04ea15040008347049e0424399802f015a082a017c541068e0d341d283530342068c0cf824f0212009c05a825b02b20854233810b03c2186401784a501b61c9c643410b82b2119c2a081a30342009c1a3873300de0424095810b0c3600ba0acc541068e0d4c0d1824f016a096c0d080270e660d340848167021a05640174167868e0d341d2806f021212c40b381e10375036e1a3834d074a1c44084861901b5059e000824f021207bc213866b19ca3334350819481b71174689402f8a820d1c1a683a5033e01bc06a824f0212) (q (ReplayFast.packedGroup 6 0x8a401781f3035e02740e186a1209637d472785c9012a103401a83c70fbe1dbc053824109e20dc4105402f815218b40568002801f000c025800f003a035c04d802f014600ea017c02f03bd00ee00e80d70136003c01d83508137008c00e824f00ea17ac2e185ab122a026a01dc00f0096008c15d8003003a093c18482e505ee026401d81c30bd607040008323073a150434a86a7092a1232007c04b0006003c2eb85dd0131003e025801d01ae000c127810907a200340078915272616ac03c8099816200ec04c400f803a093c1e8800b014a003c14d80230006042404d8aab00de053c0ad80c901760ce424181508177093c14d8023003a0f4400580a500de003c04d815b057602ea064c24f02b6008c15d81f3017711940a4406f85760c2446a404b803a035c011824f0212012c31280bb0c3201bc74e80c901020f4412e800b014a0aec15584970a82002424882828193093c3128023057604241e58c15052a0aac0d092ce80df0424011804b017618640f9801d049e0c8c03780810c3e01cc1d787268177042403f804b003a035c12780bb04ee08ac74e806f0bbe020205dc04b003a035c1278109182a02040378e9d07a2484c00580d1004101be001839d013a1982011c109004601fc0378109049e090c03c802280df01bc05d905b0176000c037868720b902ee00186a100061a5403790fc815b0754350869521f901be011801d26124c9c06b4023800601bc01180ad009602c6058803b20ed02b6011806f0006198405640b180761a5489540ad80de4162011c06f049e0424121802300ea4162011c109049e090c03a8023010201bc001869521ed01be1278023079a000c084809d0c5a090c0378081849e042496b803f01010276001809d015a016402586a7049502b634c8002813b000c01d800301331a9c346907c80e7177c2ed83bf0b26199a037c6a70d1a41f4460904f07da362c983905c80771a1c350869920f1008e2d185a102120aac01182af0e820d0401d8655022900ee00e82ab00461d041a0824f000604241578145069630ec33380730076217c20c91ed063a168c5fe84b305c601bc0e183cf013233542d4816721f9026612780030212199c0f3843d0006093c14481bd01d60982039c5a1049e0b4c9838458807700ec04e81d480773fdc464827b06d9008e1278073002a46040848c150192008c1578099015a09ac025803a815b042460a802300e60324127801523020abc04c8017071e0aac2d2801d015a00ec06b8c67069e0d141a980bb099611f2056d27f239609e41a984d88133005c1c782ab0b4a195446b8387085e15041a2849d08fa319c93f84cb06a101ce0848c1500e60eac2d085a30572195446b93d50046169400183150a22026417181ef0df6158c4e04099849e147c7dd833111fe4224080849a80e7042460a92fb015e008c001807f00e60e74191839b087901ce0848c15015e000c039809107a901ce069810900fe305497d803b015e0abc135801d014a008c1c782ab0b46000c127851f08f23eec26585411906100c04f82790412211c0398f6b035e23fc6238f8a80e704240e18c1511be000c0b3843900b2176c16788ff0e960a8a01dc0230212305446f807f06a207fc1d681c3015e0c6c0b3803b0bb643cc018c4390d9e0462011c2ab003a093c1e78469001a002c8c080a525f600c42a0826b004500c612783cf001e11a42d2810908fa008c26582ae8047093c46483c51fee2304084820b0745000e039824f015a008c084804307a21784114804b0162000c0e18099003a3a74074833d053e00c2056c24f00e6008c08480db01ca305405683cc81cb007406b80230212093c0398e9d0162036c18480e50132226c004804b0006070c12e833d04ca237c326829f1ec2375c7a188811f4d0396115822f05ba0b9c177873e81b7007406b80b1049e01cc74e80230212036c115822f05ba09dc1768c150536056a06dc0b10046012c04c83a3003a0424039824f1d3a097406d862b0012193206dc01d004602c40258099074604240398003049e3a7412e833d01b6053c19b898f0c99036e00e8023021202c402580990746093c0398e9d04ba0be4326407380460264084801d049e28cc074804b01da016403980db07360392039c023021200741278a3301d20264039804b01da08a402c818f0386036c084812a81db01fc07640b1804602a6084807e80e702a4011810900e608a403f835080e7008c08480728153012c01140998046093c08482432566237c1c783ab01524bbc3338ad90caa206c1a280b1013204a48fc40b18212008c127824325660e3c0548667070628041d5865510360d1456c92ef11be03a419e884101f2070c14f831306463dac069884704f102a612781090046090c95983ab071e237c074833d003a00fc1dc80b107664b5c50085dd0152026407c81c3053e0c4c7b58323108e034c24e40a9a4fe047a039c04b00fe0262025c01d0419008e084833d143601cc084804b00ea008c127801d01520aec155827481533a7431588c906da23041cd803080e70424011824f04d601cc10a840f087d01ce0848072806309740e780090e922c4a011c04b00ea00c419e824f021228cc05480e901da008c00981f305c6063c218833b0c29008e8f6833d02120a7c018804b00ea03a407680d301ee099405483090046) (ReplayFast.packedGroup 6 0x22415083a707ca41647c4809582362b0a044c0910ba6485c03cd277003501be0018d87061a1aac519405f80060b8c0cb800b080e03e41f3800305c6041c25a850709360dc41d3805f031a34e202fc66b11da0ad2026c00b0a3e013400184b90caa19ac15a87290791015e37e807480ab42141f38d90809b000c2fb807911761aea016d04507ce360200ec69f0015001e0038003003a048406f8129005a0d52019c0030d3200ca016c003000e0384017836e803b001c341800300fe01e42fb81c50059001e3418003003a013402a8057284605cc03c90a1000e501427b40578006015a02ac04d003a000c02a8057808a4c2c0904055803a1a0ca11817300fe01e400385f7280a416c34b84a70e0644c2027c6ab20ed013600e83b7006a1aac14640358006419c353910a803b1a6434f8003003a0edc019c6a120c90076001801d0cd600cc09080350d461a6c9859058806b007433580330d42000c090930b00c900ce3418003284605cc03f8079020a17dc28580330d16456481d4033a1461c0c88b401d8d06000c1b8803f009e0b8c0e1804d011a00d4a11801d02e601fc03c85f7280a142c39783430682043c17d864311fe1a2c0198eba806b0dc402782e3009a021c0018121006a1a6c34e92fb20a900d6001812106e2013c171804d010e00d435192fb20b100d6001812106e2013c171804d010e02340e190c720ca3e5402a90df006a0cc4002902905aa0a443c887b310c2438c0948e6880ab427c0d6815f246a3c9a026c68300061864026404f86e2147c04881ef1381013619b8867050e1a74351909e80670c1c1bb828905c1005e00181ea8017005c0058003016607ac0e240178006002c6d490e507e243d2005c003002e002c1fb842880570bcc4904017800646bc10a84bb26b646ac93f85f70016099c4208379000e2eec00b83e720563ca476a82df0afd005e2fb82ad1a5e04a435d80788017002c00b804d009e00cc93f90310172003c04d8ff910823cc400382df00be1e7c3d191b324ae015425d830b09920bdc1e992c901823b747098fff0f9a00ac2df85a103ba4694153811080ab003c420800724fe40c47fc8f3100be1e9493680990946240476e4033809e00cc005404f8016005c02690d7009e3b0c2fb935b1e2e46bc25d927f203601e414590c902da21042bf82df000d013e00b90d70bee002c04a801721ae17dc8d591af009a43240b6837905ee2eea005c017009a02e400590d7235e4d6c00190c9009e05b2005caab0616015417e800d0016469447b85a1079a125c268404f85c6013c009404d802e367c6de85d70bee00cc05f83d0806709a42eb80b9235e46ac185800b25c60bdc1f1841504d9005e00b8d9f001e013426a803326da083c0374033809a0bdc0608d750b8e13546ab84d3000e132418580b92592349493f80331afa017c3cf91b303ba0a9c37f8dc3251e135a026c099094202746e1401787e20224026800f00ae2aac05c80170132128c76a81571ff23ca202bc04d07e202e426a8057002e0bd202bd36d041d015627e8756809b0fc41f9805722120134915902d1b8a4bac5558be11e5e001c2118e6d00be0fbc708404d87e60fc402b910901720c2c02682bb08e2150420a84fb07a2003400588f6809b259c93f902d0476384418584bb017209a420a854109b2136c0038f2f05be017c3d187a524ae49b41e980551db639b4026821d05a5015e1f880b900de005c04d809f09760bdc26984d50182001c7948005194249fc02b85c720560b7c02f879f0f4646cc92b81dd07a6049c1538ed501c6238204fc0b900de005c04c84a12226027642092088133469c04c925a81370b8c1728379234e02662d0825080df004c17282e311e5005e1358309082a01bc2a084c9234e496c00b8d1081130fc400190c8809f3c5c7bf815d1b3d010e00182a0806f3b2c1f28ebe803343ec00c800321d60f948614019801e026487d815324ea000c01b910500321c6484e401980864edc46480c1084a3fb48139061000e43ac34d8405009e399c03080cf0126309c707835900322204260851f04ca094c23d403780fa128c76882f708fe026493a804302a605540b491051e46427494d821f01123fb407182b1006e04943cb877b01f5026687d80031b5e0fc48754095851601e2040c07f02e6006a03bd0eb00eb36bc1f390c280e7000c0f5807280b7070c28f830b0856045c02d80bd018601dc0338f2d09e501ce271811680cb000c82a405b800607ac00781c30a3e23e414f40598cd6039c0ce404b818217641aa403b9b0236a41238d70806b01949a4402f857609a49b840238006037a00ec0652571005600192fb0d79003e13380038046000c00e824f0212003c00a930900ea17ac985805b04860bdc06a8302802b003c06980230576000c00e824f021200bc9448043118a07cc1e885a50b42085404c8c1505560abc39c82750df6005403788a903420d4c260850c802b093c02183d101a6008c14b8015013e17a4049402f800600bc056824f0212090c03c8003005e00d4353868d20b900d687b869520b100be0178023042a003c001801d049e042402c82430102187c95985a50ba601cc15786fb006a199c06583d4806b008c0f9800f01a6000c39191f1068a127428885e905de219c84a402f801e034c011847f0006007412781090c5a)))) (q (q (ReplayFast.packedGroup 6 0x6140354075830a49a401e82c109aa01d439380c280eb003405782a480df09a41b7406b802e237419a4037806e3b1a032cff906a901660c984dd07da0fc4789405783e20fc426f401d803a424202ac003005b00b482a404380860192029c00301be037403388c680973ddc1f38d60808b05bc1304043a08a0f9482c403980061af459f86ba804b019c04c401da10a0f9484a4009859a0b3c1b4881c800f000c17182e50072012c0048007038a041c1d3801d031602442a480430c2a00942f980568087000c0e2908f0086414c1ca807c80870e9c01285f52185009630b92670bb20094653806a803b012c00e83a700060b8c003810705ca0714004803901c2037c7bb802d00aa025c1ca870900ea17d45fe86fb0d8649dc155833f09d24f9c15a842d1222089c61b81e10169007600182e3000e041c17281c50012012c30c841f012201543848074800f012c1728003003a062c048808b0086030408b914b276e0b3c003833f1399010e00e8091030a0024025803905c6000c1d380430186421402280b70366294c0d38f10808b012c02283a7003a0244004803905ca0b8c00180c3210a27dc19f826314a62b142008b9509fe2d92022c01d030a062c004804b00720b8c001805300b2033c219806f208a01143518a3308163802037c2e30085016617182e50072012c004801d03160614029809100060a840d98003208a030c842804513ee1a8c2748059278201ba029c0910006014c0d98043018642144fb83a700df113c5298e5d034e3c52029c003019e014c12183a706f6030c4fb823c80a7024400180430a12030c84280370a760ffc4fb851b01de343c1a1834907f20e7c22e805f1fbd007600182e3032e0b8c172804b03b2014c0018171276e00744e6405380060b6a004c04b05ca00240298091045e030403c405380a601bc041852d0841020e001836e80f30b8c001819680df002402982e303b216840048053009600e400182e505c6062c1bd806f067e045a037c003006e030c4fb90850e3e000c03785db0d7d01be1d38003193a3f7c167805e8013012c1d3803905ca000c0e280090316061404880c70baa329c2ec802501f201ae4888ec51fc2423402fc2a91561009632a88d68013000c171810705ca07140258053074e307401c80e101be3ddc0168055012e0e5402f819100120094066820712a60bfc09d806b007e0b1c282406b8006041c0e2802d00aa0e541d38a1d195a0a7415a4009818e174c2ea82b50012126202fc00305ca071401c82e3020e3ddc016804b00aa0e541d389c10006038409b80df012e04b40138047183a089c1008c1e80a7012c00180530c3205e400f8091026e04b406280e101be011c1b1405380960e9c02582e50006014c0b893b700be007411c405f85ca000c0b893b722960304171818b059e07bc0038a1a80a7012c01c82e300a6061420b845d2175014e171800301c2037c1aa922b00da08b48c2860105fe20b422881d304861934005404b85ca0b8c001818f030e138c08b804b00a605e40cb405385ca000c2718117031e0b8c0cb804b05c601fc20f801a8097012c172800309c6045c0c782e303b2041c029832b000613a433584270569015e376801a80a7063c172800309c6045c17181d9020e00b401c8f770096015c1cd80790006002c28b857b00a60ad202bc04b05ca000c2718117030e063c01c82e3020e02ac7bb802d056a015c00580090736014a02bc32f0ba649dc30b839b0bf2244422d850480970b9400184e3022e063c06f818705c60cb419483df0076047408380ab056a012c2e9927700ad012e00180df023a02bc0708097038e13ba01dc2e50006045c06f861906aa04a418e403980060eec037823501120b8c037804307ca0eec0018039008a416435186bf146500e604482e305ca01bc02183bb000600e4035804b00760ca402f404b8096088447d86170be6006a01dc06b031a01bc17182e50086022401c83e7077600ec130803f00be0cac2bd876880d7022403782e305ca010c04e83bb007200b435183e71ac236441d3839517260f040358d7100764874937406b811201bc17182e500860eec01c802d074e0f9c6b08d91072a2e5400180e101be025c5f98047012a06446a7808316c60b5c0358d7a810701bc17182e50086022401c800301be038404b83bb005a0e9c1f38d611b220e545ca8047012a0644078804b172611bc2768c1d018e29d410b856705fe1bb425f880d100a1c548ad8177056a150c50e86c3010502565c980b700d204c40138a75025a09cc5b14039831e061404883a700723c14777809b1e1900e60c7818b02a6027c2ea8ca7012a3a347c780391ed502560c78091074e0b94171800309d2109c04a905e813f024430c80032516185a04ec00b1f16416c0c78091212e0e9c04dc3951585022617182e500de010c20384090676002c7c58e0b030a033c78f81b31cc6069c4d7406f89c60b940378401067602240488ade8133000c92091e90d7902261dd82e30006037c044810700da4614186824281130eec001835502260eec01683e71ac20e6c001835500de100417286ad063a07b2037c3e507ce0eec17282e30006022406f806f020e174c0168d610d560e6c51986ad0132213c5c984e900362e648bd86cf056902663558a3300f31ab42e9807881130b8c001818f0122) (ReplayFast.packedGroup 6 0x18c024808d052613e43db813d2366046438280f30676075c7ef40158002000c35f8015002e0e4c06180910002000c01986bc802b00540008017000601f435f4015810e0054000400d8002003c0488003074e07ac28f830b08be0ef400988c9001a4ba4112897f021e00d418084d5007619440cc403b80d600ec0aa8ec51dae0f94770403b9e6a3c641f28f2a806b000c035819c801b000c007809103d6147c000845f001a037401e92d10a020112006c061008a003405780010122000c05180cc806704a40294001802e00cc0008091001e000c02d4033800200ec04881c3001e000c1d381eb25d2089428f830b090210ac087837712fe05fc07388c91dc20f947624001807602440e1800f00060104019862d0002012c0f592e9096a147c18584810856133c01a845500f21d1403a404b801e00ec02080330006012c04c801707264c2c021404b855600cc04881c300061a9c3558695221a187c1d780170726431c21584e91f2a050c04e4041810e02340048003011e01fc257903b0d2a428a01dc009000618644e680330886003c00b8393012214ac04f830b1906000c30c80490386120421580590336199c01d8067008216f42ba92f08077024419b833306fe0e948bf83650ccd0026182871f0e1200ec7dd8009000602441d381c3064223fc18c831116de1d1450e808b091e0e0c01f836b071e012c04081a5163e0a1402184d320f5002601d8fbb27b2002418c80928013002402a403b80ba01c404a803b03864f54188831701361d145a092e91581026e50092e9157d0256038805d0122025418783190e9e25f204ac0710122070c049c311140901c6048809500e201dc049409581220174038838b0706070c18c843d1435024e02e81c306320c5c0e58745169d01c602e803b03864f5418b900514021d1450140698c3e026a02ec009009d016604a80c28083019c0208044800f001c03440458122024a01ac011146600d401b83a7284600cc9688666806f004451980350076004c00181eb001e045c070851f010201c402e803702ba016201bcca90d561a9c6d94011806a000c1c28463063a0aac341803b0026003c1d381eb0022210428f8a6d096a4bcc64d853319023eec2678457107a007c01b403580060244009809d006a003c0518165013e0c8453680a1008a029c63184d30049029e00f832114da1ab433a860d107220841a4834b0d9619ac49080250252036497d4045864229b47dd833505a20d7c2fb84d30c2e006c0c085d30bb24bec32f85010089028604e8003013e0c847dd80910026028c0b2803501421aec33b86752612029419a82d10a56185c6418ca708ae3aca052cfbb0556007c11282230c1a20e4410847706920d0427586cb17f60b2433540a19f760aac009862d0766174c0008c630e822fe46f7861701fe0d241a08621044a088c16588ff099e115c744409f8122013a01ac091006a013e0018448806b02740078003012200d40c088410026027c9498165064229b406140358026027c94981650d7e1af433b800f071600d41908a6d12b2030a01ac4c302c2013ca2a8034813f003c35f8049013e0284051c46b03c502867fc801302ca052c9308321079e030a04fc2ab08420df42ef9242813b28cc3a783888137176c0c1409981321a4c35290788133419434690688123001c007408b86860d242174007800e0024040400780060b8c01d800908ba001c17182a121c501c6012807100ad00ee0078009074e0cb405084e30075019600186bf006e0e4c0324083802e022c007800300120c7423193d5070a147c64088411f76160407e92e9003e024433580830339024604592e913f5022e03b8a130e9228ea042c47708e6147a041c6d30da22f1a022c25d0089017e280926105b2051a022c3750089017617b80030a3e13541aa805d26e1015619f801280970c641888af88013000c0048266804b012c7c24009800613a402f82e300aa00941728003067e045c0458091010a062c0c2818f000e0dbc29785331a1e0264004857b01360072004c2ab1706020c004834306920622041c6bf0d7a07d4041824d0bbe19dc0e890eb0d920b3204dc5e322f61c24875409980060b3c1ae86bf214e16f42ba821280bf0b940018055031e0e9c04580910316001c171866b037e001421381ef1dae017c8524083803a1c0c0ce4055867e000c17282e3022e07640838055056a026c03bc00309d1015636680550722026202ac2e50006045c17181d9020e015400387150dfa0d7c03b8187031a23ec0418ec7000a2b441588d631b320e6c2438b4727ca213c2a4409985c6000c172811703b2041c04c831f06561bf42a4807681370b94335857b065602661aa835f01321c542bd82b481330d541af87150e12007c15a917b00ed02560278155006d0226394807480af07c402b84e0806b00d46a7407d8726030a027cf1b00fa3c4201acf1d07e23c6a019c0330d4a1a7c0274033806600d2041cf1b1a9e0f9c788407d87ca3c7203ac075140501e676986a71d5501d607a8a4080d7196c4fe86cf140501960328eca80d3005c28f40659a720fc4763404980ca4a6c00b80e100924b8c2d291ad26e2037c034859d05564b2202ec41b0616037c034805c80cb019400b818524d205f401e806f002601d406e8ff9036200dc0618169003a01ac64d882880d7)) (q (ReplayFast.packedGroup 4 0x4039809100120d7c1558007003e11ac7dd867510420cc4015860d010a13ac0008091000610ac02f80e0800f0004008800f002e00341558619077a15ec00380730122000c07080df004a00b415a80190d5a10ac00587290736287402888f9012e008496880b48033000c007800d055618641de800708561aec01c85d3002b191c5fc401180060734006c00f000e01cc001801301be0d54094823e800b000c00080e1001a003c00080910006025c0f5851f061612e42158655005e02d41ad8029008e00441aa802d006e02f435d8083214e100415a807b000a3b1c15885cf17e90046048800f000607ac11f851e801b008c000c0770122000c2248013003a174c00780010d5a006c93b82250602005400880030122028c00c800d00120c8407f909b010600c40e4401d8006024400080a30032004c00680090d7617cc33a930901060054008805d08020c847dd80a50a560cd493386171906429475990a1194e022200cc0910385005619f800080270244001801500de004a00ac00300021af49858003002a003c04881eb0a3e0c2c00083bd0d7e0e4c0068019033a23e40184019802a003c00080030d7e07ac1c9804307360244004801d0a3e0c2c1de842b002212e429786bd001a1a0c034866b214e0ea4161801909d60a9c15e824100ca) (q (ReplayFast.packedGroup 2 0x2c08781f90dce00fc01d81c280170adc15f80ee80130014001932701bd00160048005010100260398003001100160398003000a00260098354800b027c00586ad000e000c000807300120d7c10d801f002a0012005c091009e0004001800700e60244004835f001e0bdc00583270099002e00780030d76) (ReplayFast.packedGroup 1 0x200140038073001e024400180e101be025c036800900ae0a847fc895924fe0bdc26485ad0b4208ac1168123004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32790 : (runProg 6 (evenMask 217) (s32790,get4 s32790 0) p32790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h35 h60 h64 h72 h78 h80 h88 h100 h103 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z7554,(R u1 Z3 1)⟩,⟨Z967,(R (R Z5123 u14 14) u78 78),Z967,Z967⟩,⟨(R u109 Z1917 109),Z6022,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),(R Z6992 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4136 u14 14) u78 78),(R Z7680 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z5269 u100 100) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,(R (R Z6314 u35 35) u80 80),Z2150,Z2150⟩,⟨(R Z2836 u103 103),Z7182,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4560 u100 100) u103 103),(R Z7789 u35 35),Z495⟩,⟨Z1411,Z5460,Z1411,Z1411⟩,⟨Z2253,Z6614,Z2253,Z2253⟩,⟨(R u60 Z3055 60),Z7327,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z595,(R Z5004 u103 103),Z595,Z595⟩,⟨(R u93 Z1581 93),Z5700,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2455 64),(R (R Z6820 u35 35) u88 88),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3434,(R Z7450 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7599 u35 35),(R u65 Z30 65)⟩,⟨Z1030,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z1030,Z1030⟩,⟨Z1962,Z6090,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7063,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,(R (R Z4162 u14 14) u78 78),Z7707,Z244⟩,⟨(R u93 Z1293 93),(R Z5323 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6382,Z2176,Z2176⟩,⟨(R u64 Z2855 64),Z7212,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z531,Z4676,Z7821,Z531⟩,⟨Z1444,(R Z5524 u103 103),Z1444,Z1444⟩,⟨(R (R Z2293 u100 100) u124 124),Z6694,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7367 u35 35),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5058 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5730 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2506 113),Z6844,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z7470 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R Z7638 u88 88),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5176 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2001,Z6170,Z2001,Z2001⟩,⟨Z2760,(R Z7095 u88 88),Z2760,Z2760⟩⟩,⟨⟨(R Z325 u8 8),Z4248,(R Z7738 u35 35),(R Z325 u8 8)⟩,⟨Z1348,(R Z5361 u20 20),Z1348,Z1348⟩,⟨(R Z2211 u35 35),(R (R Z6458 u35 35) u88 88),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u49 Z2895 49),Z7250,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,(R (R Z4917 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5596,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6760,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7404 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z787,(R (R (R Z5077 u14 14) u20 20) u78 78),Z787,Z787⟩,⟨Z1727,(R Z5794 u103 103),Z1727,Z1727⟩,⟨(R u49 Z2523 49),Z6874,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7501 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R (R Z7658 u35 35) u88 88),(R u65 Z115 65)⟩,⟨Z1146,Z5218,Z1146,Z1146⟩,⟨(R Z2056 u8 8),Z6238,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2781,(R Z7139 u35 35),Z2781,Z2781⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4364,(R Z7769 u35 35),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1383,(R (R Z5393 u20 20) u103 103),Z1383,Z1383⟩,⟨Z2236,Z6550,Z2236,Z2236⟩,⟨(R Z2993 u124 124),Z7280,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z572,Z4961,Z572,Z572⟩,⟨(R u29 Z1509 29),Z5648,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),(R (R Z6784 u35 35) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R (R Z7429 u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z920,(R (R Z5096 u14 14) u78 78),Z920,Z920⟩,⟨(R Z1817 u103 103),Z5958,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6951,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3637,Z7528,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R (R Z7569 u35 35) u88 88),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5133 u14 14) u78 78),Z979,Z979⟩,⟨Z1937,(R Z6042 u80 80),Z1937,Z1937⟩,⟨Z2628,(R Z7003 u35 35),Z2628,Z2628⟩⟩,⟨⟨Z175,(R (R Z4143 u14 14) u78 78),Z7691,Z175⟩,⟨Z1216,Z5281,Z1216,Z1216⟩,⟨Z2157,(R Z6330 u80 80),Z2157,Z2157⟩,⟨Z2843,(R Z7191 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z505,(R Z4584 u100 100),Z7798,Z505⟩,⟨Z1416,Z5476,Z1416,Z1416⟩,⟨(R u60 Z2258 60),Z6634,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7336 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z605,Z5008,Z605,Z605⟩,⟨(R u93 Z1591 93),(R Z5710 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u128 128),(R Z6824 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3464,(R (R Z7455 u35 35) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z7606,Z35⟩,⟨(R Z1037 u88 88),(R (R (R Z5153 u14 14) u78 78) u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1967,(R Z6110 u80 80),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4170 u14 14) u78 78),Z7715,(R u72 Z276 72)⟩,⟨Z1321,(R Z5331 u20 20),Z1321,Z1321⟩,⟨Z2180,(R Z6402 u88 88),Z2180,Z2180⟩,⟨Z2859,(R Z7227 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z537,(R (R (R Z4905 u14 14) u20 20) u78 78),Z7830,Z537⟩,⟨Z1451,Z5535,Z1451,Z1451⟩,⟨(R u45 Z2307 45),Z6735,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3169 64),Z7372,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z746,(R (R (R Z5063 u14 14) u78 78) u100 100),Z746,Z746⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5736,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6851 u35 35),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,(R Z7475 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7645 u88 88),(R u65 Z68 65)⟩,⟨Z1111,(R (R Z5183 u14 14) u78 78),Z1111,Z1111⟩,⟨Z2032,(R Z6186 u88 88),Z2032,Z2032⟩,⟨Z2768,(R (R Z7109 u35 35) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z332 72),(R Z4268 u20 20),Z7743,(R u72 Z332 72)⟩,⟨Z1354,(R Z5367 u20 20),Z1354,Z1354⟩,⟨Z2217,(R Z6474 u88 88),Z2217,Z2217⟩,⟨(R u113 Z2934 113),(R Z7258 u35 35),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,Z4932,Z560,Z560⟩,⟨(R u93 Z1489 93),Z5602,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z6767 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z7411 u80 80) u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5082 u14 14) u20 20) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5830 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6891,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,(R Z7505 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R Z7663 u88 88),(R u65 Z125 65)⟩,⟨Z1155,Z5233,Z1155,Z1155⟩,⟨(R u72 Z2076 72),(R Z6258 u35 35),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2785,Z7146,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),(R Z4516 u100 100),(R Z7773 u35 35),(R u65 Z441 65)⟩,⟨Z1392,(R Z5413 u20 20),Z1392,Z1392⟩,⟨Z2240,(R Z6570 u35 35),Z2240,Z2240⟩,⟨Z2997,(R (R Z7295 u80 80) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z577,Z4968,Z577,Z577⟩,⟨(R u93 Z1531 93),Z5656,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R Z6788 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R Z7434 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z925,(R (R Z5104 u14 14) u78 78),Z925,Z925⟩,⟨Z1832,Z5974,Z1832,Z1832⟩,⟨(R u49 Z2576 49),Z6968,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3653,(R Z7534 u35 35),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R Z7576 u88 88),(R u65 Z22 65)⟩,⟨Z988,(R (R Z5139 u14 14) u78 78),Z988,Z988⟩,⟨Z1946,Z6058,Z1946,Z1946⟩,⟨Z2667,Z7017,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z184 72),(R (R (R Z4150 u14 14) u78 78) u100 100),(R Z7697 u35 35),(R u72 Z184 72)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5298,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2164,Z6350,Z2164,Z2164⟩,⟨Z2847,(R Z7195 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z509,(R Z4628 u103 103),Z7808,Z509⟩,⟨(R u60 Z1423 60),Z5501,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2262 60),Z6658,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7353 u35 35),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z5029 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5717 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6830 u35 35),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3488,(R (R Z7459 u35 35) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7618,(R u1 Z39 1)⟩,⟨Z1042,(R (R Z5160 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨Z2748,(R Z7078 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4175 u14 14) u78 78),Z7723,(R u72 Z289 72)⟩,⟨Z1327,(R Z5341 u20 20),Z1327,Z1327⟩,⟨Z2184,Z6422,Z2184,Z2184⟩,⟨Z2872,(R Z7235 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z543,(R (R Z4909 u14 14) u78 78),Z7843,Z543⟩,⟨(R Z1462 u124 124),Z5540,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),Z6745,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7383,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z767,(R (R Z5067 u14 14) u78 78),Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5743,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,(R Z7481 u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z87,Z3877,(R Z7649 u88 88),Z87⟩,⟨Z1138,(R Z5194 u20 20),Z1138,Z1138⟩,⟨Z2038,Z6194,Z2038,Z2038⟩,⟨Z2772,(R Z7113 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z383 72),(R Z4296 u20 20),Z7749,(R u72 Z383 72)⟩,⟨Z1358,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1358,Z1358⟩,⟨Z2222,(R Z6498 u35 35),Z2222,Z2222⟩,⟨(R u60 Z2959 60),(R Z7263 u35 35),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z564,(R Z4941 u20 20),Z564,Z564⟩,⟨(R u93 Z1494 93),(R Z5610 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6771,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7420 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1761 u100 100),Z5843,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2532 49),(R Z6932 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3594,(R Z7509 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4122 u14 14) u78 78),(R Z7668 u88 88),(R u65 Z129 65)⟩,⟨Z1167,Z5249,Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R Z6294 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2809 u63 63),Z7158,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z459,Z4536,(R Z7778 u35 35),Z459⟩,⟨Z1396,Z5434,Z1396,Z1396⟩,⟨Z2244,(R Z6586 u35 35),Z2244,Z2244⟩,⟨(R u127 Z3037 127),(R Z7300 u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z581,Z4979,Z581,Z581⟩,⟨Z1553,(R Z5666 u100 100),Z1553,Z1553⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6797 u35 35),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3378,(R Z7438 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z930,(R (R Z5111 u14 14) u78 78),Z930,Z930⟩,⟨Z1836,Z5990,Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R Z6974 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,Z7540,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7590,(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5143 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1956,Z6074,Z1956,Z1956⟩,⟨(R (R Z2679 u100 100) u124 124),Z7029,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4156 u14 14) u78 78),(R Z7701 u35 35),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R Z5316 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6366 u35 35),Z2171,Z2171⟩,⟨(R u64 Z2851 64),(R Z7200 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z518,Z4652,Z7813,Z518⟩,⟨(R u60 Z1432 60),Z5516,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2281,Z6681,Z2281,Z2281⟩,⟨(R u60 Z3067 60),Z7359,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z617 u80 80),Z5042,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u64 Z1625 64),Z5723,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2493 49),Z6840,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,(R Z7465 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R (R Z7634 u35 35) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨Z2755,Z7087,Z2755,Z2755⟩⟩,⟨⟨Z314,(R (R Z4184 u14 14) u78 78),(R Z7734 u35 35),Z314⟩,⟨Z1342,(R Z5352 u20 20),Z1342,Z1342⟩,⟨Z2188,Z6438,Z2188,Z2188⟩,⟨(R Z2889 u88 88),Z7243,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z547,(R (R (R Z4913 u14 14) u78 78) u103 103),Z547,Z547⟩,⟨(R u29 Z1471 29),Z5579,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R Z6755 u35 35),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3255 127),Z7390,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5073 u14 14) u20 20) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5763 u100 100) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6863,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,(R Z7492 u35 35),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4051 u14 14) u78 78),(R (R Z7654 u35 35) u88 88),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z5204 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,Z6210,Z2047,Z2047⟩,⟨Z2776,(R Z7128 u35 35),Z2776,Z2776⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4328,Z7756,(R (R u72 Z401 72) u80 80)⟩,⟨Z1369,(R (R Z5378 u20 20) u100 100),Z1369,Z1369⟩,⟨Z2229,(R Z6534 u35 35),Z2229,Z2229⟩,⟨Z2979,Z7272,Z2979,Z2979⟩⟩,⟨⟨Z568,(R Z4956 u100 100),Z568,Z568⟩,⟨(R u29 Z1501 29),Z5633,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z6776,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R (R (R Z7425 u35 35) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5092 u14 14) u78 78) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5864,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),(R Z6944 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,Z7517,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z4128 u14 14) u20 20) u78 78),(R Z7674 u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),Z5262,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6307 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R Z7173 u80 80),Z2820,Z2820⟩⟩,⟨⟨Z483,Z4547,(R Z7784 u35 35),Z483⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨(R u60 Z2248 60),(R Z6594 u35 35),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 Z3044 127),(R Z7305 u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z585,Z4991,Z585,Z585⟩,⟨(R u29 Z1564 29),(R Z5685 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2445 64),(R Z6806 u88 88),(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3413,(R Z7445 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z934,(R (R Z5118 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1840 u35 35),Z6006,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2605 113),(R Z6979 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,Z7544,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z7558,(R u1 Z4 1)⟩,⟨Z968,(R (R Z5125 u14 14) u78 78),Z968,Z968⟩,⟨(R Z1920 u103 103),Z6030,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z6994,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4138 u14 14) u78 78),(R Z7683 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨Z1203,(R Z5271 u100 100),Z1203,Z1203⟩,⟨Z2151,(R Z6318 u80 80),Z2151,Z2151⟩,⟨Z2840,Z7183,Z2840,Z2840⟩⟩,⟨⟨Z499,(R Z4572 u100 100),(R Z7791 u35 35),Z499⟩,⟨Z1412,(R Z5464 u100 100),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6618,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),(R Z7333 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z599,Z5005,Z599,Z599⟩,⟨(R u93 Z1582 93),Z5703,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2457,(R Z6821 u88 88),Z2457,Z2457⟩,⟨Z3460,(R Z7451 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7600 u35 35),(R u65 Z31 65)⟩,⟨Z1031,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1031,Z1031⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z7064,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,(R (R Z4163 u14 14) u78 78),Z7708,Z247⟩,⟨(R u93 Z1299 93),(R Z5325 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,⟨Z2856,(R Z7215 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z533,Z4704,Z7823,Z533⟩,⟨Z1445,Z5527,Z1445,Z1445⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6719 u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u60 Z3072 60),(R Z7368 u35 35),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5059 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5732,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6848 u35 35),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R Z7471 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7639 u88 88),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z5178 u14 14) u78 78),Z1096,Z1096⟩,⟨(R Z2003 u35 35),(R Z6174 u80 80),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2762,Z7100,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z328 72),(R Z4254 u20 20),(R Z7739 u35 35),(R u72 Z328 72)⟩,⟨Z1349,(R Z5364 u20 20),Z1349,Z1349⟩,⟨Z2212,(R Z6462 u88 88),Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z7252,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,(R (R Z4919 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1485 93),Z5599,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6761,Z2329,Z2329⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7406 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z796,(R (R (R (R Z5078 u14 14) u20 20) u78 78) u100 100),Z796,Z796⟩,⟨Z1735,Z5798,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6875,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R Z7502 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R Z7660 u88 88),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5220,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2070,Z6242,Z2070,Z2070⟩,⟨Z2782,(R Z7140 u35 35),Z2782,Z2782⟩⟩,⟨⟨Z406,(R Z4382 u100 100),(R Z7770 u35 35),Z406⟩,⟨Z1389,(R Z5404 u20 20),Z1389,Z1389⟩,⟨Z2237,Z6554,Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z7284,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z573,Z4962,Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z5653 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R Z6785 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,(R (R Z7430 u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z921,(R (R Z5097 u14 14) u78 78),Z921,Z921⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨(R u113 Z2557 113),Z6952,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,(R Z7531 u35 35),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7570 u88 88),(R u65 Z19 65)⟩,⟨Z980,(R (R Z5134 u14 14) u78 78),Z980,Z980⟩,⟨Z1940,Z6046,Z1940,Z1940⟩,⟨(R u60 Z2645 60),(R Z7004 u35 35),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4146 u14 14) u78 78),Z7692,(R u72 Z178 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5283,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2158,(R Z6334 u80 80),Z2158,Z2158⟩,⟨Z2844,(R Z7192 u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z506 u78 78),(R Z4592 u103 103),Z7803,(R Z506 u78 78)⟩,⟨(R u60 Z1417 60),Z5479,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z6638,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3060 60),(R Z7337 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z606,Z5010,Z606,Z606⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5711 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2483 u80 80),(R Z6825 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3467,(R (R Z7456 u35 35) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7607,(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z5155 u14 14) u78 78) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R Z2731 u125 125),(R (R Z7073 u35 35) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4171 u14 14) u78 78),Z7716,(R u72 Z277 72)⟩,⟨Z1322,(R (R Z5332 u20 20) u103 103),Z1322,Z1322⟩,⟨Z2181,Z6410,Z2181,Z2181⟩,⟨(R u64 Z2860 64),(R Z7230 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z539,(R (R Z4906 u14 14) u78 78),Z7833,Z539⟩,⟨Z1453,Z5536,Z1453,Z1453⟩,⟨(R u45 Z2312 45),(R Z6736 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z7374,Z3183,Z3183⟩⟩,⟨⟨Z747,(R (R Z5064 u14 14) u78 78),Z747,Z747⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R Z6852 u35 35),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,(R Z7476 u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R Z7646 u88 88),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5185 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2033,Z6189,Z2033,Z2033⟩,⟨Z2769,(R Z7110 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z334 72),(R Z4278 u20 20),Z7744,(R u72 Z334 72)⟩,⟨Z1355,(R Z5368 u20 20),Z1355,Z1355⟩,⟨Z2218,(R Z6478 u88 88),Z2218,Z2218⟩,⟨(R Z2942 u125 125),(R Z7259 u35 35),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z561,(R Z4938 u20 20),Z561,Z561⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6768,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3279 64),(R Z7416 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5083 u14 14) u20 20) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1758,(R Z5833 u103 103),Z1758,Z1758⟩,⟨(R u49 Z2529 49),Z6894,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3579,(R Z7506 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R Z7664 u88 88),(R u65 Z126 65)⟩,⟨Z1158,Z5236,Z1158,Z1158⟩,⟨(R (R Z2077 u100 100) u103 103),Z6262,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2786,Z7152,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z4520,(R Z7774 u35 35),(R u65 Z446 65)⟩,⟨Z1393,Z5422,Z1393,Z1393⟩,⟨Z2241,(R Z6574 u35 35),Z2241,Z2241⟩,⟨(R Z2998 u124 124),(R Z7296 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z578,Z4972,Z578,Z578⟩,⟨(R u93 Z1533 93),Z5657,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z6790 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R (R Z7435 u35 35) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z926,(R (R (R Z5105 u14 14) u78 78) u100 100),Z926,Z926⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R Z6971 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3656,(R Z7536 u35 35),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7579 u35 35),(R u65 Z23 65)⟩,⟨Z1017,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1017,Z1017⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R (R Z2675 u100 100) u124 124),Z7022,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z4151 u14 14) u78 78) u100 100),(R Z7698 u35 35),(R Z191 u100 100)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5303,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2165,(R Z6354 u88 88),Z2165,Z2165⟩,⟨(R u64 Z2848 64),(R Z7196 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4636 u103 103),Z7809,(R Z510 u78 78)⟩,⟨Z1425,Z5504,Z1425,Z1425⟩,⟨Z2269,Z6662,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7354,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z5034 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1606,Z5718,Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u128 128),Z6832,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3489,(R Z7461 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,Z7624,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1973,(R Z6134 u35 35),Z1973,Z1973⟩,⟨Z2749,(R Z7080 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z292,(R (R Z4176 u14 14) u78 78),Z7725,Z292⟩,⟨Z1329,(R (R Z5342 u20 20) u100 100),Z1329,Z1329⟩,⟨Z2185,Z6426,Z2185,Z2185⟩,⟨Z2878,(R Z7239 u35 35),Z2878,Z2878⟩⟩,⟨⟨Z544,(R (R Z4910 u14 14) u78 78),Z7844,Z544⟩,⟨(R Z1463 u124 124),(R Z5564 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2317 109),Z6748,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7384,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5068 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6857,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,(R Z7484 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7650 u88 88),Z88⟩,⟨Z1139,(R Z5196 u20 20),Z1139,Z1139⟩,⟨Z2041,(R Z6198 u35 35),Z2041,Z2041⟩,⟨Z2773,(R Z7115 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z386 72),(R Z4298 u20 20),Z7750,(R u72 Z386 72)⟩,⟨Z1359,(R (R Z5375 u20 20) u100 100),Z1359,Z1359⟩,⟨Z2223,Z6502,Z2223,Z2223⟩,⟨(R u60 Z2962 60),Z7266,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z565,(R (R Z4942 u20 20) u100 100),Z565,Z565⟩,⟨(R u93 Z1496 93),(R Z5615 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7421 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u100 100),Z5848,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2549 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,(R Z7510 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4123 u14 14) u78 78),(R Z7669 u88 88),(R u65 Z130 65)⟩,⟨Z1172,Z5253,Z1172,Z1172⟩,⟨(R u109 Z2115 109),(R Z6298 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2810,Z7159,Z2810,Z2810⟩⟩,⟨⟨Z474,Z4538,(R Z7779 u35 35),Z474⟩,⟨Z1400,Z5436,Z1400,Z1400⟩,⟨(R u60 Z2245 60),(R Z6589 u35 35),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3038 127),(R Z7301 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z582,Z4980,Z582,Z582⟩,⟨(R u29 Z1554 29),Z5674,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6798,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,(R Z7439 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z931,(R (R Z5113 u14 14) u78 78),Z931,Z931⟩,⟨Z1837,(R Z5994 u35 35),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6975 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3680,Z7541,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,Z7592,(R u65 Z27 65)⟩,⟨Z1024,(R (R Z5144 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1957,Z6078,Z1957,Z1957⟩,⟨(R (R Z2680 u100 100) u124 124),Z7050,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7702 u35 35),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,Z6370,Z2173,Z2173⟩,⟨Z2852,(R Z7203 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z519,Z4656,Z7818,Z519⟩,⟨Z1440,Z5517,Z1440,Z1440⟩,⟨(R (R Z2289 u100 100) u124 124),Z6682,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u60 Z3068 60),(R Z7362 u35 35),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z618,Z5049,Z618,Z618⟩,⟨(R u64 Z1626 64),(R Z5725 u103 103),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2495 49),Z6841,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,(R Z7466 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R Z7635 u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,Z6150,Z1987,Z1987⟩,⟨Z2756,Z7088,Z2756,Z2756⟩⟩,⟨⟨Z320,Z4220,(R Z7735 u35 35),Z320⟩,⟨Z1344,(R (R Z5353 u20 20) u100 100),Z1344,Z1344⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R (R Z2890 u88 88) u128 128),Z7244,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z550,(R (R Z4914 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1476 29),Z5582,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z6757,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7395,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z776,(R (R (R Z5074 u14 14) u20 20) u78 78),Z776,Z776⟩,⟨Z1712,(R Z5769 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6864,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3550,Z7493,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4052 u14 14) u78 78),(R (R Z7655 u35 35) u88 88),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z5208,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2053 u8 8),Z6214,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2777,Z7130,Z2777,Z2777⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4334,Z7759,(R (R u72 Z402 72) u88 88)⟩,⟨Z1374,(R (R Z5380 u20 20) u100 100),Z1374,Z1374⟩,⟨Z2230,Z6538,Z2230,Z2230⟩,⟨Z2989,Z7273,Z2989,Z2989⟩⟩,⟨⟨Z569,Z4957,Z569,Z569⟩,⟨(R u29 Z1502 29),Z5636,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R (R Z6781 u80 80) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,(R (R Z7426 u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5093 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5907 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R Z6947 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,(R Z7522 u35 35),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4130 u14 14) u78 78),(R Z7676 u88 88),(R Z163 u8 8)⟩,⟨(R Z1196 u88 88),Z5263,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6310 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z2822 127),Z7177,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4548,(R Z7785 u35 35),(R Z484 u14 14)⟩,⟨Z1408,Z5455,Z1408,Z1408⟩,⟨Z2249,Z6602,Z2249,Z2249⟩,⟨(R Z3049 u124 124),(R Z7308 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z588,Z4997,Z588,Z588⟩,⟨(R u29 Z1565 29),Z5693,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 Z2451 64),(R Z6809 u35 35),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3417,(R Z7446 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1873 45),Z6010,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),Z6982,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3686,Z7547,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7559,(R u1 Z5 1)⟩,⟨Z969,(R (R Z5127 u14 14) u78 78),Z969,Z969⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R Z7001 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4139 u14 14) u78 78),(R Z7688 u35 35),(R u72 Z172 72)⟩,⟨Z1205,(R Z5273 u100 100),Z1205,Z1205⟩,⟨Z2152,(R Z6322 u80 80),Z2152,Z2152⟩,⟨Z2841,Z7185,Z2841,Z2841⟩⟩,⟨⟨Z500,(R Z4576 u100 100),(R Z7794 u35 35),Z500⟩,⟨Z1413,(R Z5469 u100 100),Z1413,Z1413⟩,⟨(R u60 Z2256 60),Z6622,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7334 u35 35) u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z600,Z5006,Z600,Z600⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5708 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2466,(R Z6822 u88 88),Z2466,Z2466⟩,⟨Z3462,(R (R Z7453 u35 35) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7602 u35 35),(R u65 Z32 65)⟩,⟨Z1035,(R (R (R Z5151 u14 14) u78 78) u100 100),Z1035,Z1035⟩,⟨Z1965,Z6102,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7068 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4166 u14 14) u78 78),Z7709,(R (R Z268 u8 8) u14 14)⟩,⟨Z1304,(R Z5329 u20 20),Z1304,Z1304⟩,⟨Z2178,Z6390,Z2178,Z2178⟩,⟨(R u64 Z2857 64),Z7222,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z534,Z4716,Z7824,Z534⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R u45 Z2298 45),Z6726,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7370,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,(R (R Z5060 u14 14) u78 78),Z724,Z724⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5733,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6849 u35 35),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7472 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R (R Z7643 u35 35) u88 88),(R u65 Z66 65)⟩,⟨Z1107,(R (R Z5179 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨Z2763,Z7102,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z329 72),(R Z4256 u20 20),Z7741,(R u72 Z329 72)⟩,⟨Z1351,(R (R Z5365 u20 20) u103 103),Z1351,Z1351⟩,⟨(R Z2213 u35 35),(R Z6466 u88 88),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u113 Z2927 113),Z7254,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4922,Z557,Z557⟩,⟨(R u93 Z1486 93),(R Z5600 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z6764 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7408 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1736,Z5800,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6876,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R (R Z7503 u35 35) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R Z7661 u88 88),(R u65 Z117 65)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨(R u72 Z2071 72),(R Z6246 u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2783,(R Z7142 u35 35),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z4408,(R Z7771 u35 35),(R u1 Z408 1)⟩,⟨Z1390,(R Z5408 u20 20),Z1390,Z1390⟩,⟨Z2238,Z6558,Z2238,Z2238⟩,⟨(R Z2995 u124 124),Z7285,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z574,Z4966,Z574,Z574⟩,⟨(R u93 Z1528 93),Z5654,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R Z6786 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,(R (R Z7431 u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z922,(R (R Z5098 u14 14) u78 78),Z922,Z922⟩,⟨Z1830,Z5966,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6956,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,(R Z7532 u35 35),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7571 u88 88),(R u65 Z20 65)⟩,⟨Z985,(R (R Z5136 u14 14) u78 78),Z985,Z985⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨(R Z2651 u20 20),(R Z7006 u35 35),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4147 u14 14) u78 78),Z7694,(R u72 Z179 72)⟩,⟨(R Z1223 u20 20),(R Z5288 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2159,(R Z6337 u80 80),Z2159,Z2159⟩,⟨(R u64 Z2845 64),(R (R Z7193 u35 35) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4608,Z7804,(R Z507 u78 78)⟩,⟨Z1419,Z5490,Z1419,Z1419⟩,⟨Z2260,Z6641,Z2260,Z2260⟩,⟨(R u60 Z3061 60),(R Z7344 u35 35),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z607,(R Z5014 u100 100),Z607,Z607⟩,⟨(R u93 Z1593 93),(R Z5713 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6826 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3469,(R (R Z7457 u35 35) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z7613,(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨Z2734,(R Z7075 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4172 u14 14) u78 78),Z7720,(R u72 Z285 72)⟩,⟨Z1323,(R Z5335 u20 20),Z1323,Z1323⟩,⟨Z2182,(R Z6414 u35 35),Z2182,Z2182⟩,⟨Z2867,(R Z7232 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z541,(R (R Z4907 u14 14) u78 78),Z7835,Z541⟩,⟨Z1456,Z5537,Z1456,Z1456⟩,⟨(R u109 Z2313 109),Z6741,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7377,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z748,(R (R (R Z5065 u14 14) u78 78) u103 103),Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6853 u35 35),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3539,(R Z7477 u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R Z7647 u88 88),(R u65 Z70 65)⟩,⟨Z1119,(R (R Z5188 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2035,Z6190,Z2035,Z2035⟩,⟨Z2770,(R Z7111 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z352 u103 103),(R Z4280 u20 20),Z7745,(R Z352 u103 103)⟩,⟨Z1356,(R Z5369 u20 20),Z1356,Z1356⟩,⟨Z2219,(R Z6482 u88 88),Z2219,Z2219⟩,⟨Z2946,(R Z7260 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z562,(R Z4939 u20 20),Z562,Z562⟩,⟨(R u93 Z1491 93),Z5604,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6769,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7418 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5084 u14 14) u20 20) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u100 100),Z5838,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2530 49),Z6895,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R Z7507 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R Z7665 u88 88),(R u65 Z127 65)⟩,⟨Z1160,Z5247,Z1160,Z1160⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨Z2787,Z7153,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R Z4524 u103 103),(R Z7776 u35 35),(R u65 Z447 65)⟩,⟨Z1394,(R Z5423 u103 103),Z1394,Z1394⟩,⟨Z2242,(R Z6578 u35 35),Z2242,Z2242⟩,⟨Z2999,(R Z7297 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4974,Z579,Z579⟩,⟨(R u93 Z1535 93),Z5658,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6791 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3372,(R Z7436 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z927,(R (R Z5106 u14 14) u78 78),Z927,Z927⟩,⟨Z1834,(R Z5982 u88 88),Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R Z6972 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,(R Z7537 u35 35),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z7580,(R u65 Z24 65)⟩,⟨Z1018,(R (R Z5141 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1951,(R Z6066 u35 35),Z1951,Z1951⟩,⟨(R Z2677 u100 100),Z7024,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4152 u14 14) u78 78) u100 100),(R Z7699 u35 35),(R u1 Z195 1)⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨Z2166,Z6358,Z2166,Z2166⟩,⟨(R u64 Z2849 64),(R Z7197 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4643 u103 103),Z7810,(R Z511 u78 78)⟩,⟨(R u60 Z1426 60),Z5510,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2272,Z6674,Z2272,Z2272⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7356,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z614 u80 80),Z5036,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1623,Z5719,Z1623,Z1623⟩,⟨(R u49 Z2490 49),Z6834,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R Z7462 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,Z7625,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨Z2750,Z7082,Z2750,Z2750⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4182 u14 14) u78 78),Z7730,(R Z298 u78 78)⟩,⟨Z1330,(R Z5345 u20 20),Z1330,Z1330⟩,⟨Z2186,Z6430,Z2186,Z2186⟩,⟨(R Z2887 u128 128),Z7241,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z545,(R (R (R Z4911 u14 14) u78 78) u100 100),Z7846,Z545⟩,⟨(R Z1464 u124 124),Z5568,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2318 109),(R Z6749 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3209 u125 125),Z7385,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5069 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,(R Z7486 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3902 u14 14) u78 78),(R (R Z7652 u35 35) u88 88),(R u1 Z89 1)⟩,⟨Z1140,(R Z5197 u20 20),Z1140,Z1140⟩,⟨Z2042,Z6202,Z2042,Z2042⟩,⟨Z2774,(R Z7116 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z392 72),(R Z4306 u20 20),Z7751,(R u72 Z392 72)⟩,⟨Z1360,(R (R Z5376 u20 20) u100 100),Z1360,Z1360⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,⟨Z2965,Z7267,Z2965,Z2965⟩⟩,⟨⟨Z566,(R Z4947 u20 20),Z566,Z566⟩,⟨(R (R u93 Z1499 93) u125 125),Z5623,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2358 109),Z6773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R Z7423 u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z883,(R (R Z5090 u14 14) u78 78),Z883,Z883⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R (R Z6937 u35 35) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,(R Z7513 u35 35),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4124 u14 14) u78 78),(R Z7670 u88 88),Z139⟩,⟨Z1190,Z5259,Z1190,Z1190⟩,⟨(R u109 Z2116 109),(R (R Z6302 u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2815 127),Z7165,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z475,Z4539,(R Z7782 u35 35),Z475⟩,⟨Z1402,Z5438,Z1402,Z1402⟩,⟨Z2246,(R Z6590 u35 35),Z2246,Z2246⟩,⟨(R u127 Z3042 127),(R Z7302 u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z583,Z4984,Z583,Z583⟩,⟨(R u29 Z1555 29),Z5675,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6801,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3385,(R Z7442 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z932,(R (R Z5116 u14 14) u78 78),Z932,Z932⟩,⟨Z1838,Z5998,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R Z6976 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3682,Z7542,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7597 u35 35),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z5146 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1960,Z6082,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7055,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7703 u35 35),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R Z5318 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,Z6374,Z2174,Z2174⟩,⟨Z2853,Z7207,Z2853,Z2853⟩⟩,⟨⟨Z522,Z4667,Z7819,Z522⟩,⟨Z1441,Z5519,Z1441,Z1441⟩,⟨(R Z2291 u124 124),Z6683,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7364 u35 35),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5052,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1627,(R Z5727 u103 103),Z1627,Z1627⟩,⟨(R u49 Z2497 49),Z6842,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z7468 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7636 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u35 35),Z6154,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2757,Z7091,Z2757,Z2757⟩⟩,⟨⟨(R Z321 u8 8),(R Z4224 u103 103),(R Z7736 u35 35),(R Z321 u8 8)⟩,⟨Z1346,(R Z5358 u20 20),Z1346,Z1346⟩,⟨Z2199,(R Z6450 u88 88),Z2199,Z2199⟩,⟨(R (R Z2891 u88 88) u128 128),Z7245,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z551,(R (R Z4915 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1477 29),Z5587,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7399 u80 80) u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z783,(R (R (R Z5075 u14 14) u20 20) u78 78),Z783,Z783⟩,⟨Z1723,(R Z5772 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6869,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z7496,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R (R Z7656 u35 35) u88 88),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z5211,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2054 u8 8),Z6218,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2778,Z7131,Z2778,Z2778⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4336,Z7760,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1377,(R Z5388 u20 20),Z1377,Z1377⟩,⟨Z2232,Z6542,Z2232,Z2232⟩,⟨Z2990,Z7278,Z2990,Z2990⟩⟩,⟨⟨Z570,Z4959,Z570,Z570⟩,⟨(R u29 Z1505 29),Z5638,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u78 78),(R Z6782 u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3335,(R (R Z7427 u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5915,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6948,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,Z7523,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4132 u14 14) u78 78),(R Z7678 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),Z5264,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,(R Z6311 u80 80),Z2133,Z2133⟩,⟨(R u127 Z2828 127),(R Z7179 u35 35),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z488,(R Z4556 u100 100),(R Z7787 u35 35),Z488⟩,⟨Z1409,(R Z5456 u103 103),Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z6606,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7312,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z593,Z4998,Z593,Z593⟩,⟨(R u29 Z1567 29),Z5694,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2453,Z6813,Z2453,Z2453⟩,⟨Z3422,(R Z7447 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5120 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1905 109),Z6014,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z6984,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3688,Z7549,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7568 u88 88),(R u1 Z12 1)⟩,⟨Z970,(R (R (R Z5128 u14 14) u78 78) u100 100),Z970,Z970⟩,⟨Z1936,Z6038,Z1936,Z1936⟩,⟨Z2626,(R Z7002 u35 35),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4142 u14 14) u78 78),Z7689,(R u72 Z173 72)⟩,⟨Z1210,Z5279,Z1210,Z1210⟩,⟨Z2156,(R Z6326 u80 80),Z2156,Z2156⟩,⟨(R u64 Z2842 64),(R (R Z7190 u80 80) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z501,(R Z4583 u100 100),Z7797,Z501⟩,⟨Z1414,Z5474,Z1414,Z1414⟩,⟨Z2257,Z6630,Z2257,Z2257⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7335 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z601,Z5007,Z601,Z601⟩,⟨(R u93 Z1590 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,(R Z6823 u88 88),Z2472,Z2472⟩,⟨Z3463,(R (R Z7454 u35 35) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7603 u35 35),(R u65 Z34 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z5152 u14 14) u78 78) u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1966,Z6106,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7069 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4167 u14 14) u78 78),Z7712,(R Z270 u8 8)⟩,⟨Z1307,(R (R Z5330 u20 20) u100 100),Z1307,Z1307⟩,⟨Z2179,Z6394,Z2179,Z2179⟩,⟨(R u64 Z2858 64),Z7224,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z536,(R (R Z4904 u14 14) u78 78),Z7825,Z536⟩,⟨Z1450,Z5533,Z1450,Z1450⟩,⟨(R u45 Z2306 45),Z6734,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩,⟨⟨Z729,(R (R Z5062 u14 14) u78 78),Z729,Z729⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5734,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6850 u35 35),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7474 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7644 u88 88),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5181 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2031,Z6182,Z2031,Z2031⟩,⟨Z2764,(R Z7108 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z331 72),(R Z4258 u20 20),Z7742,(R u72 Z331 72)⟩,⟨Z1353,(R Z5366 u20 20),Z1353,Z1353⟩,⟨(R Z2214 u35 35),(R Z6470 u88 88),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u113 Z2933 113),(R Z7257 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z4926,Z559,Z559⟩,⟨(R u93 Z1487 93),Z5601,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6765,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7409 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z5081 u14 14) u20 20) u78 78),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1737,(R Z5821 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z6889 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3577,(R Z7504 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4092 u103 103),(R Z7662 u88 88),(R u65 Z118 65)⟩,⟨Z1154,Z5231,Z1154,Z1154⟩,⟨(R u72 Z2072 72),Z6254,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2784,(R Z7143 u35 35),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),(R Z4484 u103 103),(R Z7772 u35 35),(R u65 Z434 65)⟩,⟨Z1391,(R Z5410 u20 20),Z1391,Z1391⟩,⟨Z2239,Z6562,Z2239,Z2239⟩,⟨(R Z2996 u124 124),(R Z7293 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z576,Z4967,Z576,Z576⟩,⟨(R u93 Z1530 93),(R Z5655 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R Z6787 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3355,(R (R Z7432 u80 80) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z923,(R (R Z5100 u14 14) u78 78),Z923,Z923⟩,⟨Z1831,(R Z5970 u80 80),Z1831,Z1831⟩,⟨Z2575,(R Z6959 u88 88),Z2575,Z2575⟩,⟨Z3652,(R Z7533 u35 35),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7575 u88 88),(R u65 Z21 65)⟩,⟨Z986,(R (R (R Z5138 u14 14) u78 78) u100 100),Z986,Z986⟩,⟨Z1945,(R Z6054 u88 88),Z1945,Z1945⟩,⟨Z2661,(R Z7007 u35 35),Z2661,Z2661⟩⟩,⟨⟨Z181,(R (R Z4148 u14 14) u78 78),Z7695,Z181⟩,⟨(R (R Z1224 u8 8) u20 20),Z5294,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2162,(R Z6342 u80 80),Z2162,Z2162⟩,⟨Z2846,(R Z7194 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z508 u78 78),Z4616,Z7805,(R Z508 u78 78)⟩,⟨(R u60 Z1420 60),Z5494,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2261 60),Z6654,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3062 60),Z7347,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z611,(R Z5016 u100 100),Z611,Z611⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5715 u100 100),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6827 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3471,(R (R Z7458 u35 35) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,Z7614,(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1971,(R Z6122 u88 88),Z1971,Z1971⟩,⟨Z2738,(R Z7077 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4174 u14 14) u78 78),Z7721,(R u72 Z286 72)⟩,⟨Z1325,(R Z5336 u20 20),Z1325,Z1325⟩,⟨Z2183,Z6418,Z2183,Z2183⟩,⟨Z2869,(R Z7233 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z542,(R (R Z4908 u14 14) u78 78),Z7840,Z542⟩,⟨(R Z1461 u124 124),Z5538,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2314 109),Z6743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7378,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z750,(R (R Z5066 u14 14) u78 78),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5741,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6854 u35 35),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z7480 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R Z7648 u88 88),(R u65 Z71 65)⟩,⟨Z1128,(R Z5193 u20 20),Z1128,Z1128⟩,⟨Z2036,Z6191,Z2036,Z2036⟩,⟨Z2771,(R Z7112 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z380 72),(R Z4294 u20 20),Z7748,(R u72 Z380 72)⟩,⟨Z1357,(R Z5371 u20 20),Z1357,Z1357⟩,⟨Z2220,Z6494,Z2220,Z2220⟩,⟨(R u60 Z2958 60),(R Z7262 u35 35),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z563,(R Z4940 u20 20),Z563,Z563⟩,⟨(R u93 Z1493 93),Z5606,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6770 u35 35),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7419 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5086 u14 14) u20 20) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u100 100),Z5839,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2531 49),Z6898,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,(R Z7508 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R Z7667 u88 88),(R u65 Z128 65)⟩,⟨Z1165,(R Z5248 u100 100),Z1165,Z1165⟩,⟨(R u45 Z2084 45),Z6274,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,Z7154,Z2797,Z2797⟩⟩,⟨⟨Z455,Z4534,(R Z7777 u35 35),Z455⟩,⟨Z1395,Z5426,Z1395,Z1395⟩,⟨Z2243,(R Z6582 u35 35),Z2243,Z2243⟩,⟨(R u60 Z3009 60),(R (R Z7298 u35 35) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z580,Z4977,Z580,Z580⟩,⟨(R Z1552 u78 78),Z5659,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2412 109),(R Z6794 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,(R Z7437 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z928,(R (R Z5110 u14 14) u78 78),Z928,Z928⟩,⟨Z1835,Z5986,Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R (R Z6973 u35 35) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3674,Z7539,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7588 u35 35),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z5142 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R (R Z2678 u100 100) u124 124),Z7028,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4155 u14 14) u78 78),(R Z7700 u35 35),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z5313 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,⟨Z2850,(R Z7199 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z512,(R Z4644 u103 103),Z7812,Z512⟩,⟨(R u60 Z1429 60),Z5514,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,Z6678,Z2275,Z2275⟩,⟨(R u60 Z3066 60),Z7357,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z616 u80 80),Z5037,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u64 Z1624 64),Z5721,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2491 49),(R Z6839 u35 35),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3493,(R Z7463 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z7633 u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6142,Z1975,Z1975⟩,⟨Z2754,(R Z7083 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z300,(R (R Z4183 u14 14) u78 78),(R Z7733 u35 35),Z300⟩,⟨Z1335,(R Z5350 u20 20),Z1335,Z1335⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨(R (R Z2888 u88 88) u128 128),Z7242,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4912 u14 14) u78 78),Z546,Z546⟩,⟨(R Z1465 u124 124),Z5572,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2319 109),Z6753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u127 Z3254 127),Z7389,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5071 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5754 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6859,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,(R Z7489 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4050 u14 14) u78 78),(R (R Z7653 u35 35) u88 88),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z5198 u20 20) u100 100),Z1141,Z1141⟩,⟨Z2044,Z6206,Z2044,Z2044⟩,⟨Z2775,Z7122,Z2775,Z2775⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4314,Z7754,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1368,(R (R Z5377 u20 20) u100 100),Z1368,Z1368⟩,⟨Z2225,Z6518,Z2225,Z2225⟩,⟨Z2978,Z7269,Z2978,Z2978⟩⟩,⟨⟨Z567,Z4955,Z567,Z567⟩,⟨Z1500,(R Z5630 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6774,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R (R Z7424 u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z5091 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1811,Z5858,Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R Z6941 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,Z7514,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4126 u14 14) u20 20) u78 78),(R Z7673 u88 88),Z141⟩,⟨Z1193,(R Z5260 u103 103),Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z6306 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2818 127),Z7168,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z481 u14 14),Z4540,(R Z7783 u35 35),(R Z481 u14 14)⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,⟨Z2247,(R Z6591 u35 35),Z2247,Z2247⟩,⟨(R u127 Z3043 127),(R Z7304 u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z584,Z4986,Z584,Z584⟩,⟨(R u29 Z1556 29),(R Z5682 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6803,Z2435,Z2435⟩,⟨Z3412,(R (R Z7444 u35 35) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z933,(R (R (R Z5117 u14 14) u78 78) u100 100),Z933,Z933⟩,⟨(R Z1839 u35 35),Z6002,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2604 113),(R Z6978 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3683,Z7543,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7598 u35 35),(R u65 Z29 65)⟩,⟨Z1029,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1029,Z1029⟩,⟨Z1961,Z6086,Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z7061,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7706,(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),(R Z5320 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6378,Z2175,Z2175⟩,⟨(R u64 Z2854 64),Z7210,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z524,Z4668,Z7820,Z524⟩,⟨Z1442,Z5521,Z1442,Z1442⟩,⟨(R (R Z2292 u100 100) u124 124),Z6690,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7365 u35 35),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5057 u14 14) u20 20) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5728 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6843,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z7469 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7637 u88 88),(R u65 Z63 65)⟩,⟨Z1091,(R (R Z5174 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1999 u35 35),Z6162,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2758,Z7092,Z2758,Z2758⟩⟩,⟨⟨(R Z323 u8 8),Z4247,(R Z7737 u35 35),(R Z323 u8 8)⟩,⟨Z1347,(R Z5359 u20 20),Z1347,Z1347⟩,⟨(R Z2210 u35 35),(R Z6454 u88 88),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7248 u35 35),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z554,(R (R Z4916 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1483 29),Z5593,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z6759,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7403 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z784,(R (R (R Z5076 u14 14) u20 20) u78 78),Z784,Z784⟩,⟨Z1725,(R Z5774 u100 100),Z1725,Z1725⟩,⟨Z2522,Z6870,Z2522,Z2522⟩,⟨Z3566,Z7498,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R (R Z7657 u35 35) u88 88),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z5213,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2055 u8 8),(R Z6234 u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2780,(R Z7138 u35 35),Z2780,Z2780⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4356,Z7761,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1380,(R (R Z5390 u20 20) u103 103),Z1380,Z1380⟩,⟨Z2235,Z6546,Z2235,Z2235⟩,⟨Z2991,Z7279,Z2991,Z2991⟩⟩,⟨⟨Z571,Z4960,Z571,Z571⟩,⟨(R u29 Z1507 29),Z5645,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z6783 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R (R Z7428 u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z908,(R (R Z5095 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1815 u100 100),Z5954,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),(R Z6950 u35 35),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3635,Z7525,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4134 u14 14) u78 78),(R Z7679 u88 88),(R Z165 u20 20)⟩,⟨(R Z1198 u88 88),Z5266,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R (R Z6313 u35 35) u80 80),Z2136,Z2136⟩,⟨(R u127 Z2831 127),Z7181,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z489,(R (R Z4558 u100 100) u103 103),(R Z7788 u35 35),Z489⟩,⟨Z1410,Z5459,Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z6610,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3054 60),(R Z7320 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z594,Z5003,Z594,Z594⟩,⟨(R u93 Z1580 93),Z5698,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2454 64),(R Z6819 u88 88),(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3427,(R Z7448 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5122 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1906 109),Z6018,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z6987,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,Z7552,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32790 ok32790)

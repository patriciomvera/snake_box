import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s21634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001443) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 11141341222) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 8781695123058330501190) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091)) (node (node (lf 9740061028098481635332) (lf 7527172388865490616350) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 1130533262801600592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15101206729) (lf 16980549875)) (node (node (lf 10134659219) (lf 1144009971319963694) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 8781695088973470040072) (lf 135802505322663) (lf 135802505322663)) (lf 680011) (lf 3211529)) (node (node (lf 119309428007061) (lf 1130484879457419272) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523358271) (lf 108863999754296) (lf 8523358271) (lf 8523358271)) (lf 1925351) (lf 3408207))) (node (node (node (lf 1335435) (lf 94568200896536) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 16846323828) (lf 15637749927) (lf 15637749927)) (lf 128107132035209) (lf 130307900154029)) (node (node (lf 1138699) (lf 8264925063722461151272) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 1130537662861443182) (lf 12282405043) (lf 12282405043)) (lf 14832672917) (lf 140204310323415)) (node (node (lf 10537312389) (lf 112162266251316) (lf 10537312389) (lf 10537312389)) (node (lf 31339638497305) (lf 107761669537806) (lf 31339638497305) (lf 31339638497305)) (lf 9224371956932425629850) (lf 3359007)) (node (node (lf 990878240020267148) (lf 1130484879725854732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 118760544075846) (lf 680003) (lf 680003)) (lf 7315693605) (lf 3309923))) (node (node (node (lf 11074084997) (lf 86871887822876) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 1130512370469748792) (lf 7181033515) (lf 7181033515)) (lf 59928551661581) (lf 140203773485231)) (node (node (lf 11610988677) (lf 9371864816135868874792) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 118756383326216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804250415315) (lf 8389566573)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 127553281785876) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3457321)) (node (node (lf 1351843) (lf 1130517865209397262) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 135255500439656) (lf 5839069255) (lf 5839069255)) (lf 7449944167) (lf 3277175))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (node (lf 11611234445) (lf 1130533261996294212) (lf 11611234445) (lf 11611234445)) (lf 7449747527) (lf 893009)) (node (node (lf 11745353871) (lf 7896107278036934131756) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (lf 53332287234073) (lf 1040481)) (node (node (lf 48929945346069) (lf 138551887888456) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 108862657576996) (lf 4362575917) (lf 4362575917)) (lf 1013431976714764496) (lf 3473729)) (node (node (lf 1368103) (lf 1130537656821645332) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9076689904751377694788) (lf 44535120453641) (lf 44535120453641)) (lf 16577781959) (lf 918841537642201128)))) (node (node (node (node (lf 548875) (lf 15033172035) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 13154607172) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 8707908156658962727000) (lf 114912455614601) (lf 114912455614601)) (lf 9224444023324234301610)) (node (node (lf 9740205152083657170950) (lf 112160789856286) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040452263) (lf 1044953871208480856) (lf 16040452263) (lf 16040452263)) (lf 16309215443) (lf 139104664461493)) (node (node (lf 1220629) (lf 112161863598126) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 91268860657676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810635) (lf 3178765)) (node (node (lf 972878684850667656) (lf 1130494775062216712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 129754720993336) (lf 4228243487) (lf 4228243487)) (lf 1990891) (lf 3424599))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 16846340214) (lf 12416524453) (lf 12416524453)) (lf 8560226109437932765320) (lf 139104127393965)) (node (node (lf 11476787339) (lf 8264961092519480180776) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 78074452492296) (lf 16308953267) (lf 16308953267)) (lf 1098999269854691476) (lf 1144050111280365750)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 127552879132686) (lf 101717107974297) (lf 101717107974297)) (lf 6241755165) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 1130494775330652172) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 134153707094086) (lf 1728707) (lf 1728707)) (lf 15906709733) (lf 3309929))) (node (node (node (lf 13221601413) (lf 8264925057125391384604) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 1130533261190987832) (lf 11745452171) (lf 11745452171)) (lf 130305886871749) (lf 131407344877742)) (node (node (lf 13758734477) (lf 138549740404776) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447589) (lf 135249057988616) (lf 103916265447589) (lf 103916265447589)) (lf 135804250415255) (lf 1139548160517701820)) (node (node (lf 118209782161559) (lf 1144026463994478656) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 91269531746326) (lf 2056381) (lf 2056381)) (lf 778271) (lf 3359023)) (node (node (lf 29140078370853) (lf 1130537656418992142) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 135256305746036) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449927751) (lf 3219847))) (node (node (node (lf 10134560903) (lf 92369580261406) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 1130517868967493702) (lf 15906218149) (lf 15906218149)) (lf 12322920488879407054918) (lf 7852679251)) (node (node (lf 1171597) (lf 117659287601196) (lf 1171597) (lf 1171597)) (node (lf 65424633159703) (lf 8781532959386884407304) (lf 65424633159703) (lf 65424633159703)) (lf 15101272279) (lf 794689)) (node (node (lf 31337759285257) (lf 123158993305676) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 129753378816036) (lf 4094009373) (lf 4094009373)) (lf 123709958062288) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 1130494776001740822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 8707836088069808390212) (lf 48933703852101) (lf 48933703852101)) (lf 1908841) (lf 524323)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 13959913552) (lf 57728185999369) (lf 57728185999369)) (lf 119311039013061) (lf 68726792478765)) (node (node (lf 92919001325703) (lf 138549069316126) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 1130537661385048152) (lf 131403384938639) (lf 131403384938639)) (lf 16443400389) (lf 2023543)) (node (node (lf 10268876947) (lf 123156980039726) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 114358605185036) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 3195157)) (node (node (lf 1286299) (lf 1130517864806744072) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 108864805060676) (lf 17114325175) (lf 17114325175)) (lf 8929278100447367282850) (lf 3342681))) (node (node (node (lf 1409392645) (lf 109961363914776) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 1130517866820010022) (lf 128105521160357) (lf 128105521160357)) (lf 15772262603) (lf 1135037413930401964)) (node (node (lf 24740957888517) (lf 1144006672785080360) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987412517) (lf 6124994647185017716744) (lf 64324987412517) (lf 64324987412517)) (lf 1761367) (lf 9372058511608756486326)) (node (node (lf 47830836371475) (lf 7896107283534492270646) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717040857240) (lf 8560027918612425900046) (lf 101717040857240) (lf 101717040857240)) (lf 15101304989) (lf 3260709)) (node (node (lf 105014031999119) (lf 1130522263121756172) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 129756331606096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16443613413) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 891820488761327684) (lf 24741897609229) (lf 24741897609229)) (lf 114912724033677) (lf 7449976937)) (node (node (lf 25840603750411) (lf 95669054717996) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 8707601867903835865096) (lf 134702859460773) (lf 134702859460773)) (lf 9076798002144061571222) (lf 1148555360443678942)) (node (node (lf 7895918115861830975622) (lf 1135030259721961536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 118757322850326) (lf 2056383) (lf 2056383)) (lf 15101321375) (lf 3359031)) (node (node (lf 125905692598437) (lf 1130504671472320532) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 8560118002699601379364) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 6912794663) (lf 3473791))) (node (node (node (lf 11208351879) (lf 8264952079822667284510) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1130531063107223622) (lf 130303739076749) (lf 130303739076749)) (lf 6510223437) (lf 16577880275)) (node (node (lf 1155209) (lf 98967723868206) (lf 1155209) (lf 1155209)) (node (lf 105015777091751) (lf 8781541966586139164680) (lf 105015777091751) (lf 105015777091751)) (lf 123709622509721) (lf 3219847)) (node (node (lf 10330573011789929414664) (lf 123159664394326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12684992669) (lf 107763280150566) (lf 12684992669) (lf 12684992669)) (lf 827427) (lf 3162439)) (node (node (lf 127005875364007) (lf 1130517865746268182) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8781695121958818873412) (lf 48933166948361) (lf 48933166948361)) (lf 128108541542600) (lf 139646432968739)))) (node (node (node (node (lf 1204359) (lf 8264852997332330070040) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 16846225512) (lf 92919941079177) (lf 92919941079177)) (lf 119310502109321) (lf 7315497005)) (node (node (lf 13490135177) (lf 94569274638376) (lf 13490135177) (lf 13490135177)) (node (lf 1417385) (lf 1130537662458789992) (lf 1417385) (lf 1417385)) (lf 16443449541) (lf 69826975031351)) (node (node (lf 10537345173) (lf 12080119860) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 135249326424076) (lf 35737953558553) (lf 35737953558553)) (lf 2056403) (lf 3424537)) (node (node (lf 1286173) (lf 1130534357481406472) (lf 1286173) (lf 1286173)) (node (lf 1144019320927797406) (lf 129755526299716) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7047258181) (lf 3408225))) (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (node (lf 15637749897) (lf 1130534359494672422) (lf 15637749897) (lf 15637749897)) (lf 42336231399437) (lf 1040495)) (node (node (lf 11610988683) (lf 9298059825442386935848) (lf 11610988683) (lf 11610988683)) (node (lf 64325524299813) (lf 101164197019656) (lf 64325524299813) (lf 64325524299813)) (lf 65426780905495) (lf 2089211)) (node (node (lf 87421443301523) (lf 9298122883533751631926) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 101165002326036) (lf 499755) (lf 499755)) (lf 16980353229) (lf 3211559)) (node (node (lf 999903581552459926) (lf 1130537656284774412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13758931077) (lf 130856380121176) (lf 13758931077) (lf 13758931077)) (lf 16443547813) (lf 3277173))) (node (node (node (lf 2617319431) (lf 8265105201110486532124) (lf 2617319431) (lf 2617319431)) (node (lf 11068532857727317475340) (lf 972885282054144068) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8707800064226900869260) (lf 7449944145)) (node (node (lf 10671480971) (lf 100067101294636) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 8707610875103090622472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1777753) (lf 9408965512754617893054)) (node (node (lf 7896026205551422750854) (lf 9298077857433082495048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 7305658333195195957270) (lf 2056363) (lf 2056363)) (lf 1843297) (lf 3391803)) (node (node (lf 8412526040113757855906) (lf 1130522263658627092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 7674737355146901635140) (lf 57729259987013) (lf 57729259987013)) (lf 15638257831) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 900806791725056030) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585063) (lf 1130538759688732742) (lf 61027123585063) (lf 61027123585063)) (lf 6510223437) (lf 1675407238955417700)) (node (node (lf 114358739894408) (lf 9371765740242601426990) (lf 114358739894408) (lf 114358739894408)) (node (lf 135802102669463) (lf 8560262102494514708488) (lf 135802102669463) (lf 135802102669463)) (lf 123709622395033) (lf 3449251)) (node (node (lf 101715094462601) (lf 139653010145376) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 127554489745446) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3342663)) (node (node (lf 8486322021408760414342) (lf 1130534358420930582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 8560262136579375169606) (lf 57729796874249) (lf 57729796874249)) (lf 128108541313192) (lf 1135017070347386952))))) (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 16845684774) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 9076843028238220197958) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059)) (node (node (lf 9740205143286557491204) (lf 7896107270340352737310) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 1130534362313244752) (lf 11745452199) (lf 11745452199)) (lf 1761491) (lf 139104664576181)) (node (node (lf 12013707411) (lf 7527172397661583638574) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8781713103371979554824) (lf 135801968320663) (lf 135801968320663)) (lf 104576584825608356753915930) (lf 3227913)) (node (node (lf 119309428007049) (lf 1130485978969063432) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 114361557975096) (lf 4228309039) (lf 4228309039)) (lf 1990887) (lf 3457359))) (node (node (node (lf 1597579) (lf 7895990173451506008088) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 16509747227) (lf 101716168335497) (lf 101716168335497)) (lf 128107668906121) (lf 139104127590605)) (node (node (lf 1006739467) (lf 95668786282536) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1130538762373087342) (lf 12148170899) (lf 12148170899)) (lf 16443285653) (lf 140204310323383)) (node (node (lf 12147990677) (lf 117659824472116) (lf 12147990677) (lf 12147990677)) (node (lf 35737953443865) (lf 108861181181966) (lf 35737953443865) (lf 35737953443865)) (lf 6510321741) (lf 3408159)) (node (node (lf 990895282651873428) (lf 1130485979237498892) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 127556637229126) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3342691))) (node (node (node (lf 13221568645) (lf 8264898035527627112476) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 1130517868027969592) (lf 11745468587) (lf 11745468587)) (lf 100344827939109294114947140) (lf 140203773452463)) (node (node (lf 13758472325) (lf 8265105207707556298792) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 127552476479496) (lf 101716973740197) (lf 101716973740197)) (lf 122610110881991) (lf 114852565098911132447113276)) (node (node (lf 118208171548823) (lf 918844280247222336) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 129752305074196) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3375405)) (node (node (lf 1368227) (lf 1130522263255973902) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 130857722298476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986815079) (lf 3342711))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (node (lf 15906218155) (lf 1130534361507938372) (lf 15906218155) (lf 15906218155)) (lf 5436399631) (lf 860241)) (node (node (lf 96217938911371) (lf 109962706092076) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 7969876220142187741192) (lf 31339772698647) (lf 31339772698647)) (lf 1549287205854838808) (lf 1040449)) (node (node (lf 31337759301641) (lf 139651399532616) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 114360215797796) (lf 4362575901) (lf 4362575901)) (lf 1013431976714764496) (lf 3547567)) (node (node (lf 25841275035655) (lf 1130538756333289492) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745223) (lf 7969930296323065118788) (lf 57730333745223) (lf 57730333745223)) (lf 16577781927) (lf 1008898681950502947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 16845930564) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906183) (lf 8781695132953935151192) (lf 128107668906183) (lf 128107668906183)) (lf 1941613)) (node (node (lf 9740205152083657170948) (lf 8265105202209998159902) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040452239) (lf 1130531064315183192) (lf 16040452239) (lf 16040452239)) (lf 14430134419) (lf 16980549813)) (node (node (lf 29139004497941) (lf 9371864819434403758126) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 101164465455116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056413) (lf 3195149)) (node (node (lf 972878684850651272) (lf 1130504670667014152) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341855) (lf 130854232637496) (lf 8523341855) (lf 8523341855)) (lf 1925315) (lf 3178841))) (node (node (node (lf 1409359877) (lf 8264961083723387158552) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 1130504672680280102) (lf 11342749833) (lf 11342749833)) (lf 8560262142083443769480) (lf 1135037413930598604)) (node (node (lf 13624270987) (lf 100066832859176) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 7305550239107557474312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1098997070428668052) (lf 1144050111280234678)) (node (node (lf 47830836387863) (lf 139650057355316) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107875993) (lf 129751902421006) (lf 101717107875993) (lf 101717107875993)) (lf 1843421) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 1130504670935449612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 135253218738246) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3342697))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 1130534360702631992) (lf 15772016811) (lf 15772016811)) (lf 112713566560397) (lf 139654017663150)) (node (node (lf 112711552966797) (lf 139649252048936) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 6125057697579801018376) (lf 101716973625493) (lf 101716973625493)) (lf 135804116066455) (lf 9335178535360133824700)) (node (node (lf 100615985488007) (lf 14362001472) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 101165136543766) (lf 1564851) (lf 1564851)) (lf 8523603999) (lf 3506479)) (node (node (lf 88253503491431971867082756) (lf 1130485979774369812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963880284776317062) (lf 6789149506826970382372) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449927719) (lf 3391869))) (node (node (node (lf 11208302727) (lf 774706001621647390) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 972886381565771846) (lf 12684992653) (lf 12684992653)) (lf 12322920488879407054862) (lf 7852679219)) (node (node (lf 1171593) (lf 123156845821996) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 7674737322161552801800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564384969) (lf 3162371)) (node (node (lf 48929945329673) (lf 138552156323916) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 130852890460196) (lf 12685058221) (lf 12685058221)) (lf 123709823844560) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 1130504671606538262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8781623064364780814404) (lf 57729796874309) (lf 57729796874309)) (lf 57731139051561) (lf 1335360)))) (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440740) (lf 14496784472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 128107132035269) (lf 7315693613)) (node (node (lf 10268778629) (lf 139648580960286) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 1130538760896692312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14161584277) (lf 69826975260759)) (node (node (lf 10537312403) (lf 138550143057966) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 127552744914956) (lf 35737953558581) (lf 35737953558581)) (lf 2056415) (lf 3277077)) (node (node (lf 1302683) (lf 1130522262853320712) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 114362363281476) (lf 12819226783) (lf 12819226783)) (lf 1876069) (lf 3391835))) (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1130522264866586662) (lf 128104447385737) (lf 128104447385737)) (lf 13758980235) (lf 9298226494919463764140)) (node (node (lf 42334217805837) (lf 7527172394363048755240) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 7305586267904576503816) (lf 31339638464533) (lf 31339638464533)) (lf 65426915254343) (lf 1024123)) (node (node (lf 47832447049751) (lf 8265060179407863906358) (lf 47832447049751) (lf 47832447049751)) (node (lf 833265998702641304) (lf 8781388847497343172622) (lf 833265998702641304) (lf 833265998702641304)) (lf 1810637) (lf 3309861)) (node (node (lf 122606218043535) (lf 1130531059214909452) (lf 122606218043535) (lf 122606218043535)) (node (lf 13758963909) (lf 130855843250256) (lf 13758963909) (lf 13758963909)) (lf 15906676933) (lf 3178869))) (node (node (node (lf 1105927) (lf 10469507100) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 1130512371275055172) (lf 59926403915789) (lf 59926403915789)) (lf 130305886822541) (lf 909421)) (node (node (lf 2080497675) (lf 810742495222071340) (lf 2080497675) (lf 2080497675)) (node (lf 134702322458773) (lf 6789149491433807593480) (lf 134702322458773) (lf 134702322458773)) (lf 9076770979996205891734) (lf 1148555360443678910)) (node (node (lf 7896026205551489900690) (lf 16912449600) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 127553416003606) (lf 1466539) (lf 1466539)) (lf 17114587351) (lf 3408183)) (node (node (lf 125906229469349) (lf 1130511268542185492) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 8707691955289546227748) (lf 1646665) (lf 1646665)) (lf 16040927463) (lf 900827138058944536))) (node (node (node (lf 13355835527) (lf 7379517371482252951582) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1130533262130511942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 663629) (lf 16577880243)) (node (node (lf 14026907785) (lf 7896026214343152943150) (lf 14026907785) (lf 14026907785)) (node (lf 105015777091735) (lf 9076689871766028861448) (lf 105015777091735) (lf 105015777091735)) (lf 15101272265) (lf 3260675)) (node (node (lf 84122774184073) (lf 138552827412566) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 108862791794726) (lf 16980091053) (lf 16980091053)) (lf 942183) (lf 3211591)) (node (node (lf 6715398561535624495238) (lf 1130522263792844822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 9076843027138708570180) (lf 57729259970569) (lf 57729259970569)) (lf 128108541542568) (lf 13423108168)))) (node (node (node (node (lf 1335431) (lf 6715371531134182948888) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 16846258284) (lf 128104447402149) (lf 128104447402149)) (lf 128106595131529) (lf 68726792233005)) (node (node (lf 13490266249) (lf 9297933724652820332584) (lf 13490266249) (lf 13490266249)) (node (lf 11678351528) (lf 1130538761970434152) (lf 11678351528) (lf 11678351528)) (lf 14564237461) (lf 13798700558169410289718)) (node (node (lf 99516071190661) (lf 7896107282434980642868) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 90169483231246) (lf 31339772715033) (lf 31339772715033)) (lf 1728667) (lf 3375389)) (node (node (lf 10478020865789331144716) (lf 1130537656016338952) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 130855037943876) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258149) (lf 3514795))) (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 1130537658029604902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 59928820162629) (lf 909359)) (node (node (lf 13758472331) (lf 9371846801737359360040) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 107761266884616) (lf 64324987297813) (lf 64324987297813)) (lf 103366625961301253300994070) (lf 2056435)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 108861583835156) (lf 516139) (lf 516139)) (lf 14832738461) (lf 3260711)) (node (node (lf 999903581552459918) (lf 16845488142) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369543813) (lf 135254426697816) (lf 15369543813) (lf 15369543813)) (lf 15369543845) (lf 3342709))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 1130522266879852612) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8707854109071898132620) (lf 909393)) (node (node (lf 11745222795) (lf 918828887084367916) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 8560117987306438590472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332287348809) (lf 1040509)) (node (node (lf 1253401) (lf 9371864833728054919240) (lf 1253401) (lf 1253401)) (node (lf 2056347) (lf 91270471270436) (lf 2056347) (lf 2056347)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 1130531059751780372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 7969885260326791331908) (lf 40136939708425) (lf 40136939708425)) (lf 16577847527) (lf 774711497837576227))) (node (node (node (lf 7305658333200028598407) (lf 918821190502973470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 1130522267685158992) (lf 61026049777679) (lf 61026049777679)) (lf 123709085556937) (lf 1675407238955417652)) (node (node (lf 1204243) (lf 900815587818078254) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8707836055084459556872) (lf 100617327796375) (lf 100617327796375)) (lf 778333) (lf 3482023)) (node (node (lf 119307280507017) (lf 139654889193596) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 130853024677926) (lf 4362592311) (lf 4362592311)) (lf 1925349) (lf 3391821)) (node (node (lf 8486322024707295297670) (lf 1130537656955863062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 8707836089169320017990) (lf 57730333745161) (lf 57730333745161)) (lf 128108407095464) (lf 1144024269602144328))))) (node (node (node (node (node (lf 90119) (lf 15033172003) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 12349300792) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013063) (lf 9076870049835984470086) (lf 119311039013063) (lf 119311039013063)) (lf 16040943819)) (node (node (lf 9740205152082650513412) (lf 109961766567966) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226791) (lf 1130537660848177232) (lf 12819226791) (lf 12819226791)) (lf 1990867) (lf 16443662517)) (node (node (lf 14161207443) (lf 109962840309806) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9076870015751124008968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827037) (lf 3293449)) (node (node (lf 828746454143238280) (lf 10402988040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 118759604551736) (lf 4228309023) (lf 4228309023)) (lf 1892547) (lf 3539279))) (node (node (node (lf 1597587) (lf 8264925054926368129048) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 16510050422) (lf 128105521160359) (lf 128105521160359)) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 9597722763) (lf 98967321215016) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 1130538762775740532) (lf 16308936883) (lf 16308936883)) (lf 1098999269854691524) (lf 140204310192311)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511025036863824265240) (lf 114358739402766) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 6510321693) (lf 3440927)) (node (node (lf 990895282651873420) (lf 10403020812) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 129755660517446) (lf 1630403) (lf 1630403)) (lf 7852564517) (lf 3178857))) (node (node (node (lf 10000375941) (lf 8264916049926136627228) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 1130522266074546232) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114947084) (lf 139654017663206)) (node (node (lf 11611119757) (lf 117659019165736) (lf 11611119757) (lf 11611119757)) (node (lf 99517816152213) (lf 129751499767816) (lf 99517816152213) (lf 99517816152213)) (lf 135804250415303) (lf 1139548161054703836)) (node (node (lf 100615582834823) (lf 13422362688) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 130851816718356) (lf 1548459) (lf 1548459)) (lf 8523604055) (lf 3391789)) (node (node (lf 1400995) (lf 1130531059349127182) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 135255768875116) (lf 127008023060679) (lf 127008023060679)) (lf 7047274567) (lf 3449251))) (node (node (node (lf 4765048839) (lf 7379454321087469649950) (lf 4765048839) (lf 4765048839)) (node (lf 12684992677) (lf 1130538759554515012) (lf 12684992677) (lf 12684992677)) (lf 7449747471) (lf 1657385143260479568)) (node (node (lf 96217938911367) (lf 9371846803936382615596) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 8560172030501967134728) (lf 65424767508519) (lf 65424767508519)) (lf 12691792317210438467608) (lf 1024097)) (node (node (lf 48929945346057) (lf 8265105227498765598796) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 118758262374436) (lf 4094074925) (lf 4094074925)) (lf 123709958095064) (lf 3178821)) (node (node (lf 56628003282983) (lf 10403102742) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 8560226106682844512324) (lf 48933166964745) (lf 48933166964745)) (lf 15503777959) (lf 109955995140131)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 13288824902) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125705) (lf 9076843038133824847960) (lf 119310502125705) (lf 119310502125705)) (lf 8389501035)) (node (node (lf 10268778631) (lf 117658348077086) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971431) (lf 1130533263338471512) (lf 131403384971431) (lf 131403384971431)) (lf 14564352197) (lf 16443547829)) (node (node (lf 10182836929063844724740) (lf 117659421818926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 107761535320076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3244301)) (node (node (lf 237595) (lf 1130511267736879112) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 134152767569976) (lf 12819292335) (lf 12819292335)) (lf 1925283) (lf 3211609))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 1130511269750145062) (lf 15637749925) (lf 15637749925)) (lf 8560262142083443753096) (lf 1135037413930598572)) (node (node (lf 7453250302387237781643) (lf 900812289283194920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 81372987424776) (lf 1482805) (lf 1482805)) (lf 1098999269451923604) (lf 1112522164304265398)) (node (node (lf 47832447000599) (lf 12214337590) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973658265) (lf 130851414065166) (lf 101716973658265) (lf 101716973658265)) (lf 15101305037) (lf 3178789)) (node (node (lf 10551960982613777399822) (lf 1130512367516958732) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953832472922519257092) (lf 118761215164496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15638241477) (lf 3285391))) (node (node (node (lf 13221666949) (lf 8264952078723155656732) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1130537659237564472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510062301381) (lf 139654017630382)) (node (node (lf 7527046286980775231620) (lf 9372080988917983051816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 6789140484234552836104) (lf 134702591025317) (lf 134702591025317)) (lf 9076798002144061571270) (lf 8523800687)) (node (node (lf 118209782210711) (lf 1144031961552699456) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 108861718052886) (lf 1564843) (lf 1564843)) (lf 15101321431) (lf 3522863)) (node (node (lf 88255274378863047984037892) (lf 10403086356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 8560036937906308562980) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7986798663) (lf 3416479))) (node (node (node (lf 13355786375) (lf 94568603549726) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 1130522267014070342) (lf 15906349229) (lf 15906349229)) (lf 1712209) (lf 16577896691)) (node (node (lf 14026924169) (lf 138550008840236) (lf 14026924169) (lf 14026924169)) (node (lf 101717107957927) (lf 7969885227341442498568) (lf 101717107957927) (lf 101717107957927)) (lf 14564384921) (lf 3187075)) (node (node (lf 48932092846101) (lf 139651667968076) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 135250937036836) (lf 12685058205) (lf 12685058205)) (lf 843877) (lf 3293509)) (node (node (lf 88859811120685952352403462) (lf 1130511268676403222) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9076770969544670511172) (lf 44535120437257) (lf 44535120437257)) (lf 7047028777) (lf 548928)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 16846094424) (lf 11342766245) (lf 11342766245)) (lf 114912455598217) (lf 8389501005)) (node (node (lf 110511187370117) (lf 7379472340983537303592) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433773) (lf 1130533264412213352) (lf 1433773) (lf 1433773)) (lf 14832836805) (lf 69826975260727)) (node (node (lf 12147925139) (lf 139649654702126) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 129751768203276) (lf 31339772813337) (lf 31339772813337)) (lf 1826971) (lf 3162391)) (node (node (lf 1269907) (lf 1130531058946473992) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 118760409858116) (lf 17114325167) (lf 17114325167)) (lf 7315726437) (lf 3318163))) (node (node (node (lf 4630618117) (lf 8265105198911463276568) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 1130531060959739942) (lf 12416524425) (lf 12416524425)) (lf 1053954476615417994) (lf 1135037413527748780)) (node (node (lf 9887797121270128132100) (lf 7896107275837910876200) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 90169080578056) (lf 64325255864357) (lf 64325255864357)) (lf 48934106488855) (lf 1040507)) (node (node (lf 84022336846697872777953286) (lf 112162400469046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717040758936) (lf 82473304375316) (lf 101717040758936) (lf 101717040758936)) (lf 2072797) (lf 3326245)) (node (node (lf 855771350710796430) (lf 1130533258238197772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490495621) (lf 135253889826896) (lf 13490495621) (lf 13490495621)) (lf 15906676901) (lf 3195253))) (node (node (node (lf 1006706695) (lf 8265042150715703230492) (lf 1006706695) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 936856485035114564) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8707854109071898132676) (lf 7449976913)) (node (node (lf 3154370575) (lf 98967589650476) (lf 3154370575) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 7305658325498614562824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798002144061472918) (lf 1148555360443547838)) (node (node (lf 7896026202252887867526) (lf 17046683712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 130851950936086) (lf 1466523) (lf 1466523)) (lf 14967038111) (lf 3178809)) (node (node (lf 125906229502117) (lf 1130512368053829652) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 8560118003799113007142) (lf 44535120453701) (lf 44535120453701)) (lf 16577798375) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 8264961087021922041886) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 1130534361642156102) (lf 1433647) (lf 1433647)) (lf 663625) (lf 9224480056519836713138)) (node (node (lf 1712269) (lf 8264961095818015064110) (lf 1712269) (lf 1712269)) (node (lf 101717107859607) (lf 7969930263337716285448) (lf 101717107859607) (lf 101717107859607)) (lf 15101272217) (lf 3293443)) (node (node (lf 101715094462613) (lf 139652339056726) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 114360350015526) (lf 16980091037) (lf 16980091037)) (lf 843843) (lf 3260743)) (node (node (lf 8486322024707362447522) (lf 1130531059885998102) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333810761) (lf 7969930297422576746566) (lf 57730333810761) (lf 57730333810761)) (lf 1049465172316979368) (lf 13422362691)))) (node (node (node (node (lf 1597575) (lf 7379454317788934766616) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 15973179502) (lf 12416524455) (lf 12416524455)) (lf 128107668971721) (lf 139104127639757)) (node (node (lf 110512261243017) (lf 783718698434543656) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691421747) (lf 1130534364192292972) (lf 3691421747) (lf 3691421747)) (lf 16443449493) (lf 140204310421719)) (node (node (lf 10268876933) (lf 109963242962996) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542185) (lf 91268994875406) (lf 35737953542185) (lf 35737953542185)) (lf 2056395) (lf 3391773)) (node (node (lf 10478164998020038606868) (lf 1130538755527983112) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 565315) (lf 135253084520516) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3162467))) (node (node (node (lf 9463472261) (lf 139648178307096) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 1130538757541249062) (lf 3154485291) (lf 3154485291)) (lf 44535388872717) (lf 8523735147)) (node (node (lf 112711552835723) (lf 112161460944936) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 108860778528776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 103367511432038939215151126) (lf 2056427)) (node (node (lf 118207768879251) (lf 9371954895824997842998) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 114359142055956) (lf 417835) (lf 417835)) (lf 16980353181) (lf 3309863)) (node (node (lf 303139) (lf 1130504671069667342) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 129757942218856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074085041038983332) (lf 3162487))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856010252) (lf 1044942876092203076) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8707854107422429315212) (lf 893033)) (node (node (lf 10671480967) (lf 963864884029161516) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 8707691939896383438856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287348761) (lf 8523849825)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 101166076067876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 123710025179345) (lf 3375425)) (node (node (lf 8412526037914533249156) (lf 1130533258775068692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 8560181070686570725444) (lf 48933703852103) (lf 48933703852103)) (lf 16040911047) (lf 900827139132686376))) (node (node (node (lf 1122313) (lf 10603724830) (lf 1122313) (lf 1122313)) (node (lf 11142328842320922066958) (lf 1044949473161969744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 14027432137) (lf 1675403390463279156)) (node (node (lf 1543675923) (lf 918829986595995694) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 8781623031379431981064) (lf 135801968418983) (lf 135801968418983)) (lf 761939) (lf 3547567)) (node (node (lf 101715094446217) (lf 1130480481410842632) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 135251071254566) (lf 4362592303) (lf 4362592303)) (lf 1876163) (lf 3457357)) (node (node (lf 1384489) (lf 1130538756467507222) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 8781623065464292442182) (lf 114912455614661) (lf 114912455614661)) (lf 7449976939) (lf 13690830915))))) (node (node (node (node (node (lf 155655) (lf 15033720928) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 16845832248) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 8560262142076933308496) (lf 128107132035271) (lf 128107132035271)) (lf 16040943787)) (node (node (lf 79791760605869319544422404) (lf 8265060166213724373022) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745419407) (lf 1130538760359821392) (lf 11745419407) (lf 11745419407)) (lf 1728659) (lf 16980549861)) (node (node (lf 7748434236364146507923) (lf 9371846805035894243374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 90169349013516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 3326217)) (node (node (lf 972861642219094152) (lf 16845438984) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341879) (lf 127555697705016) (lf 8523341879) (lf 8523341879)) (lf 1892515) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 95667712540696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 16509788278) (lf 128104447402121) (lf 128104447402121)) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 11476770955) (lf 7379517376979811090472) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 76974940848136) (lf 12282388627) (lf 12282388627)) (lf 990910679371776148) (lf 1144050111280365782)) (node (node (lf 1237015) (lf 9371954894725486215220) (lf 1237015) (lf 1237015)) (node (lf 101717107974313) (lf 118756785979406) (lf 101717107974313) (lf 101717107974313)) (lf 8389369933) (lf 3473695)) (node (node (lf 8117414155484147122316) (lf 16845471756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 130855172161606) (lf 1663171) (lf 1663171)) (lf 6778560549) (lf 3211625))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 1130531062167699512) (lf 15772000427) (lf 15772000427)) (lf 114912724082885) (lf 1144045712696983726)) (node (node (lf 13758603405) (lf 123156577386536) (lf 13758603405) (lf 13758603405)) (node (lf 134702322573461) (lf 130851011411976) (lf 134702322573461) (lf 134702322573461)) (lf 119311441649815) (lf 1139548161054572732)) (node (node (lf 118207768879239) (lf 13690830912) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 135249863294996) (lf 1548443) (lf 1548443)) (lf 6376054815) (lf 3457325)) (node (node (lf 1466531) (lf 1130534357884059662) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 135255903092846) (lf 127008023044231) (lf 127008023044231)) (lf 7047274535) (lf 3187075))) (node (node (node (lf 9597689991) (lf 8264898036627138740254) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 936857584546742342) (lf 11611185293) (lf 11611185293)) (lf 7449665551) (lf 7986913395)) (node (node (lf 783713206178758790) (lf 112161729380396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8707745983091911983112) (lf 65424767508503) (lf 65424767508503)) (lf 1549291054346862616) (lf 1024065)) (node (node (lf 48932092846103) (lf 117661435084876) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074909) (lf 127554355527716) (lf 4094074909) (lf 4094074909)) (lf 123709958095056) (lf 3195205)) (node (node (lf 88858040197222780681601030) (lf 16845553686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 8560262135479863541828) (lf 57729259986953) (lf 57729259986953)) (lf 9076870068535266164902) (lf 109964249595968)))) (node (node (node (node (lf 1138821) (lf 16912449603) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 16845946950) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9076870059731589120088) (lf 128106595147913) (lf 128106595147913)) (lf 68726792478797)) (node (node (lf 13490004103) (lf 123155906297886) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971407) (lf 1130534362850115672) (lf 131403384971407) (lf 131403384971407)) (lf 16443449555) (lf 1135041812513980596)) (node (node (lf 99516071190675) (lf 9371909855430677545006) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 108861046964236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827027) (lf 3162383)) (node (node (lf 253979) (lf 1130512367248523272) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 135252279214136) (lf 12819292319) (lf 12819292319)) (lf 1990819) (lf 3277145))) (node (node (node (lf 4630585349) (lf 10201071640) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1130512369261789222) (lf 101716168319113) (lf 101716168319113)) (lf 630859) (lf 1067481769849749676)) (node (node (lf 1155085) (lf 11274813480) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 82472499068936) (lf 29140480991253) (lf 29140480991253)) (lf 1098999269854576788) (lf 1144050110474928310)) (node (node (lf 30238650327059) (lf 7527172402059630149686) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717040857256) (lf 135249460641806) (lf 101717040857256) (lf 101717040857256)) (lf 16980386013) (lf 3195173)) (node (node (lf 86441664369572064459407374) (lf 1130517865075179532) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 127557308317776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3457393))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1130538758749208632) (lf 1417261) (lf 1417261)) (lf 130306155323589) (lf 1144045712696983726)) (node (node (lf 1171471) (lf 783720897457799212) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 8560027915313891016712) (lf 134702591025301) (lf 134702591025301)) (lf 8191327264458147414166) (lf 115457101795695841518534718)) (node (node (lf 6715326495144419672198) (lf 15033172032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 114359276273686) (lf 1564827) (lf 1564827)) (lf 17114603743) (lf 3391797)) (node (node (lf 88255274414891845003001860) (lf 1130494775867523092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 8707610890496253411364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986798631) (lf 3383707))) (node (node (node (lf 10134610055) (lf 9371729702649489375262) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 1044943975603830854) (lf 15906218125) (lf 15906218125)) (lf 5436448841) (lf 16443662515)) (node (node (lf 1712271) (lf 139649520484396) (lf 1712271) (lf 1712271)) (node (lf 101717107957911) (lf 8560181037701221892104) (lf 101717107957911) (lf 101717107957911)) (lf 123709622509769) (lf 3195139)) (node (node (lf 48932092846089) (lf 9372081008709192351820) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091061) (lf 101166210285606) (lf 16980091061) (lf 16980091061)) (lf 942181) (lf 3342661)) (node (node (lf 100617059360903) (lf 1130512368188047382) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 8707908145663846449220) (lf 57730333745221) (lf 57730333745221)) (lf 13282128667113555558440) (lf 1597504)))) (node (node (node (node (lf 1138823) (lf 7895918115857467949080) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 15570526312) (lf 101716168335525) (lf 101716168335525)) (lf 128107668906181) (lf 8389500973)) (node (node (lf 11342651529) (lf 7527046293573482151976) (lf 11342651529) (lf 11342651529)) (node (lf 1433769) (lf 1130534363923857512) (lf 1433769) (lf 1433769)) (lf 16443482329) (lf 65428660084791)) (node (node (lf 86321931657349) (lf 7896026217641687826484) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 130851279847436) (lf 35737953558569) (lf 35737953558569)) (lf 1728715) (lf 3277079)) (node (node (lf 1269899) (lf 1130533257969762312) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 127556503011396) (lf 17114325151) (lf 17114325151)) (lf 7852597349) (lf 3375457))) (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (node (lf 15637881001) (lf 1130533259983028262) (lf 15637881001) (lf 15637881001)) (lf 1679437) (lf 1957999)) (node (node (lf 10537246859) (lf 109962437656616) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 91268592222216) (lf 64325255864341) (lf 64325255864341)) (lf 65426915254295) (lf 2072827)) (node (node (lf 84023517546404981246148614) (lf 8265105215404137693238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 91269397528596) (lf 101716906541208) (lf 101716906541208)) (lf 1810589) (lf 3162407)) (node (node (lf 999886538786652302) (lf 1130534357749841932) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369609413) (lf 127557845188696) (lf 15369609413) (lf 15369609413)) (lf 16443547845) (lf 3228021))) (node (node (node (lf 1543577607) (lf 112160655638556) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 1130517868833275972) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 8117504253868195217548) (lf 909417)) (node (node (lf 9961448981879698046982) (lf 8264961094718503436332) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 8560036922513145774088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798001593970114710) (lf 1148555359906676926)) (node (node (lf 7896026205551489900678) (lf 112163608428616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 135249997512726) (lf 2056371) (lf 2056371)) (lf 17114587295) (lf 3211577)) (node (node (lf 6641602578041397330052) (lf 1130517865612050452) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 8707691956389057855526) (lf 48933166964805) (lf 48933166964805)) (lf 15638257863) (lf 756691603313459230))) (node (node (node (lf 13355901063) (lf 100066161770526) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 1130537660177088582) (lf 25841409253391) (lf 25841409253391)) (lf 794705) (lf 68727329415221)) (node (node (lf 1712265) (lf 100067235512366) (lf 1712265) (lf 1712265)) (node (lf 135802102669479) (lf 8560226073697495678984) (lf 135802102669479) (lf 135802102669479)) (lf 14564270233) (lf 3350935)) (node (node (lf 119307280507029) (lf 138553498501216) (lf 119307280507029) (lf 119307280507029)) (node (lf 1135011022027194524) (lf 118758396592166) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 106994141370981130044981282) (lf 3293511)) (node (node (lf 8486285992611741450374) (lf 1130533258909286422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 8560226107782356140102) (lf 48933703852041) (lf 48933703852041)) (lf 1049465172316979368) (lf 13423370312)))) (node (node (node (node (lf 1204363) (lf 92369177608216) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 16846274670) (lf 11342766217) (lf 11342766217)) (lf 119311039013001) (lf 139104127639725)) (node (node (lf 7379454317793297612932) (lf 7379481348182792060968) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7717953587) (lf 1130537662727225452) (lf 7717953587) (lf 7717953587)) (lf 16443482309) (lf 140204310421687)) (node (node (lf 12147957909) (lf 8265060178308352278580) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 101164599672846) (lf 35737953542169) (lf 35737953542169)) (lf 1663131) (lf 3473693)) (node (node (lf 10478164998020038606860) (lf 1130481581190922252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 114362497499206) (lf 581699) (lf 581699)) (lf 7315693637) (lf 3195235))) (node (node (node (lf 10000343173) (lf 8264852999531353325596) (lf 10000343173) (lf 10000343173)) (node (lf 3154468875) (lf 1130511270958104632) (lf 3154468875) (lf 3154468875)) (lf 59928820162573) (lf 8523735087)) (node (node (lf 10537246853) (lf 9298077839840896450600) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 114358336749576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311441748167) (lf 2072701)) (node (node (lf 87421443301511) (lf 138550679928886) (lf 87421443301511) (lf 87421443301511)) (node (lf 94905178124558540946620442) (lf 118757188632596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510338135) (lf 3326247)) (node (node (lf 319523) (lf 1130511268139532302) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 130857453863016) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3252619))) (node (node (node (lf 2617368583) (lf 9371954881531346681884) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 1130531062973005892) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898083468) (lf 7315726417)) (node (node (lf 11745222791) (lf 11543248940) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 7305793433487435923464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 48934106505241) (lf 8523849793)) (node (node (lf 31337759301653) (lf 123158724870216) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 107763145932836) (lf 4362575925) (lf 4362575925)) (lf 123709890961617) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 1130534358286712852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 8781541999571487998020) (lf 57729796874311) (lf 57729796874311)) (lf 16040911015) (lf 918826688060915747))) (node (node (node (lf 40134926082057) (lf 1144001175226941470) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567594852366) (lf 1130531063778312272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 15101206733) (lf 1675407238955302964)) (node (node (lf 5570224147) (lf 11677466670) (lf 5570224147) (lf 5570224147)) (node (lf 105015642742935) (lf 8707908112678497615880) (lf 105015642742935) (lf 105015642742935)) (lf 1007709) (lf 3178761)) (node (node (lf 119307280490633) (lf 1130481580922486792) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 107764488110136) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 3359055)) (node (node (lf 31338833174565) (lf 11007123492) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 8707908146763358076998) (lf 119310502125765) (lf 119310502125765)) (lf 16040960235) (lf 1144026468625399884))))))
set_option maxRecDepth 524288 in
private def p21634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258268dc5d11a36348e1718cee8f171dc43e3878b09c534861d285d7081e0f3268fc1c3185d1f0e65186670d361f0c39f44af82e6027a255c4ab0a0e12ba689c0651a2534762d58c8c9a37337c1e14d198a6e068268bc57b0c911c563e387148ae315c42b68d1585c607aa683c3a30092341a689cceb19be328e0df8ca2982b17f460a4d11896215aa687c0fd026d332e2eb83a50816332a686c28718c9342e2c28587004d34261cf82e919a633bc66fccdf0eed341e22983bc9a0b016c675430185fa0c041ae47c38eb61f0a640c26d19011e7e3e4879f0aed340e0e181f88f7b1f1c3de4d018bae10042d685f699ff1d9c0414cfd837e0164651c5cf1945022e2ff862e81130224000808a99f70bdc0fc4cf9873a00bc1d84cf78bfe192262ac17518a933c62ec85a919e133d638e87229927092c1ae476799261d9a679c02f09a933c611085f299df06fc2e881ea98d317646344ced8ba61922675c39f0b9a12cc1e14ce9872e155c0dc4ce78cce1a6a672c7a90bdd330e17182b718f6330a671c5c705c6330c6488cdc84d709ac130835c99c330d43b94cdf8f2a1cf266ec5950bdd336e2ed86b10b12193a26ac39d0b460ec2269c4d30a1e13523e8c0790fa133662768cd789061342001c057026e000c0434cd585d2330a669c5cd09720f0a668ccb100b61ea40438ccf8f2a1c120bdc17b00d2027a186c5e100da0f3a185c30b06960c32666c5ab0bed31fe0de8c7e998706fc6614ccb898e0f3a664c011001a053a663c00d02a133160df820503d2325c0434cc38b8e01840f543c9874a0f22660c1bf01fa057c17181eb026e1cec38bc7ad0e2d0b7e03983cc85b70b7c1a182da997f14ac2a68562985f01e46174cbd828615542684cbb823214dc254415782ae2ce40b58b8482af05a40b78b3e82a7055c00c8152997332e465d8b6704162e1a65dc20f04222d7265ccac31572083455a4cb78382011c0eb482990520c8c48c4cb5996a2cfc5c2815f16a132d665a8b3902ce2cd265ac16d02c22d2a659c101024918d629584f30ac518c631a857b0c611d1e3d88746996317142f747ab847a09fa357c5bb03bd124e249852083770d1c1a08551037507ee1c7839303f51aae3ad87aa8bf716cc2fd41cd837a00cc12981cc8ce7309c1ae8673055515ae35585830d5d15a62f181fa8a0b15ac2828568995f1aa43538303099d32b617c84ce834b06440d24cab8aa2158a654c4850ce9329e3b987b58f921ed2652c1c5048a009a651c2e503d5328613a8648993f006c2c84c9d873e01941e147b98f5a1ee264dc2dd066d32660e185df0b21325e32686fe992b0214397c72f19271f243804c918c9a1e92647c7710f8e1bfa338c5910d7619c42904c8d8ba617ca1d7c39d075d322e3e387709913143428f8456990f0b944534c85837a073240dc2e91035320e1ce859907d60eba640c26306b931fe159859b006e073a63ec59907de17ba63dc3250e6e1f1c3aa4c798d161b1a63bc557072e1b5a0a0c38f028131d629983b308ad31ce35c85530d4a1b52638c18f070a04a40d54c6f831e0e2406a81ac98db1a1c34085908373064c0dc47c5897a1bc637c87248d9314e4364466d8d6e1b1c364866d0b621642117c1c1008216e4166822f03b91bbe00586f10ddd0f4603b83d08e331f1438c43d1874a132c2f083d098d70e5436c4c6983860bd411281f898cf166c0e6449f87221b4a248c491093e1482632c1c30bb208840fb4c4b8606312a631c5ab0be53186154835c98bf14cc22d4c5d85420c1a168c5b7009e099416881de98b731343ab4c59803e054262bc7c70f49315608081548db31ae436c4c49874a3122629c3a30382013c0134c5188021cd2388cc510bdd001e00380010e21314662687a6989f16ec02783bc8e23043438884e2989b1f243974c4b8cda1ab2624c4c7080a0f2a623c4070e6b175c62146f78dee1cd2056c19701590a0e142828306b91e3e3d6878e988b0e941e54c43874a0f323e8c3a518851c8600f81588243048439046fb8df61c9a3c1c7d10f05310e2f283cc9883070c0fd4c3f8202053a23dc47b0ac504863e78796822704840898026987b044408e8026834714dc0d14c3b8a66129a61cc3a507a11efe1d285e507a11e360e185e503f51c363df870c8eff1f3c3bf47138f5a1c4a388c78d0e2130de35b86c8986b1f243b34c2f8bca07e23c3c7cf0f0d1e2638e87988df71bec3c147458f9a1d1237cc6f90f111db60c88c2e8e671db43ca87328f1b1f243c640cb8a76032a60ac577182a1d92617c53d185d1b4e35c86d2986717bc618c7670f921e9a617c375034917ee2ff862c8bf317e42bc85fa985b160c2c48644985715e42bd86449853176c35447af8df61eba1a9c30f06a60a4a613c1c5038e0d72612c6b706e618a43654c238ebe1c763e6871c8e9f1f343a743a9874e0ea42904c218542090e121836b06b9307e19581888f3b047c0c54141832605040dc474d8b5617c2326c7c70e6d192e32585810c991bf637e874c8ddb1bb43ce85768fa31ec43e84091865602440a281888e931f3c3a44c1d8202009a60dc1930375306624184a88f971f343e54c178eba1e6e3e787208e531e6c3944c158f8e1e72065c19101960dc40d241a3832204640d14c138b1216040c981b9028605043564c118322068a04ec09d0315) (ReplayFast.packedGroup 6 0x11426efc04f1b25114602484509b27086c6c94db58b5a36d26eec2310b5e376e16581dc9bb301e46284dd3856a374a6ebc0770e6937562d383ae9b7f175c6df4c978b9600a464b4dd38b4a073a691c5a71a4537462d785f29b9f104c2fa4dcd886218226e5c5d70be937263b787070109371e014808098b7316c19247138e2604326e2c5cb03d1370e2e58059192f09ec0428c9703d1370620e85f89b7f101c16f45f78bae102c2fb4dbd87a617e26ddc0751b2536e66db81f90af207740ed82c304be0a0c1ae82f103e536de13282c903ad36d620083bc9b6717940fb4db184be0d726d7c06b013d36b63758709016936ae01c82b3039d36a603082e31a91369e2dc81dc9b4b36043d34da385420e341844da18af2310a6cfc0c908b1306608f8c189b3b04f40834d9b80d205e404f4233846601040358d929b3316bc0ed4d978a1e158a6cac5a7190a1ccc1d84d938bb216bc610cd0303ee077461081da9b2316ec0ee4d8f8b76076a6c6c26703b5362e0b08d899a8612d43c54d878082075a6c2c5c71b0731242cd87109b0331340e74d2180da3482389c7130e6135fe2cd85ee9afb171c10481e898f70cfc3a982ea88bf01641048d4488b31164284845e875b00e41d64291852231ea09ac0fd02be04d26a1c0631a85312e2f18c4a9af70a8416a4d798bc607da6b0c2a918fd320e2c0862a985b176c6164b618ba62d82598c43b19052c6e58d8b3108c62d8a5b0c5a90be52cc66b08b31081e2d82671c39106b92cc65988b1a89cb33ac25984e4966714bc3624b3199c601b45b18d79166219646bb8b328ee301843b84d7980da2d8c2328c390bba2daa6bbc5dd187135d61cb8d738aae306a6b8c2e103d5342608a8106910700d4684487390e6220c094893090e704b409588729adf04b41e14d6d8b5a0ef26b5c5110acd1dd62ea85f689cb1dd43c784e49ad30a9c0834ce199c20f0a6b3c4a70a2e115a6b2c5110ac5358e10f806b195d358658d8d3319c535362a881b699c7338c5b14d3380da3112697c06d18cd0d4e1c683529a4710f41d74d1b8bba0f3a66fccdf19dd342621e8c8299c7118c5b04cd38b660ef2668c0b7004d30b661686a6998b154460d4caf851231ee2ef81f680171c4c0054c798bca0f3a633c5d7079d034606886ee8f9f178c65741f9843a07e23e6c05919891f261f38cd08f8f171c6a647c380b231ea3e0c0651a351ec61038ce288a30e8c22847ad87c634fa3d1c5d31a651e8617287c28f2b0164697457180c215c23c9c0651a111d8e1cf8cd28eb7019469141bd837a319a367c6b718f106760c6819c835b063c0d646c38d661b0a0e5c1bd0395073e0de81ce833f06340cf419b831a066a1d6c39d075906be0c781ae8357063c0d541a9831e06a20f6c1bf03d9079e0df81e687870e7c1e141e9837e07a235ac6b50d9d1cae3b1872a8e0f1d6c38346f58f2a1bd23bbc7950eed1df63d8877c8e831ec43a045038f9a140a19fc7cd067d1dee3e6877a8ea31f3c3a847598f5a1f02385c7c90e151bae3e386ea8aef1e8c2bb46f38f4215da281c7930a050cfe3ac833e80171bcc00546eb8dd6002a37ac6f5001534660c88d189a0b17741e44cbf89d232fa677c06519dd32a61f28d0485bf0e9416f41fb838607ea357c1c10d5d31fe35d8ca8839b16840e646c98d6e1b22637c54918dd31261068c7e85a3070416846d780ee3122083c195020d19d635d8674849b071412646d18d721b4236ac6b90da910d635c86d683ef070c0fb41f5838607d21d3c3a7086906860c881a0834f06440d341df8382077a0eec1c103b907660e081d883b707040ed41f3838607ca304c6bd0c111b1e35b86c68d8b1adc36243cf874a0f3a155c1c70555075e0e081d6836f064c0db41b5832606d2365c6b70d950ef61d183bc9a6f178469b4c6980ea31a2686c0711a1931ce1c88c7298ef1ae463b478d80f21e32627c3a3189d309629c8c2488a311441de4d5f804e16140fb4d5d8272009a0f5c5c7037e32440f54d5b80d6070c10f828703ed0f2e1d284b1079535660368d158bba310a186c40d074a13141864c578bfe18aa39bc5c50e6e315c6584d078b66341a610c38d18411cfe3ad873e8ee3081c68a4737837e0e7c39b877103d60f0c17084b102a9355e035821f013d35561c783349aa70bb41ae4d51808610640bd4d4f8dd220ba661c207198535361038ca3192332442f74d4783860bdc2f181f483f3070c0fc81f705da0a0a67dc1c319f530be10e8c2e8d5701642f786ab1a89308e611839a9a870e7c6a147bf9a8e1cda382c7a90f2a1c1404444a180f21efa249c4a109250ec61ce83b09a97165c2f74d49837e07aa68ac1bf0b8e34526a3c7c70dfe0222650c21d05ea0cd22b4c1bf194207a2181c07503860c0c2b44c2f838630ba6a2c02b02d6021a6a1c4b5078530be17a8c2e9a8301cc61c4d3f8b2e32c267dc5e319f51aae35587069a7b1d9c0434d2d82fa34b269dc1fd0bf134e639f85770eb61e8a665c077199534de1d2807709960f3a660c061198134d629984a89a6708e42fa4d318bae0f361d2806d07991f0e10280590b9e1f0a697c169056e31ee10282e518f6328a387c7c70e1d05fe0bf8d2d807e027a695cca30cce1eee39f867d0eb61eea694c5810be5346e25a8d1a9a4f16243244d1b873e081468d4d258d82)) (q (ReplayFast.packedGroup 6 0xb42cd87c88207040c3374d7d80b235f2698c41b1a6136ae01d85a7076134a6034810102e60552685c5dd0c890aee15d81ce99f708a416c4c9f85c607aa533c06f01cd1cce2d3873294ab3aa453383d914a91cce01d87328ad31744032864d0ad1321601d85a71909007600e8c9e8e670ebc3998c8499e3104c74c4c9b8b4e36aa09bc72d0e2a04da53ec599075d29be1fe8e9894a30ff45084a138bba1922508c44f189d02560238094941b012c72e4a01809e39721aac5a906a927fe03880f886ab34a41aa4195832a261232dc5df051233da286ca050422285a0cac9ff041e285a0a7c14f14f905462ec8a5c812b16d413881da807b025401e8cf1140100f601e8a0503fa07fc0a84095807a07f45028a17041a054201ec1fd0a2a146c01e815b030605e42868095038633ec75384d119e2026463c8a5113ca28345098a2500c61e2a04ac50d007a07f40ca85a90bf2025468585f28a1b023401e419583fa3ad40a8c65b13fd053e7528a6e807b07f432d803d032a064c4f2806902a2053c17c82f513fe143475a465b80823972286c5f90a2a146c2078423099900f601e85ff01ee284432d8a1c86ab16a4317408f8b52372a01ec08f007a010c0fe851f0a1a03dc22b83550af218ac367833686ab023c01f804103fa0d1c1aa8eab0b62326a755c34706aa18ac64d8013002a39cc19b408f824e07f428f850d01ee3acc075808f013e03c46858eb91d76115c755862f052a17cc0fe8d0b03ee3ada755c195032e3aaa75dc5150a36106c20c8ea70806133c0e18eb516353ae60ca81970b161634013408f80d63acc0fe808f0bf23ade4ff8eb59402080c50b4eb383fa3972758c5db0c9139761348e5c9d5f1d9c6a24def8b7237ba389c5a505761c4a2fac5d70b5e08b42fa47038e1a1c0a756c0d1010136ce2d3803b192b3254642470f840202122bac07505ea07ca097cdef03ba0b2c25440d7837e1c3c32681e903ce035c2ba812f0dd5043603c8db28017002c0864a898bba33da535cc311a9529762d485f48f830f943e04a5982ca12d470e4a5194a22a241ec83ef14d529465288a5d07c62962544ca8914dd3aae2be857f004d3a4e2d98043082a3a4a744ce8914112a261eb8a889d530f7c1f58a5099db17fc6764ea7832a065c1d18043004d3a961ea8a5c9d4717642f942258bb208942f94e3d8b5238f43174e77809639da750c4b11d353a7e2e986449d3b1c04040408b8b66022a659c04d1965022e227808a9d37016c1e14e998b663a4a74bc5c30bdd385670a80849d2b16cc2088e93889e0ef2748c20502de021a685c195032e342a747c5810c651cbe39781cc9d1b101468a4e8b80ae05740404e89941a0f6450b4e879b920eba687c4b105c2015c0ae8d0e9d0b17640fb4e83898a0c220d4c12b03511b3e29a836f0d9d1e2e259878b19d530862f2807918413a06059819e9ceb11c429180b3033e1df473a4e7f8d7a39f630285209cf7149471f4e798906135a73bc2d31cd939d62918e3a9ce71a0c3448590829b0e3c2aa814d037109762aa8143036d06d62aa81430371052e1c7814b0369096612e833904b139c65f28af707b62fda737c3750d8d395629e8e54982314f46084e6d8b72077a68cc1191a3139ae1ca84349cd3031c3b64e678a5e153c2b34c1186ea3042732c0c70341398e2f181f49cc301c40f9427f847a035413f4e5f88fe141272ec5b503b538b606a846b84fe38b42354c3f85ea01d461f4e5b8e5209fa72cc07503e51d2e2da81d88e531ca43a54e318a5638c272bc5b90b6a1b2a12dc23d04b539561ba8c3683470dd40d14e2988fe38a2729c0eb0159392e29783730a9e0e4461b86d5086a187c72540b9818202e40134e5185420b62722c47f019218a47224443885e110a727c54f0ac939362db83bc8a63177c0fa437186e214c2725c5db0cd9389624381068a6314c47124e498a9203540d740c5818a1db2723c42f08d539166b2845a9c871bec2354e358aa205021c9c3931c6939062f083c89c7f042c0ce4e3d8b0217c2664ccc902f538ee21784448247048c6084e398782301271bc48f0a4138c62a68e309c6b03846624e3389ea14ac2b24e3189d21592717c5d30be938b637e87848efb1df438f4e2b8b720762714c3a70a41389e3be84449c4b03140d24e23809a334a710c04b03ad387e24085f896b314c40d24ab380ee3112558cb59156601940318ab095672d6456a806115652d6602b805900b62d6270ec05907ca17440438c8f078534be2078d2e9c37374c15a8c5a8e5f1cbc0444c1d80de307270cc5d103d1385e08182aa9c2b333c3d48d4a9c2701640424e118a9e1b52707c0731a293836017816f1c1734f426a4e098b761044228429180e20a42703c5c70bdd38160f482750c9531f62e38c7c9c0712c41e44d27846e37022c1c5831a4d380601583f1076104d602381da81a31bfc38a864d0e0206fc6d482e301fa15d40f380d1026937fe15981ca9bfb16bc1188c8c9bbb012c6ee466f8cde0aaa610c5bb009e30826fdc04b0b720b4c0ee4df9805605a43e446078c0e09326fbc02f010d37d601480849be700a402a80849be3131c1ff8c789bdf08a416681dc9bdb1ea466780849bd7130c25f85208e271c4c0e74ce5999e33926f4c27b1af9379e0b780889bcb0ff42284de382ba021a6f0c5ad0826) (q (ReplayFast.packedGroup 6 0x3cb6170864d19dd3cae11688f48e1f00b43874f2984ce363a47ac26711e932762e88c9c97af0b847744bcf8cfa15cc6d44add96ba2dbc1008ab895b30e4c3244ad1979e2b4456e81ff15b12f3e5eb820b040a2f3a5ebcbd304022f5a793c5330949226e30c889a9b9b18746e64f258c461a1c3654e4381aa390a569c0d515a53af60388e848cdf083c3374eb384963af273dc52b1d650aee01b82ba844b16ac112436786ce39ea39bc0650e6d035e02e80d69e37131c78d4f2395c60fac57c419f86d2067a790c017001a03326afc1c31abd122e087848a9e3f126416c4f1d86fe3aaa1ccc39906b93c6e03b83ce9dbf17942c84ec99b3a2b8c7648af89a1334242564ce386de1b2a243c44116210a8e24382a2854b0a946714be387e62f8a76bc16f103936766ce8be707b62fe2769cd9d15c63b261ec8aec9b3b0f9c1f98bda8c6716d4319448b8916367275ac69912953a9e1b18361108d3a3e1b48eb49c6f0dbc73986ca86070b9445541fb8bc60c0c0fd4d09989e0b6a061c0c3004d0a8e1518d089b3b0a8c6ce4d478af23a3a5e6cd47179a0cd2415c2cb1055338e3428c7e8cf719ec5ae4497892e38da5fac36b1da52f564a388df1d6e214a5e8cbf5180e0f9c57a4bcd87221b6243ac03f10ea027a5e5c3910d3e3a9a090c12103552b6e1648ec8959f1ae41508ce2959b061c165818895972b3c56d8acd0406083c5654adb959e08441038aca959b2b341048bca959f2b3c56d81ff04162b2a56dcbd504022b6a567cbd1179a081456744e1903e138445b4c27976e2eb432c8bb89057313c16684aa834b309c76b835c818f031c0d246c9872e1b22157c0b30c320aba3a5cd8f0e9632dc22c481983222062094c1291055206629e8ede8d1f16e4347412982522062783c39703221ae41ba8c271e0d345e2e98d168d93064c35c8c270d9139ae2a98e6a9e330c744a74545870e151278bcb0b196e2d72338c5e10ce10cfe11e8365067d095e3a2833f0562095a772cee512490c4e1898ed09e2b16d43154ef9872e1ae40c98c271df230da789ce7f1d610bae18a82ea9df3187c77c4efb929e3bec49d4ea785520c1a35ac3731d4d15162a286b49df70c4c492438186f60e0449e4ee5929e0c7c41c4e8187223b923a3c5d70b210abe12d87471d01095615782549d770c4c49e428f86ba02a614780a8867731dc7548c131d610a062d781dc84fb0a0419d827c9b230e1475d467f809e364233dcefb170d15be33f856f0cf53c461b0825699f733ec16e4ec58c823b12787c5df0c89152e2a5838b03553c361b7868b0a6a1b2a16acf0900820b5249bc937129d3c2e32e89969117266c3608996825304b4094888a8b1316242c086ac98770ecc61d4f0985aa3c140ed462d8b6a18b235ac6990d69324e35e8c92956f120c27585330766129255ac977129d181e5618ab704062ad2054c0a90c0d3c1e29e81911caa3be42ff8c768d9314e4364861d1df104d6782813505a93c1616a85b905b13c0e11e8ad28d87149c30a86c29cb73bf44a74dd58876375256bc5e10d512b4e31d8e5a95972b4c565820d15ad3c0677a8d7906113bfe28c850b094d3bb67768ab916de08245c34efd8dc625e23e2c5470f893bee1018b6e9df31adc7548c770aae176c76f458b8b0a162c3224ef787b22baa77ac2a106093bce64685f30baa1b62286c50d13093bc62f1807103ed3bbe777820b040a2d6a777cab703fe2ad2776ceed040e08145614eed96f2084455b4eeb841a2d6a774c06b1a053b9e1be89109dc7042477149778dce25da772c6a50db121161b1836110893b8e057819a8c13147c3044ee18c8631aa76fc3a90cd935761a68272827f04fc6ae4d73872e033c6b940e5982e06aa071c0e501c51d1e3a3871e9dbb231c18b893a9db701d40fb41418aae050276cc54918e124de49d8319107120d62bc8d16903320d4099881881c7038c0134875821e009a415c82b126e04ac43a4675854a19d276bc2a3004d3a5e29983b31d2e129272dcc6f0712396a761c6a31d853b561bf837b10e923d60238d988d1b0df41bd88f48b7b1a342de4ed386ba309c12385909da3305c1cd4ecf86d60b0c6d84ecd80d607ca765c0a904993b26161835c9d8f155c1cb86d89d8b190c2c84ec38d3e1642760c2471b993afe2a381ac9d7b19046e64d8d8eba0e6a1b6c0471b19048e1b681229d7704cc2a381aa9d2f145c22a40d180c203426dcc2171b713a461ec8e989ceb0da473a4e4580b23a426ddc52f1c89325e10d8dba94ab017c64b45a58b2e3a5a15dc5a50575053e52a814e8353151c0d44e8b80563a2a71fc3671c7d31f61038c7c88bf0fec22f4dff806e37fa6e7c5ad1b9d37a602c8de89a4700cc6914d958076365275cc0390761330e0af8cc29d6f0da47404dd5807637520a8c22102a138660328e18987f0fc467944d58072135229bc175187d048e29b81229be314bc7274c4b8992312a6dbc2291b6d1d8e03b8df0858f018c3b142718b6a09c2081c2c70205363e0278d8e9cdf14f47374c7980f231e2357c04f0d5d3a062948e809d6b14a46118e809d67154427a85648f8b1f140d5400b814600c40054eab8a8e04ac0d54ea98aae0e5c36a41a58a760692753c6290d913a96020822b1cb909c6023827103bd3a662cc8cb11b9700bc3d38c35076107ee0fd81b88cdf) (ReplayFast.packedGroup 6 0x3ccc0fe899307c6344c4ce873b8bb61cea1d5cf3304560eac4c787958bba1cee38b8998875707f40e98f33075618b43d08a2f14e601642ca865114ea176c53c87c707f61cec24d849913aa1e5453b47a19e6616ec1d186bd0a3a0d6c289850b038219c42ee87a1154619445e247a19e6617741d587a1153a28e42ca80590f8e0fec39d849b0932277c3ca8aa08f4316ec1d586510cb21e4c5408cfd1bca1cf44da8ccf00521e84546849b093227743ca8a9e8f430fec72241d383a628fc79989071482175c2ee87a1148d241e483822d148d241e0e98a3f1e6608ac4c58a2b00b207f41f38906922f016435c87a50c9a07a413a864b1496119c07789bc920f16fc35c862d149219445258cdd0f4a193470241d383a629041168a470456262c0fe8e908f7f18e4483458b8d72162a0e9c6bd0d7607041d281d3148e16bc3a341d39456000c3df8a4f074a074c2ee87a1949619443168a4883a716642e7822b13160e7402c81bf03fa1af435d86b9038216442da85b903a6292452687a10cce1e9c3d2879f0c9a17f40f48a4b04ea191a3dfc6bb0d72132c33bc5e10d4d000e1a88357060a08b40018a470cee293c35d86b90c5a30a41e58a488f771eb42308a451486194474a8a488cef08ac001898b145601644f5822d148e07f41a4835719aa1cf43268ccf0f4a19dc3dd83fb07e6291451f849b1e3e1aba3ddc5a5149a39dc4e8802b1bc51e8635d86b707e616943478a4c8cef08b40018a4703fa08ac4c5826914921e841f3867714811e8634887bb0cef135c1e5c65114950b9e22083ae800708b411581fd000619dc1738a3513ea01642e78cfd02c61cf466787bf14be00bc04383d31e061f0c15683cb053239b40ef8a990af2380c3d043cb801a012c4ed83cb19811efe1168a3502c60a6435782ad0f850b9e00182e70c5a1efc3288a368f7f18b433b81fd00b233f439e8ccf0ca227dc0b187c3055a1efc3ac8a608f7f18b40fe86af04ce371c4da4793946228b45178a51146d0b9e001867706ae0d4418281fd0b8618b41738a3713d228e42ca87bf0bde1e9464582c70f251efe1f3879389ae28ba173c62d0b860164651864d0f4a0b9c4fc89f719ba0f9c26b89ee8c5b1af435b862c85cf0164651873d199e058c17380888eb7099c4da42e782c61f0c156805919461cf4667875907f60f9c39d82e709ae298c24d849913be330c55044d78d7a1ae468542e78d22144c28c84d714a6126c24c82e68e7729b452d8a8f0bba3cca33bc22d045607f44ca89891306171c33b8717133217744c787930972272c1f189928e2f1af435b8651132e18b6134862c8cef07f466a864d0f4a08ac35e86bb0d720704799898d16b6263c1d285910b6a265c32886451331000e116835706a20c1411581fd0d761ae4001867715ae267233bc3a50d7a147435d835b0a26142c35c81c10cee28d44f48a3d00ae058c2f086711e661ac42dc8a2d098a28ec3ac8a330e761c0233bc0590e2e178454d89fd0ee2058c39e8ccf0eb2299404483fb1526126c24c86768eb30fcc6fb471780b20e9435e86bb0d72070479985910b2616e438b87590f7e1ac4262875a8f7f327c4fe475b8d76144c35c85190d5213423acc7170d761ae44fa8a9b14be2a640b186b1005e021c262870115161cee61a8c3e8e2f1aec35c87171536297c35883f1098a2a2a38bc6bb0d720fec1f98a6514b613143584003845a0d5c1a88305045607f435d86b90f7e3ccc0018939122e3c0c3ac86b11e6212c438b83e707e6294a38bc22b1396263a001cab10d761ae400186a91339000e38b800313d91c5e35d86b90d5227f2001c2e302c6000c3ad877114e1000e35d86b90e761cf438b8ccf0006021c258802f0d6229924f6c6bb0d723cea3dfc22b156208b41ab8351060a07f435c85bf0f7e28d44c489e9145e28f41f389ed0dfe322c68883c293db058c1f380888f7f08ac11681fd13da176c54d899d13fa29e41f3877102c61efa4f6c22b156208b41ab8351060a07f435c85e71e7a0b8c4c189f50ad627bc1f385bf0a26146425884cf07861dcc3bb8c350f52352c4fd849913da166467c4f3d8b7e08b411581fd0a2614646a4873b0e7a1c5c66787771e7a12c42678f4314e227bc4c78cc102c6275400183f30936294a7a1c22b03fa0f0c4e583e713ea3c0c66089e18936276a4e5c22b03fa26544c183d91982263424d89809273267453c83db14c9245e4c48a2f07b628b23ddca2b13d629043c98a4e8eb31d644c98a6d07b6296a3acc759131a0f94529475987ae0fc44c7469b9e86296c1f58a7a8cef278c6618aa485cf3cc433b89e9145e273c51d82e709720adc48b467785ca19dc4fd89cb13de165c15b86670f7633ba33bc7710e761d6433b84b914ee330c4ea467785ca1adc6608939122e1a6c33b89e09e870fbc1fa8a569e83131c5594f3f9e7e0f7c1f58a529e7f29a41ec8a569e7b1ae42b54f3b8d5228f279cc5e109961ac279bca4100ca28aa79aca3100ca29a2327c5dd0c9d3cce35e86bb03820e8c2dd85909e6317142e38a2e9e5f2a347498a7a9e0729c452f83db13292f3e2af8dea96b716641ec8cb08f6b16bc116826903b11d5e303820f04122d6a3aac0d51e0515c6017859f076112be034803f095d0c9617183250eaa1d5c32685708eaf1d5c3aa87b50c9a2f3a2b9c5730cf9)))) (q (q (ReplayFast.packedGroup 6 0x93c1e98c4f0cfe29442288a95136617f42f58a8b0e2e15dc54c4717855a000c6fd82cd13b6291c327c16b0f8515de01481bf086e0ab42bb45eb878e0adc0058a5f0b760f4c22889b300523ccc2ee8a9714a22a542fe80031b1e07044f08a35037e144c1d2850b0d7a14741ad86711536313c21b85bf0cfe0ab41278499153215de33380098cfa1ecc3db86ed0e1a002405a43c780160fe41fd83c70bda0e941df80030d7a14741ad85130a1607042bb85bb0cfe3ccc4f08671055a17742f5865715062a3c55184991542199c33e87b30c9a335436b89f88c7b280454045eb8f26194451c457789ae298c32886b0878f002c1d283bf0d7a14741ad85130a1607042c985eb0b2a278433887930d62000c1a883570cfe193c1668499060e29141818a9281f7002c4c68f330bba266415b87171329002e1d286bd06b2147435d835b0a260d4428586b906ae07041ce800b0b320fcc2bb89e10ce216442df85dd01f6014c03b807300da0f1c4c1830f052625fc4c4899d13320ba413d81bf11e623e40f6863d0d2634e207dc00b07e607042bb83d307de0fac07d86bb0d7a0e943ca859093eb18b44cb40fb83820e9400183590a3a0d5c28c804103b603ec07b8a7a8e7f05fc0c182d88aef002c1f783f307a616e42da85790b320e7416f8da100a601dc03c806d130626244c98997133625fc2e384d7133217f413d85770e0a26722bbc1bf0cce0ba42bb85cf8e7e07b2005c2b707a6173c4ca806d1b42000c15b85cf132a0f4c0368041074a0d6428e83570a3207044f081db03ba28d40058a7f07d22a2c07dc17b02fe041c01380b91ca5002e0df82ad013e056c1ce83590a3a03b407989c5136602b402f802710ea03ec00589da856f07042d782b68b9f0fc41f6839d07a6000c53f8a8b13f607443828a991536168c33386d713ea015c4fe8d1f146a0ba42e784d701de271451a81bf06b20d4435c8a97052609ec0f688f90e7218f43cf49fd8e0a0d441ab87d1061d27ee1e986d7148e000c1a8835713ea27ec51a830505c6081400188aa93f7347c7418c7893db10b462149e3805e2cc24f0c6bd0d760e9476f4003842a000a49fc49b1e3d24e661887cc84e30b4c13849078d761ae42f186a6800708a400147058d761ae4382474787b21352382c5e10d1f1314353464f8b2a165c54f8a8514a229da265c6bd0d72193a0e8c6bb0d6e0742229cc311c0d074e37f8c8b1a2232720e8c2cd0d1d05de23389c508c203bc53f4003845a114c0bb81d3000607f435e86bb0d7207043a38f3314be0e7438283a50b22164c2da85b903a22a5454c890709961a9a483ca35037e0d4435b8357060e2a6c2e782e519fa199c39f893f11b218442bb4705845a05dc3a38f33146a08ac0fe8a711e061c1433bc6bb0d721a9c35484b105c219da3a3c45302ee08b451a805903a6000c0fe86b90b7e1c142f085db14e22a5c3a3856b05c2352439e8ccf120e26cc0148a71045607f404280811e060f940b489e11515241e54b8a7101d2119c4e2474789621324545816f1c3a119c01489c501d226ca382c177045a28d40e9835106ae0c1c54d82e50d6e1ae44a086db127d19de66f8c9c88a705dc115822d13290ade35e86bb074a1d1a0bbc1d3000608ac0fe82b702ee26244c6859908a6263c33b800100be25fc3828e0707a61c5c70789988e0b08ac2cc87a7186a1c14263899307de0ec2382c07704561e5461c46778456114c4c785c703fa1aec35c86770f4a19346518d49133a0b8479c46778456114c4c780770b3231f44c984c70cee26743e383d30e2e346c4cc46778d761ae433b4453845607f45ad859907b201943e3899d0b8e1ae43d2864d191607a46a483c304ea0b842588cdb1332119c230897f01de26420bbc2b703fa05dc1f38e99141505de15b81d3000607f40e08177145a294c02c845319fa19343d2870507f20fec52b86d714b51c162e38cdd0d6318b4530445394a61aec35c8a6508a6132c2f08d370b261ac41e98d7082ef074c00181fd0b320fcc38281770f9a30d43d385ef1c0e3cc41e88a3c8f9b16641f98cf882ef0fcc2cc835106ae1a442e183070bde1e9c3d28c350c9a33f45178a3b00ee30fc26a8a33139e131c080817702a91c160fe85b907e6166435e86bb03821c141d285910b7e372c2f7470587e616645178dcb1c0d114e35e851d06b6144c2858a6514a60e9433843ab9a7a33e215bc1d307560adc49c870500061f3408081fd120e114c39b85950b2e18b454f473780520f9c70387c90f52056c0b78ccf0e6e37cc03789c28e0b128c3e6445383a60adc49c84530e0a277e0b78a1488a73ccc35b85950b2e26e454f826708a6351a382c1fd03a60eac15b89390f9a241c1f387051c0d241e1f38a3302de241c01489a904ce39dc51d87050f59241e519816f13da1f2413485971cee28ea3e6c1fd0f9a273c015862d13d91f364f783e71e6616fc0fe86b9120e1f341f3802b13b2275c68989e30bb611844ef490793de3ccc2df89fb01ea241a4fdc3e70d721f363e487cd0b2a18ec13a864b13ef18b454e49ef82de05a44ec49ed946628dc0b789cb8b2a1f224dec28b0c9524e624c834906ae126c67d82990d5d241e014802b13411cee0378736856f0eac11581d31312241c24c80651e6608ac0fe899b0b2e126c4c082b70e7634ac4ce49078456) (ReplayFast.packedGroup 6 0x2252173c03505cd07b60018a0c82cf000c2d7836d000639744da40fb8006002c25780fb012a286a07dc9ab1366268c0318c9f08c203ec4d48291136d03ee231899e81e701944eb80f3003e000c45e40f3800610ec21e89dd012a2682032c06509b2000c07d84d908a1001e0b684b3000e1e2a076c1671b110196005835903da03cc07683c314b6291454980650422081c4c98a330bc6358c6ad8a8f08ce270a032ca451526165c2e283bf0d76144c35c85191a961e9c3d28c350c9a322c3a38cf913b2264c3ca80650ee207ac64e89f305c212c469443c380060f0c35b86b911961b6c46443c38786107c07681ed0c5a19742f543c380161adc35c896312c21b7c4a243338d6e349452440ed81da2862182ca9505ef194c54b413581ee2652079c1ed06b203b4005800306a21ae41ab80f314be2a2c5238a99153637ec4ed80390c5a2a542cf83b10eca322c09a82f7146a081464e899509620c1217bc5b90d76002c35e81c10bc6241c199859109da13ac0b487d2826b03cc0768a990b7218b454a800314be1474285836d1366117422088bc81e71ac417b87a70f4a1ea461a8ccf026a28840f683590016000c0e085b91bf60f0c0798a65147e274c264841f131a19de02d802b0b9f05a404344c98c9a1af435d86b90fba22ec2c885e30bb628b4531863f1c3103ce0018dfb00160ec43e68039006a260407989a085ef04d42e281ed00160bdc2f783c3800637ec2e281ed06b2002c2648a4f147e274401c83b10eca322c2e78c4b120e27ac25880630785173e2e283bf0016000c1a886b906ae3cdc51583c3041212c44c583058ad61c5c18244c98422081c5018333800637ec2dc800b0d7a1aec0e080f7133a260462585e3120e260c2c884eb09da057c3e942f7801629342f78211066507b61ac80ed001607440f68a99154a0bdc51d84c90cee176c32b8aa089930824199c0f7133507b61ac80ed03da2a6c32e862d17890bde35d86b90bc60bdc35441ed8f6e03b400586bd0d761ae419981ed0b8a1f0c35386a90962132417082f70f8e019439f8c9d0c8e1de413a85ce8f8f28b44e789e909aa018c67047c38bb61edc00580ed066607b439fc65d0cae27da0f6c6b914be276c26a87650c9a322c39f85bf0bc6176c51a8a9700ca327425881ed0ad51cfe35d86b90d4e1aa425882f7193a28d2199c0ed0016000c35d86b90d360b2c0c08e210b2615e42da83330d4e0bdc25880f70e7e297c4ca8a95146a00bc64e8773186a099c1d7844113651cfe785873f041219da3dbc35901da0efc00580030d76144c35c85191516296c54985c503a22a443db89d90d3615e43538cad0d511ede1df86bb0a321ae428987cf1466019426a87650c9a322c64e84b1185a15ac54781ed85c218ec0f647958f9e28ca3c9c209116d04d609a8a908b9b00bc0424455860e0814643435988aa03b42e68a5f15162a5c3168a950f2628d43ca841f132a00bc2cf800b0f6e185436083af15321d940e8864d06b2291a3dbc6b70d7225ec37186e1090225423caca9500161adc4b0800b0a3a142c35c86db0c2e1854472895b04ce11722e6c4550b9a19744fb47938d7a1ae478745cd8d7a1ae43258c2b0c8a09d42ef85cd0f4a1e4c00586b11962197410480f713e917362e686b18b32165435845cd8016322c32685cd0f2601943e38d7d03da327434c80f70006147428586b70d7226344c5862d06da07444cb845d12fa222c220896e8f2718b439fc65d146d1c5e020841f02f5115632b84548d37012c6ed45eb949208444cb445581da194c3168a9488a3146428584a481db03b420e83c78a32142c09a84a486b3081467e4135800603ee6fd8efe81db03bc00185af1c5e287c23389ba8017002c1e980ec8173000c28e850b0c5a23d422e401f800614742858457012a1152005ca19003e002c1f389868017002c507401f803e019c00583d301ee03ec08380b90b5e1e8c09a83d51382119c5414135937e119c53141078aee313a05ccf3f017103ee07b800b01f616bc2dd8f3f14e103ee0058ea501ee01041e980030a3a142c0ed826708b6313c79f85f914e103b600185f8803f010400583d30006027c00f83a30afa16140ee80f707a60d241ab80fb1e7e1cfc6668a710173297c1ea8a7e803f0f4c0018041013e0d6428e834906ae041c076801f08a217ac33f401f8a3a0d6400183d30082041c076801f013e002c1a48357038203ec0bf8183078e02e409a81d6878f14741ac8e53020d03b607980ed0159041e001804107a60d5c28c81c1004e041c1e3445187a6000c005851d0a1603ec6c78c4f0192116c2fc860b08a21a6c53483e314fd1a6e1fa83dd14e111465368a8b07be3cba1e3c00b07a614742858ea501ee03c422d8c4f01f703ec1e38a6d07aa29ea1e3c3e907ae29a207dca5314ae0f7452d400b87a6000c1ac851d0a160d5c28c81c1074a002c1e380fb008201b42288ea501ee03c4075845b015a313c013869b020f05ec0bf81068bd7126439f4451856e297c62780f70aed0f1e00582b7074a0f4c00186bd0a3a0d6c289850b03820f1c52f85bb0cfe313c4f08671146a2a6c5008577152a11442ce8a9909321c5c5454577800614742858a011e52116a228c3c7056e002c52f8f330bba2a5c28983a50382142c35e851d06b616ec3388a9b13c228d42df80031b1e)) (q (ReplayFast.packedGroup 6 0x74454c80f3152e02e42e5806481e70e9435e86bb0d7217746158590817327142328a9680cb297c2cf839d08da01cc0328a970bfa1bb43338a9b0bc21c144f640658516132a00ec01d004b007c15b83a5012a002c35e86bb03820ba45308a95005e019454e85dd0b2216e454f8025146e171c10480591c290096174801f00ca2a74001802480cb0ba400a801f056e196454a401f802a11b400f806501720f0c53940b980ca294c05c8a71002a11b404a807d0852007c00580030d7a1ae421d88b3041228bc787865114e902e603280b8812b025403282b701730054236801f0d7a1ae41e18a730caa114204ac01500ca025453882e90cbe29ca04ac01508da007c07980fb012a0f0c4cb4095817204d404a83c685d3005423683b0826b0e9435e86bb0382298453185b50bba164205cc65900290256020801508da007c005800306a20d5c206830d017202540bd8d1f087a279c4978a0305d228a204ac003143602544d340fb81e60054236801f07862a52079c01d143102e6036840d061a027c0bd81830611009603c8cae804711944df401d8cbe005603280f308a6005409a82b708e1005622980fb00ca002c00182f714a629c41ce859f0b5e00546ee81d113aa29dc26a87650be616fc2e985d50bb229d453c8a2f0bfa199c0df86ec802b0194001835106ae290400a85d50bb229e45178307040a0c0a00ac065148216bc07d86bd0d7607042c880150b5e0194529800301720db43f084411359005600181c10d761af42d78591002a36640128023003a01941028a2f052a357a22aca4106a20d5c2ea85d914f2115451742f781f60adc22984d705ed11c607b898e88a7197407d44519d3e29d207dc62d143503ce00f80f307862a02079c06514d20adc53f858b01f6290c0328a69056e29fc0798a570b32002c35e86b90bba11c43238267051226bc518845305cd03ee0328a69056e29fc00180fb146201e43288caf150503ee0328a69056e29fc07d8a8501e6295c22885790b161af435c82950c8d114615b8a7f0b8e06fc2cc839d074a002c00186bd0a3a1aec1ad85130a160704338869b0b222a1c4eb85dd0cce135460a8a8281f7019453482b714fe0e9435e86bb038216e42c885dd0b1503ce00f80f3135e114407d8a8088e3084410389911ac628c2228c6bd0d6e18ca07dca570d6e11044b58a57088203ea079ca57003e002c0018095008e32dc54081db055a16e454280f30596275c26a876b0f7215bc30a80fb8c2e239a079c06514d20adc53f8003008e076c2dc8a850af202545408a570b320e7400f800b0d6e03cc22888c90d761ae407d868f150d03ee2d286670b861e9407d88970fb60d6630786ec81f7184430d87df0dd903ce521821101e22642032c065003e03cc1ac84ad14fe13241e180fb1502000c35e86b908e238841658a43040e28c43288f0f150503ee0328359095a29fc54080fb0b17194454140fb86b2019407d8267135d03ee1ac80651502093c07d84ad14fe1664079800b0d7a1ae401a844105ce1da4787870d146208244c880eb058e2702264c6bd0d720f0c540865115063c3c5188209040e26441178a42895b019400f83c30b5e0d6407d8065003e002c00186bd0d76070454084ad150617242fe84c90b2217542ec8a871462162c47a89ae8b1706fc2cf839f0d721104173876519161bb464e869312d913261ac8065150212b454180fb0b5e007c00186b906da26bc22086390ffd12b635e85d30d7219121acc6bd0d720d6474f83590cc61ae44de846313890ec600f83c286b3118450f42c7814602d207dc065003e1af435b82c714be16bc07d82c714be019452b86bd0d72195474f8a62858f019452b80f3000611842318a63137e0a44516820901d6263207dc62b14c103ce03280f3003e1af435b80fb1e2a298207dc0fb00ca03cc52f865f14ad07b6645864d073e06fc6778c9d0d2e1a6437688cd0c1e230207dc5af00ca03cc52b86bd0d76070432a8a630ba6162c2c840f380ca007c00181ed06b203ec2d781ed0b3e03cc01c810900ca002c00184ad1dfe0ec40e887650ede290c645870709922644020842302f61dd44f882c7150d132602d85ce895b0424238c50b0a3212b207dc0f30212142c28c80fb0b7212b207dc1ed0b3e03cc01c8065003e0e7c00580030d7a1aec35b86b9038203ec53f843b117e1f843ef88c1075e18342c887650caa16fc3268a970dda32642ed8a3515361a5467740fb83da197c0f6859f00ca002c001836d135e03ec17341ed80ca007c35e86b703da3c5454041ed81e604240f68efe87871af435b8f1483db019400f8003117a000c0058471116e059e27988c681f730d43d38b5a81e7019400f800303da03cc21e88bc81e707b400180f31bf6146428584a500ca007c1ac800301f61a6c16585b50eb6388207dc0031bf617ac0b383c3099203ec27988bd08e2231a264c4c9132e3a4454a44c98016000c04a897d099226ca2f5c003153e02544dc43c38b32168c54c41678096059c0018359887622f20f6c00301e637ec0258065003e2a140f68a7f0b5e0f0c540835908820db44d743598d6e1b0445f41ed800603cc6fd8065150a002c2e281ed150217ac4d780f106b117ae2d18a6b05cd132649c8d3e8787000c72e435980ca007c1df800b00061adc1b682670b5e10a445c88b30c36) (q (ReplayFast.packedGroup 6 0x12d42598b56803f129c72684a8803b00745d783e3173d00761fa83dd1745005629585628017231c2f6895e8007019400e80231486007c53d80151e6616fc001867f055a002c289835106ae14642298a7f056e17542ec8a69150e13341838f3501da1e2c00389f102de275c69489908047007c0114065802a02e41fe80f7020e019407d80f30006005433f80951bf63ccc00582ad0d6e1ae409788c711961b74464412f8422081c4c0898f1312001c2f1899c820f03dc03280f30006005433f8095059a37ec1568f330b760e8c00586bd0a3a0d6c289850b0382041c09782b713c219c44ed8995146a193c54d412f931e29c42098454820f01940798003002a19fc04a8dfb1e660ab400580b90826276c0038a9b0bb605dc54b40b981f6002c35b86b9017101960798003002a19fc04a82cd1bf63ccc00589d101ee262c032816b148e0adc2ea85d9082611545278f370f15019600180150cfe025416685bb001607044c58065148227841fe87931455019600180951bf6005433f82cd13a2262c079816b0016016c032878b149d019600180951bf6005433f82cd13a203cc799800b0d72019207dc0f30006005433f8095059a37ec00f8f33001611fc627841508260ff41e1810713a22924523898b148205ac02d878b01f6293a083c559055a041c0978981131e265c003899d0bb619444cc412f93de08443ce881e820f276c4ca8a7102da00ac02d878b09ce2a6c3c885e30e0e391451a40658bc628ac22f820900c903ce079847f000602546fd801f13b2005433f82cd020e2912079c0950006005433f8dfb003e27641668a45001603cc083cc4f082a104c1fe8993151629b41e189ef005608444e58a8c81e71adc35c83b30173257c4b186dd12c102560018015003e02542dd869b0a1614642544095803e005479985bf000619fc156804f0016025420a841307fa03cc4c58a47148a2934520859700b602e452785db0bc6292c5158209122e1eea07dc5db079503ce00a809507fa104c20a8349000619fc1ab82d9022a047c00f8f330b7e002c07985db0bc63ca407d81071336264c4c789991312165c076820708ce260c39d897e820f08442f1881f02de058c5488a6d146626c44f985970e6d03ee00a8f330bc6000c00f8a8b132a28d40b78205103d03ce00a809507fa104c20a80030cfe0d241ab82d9023e007c07985130a321334545899514e22a6c0b784b3106d03ce00f8003002a19fc04a83b307fa10541a4835705b2047c079821113be207a079c513003e146426680151e6616fc001867f055a1adc4fa899b133a264c4c785950cce0e7c259867d12ce20044b983590f65025600180150cfe007c00586b7142203dc079809501f622dc4b08211111503ee1998a4c81e7000c00a867f06920d5c16c811f142203dc00f8f330b7e002c15b85d30baa1764079898b148229245228a4b149e28ac1cf85fd195206fc3b98a4d0b3a199c3cf40f386ae0d442ea85d9060e03ec07988a7103a0c6445640fb8a2614642668989133a263c4c982e5096624c2079c5d90baa1154102805b146628f40b7878a812b0d241ab82d9023e291c545899502de20c200fc003002a19fc1a48357127e007400a80030b760e8c35e86bb003e326407980951506194431e409581e6005400f86bd07461aec2dd8c99009e3a5404a40f3802a3ccc00f85d91431007e00f8003002a19fc1668a0101e6286407d810701ee3c2a083c003002a19fc166801f01e6286407d84111402002c35b86b9020e28dc10488b90db622ea083c0f30cba286207dc003002a280400e8f330b7e19fc156800b0d6e1ae45428a31020e15dc5408a870b2e199c20c83ff132229a4104867d03da1eca079c015082e349c083401f8006005479985d50bb628041828003002a280479985db003e025600180150cfe0b3404a8657153a1b045504095802a104400586b712c1007e00180151402007454186511501007600a846d012a007420c8106803b0054799801d0bb6178433080031402007a00ec0151e66000c00585130a3203ec00e88c5116e0f14266401d8006005404a866108da00740838a010806007e0798a72803b007c00e8661002a3ccc00185df140228dc1038a4881f704d4258812f01f504d600180150cc22804546401f812a00542dd80030a161464117801e825f025400a84031a6503ee33080150006280453984b3178902e63338ceb194e19f200ec0950cc20054001801d0836280454a40958006005404a86610172280453940b9817211b400a810707fe008a05cc0950cc200542dd800303822804539899714920adc4f08a9504221e8204ac661002a3ccc0018a01132e025405c80f388c22a7205cca49132e0d441ab85d30bbe176c54a8a37060e2f141088302812b198400a8003140211b40838f330046105c54a8461153a177c51b820908ee059a032c6ff1e5a074a012c69b1a69008e00a85bb009e000c2858519025d007e34d84a8803b11b408380158006070400a846d012a01f400f82b7004a007408685e51a3e01e44f082e10b7232bc14387d1187210b425884c5017201940118a6280cb278c3b287bd00ca2a8423289c880cb01942328aa30b86339a032c651138d0076012801f056e025403e80150016070400e8a5f146a00bc2cf843b037e01641d787650ede1c1c0428205148e) (ReplayFast.packedGroup 6 0xdfc1e3460d8dce20320d3c53d034d181e24086348bbf16342c386d50bbe1b422f5c7570c0e2de41008b668bc71a6417545df872a19222eac58d0042157471440018b36381c0f587a7000236022e7c2b3189205b462d42eb853a0baa24fc2a3093d17262398e468b870d7c18e839a8b731a2c60c45a585ca2b7a09fc017001a04fa16cc2a106520b622cec24b1b99164660b8c6e827f154409f80dd036d162e350869d004d16162548cb3094915f62a986d08aef153c29786d500a610d22b9ce4318dd15be24085048a770fb4264451f8a9e192a052c02f07da01647434045814a011404d40538bb630dc2ff80528a3b01cc622451980aa371a270c52d08fe159a090c5410242156a228c5df051204bc0fa409b81363072225c09b17e9112604d8e36834b026c0d2413f813604fa18ac09b1d89038e04d80e28547026c7614277813630f2117c09b1ce5044e04d811282f3026c72541158136329206bc09b18d9014e04d866c804f026c2c840258136009a00ec3ed1ba900262e380590b36082c01680091a92007404383151b4a381a00ec59b19c900262e3859b04163242003cc4f0866112c28884371b1e093c33f801d0936001c0048d510546314c029806b00da019c5b98b0f16762d340db8b23037e00c407e80a3016a1c2406b86eb04ee2b4c3eb4009803a313c2238449001214746278433088e112c28c867e803b145c627867f045e00743ce811f059a34d200ec5bb003a34045d0822f157a0454627844b088e2e7c1fb881d004a03e46868b72822b05ac0b78b3b0d362e0200ec22f189e10cc223844b0a3e013c33f85bb09c21a6c08f811518a611445d08abd003a05e476b8b8088a3313c223844b08a1138604d822f0a22313c22380150862112c28f8517009e19fc2dd8003038234d416686850f3a164429d8c210bba3bb461384e1118d14ee55e801d02f2055c40e422f8136313c21984470892145c33f804f0b7607042fc822f013e009c151848b15661472117c06b00d208bc0368b73169a2e9400e87b11745001e6278433088e112428b867f0a7635441518c5300da2e7c5d28655174e17e4003453b989e10cc223844b0a3e19fc027800902f214667a082a318a6114603980f882f3000c55e8ba3042208245c08b7313fe36e2004c09b0932313c21884490896145c21b8d8f049e19fc15685bb038234043ba8b0f174a2af45d48bab0cea00a42ce86670b2216fc2e985d9174e2dcc2fe81bf001100960f08c4f0866111c28b804f0cfe16ec0bc8451004a340455e8205170237746f78d3488a3070428c806d00ce2e7c5d18b230f46114228cc09b013e009c151848b156617e45d14179813607842198517038217a41038025045e027c01382a3091605e45598b80804b3bb46f78024845f01b45c0822f0049001e0fe8007189e10cc224844b1b1e19fc6a8849b0546314c029806d00ce146428ecb9f1746197c5d24519837e10dc127839f0a322d4c5948b410a3a2c4a28cc39f037e10dc1278519164a2c4459e8b4f0a3b028c01880fd1b591466231865f1655001e62784330cfe001c6a882a318a601b4035806716e62dd42318b1c800f026c6278431086619fc2dd81c1000e12bc43a869b00da01ac5b9801d16ee2de45b78b490b8a03b2003c09b055a070469a822f0d0a164464c85db0bba2ddc59b8b6f16fa2dcc00e80068a17165c2b98d4a89cf012c6c944e5842a308226bceaf1c0105fe035821f02fd0c266bc830903e5132e0168057010d089e035822702fd132669187671be9131602d83e509c912d602c870e89670fec45b44ad8c7618e448744718c761efa1d4c48309d2129212cc1c904b1030e04d80bb018502fe04d80bf19a10e965a58ab902ba2ce21d1c81f114a0c7c457435b8022331a1abc09b17963b121a8c3291b45074e2a786d081370d5c3fb83511016026c2c283570afa17c41d283a306b6074c744855f0aba0ea21abc47106ad121e2308bb488e313cc04d446996fa2f1c13d8b2e88af118c596445588c22f1a229c467165d11462328ba68797032422b43c79da23c721e2c43d08762c521e1c47f1ccd0ec65c9848717610d6e1d283a31432282c1ec8a0e855f0da415743598c3239d21abc80b06a31ba43f740e181c235d2186c5250619074e0e983a507462e4c5cf83d9175d0d261f38ae086670f04234430d8ab61e241b342ab86fa0e6a147c2ab051d0c162398e3a834f0dd40d341b5872e06d2181c53b1cc90bde1b782d885d32e0455c83e7170d0a1e1ed8ac283db3bbc56e41d186fe3a3a04dc1d10b0a15f41d283a30be2120404d842683a30e941d181d1090210920e8c1d10fce07b46f886e30ff507b60e887e70dce1fe20e8c1ed01ee0e8c1d2828703a20b9e6ce83e507f60fc45ee42e587ae0f8c572428787460e941e985850afa0a1c76985f115f10a1e2be858507a60e9417283d7050d0b962be858507a60e8c57183a515be0f8c2f88ae4856f0fbc577428787de17c457741ed874a074400e41d3874a0e8c0e98b9107be2e5a0e9c3d507d62e8a0e8c3d30b0a15f42f8417787e63bda0b3c43f1731026e04d85f2826b10842fc412f85e2354a083c5790b0218ba07dc06b1a5903ce02a83f9010902e63268c8b1ade352204ac05b005a3252032c59f05cd007600e8bb7175a0f7c5d0402380462d3425b8baa8047))))) (q (q (q (ReplayFast.packedGroup 6 0x28a402785bb04520db40ed8b19049e00c404783d3189e125421b82b3159208241f38bab000e37ac28e8b2f1e82028c5ab8e8b0e0602d2159c3d30306027c07b806d176a0f7c5d5408f809e08a4015807b1782023c1048ac9083203ac0c1809f036303dc597806d0361023e02785bb045239745e2836d163237bc5e4807b17822d1c159808f15910ace2cb8059006237b42f7402b80f62f045a38a2517760acc56483fb00562eac20b8b8f098e15b45b6804f1bde13945e48b7d0b2e0824355456d80f62f040158bab082e2e3c2638bbb05662b241fd8b470b36083c2b686ab16f915b603d8bc105662b24107802b1756105c5c78b47177605ac1fd8c2f00f208740c38caf103a2f1c1fe86591769131e2e385c116fa2f1c03c845f843a32ba20bc02b175601ec5e08bbb05662b241fd8b470422105c5b680091b06173c5be85c105c22f1c144878c882f01ec5e08bbb05662b24108802b17560fec5a38a2509ca2df42e3845f199e1ea466e8bc514a20b463318bb480572d1c5dd82b3159205ac03d8bc107f600ac1df85c5082e2e3c0c582110cee360c37f87c916da193464585930b2e165474d8bc9178a12c401182d1140209a410a8b7d19de386417082750c76054c5e385ff0bf6192c364862e882f01ec5e085c5168e2eec1598ac902d60fec0158a25082e2db40278def1792165c3e48d8b04122d5c5be80750afd105e0b5866e85672eec1598b6d098e2eac03d8bc10b8a105c2cd8b470ada18b45c786710eee1ea42f7820316fa358c5e386590ca22ed47498bc48ce301ec5e085c50086350c5ab8d9b082a19b60758bb50ccf118c597462d841a360a2b6c1fd046a360c5c744c797760acc5b6841700f62f045a384c703fa087c11a8b7d1b0a2e3a263cbbb05662db403d8bc1082e100c45b820308371f445be441780f62f041fa841381ee2ed2159cea5178a01ec068cbc1011f03dc32f8bb481031f445d5407b811e2cbc2d6807b082e02045648d310f46131a040cb47011e01ec1598bb5165e020420985ad0bed0206015805503fa08dc1108b8f16fa19b404080d116ae332c209c46317550ace20b8b2f1bc2349c58c8b8f006204d4564866d082607f4116822116da0acc0e544138b5a18b203dc08f00f62b24145cb2f1a622eac2d6841b0f46108a03dcbbb011e2cbc5a3807d00aa00ac0b5807b051607f411b822d04422e3c5b682b303962ed41fb808308c61c045d58c4d0802073c2d0866701f1072e5be8b2f00aa378458c80810e021bfc626864d0396073c0e6824f0ada2f140f4808b08d10a2e59785ad0516104c316ce2f1a02131e5e3846188ce2eaa145cb2f176a118c338407b968e2eec0478b2f001a01ec5ab807717560a2c0d2843f8b5a104c717842388ce2f1a145c3e500aa07f411b822d1a8a118c5c78b6d0e022ed46268de119e237fc58c8253178901ee5a38bbb02d600ac0478b2f00aa01f4093818700f607f411b8221171e3ab45be407b80fa2eec0508b6d05162df403d82010bae100440e8dcf07ee2ed2145cb2f0bb201e46e781b1975606962318bb48143003403e8f2b014201ec2ec8dcf01f102867958e5d077e175c2008db51b9e001c62f408f968e023c037806700e601c45ab8ac917562df40ae802b0d0a2db40d28bbb0c5a0f942638c8f1939023e0478b6d01422eec0d2c417045a17e2050ca29144a023c5b68c511756108c5be804f168e03ac564802b02d60f941168e5d1e5636641408bc51632093c132825f098e1c0437f870b19163274011867d176a118421f8bc7016a0a2c05080e70362069233ec22d082617e2263c0590105023e5a3808f1a1a2df2047c0eb159208043478bab0802319c7078dbf09622f1c5da85cb0caa2f140478237171e19f466083f7098e2d5a347c68b01de2ed2345c0eb159208041f080e9096a118458c8701178e31341458ced039a2f12342c0eb15920804016806f00e62d5c5d58a591776126c24c8b471792057407e87128cfb03ac564802d0402016433680870dfe322c2588c9d0ce331445d5466d82de05a45dd849b168d199e6838bc4898f131c5dd465d84222b22329c653171d195e206841f090e2eaa329c20d16da3a945e286479ac610963288bc6881317a420480f7084910262048bb50c8e2df41018b6d1d4a193e32f8bc48c8f358c322c659178d18f60788b188c6708345b6462d80de01cc011462b8a22143c63a8ee3187518866088e6f093a37c230dc3bd089a111c2468520875700bc1d54611805e0fc4705460d87e238320aac011001a0552020c0411b5d16361088df880c301842c645b989da16e2272c00309c9139e00184e685cb0f94172417787d605da211c0031bbd0ea60018c96844f14ac1d442238846089a07dc22301f504d611c81348be314e47924233800608ca2efc6211d8117562048d5884af0d9412b458f8d6e20622c6c207193d161e0018ece8aff000c6dc449780062b6a1d3c3731df10d3e2a98c6b0b3a162a189c5530b161b520e3c60d0fd5071677181868043169c05240138fd61ba4009880680370dfc1898d9080271b8c35b85870b1e14bc408854f1cce37c42ef84810fe6004c1a783910baa130435640138b0e15fc24085f10a5e006c621801309c20ef4010858d074e1adc0e281c71d120d741b9862f092e1b12307c54f0869125e24b8564878f) (ReplayFast.packedGroup 6 0x1c564802b082a2ed400480199756118c0758b2e8013001c5648d31080600ac5e0400780122f0400c8b57000e2eac03b8c50800f001c0048bc100622db46ee8b8f144a013400c8b5707522df4102810109362eec0b781c114520f940208b2f00de011404d8b19015600a40448e1d0dfe12c43268cef05c205640d98492808300c45b680091782119c5e385d3045a010200cc00700122f0424d8bbb00622db46ee8b8f144a049c00c8bab0f822df4273821b00e2028200cc00700122f0424d803116da377403e812703122eec5c7816f009a31446ec8db5094600645be8bc9040a0c9415686af01960492018c00700122f0424d8bbb00622eac2008dd916fa375c5ab816500c21a1439a4061800e00245e08031175637645be820109462f242eb802d00c22ed46e781cb046e0ad45c74061800e00245e08031175637645be80590402128c5e4802d09362eec1fb80870e0231346808dd3046e2e3a018c009178200c40fe820116fa34342ec8b2f0083373c0d2403180122f040188b7d1a1a2cbc2318bb5044210fa019cd0d0ccd00c600380091782126c5dd83e5009a00c45da8de119e22c645e285a104a60252018c0091782118c3458b2e8013001c01583d300122df40208bab0b8a128c5e4803108222eec0198b6d041e19bc3d6816f02ca1e945c78b57191601d417a8ea118a900ce003802b006210445dd800916fa01045d585c507a616ec019807b00ea2e3c0768b5680632ed40048b7d00822eac2318b2f00e200ca004c009199e1ea4104802b07a6001c2518bc90b2e381a004c02b07a6002425a8b6c8013002401880068013082401583d3000e2e3c0048b6d0382038c05e8b1904ce39dc5e4859700c22d5c02280f5165e0f4c5da846301122eac0b783ff1775038e2e3802b07a6001c66787a91a96128c5e440bd80b20f4c6fa407b842e1a6a019c007009a28940198211041e2e3c2bf8b6c806701045d5802b017a2f1c22f8b8f00f62eec2088032817b01045d585c500560f4c003804d144a02f45dd807b171e08742bf8b6d01c62d5c0b28d43191e132a071c1c3000e0134080853705ea07cc0718452817b00ac208848680f7001c0b7866f16da16ec10a836d141a2c645e280291395010601583fd176a01043224067808a2c6202bc1fd195d010601583fd00672ed432d864e8057015c5b68041000e128c5e4802b00662b240168dd3189a1e9c39887b9056a126c28583fb1775015e0198ac900ae070c00384a3179201040158597009a313c24d87d117762eac1fd816f0b8a36243e4883116ae00a4088811f00ea2c6401280bd0d5d00ce02b8007009a01ac0198b6d0b7608640ee811f013d00ce0338bbb00ae0104015800709462f2403d800709462f246e980330c7901ee62687a70f5a0202033c05702fe001a02bc00709362eec02b83fb07c60fd45648bab176a3a4c2ea84251789015e020800709462df42e38bc90056352c45b87a70f5231346678057159208ac0788b6d163200cc6e940579bce2eea020c007171e01045b68031845200c2020cb8f0082015c10e8b7c80af2e3c02b80410056001c2518bc90b2e288c51385c7046a2b24016805900ce2eec70381eb0f4e1e943d48c4d0c9a333c0de81cf03d2021c15882b9070608f40b28c7a80af0104003823515920fec02b404180822b24015806709662eea033c49b000d015e24d8bba8083001c6968067036100ae00381fd00562e3c0188b6d041e080c56480fb16f900c62dd869a805707f4003804d042208341038ac916da2df402085bb023e0772003c0311756015c5ab802b000e2e3c03d8bc1168e15b45e4858d19862b245be8d63178e03dc2434057800e2e3c03d8bc1005603f43198056805700ac03d8bc10b2e105a02bc02b082e001c5c7807b17822d1c07e8b6d189231343d380311756015c2c68d4b15920f7c20940fd80622eac0038b8f005601ec5e08b470b1a2b241158d508063001c5c7802b00f62f045a38a2507fe00c45b684e516fa12645e48cc31e822d5a018c02b07fe001c5c7807b17822d1c01b820d00622b2424c8bc901fa2d5c661815f16fa386c2f2821f17ad03f678d80f70bba19145da403180ae001c5c7807b178203f45be8031001103f601583ff0fa1015e0038b8f005601ec5e08b47144a17142e385c117562df45e383ff09ca1d8c63c8d6305122db45ab84b115921e34624805702ba03f41708136800f01ec5e080070b8a131c5d54007944a28a40038b7d043a060c5b6804f0b7636dc272857f03b62eac038825f165e0ace22884228307001c5be821d0056060c564807b1782083c1594183808610640c18dae85670acc2b68bc88567001c5be821d005601ec5e08b4705761cb438a851d0b262b2402182b28b270f4c10e83e7175630bc68f8c791a1e2d5a28ecb47057631343d3807b1afe2f02003c00716da01ec5e082030a3a166c5a3856d17921c4415d456d893200aa28ec00716da00ac03d8bc100622b240218235056500c61e9807b1782080c0f0802b00b20f9c1fc8bab176a00c40068e8d0a3a1cb432681e901de11a228ec02b168e0aec20bc499179100c65378bc50062094c1e7c0f51631023e6f583ce806329bc5e2807b1782080c5a380370056289451481bd0e5a19340f48275084a177432483c90af6130c30d4007805601ec5e08b47144a)) (q (ReplayFast.packedGroup 6 0x8c564402b80622df40fe8009178228945148211041e2e3c0158b6c804700645e2801d00462f1c0048bc1000e195c2044031801200c45e0402380122f040118b7d006308241018ac91d4a2db2011c1fd00122f045128a29006200ac6b18b6d041e2b2200cc01d000e00245e0802316fa08245648409081a107c00c402380122f040118b6d041e191c564402383fa00245e08023195e1092018c00917822e3c329865c804707f40048bc1144a28a400b800d00e201ac03c8b2f15922eac1088b8f1b6e008c12f82b2804736dc0eb81db058615e42bd828303ea0934097401d803a2b240118a29144a07f40048bc104222e3c1048b7d041e2db40158bc50ca22f1c02b82890a62003414d82ed05e236dc6d8402b8b6a09a472e81d9001e003416482c303f20a0c2c0824d025e07ca011c023000e2e7400e8ac9005e00245e087a9199e00ac58c8031176a03cc0204031879e00ae0038b9d003a2b2401787a9199e00ac5d58df3165e0b7c2f28e1316f900ae0038b9d003a2b240048e911781008e0038b9d00122f042cc8cb10bde2eac0048bc10b8e106a00ec023003a2eaa011c41b00462db40158ea5178900ae00480d0804700245e0820300561e9c011402b803a2eac0038b9d007600245e08203186a313453e81bd086e093c01587a50c9a00c45e2810700662ed4441863c806707842ea82df165e017c01c403180122f040038b9d007630d45988412805700245e08023800e2e742cc8e06803b03dc336400980122b2400e8421081e006600c8bb4803b17e40158009800e2e740118b8f00120fc41f68031177500260118b8f00122df40038b9d003a00cc01f8b47008a37f45b6404580b2169c10084d6807f00cc00e8023171e00245be8ddd16da00fc11b8d1c807f001c5ce8bc9187e1dbc38384b480672f1c0198bc50bfa001c5ce859f00122df42e5801d00462e3c02c802f037e0e745118a27007e37745b68201008a2f2461f86111b2a1d943b781650c9a1bb437b81e91a9219ac0e78279067e1d4c175404580122df40118b8f007e37745b6820100662f140038b9d0b3e016416782370756056c19b403f80122df400e8007173a00cc5e2859f168e380402c802f02d633fa019c01d00462e3c0048b7d00b2001c5ce802f006608045b68ddd0f6a2d1c166816b179233fc26a4033803a008c5c7800916fa01640038b9d00662db46ee8b4709ae168c5e482cd0f6900ce0048b7d178e00cc5da80f5163229540778b2e806700245be8059000e2e7401784c91b86010458c401d80462e3c0048b7d00b2001c5ce802f177600fc5b682011a4e2ed42648b19003a00ca020c0e9165d00765dd8023171e00245be803f16da349c5da82370402001c5ce85d316c232345e285f90af6007420587650ad22eaa01fc023171e2eec2d782310bee2eac0118b8f046216bc6938bb5191a1152018cd271769008e0048b7d00b2001c5ce802f040a008c01887390e7a30d46678e45010e2eec0b48b47093a33cc5e4402380462db40038b9d07a60f6c2fa8baa806300245be820500b2001c5ce802f1b92008c5b68007173a00bc0188bab007e2d5c66580771776311c61f8bb5179201042cf8bc50f6a0b4c5a383ad1e5610f458c4041800e2e741d78eb9087610f45a38bc504e22c6201fc02316da00245be820500b2001c5ce82e31b52079c2e58275178e33b45e280651e562c62018c00916fa081470c827500622f14676863b178d00c600385711739008e0038b9d004600c43808c351b5500e65be8bc708d23712019c0e9178e370c597403180122df402c8007173a008c10285cc804700245be8205000e2e7401783d307b60fc45d58bbb0bae332c5ab874d02c60b8c70d8bc880130884018803f00462b240038b9d00122d1c01c85d91a1a2cbc02a80410e0230d46268033171e01146e88b6c808b082c64d40419b7a020a01fc023159200245a3816902ba2e3c6348b568047001c5ce8009168e00e4512823316da03c458c8d0d165e028c09a8bb5087a358c5e38023016a094c5e28151081e1182011c70d0ed219546918bc507a60542004c031001217640038b9d008a2b2401f841d080e2eec5d5802300b631a476d8b8f008218346318bc8807f00fc6e08bba807f01145648007173a00242588c7917560f6c2ec8a5d178a070c512802318d201d476d8b8f09ce00fc020816f16da2cbc3978066808b00242588223084234bc5dd84af004500260048031008a2b2421080fa808b001c5ce8c6916ae00cc3b5878f1b822eec1f8816509c500ce0038b9d1b8208945dd8c3f179100c65da80311d7a0434019403180622ed41448465178d002600485f8807f00fc040400980122b245c78a2507a601145d5840b00f204345dd84e700822db46868007173a169c564816f165e01541d5404580122b245c785d9077e011475e8e851db607d45978b570296058c0d2841d0312134c41180d5102d0116686803f165d01065128a2904162db40258d9905020a141628242807f119c1448bc68013070c035803f1d0a002425781010842103c01280db176a00ce3338baa801301ac74285d91dd2368c0048421081e2ed40198baa80633434597400980d63a14512823316da088c5dd8007173a0a5404083bf07ae134c45a891b03922382003c0091782001c56480eb051500ae11c8ac88013) (q (ReplayFast.packedGroup 6 0x46e0e08e9c821f043c08d8024856306c4488428b816623aa143cebb124d092e06680f880fb0dbc03e423d8a8610bc237833283eb11cc2a4823c83af0c5c41640b38a5218640598eb70efa0c1205ec0bd1071074e02f86d881db0a8416e40bd83ea00fc419882101da02f41258826817b14bc35b819106ea0a2c2a780bd1cde39542d8862f0bfe18040e985210b1213046f840ed905e0a1c41980ed06ea20840eb88150c321c7c29480b3085e11cc71342ab97ca301c1f88af6807f00fc14542a99d920b9c2d242a3885a175c213428b905e0a1e371883c807f07d41b9852f186e399c6f8803f04d21b3c198829901ee370465c881e84970abc40a41f590761b9c417406784f21ba403341a983ea3c720d3cc1706c20aaa081c0551b65019e081806704523c1c112406780ce08a40d3885308f2148c145853f09ba156c3cc871d0d9e092a0d3c2290206077c112410390fa089414382291caa39bc2d8860b06ea064435c852300ce1504151862f0c0617fc23c894b09ba04ac2ad81210f2e1e641bc83890f361e1c3bd86d306ba06a434880cf097a140422280af034e040c17e829311fd0a8e14380c504510a2e1ac88dc850f08a443e806708f2214c2a0894b09ba0c34142c6cf12310a0e1938ef485030d7c0e48f11067a0af213fceb51259019e03382798dd2251a139c535007613ac2c28cd683af208475b881480cf075c2ac8273044a154c1ca8e6b0daa080c320864300cd09de06d80df0049095629e8e55020e0952139c1d7052a1ba446f835910a50896374822484e30e8c1908828847b08f41c4842f0c7638b210ccb2704322ee2103c63910dd02e6026820680430804010406380c602e2096c3870259080e1148ab48173174405c412d825a178a000c2030001019e1ba806684ab0dbc02286c683af1ba447f86e903ad093618f835f0735075e4a381b103ae21f2125ceb71c7e234a0ebc6e903ad091e18c88d883bf14d41d341d7845208947548c770d4233dc009404b83fa075a023c1df0096011c0d342458a660edc25342438a360d7211ac5531d0108ce25384a90d0e0ef2118c2450159081e66984a30d9507fe33d81ff040e3baa0ffcb6703fe2de20b6cbaf1706081c5ba415782ae2ab455c816d158108be2bc8c8284570fec1f78ae084531ba43728952844b1b844aa42238a6a16e2035c53900d5088603080888287134426681471a2903f60a1855501fa32f210ec21d043f087c1ec8286843f2e8c1f98abc843b2e445cb83e71575086e021804d030d086613d8b76842f18fc47f41779ce205dc1a48bd8841b19fc6d384a484170edc79341f9848e09ca0fbc147027a00920fac79b06be0c7c6c641ed8e8a0d7c1be823d04aa0cfa0f5c293049618ba0f3c63b0f550776312861f004d076e31d85c8838f010c0c540c389f2030a00ac4f50029070e0e181c683af07b40eb8eec83b3097c132835c83af16bc77941cb8d763182055c0ab0dd5071e05586f2838702ac37a41c181561bba011c023076106fe67a8366836315240d841b386e601f20d8c63b01aa31bc37d85c880f314cc03c83b91acd004e2a984830a6a1adc3628c370d0e0d041a380131cfa10d20d2c53500761b120c1c35302ff0c3c154806082f314d436386c50686188c30e805f010631fc030416789ee02641d9847d0859057e1c8869f0db1052e2448674827f18ec1c4827e824b0204009857d072a284a055c1250155037609d814500f5036606e80d90049049637487ec815702ac40440fb88fe32aa055c0ab0fd9032e02b80250772129a055c0fb0ffa14b423f86e31026153c2b184f50dc6204c07d87fd08fe032c3fa839f09d202ac3ec8ce9156611d45cf40ab90061f5409280aa826f0f246228579001a0ef2092c80309be1f5207ec4cf0bc20b7a07dc0fd01f6136409280ab09d2200a055c54701561bc478e412581f613d43ea411398ee3aa42ed8ad90bfe31dc2a881930a5e37c473f848f0d8903f607e86e3102503f623987d9072e153c21a80cb073e306c70780ef173d03ee37386e3102637c440740f386c60c7c6118e3e81db0e5403e40e38902154431a40d789de1412068c4810a9e18d2065c4f30add030e296847a817f04ac2a540bd872201f2055c3a1073e04ac25d40a185420bda04dcb7f170e0f645c040318a5e1b2a011c0230061025612480ac8027004c189408980260d3a043c013027d020e009849e8103004c2c540538026014a03ec0130aed01ee00980be80f3004c061407180260d5a035c0130891019e009858e80c3004c18a405f80260a8a02bc01304ed0116009822e8083004c089403f802605e201dc01301ad009e0098026804b004c01240398736305c63840338a9e38ca009c013038d006e1af801a80630f14586402b863a3a3a011c3b1078a059a00ec36b159d00661ca860e801314c473186d0800f00245e08007173a00641f98ac907d6104a00cc00917820b440038b9d003200245e08599003a2eac2e28c3300462b240038b9d00121f345e0401d800e2e740118ac9005e006400e8009178210145dd802b0b7e171c2e084c716fa2f1c5c7828900f207dc32d816f042a2f145b680ef165e01543ac8701186a313453e8619190900ae0048bc1000e2e740118ac90f9a00640048bc1000e2e742cc8c328047104c00486631781006600c8bc50056) (ReplayFast.packedGroup 6 0x3b3407c400b807203143148f0d0162056c77280e5066e00e40628629001611f4050400b8016017a062c6cf0189039614c8038818b00e414a894f016200e44b4892512220df4062823f10b9034e09d8082818f01d40c440b180721ad40c740a18766367a044c2a702223892041c097183d01c65b58e2f16cd018627684830142154c04482210d3a1a04058405d859e1b1a01cc039129d014e1bd83610736014c3af4045828205e430e86230d020184041403991d63bf401c80e10089014e0c68052808b011402e80c7108a0394367868d02121d7c069818d05160c7c0858071053a08f2072c255007202ac022868d00ba056c0638845126e0e6c3af80e5031a24ec029892481cb011434680c7108a01740ad893707361d743a480391ae604c2022c039008a038477e40459dfa00e40c880c700ba25a4422804501570dbc364404590ba3b9c0c6814b0aae14e40c986b707361d7c7548c77122224941648eb101ca1b1421880af0922117201cc05d018e06440af804500723bf2029c10b053a01c201cc15b108a014c01c806b0252054c49b81c1169500e676a8887007224ca029ced502b6211449b833107361d7414b879b00a6050c43880ab10cd050e0ad8331126e070c49280ab821607240558b3880a720fc0f2884c808b057c02e80c703223bf4422805312d2223c035853906de0dfc0a1839b06220114363414386fe078a029c88f108a059c0a5815b06fe0e6c0a1875d0aa608d4352879b0c82190c2a48483035609cc0938e790fa2014a0b3c887123e0dfc126875d0f363aac639896482bf09f4447414b863e24920a1c88f03522492022c36f072a1a240224053872a014c1a1830f05920502029c3950be2014c0bf8c6a80bb017477e410987020e6c371828680bb0174159810882833acc0bc81a50d0e190c041410980ba063c084836f0d92223a098c1e71091046e2c1815e82130174063884502121a3477d839b0eba1d244478d75019e1a340f38910821320e40a0888f00bb017477e40e58e3a067c0cd84ff03d9034e371885e81632adc0a1405d80ba063c063827d016201ae035861d0c4608840408683029501ae29c8ce31d6601ac3448643011102c64228c7306fe3bec1cd875d0ebe1e6c38e885d1072154c276848301a604240ce84fb0356049c05840d3890614e425482450d020882058ccd90d3a0884050c687041501c63a7871d033a066c15e82bf09fe094c1288256808b1a0c029806118ba16740f8804480bb031c422805d04fa0b0c1bf807080bf17e45c3405d80ba063c06388450722017c1b782a101620c440508f050d0609f403080530b3a0c1c0f8802681630dbc1bf839b0eba1e6c05885490356049c41c82d906a21a2402940b18eba1e6c1bf8241065202c40938549035502c6150836f072202c47848ef5001a0c22058c36f07220a0c19382151af5017e13e817d0a920dfc0638845073603941bf827d018e21141cd875d0f36034c3b0874100be24940678127031e0d1414b8343072220e446381c90162084c0f0830f052605e435186410075017e1bf80c7108a0e6c3ae879b01a6033c02f892481a715240d6405f824e0dfc063884507361d843a0818f04fa20e414b8391118e07242f880b1042607840c180538a72014c2ce805e816317a40b3800a80bb1b3c02e8efb00ba031c1bf884500e30e6c038875c815738845ae40718f3624ec6c8897080bb0dfc063884500e20dbc13e805d02fa0e6a02ec27d00e20dbc14b82b904fa031c422810900e20dbc3af871d0e8a1d3c3ae879b06fe0ac40d681ab052e249435f805d100a25c442e88c70262034c0cd81c9050202c415e82c10c2602ac14f87b30cf101c6063818f07220dfc29c884502360e6c1888c370c3a188c16480830daa145413e807100c20a340e5411b8236047c41c411b84fa046c0bec2970571046e0638845031e1d7c3ae879b06fe042438e82b1035a06ac13e8839052e3884492871d02120b4400382cd030205f408d81c916ca12dc4b8411b80ba230c3f18843026212dc069819b02362b02166c007024e2d7416681c90972230a168c5390d46014c164859d00761b2a166cb8109420c2a15cc2b912490b2630e862300bd0ac627d8547033a2162145c6e3124d00e618c8038818f0dd4063825484fb1d544884255832225a2120c755104908fe29480f283233bf40c8888f1e0e0a2c42e423d8dc624f20e0c2970669064621b818f02b6064449b837f11d624ec1b080398a9200e20c8cefd03820e4421b892505160ac41b782a110ba0644649825483c71d743cd8eab12e1070672d8437031e070418f837f047a14a471f871b0f363a3c0f1423d886e063c15881e5872a06a442e85531cd614f41ba80530da9078e2a48c7111ad070e76c88a883833bf421b818f18e606a61bf81a912e1011e1ba853d1cae011a0d7c5450f0608f207ec0fd04b9069e0d38c6e831f063c4b4411b8162046a0c7c94f0dc6070207fc63b08e610bc30a85270d66063c2a483890b9211ac3c08785067208fc120877b0f96140c39586fd060a110c36181af04fa00d42d1866901fe078c0f281c2838307044a742c5811a0092161c2971db90ae678c88c6838307044bb41df8aae0e5c19d41c1838225e414a82b103be223a15ac54903b703540ed41c1817a0a2c0e042b381c2223a0e0c1a310b9)))) (q (q (ReplayFast.packedGroup 6 0x192c0df8c0b026a03bc07a85f903762d6411b879d003506fe043812101fa311428283930c9607342fc8097010e311407780f5046e08b466281bb037e2d640c5834b038a006c25182d6839b073460041cf9802302c0e6c0f707ca2c020e2cbdf07ca2ba20dfc3f107ae2bc456a827b155506f613f81f1129903f627880fc816313d409081790c7606840588954834325140d0806b022606d6373896081fb097407e850701de32aa027c551009d06be0438e350726192c0bc81b512aa18ec05884f1188a252c13f856b1c7102c671a892d0aa202c44a381af129603f42838564836b13d437181790c7606d404b80870726192c2a886e712f614bc2b181bd12ea31141e08af107f62ff20dec0ef04b906d60d085ed035722bc0d4c6e3119506864a281858dc6258a0bcc179030a0e4c0bf41858aa214ac0a0856682ff1b8c48a4179872623fa063cee9018e340a065c89f0902032a0b4c9cd130a05744f2413997122b140b48b428267080429d412996f60824563401384022dec6868013165a2ee469d840b01f7118c5d3401382de05945c58c6916a9002e009800a817b004c05e40dd80261312065c0131141030e68c8119011213d405b80dd0126061a00cc2030032019a047c8c90dce22ba034c54f009f14ac2b340378a92076a016c6a11dc100a659c82bb171a12645c285b7006e056c0ab8cb5008601a41de809f060600b40858029009e03dc5c1404f87ea0f745c38d31170100b60e7859b04722e1a014c0131cbe2152003c2e90fa22ae45c383fb170a0fcc5bf83f917060ba45028a071dda00a458f807305be001c2bc8c450476130c02781ec80533bb45b78ab9170e0fec5c283f316fe0fe45c182e9140a281c01687390e7a00a4667823b189e382424d844d088e2c2c6f5851915660e92016c5c700b2281450381e91bd209d45c585dd1a2a192c1e48649001a154c2bd81ec80532814503870b189a00a45ae802d018606f45c4824f089e3a542d981070c5e12540068601011d00a67948d8f189e2c2c127843700520b1a061c1cd01ea2c2a003cb6f05be17847a0849b000e2d2c18583a5030a206a058c52d01f502a602f802b803604cc00d80b1049e0ddc054854f030604a406580cf049e1b9c015847f052e030c3a585f9119207944b0402b92d600ac14b88c8819f1b9c44840cb82fe1b9c48982af12d502a671a839319d202a409c81788037006c05dc6e312e9006e73d80b1034606a40d68361036a1b8c00d8941017602cc4b640bb86fe02ec06585c3052e232a065c47f0a8e1d743af879b0e3a3afc0d580cf024e13d400a80890342143c04680ca836b1b8c49541a9835206b63718892835302c437187551229068e371886282f335d41cb86b9032605e20d0c1c501f106463738972816302c402fc01300bd02c673d80b082f306a40d640b181621b8c37388ed12f622442a78179002a11fc0d8896a83071b9c430417f88fe00520bec52d079505e614a891282531b9c49440b1825202c2099c4f51be104a6009800b0dc613d46dd8df112da39ec44981b1052a2452090c39303bd02c63718013001613d46f888ee8103186443d4079816204a403c82ab07da2f9a03cc3f917c501ae009895e80cf019c37386db12a9019e4bd86e312a5018670b8398807700ec6b04045996e38840d040138ab202ac3748559040601144a5801300ce24640358078802701144a58c730242004c0bf80611a9e15044968853037e31c2030c5590406019c35a88df002605fc022894b0eaa018447f40138ab2080c033804512963aa400986230c3a0202090c0670ab239a410140678ab2080c03381a3008a252c0da817f04f2214c0d880b311fe0a5446f40458ab202ac374855904060a1410a853f008a353c26e86e9044a214a022c559040605f410a84b101c205fc374885308ee149414a88df016609e4022820b125a04cc09084d902f2026414b819082fb08540c186e910a601e429f8d4f02fa2464112c4770619060e37482290ab223fc112818283b7076c37d8166844b077c05541f183e22552110c143043508561148e6900ce068c114413b827635a2109c38f02a9082e1c2837f1259081e1bf839a80570dfc01541f1896209fa0ecc5490ae50046006801082531364094400380060762055c2251cb501e615680aa8023004403c41ed8822186a0c8c47d076606420f3c63b040d07960e485ed16cd078e7108d870315078608081588397052460f4089827602220e1c75511fd07061da84ab1c5601420d6c6731d8d06a62c1828e833f050c79087210199019e0338d4e833b126422c4191854610b42f985ab0b523a5a05dc24901b610cc05d80ac831f3b2415482e705ca0ada0c6c3e117f105fe374887c8127024c16240ab82fe02ac2ac82030dd2060e43e8183036209e20c1c6b503031d5446f40ff81aa03fa0bfc6e911fd02ae05586e9123102ae11281df015502a66ba8557072e3b2c0548c131d8d02ae11286e9105e019c2ac80ab040505f626e882e82f3252c26d894482cf0e2472440cb8a66032a0afcd171c5d052e5788b0107b22ba2058c1290161050e008800d02b105060778d74826303ac6ba4129825208ac155412987d20fd41fb8ae4821301bc62c8a6681cb2cfc59a81651559031657b8bd107c62baa058cf2315e9028602683bc80bf002c10140399cc2) (q (ReplayFast.packedGroup 6 0x93c0178441177a09a432d80710bd636ca02dc4e91a0901660008299052a2ecc07b80f501de11fc2408141158e2c5c596805907e617e45df405980aa093c0178441178609a45b58db30402083c5bd8151177d00be48180d511010006014803f05320a5432580010a22154402c805b00ba019c07d8bb30902157404f8127005e0184371895a81f7019c02c805b052a192c01f8ac7049e02ac5b582690cc22f0a055c3ed0e66004e009820f177d019e02c82950c96019c5d9806d887610f45e1826f162d019e01f80010a9a154402d80590a2a144c14a864b002203d42ae8b17013e01b4220815305de2f0c1798c8080bb11fc0be405b80b20a54325824f01c9016614a864b00522e6a010c43d004100be2fc80ff01561b5c57e83f31815000614a864b005200fc14c824f1736287402e80011716016c5d980f701de12040368ac7165a3d0402a8ba707b600bc5bd8e5900ea0bec17f8c65000632e402c405b9716287414c8295049e019c56383ed005e2dec0868e5900ea0bec17f8c65174e000c65c805b00b336cc5b5402f805e093c02c8205010a36cc3808b6b186a099c1348b1700ca2f0a000c05d00520a543258b9b007e004414c824f00022ecc07d806781e203ac03340fb852a192c14c8011007e00a402e80011766287c50e8b9b158e0cdc19a8ca105de0bcc5bd858704d601645b58133162d0006093864b01ee03bc23f8481158e03ec00086d702960614030400197362ee40b583f1168a14dc5bd8337066a17e415682cb05c22efc0008b6a81f73554662405d80520a543258b9b007e093c5aa80fb00ba2e2a07dc16301db2b1c072c0f701e203ac5d98067962e2cb401a843d014602d4386876911062efc69080fa80bb0a54325803f00220a6407280f7013e2b1c2af815d066e019c1b5805c81cb159c2978066813f2ee4563816516a901b65dc8b8b02de2b1a034c5071b2d00a6072850509e6042407281cd007e004414c806901e203ac02184991aae14ac65f849b00520cd419b80ed04d2071462740298bf2126c021809f00da1264014836b1ca205140a4816d023e2e1c5c083df10e505160318139822a22ba031cb831702118c58f40298bf2010c04f806d0cfe09c458d813917062e1c5c08b6f00522d2c1ef80630e5904e62fc81fe80d3042401f8011053214ac24d8499091a01a46278139066a03b419b41399a1209c41d2406989320394612806900cd042607281cd007e004414c82951aa2126c27985f9197e054c1ad81090932313c1de80ed066e09c409c41098192042407c40ed86d603b2072c1cd00220a5407a847f0902313c072855f093215740a284e906b6334c1de81770d8a20d421a8066828b03942ae848108fe12642af80f501ee073401f801105320a5424d8169189e12340a2826d0b6605d416d82dd05420cd20a2c1770d8a019c7088f130869039623f848101ee00fc0e780e5009a388c1de85790af614ac0d281450ac9073e23f8481189e03dc0e6801105320a540e783bd0af216b476d85eb00a1073e718835a839b00442a8804f01ea03bc23f8481198a06dc6278177071e334c7188154838b04d422d401d866a007419b417b9e8205ec04341bf801a311404380eb198a084c0db403f802200fa0ddc54f09c106be1c881d2832f0a446b180f882ef0d046ae41398b66126c09c8b870cbe2e0a0bac4f3066e02f424d83bd04e20e94274835a82c30d6c0bd415d96aa05745a2414b9b8208720a4c323063624b208fcb4b19923bb208ac323063222aa072c0e5022a05740b58b50822b2b040b08aae806316dc01841118c7218ec48541058bda014207fc3ef07e22c0207ec6e712b103865618baf07da2e5a060c953018221f206cc0fd12a503063f488af11fe03fc4a34011802202e627a805e8023017c72f80108077085c31d89008023004408f811d0222017c01d8175018202e429580e1053203642828e330902143c2898515041a0cbc03385f906e630dc131812f0bd503662958e4e818303646a640b985320a5402840b19c62017a01dc011023e017c08c803b1c6202a2028c8bd10d206c4451403b80be00ec07180b08077004402f8295053203840c481270076254c6dd8df100a215bc030c94311f600dc43c405186e61adc2958111023a047c1e985f90172063c559807703ee05241138115032e1a04030403b80be14ac282847f1cf6393c36d8949116221fc3f880ff1201004600880158ade017a008c0e105320a540828015001a030402f818b030e00440a586b706e637c42fc864b02ee01441dd81af007607cc19782230ad63c3462282a50bce077201dc2f502920be462285e7007506be1b9861f03f100ee01d802682ef20ac33f825f065e129c17782f30485004623f80108297017c71981458a9e019a082c5350a56080a00ac0150406159428784a9094e16dc72f83bc802b038414c8295001617e40c581871be236ec32582330a1e145c08284850906005455980f501de08c4012814500ea15ac19785e703ba3c32070c05f01ee038209ac5091ad504862848d6481fb250c3f2887911f603fc45640e189ea1412055c14b01560f9c1ed8bf0815730041f98bde810f11d40bb401b803603840ef401b815613d40d080b102f204840d7863b010e048407e8c450a0a0e4c3258e35003631042ec81ce8037048407e85050726) (ReplayFast.packedGroup 6 0xf62408069197500e60c58157017900d6325803b037a303a018c079085a0072017c1ad10f900a666980310779009e013814903ae20ba013c139103d008e03f801c800710ac001801c8043063c00ec945030a06844a281b5110a00744ab806b0042238c0d9839503622412010c06b110a153c1b0806b1c661b3c418891d063e0f1c718895c803b06ec03540098a221592003c31f078d00161c9805e8007000c003800500122bb2009c52f00150046008889b117d004630b8615112d002600383df15f1001e001800507ea0f74577400587f20fdc0c64003818a2f441fd83e517ed000602f8299000617e40688299000617e40038005052a0dc401f80010076079c00480d700a212b419180128007001c002829505320dc401f80290002000c01d81e700120144191801108e2035c2568013878e0d8c0d14011822204145d78b9701c210f40788b128013001c014813502f9000e0688009000e399c2a78005052a0a64008803f0052000431b8013004200740018323018100760098021001203ac07880071cce001414a8299002200fc01480d906460072010c00901e2153c0038295053200a400086370bbe367c0388627035e3b3200ec0fd0046098c01e822f003a0f34031400380421ae419b8335054208d41c8811b1a661b640a786a3003a000c22582630b79004e0038e67000a0a5414c800100b2004c028800901e2153c0038299002200fc01480010c6e177c6cf8c890c4e098c0d7801d022a00865c18b8707d62dfa009c63b113900260038e670a9e001414a82990052000431b8009002603240be80f90866039c0398429010e0162009c0010c6e0a5414c80070a9e002400280508013004414c82950026016c01c80f907223bc436c4007800a0a5414c8011007e00a4000863701ee03d423f84810bf2001c028854f002600245e68cb88013153c00986b904be0994010850d00120e4418086d88013153c0044021866e15d400e82cb02d1004e2f58eed04d2097c19b8335003a075430481ae800f17e4238821d021a044402885eb00fe09a455d8aa708822b12002c2950532004401f8001000a03dc07784810282331423885f900760e3c19a8115000d00162a882950532004401f80290002001401d8027036e06e407480eb071e004c19a8039022a09a45858b7f17062ae45b7802116b9009e2a88505004e181c7a040278aa200142828295000200ec14c8011007e00a407184710bf205ec0df814d066a045404d4013800200a414a8d9f00460442002c55103260a5414c80110052000431b8d75072e04c46748ec71cce01bc0fd83d101c617e404380590bd6012c12f8497066d0006000854f005200fc0088299052a00140138061005e019c01a8bbf00aa16bc5b58013158e0174075845680ab2874779834d072200740a48b8a806b11b4733801105320a541278835191a285c0658c57177a10ec02d8197162600d403287690e1a02d40518b2901d617ac02a8eec80cf2e6c5cb8835191901861e980611736057c5cb406187a60fb41ea805d106a01847178ac280c31e8c6ac8ba280bb2efc5638d21174d00be0138005000200a4017806d173500be14c829508da399c02c8029106a32340308d751652019c078805d005e118c5d1406d800a0a64013803f049e2efc076806d049e02ac5b582690b5e2f0c751859f014a2dea013c001000a11b4733854f0d7200fc14c824f004e0fac04280e5013e181c02c409f943a11b414c8295158e04a4009821116d62e2c133825f04ca04bc01c408587d611b4733829901a2016423685e907d6034404f8295106a399c14c80cb18ae03540d0808481ab0f1421d8267158a083c5b440cb853203240cb8070813f0a5441a8e6700520a6407881311ac6017402c8071010b03f406c40718052004414c8d9f1912098c134801d03fd00be0148299052a2a240174067853200a4030829501f20324028406181d610a421685dd09de350202dc011053203c413082671972065400e4027800200142a780291736181c013405584be0072017cd9f1179009e2368e670d7200a414c829500aa00bc55d802700b322b437388b8805f0a5441a846d01e203ac098805d164200bc6cf8a8908c62e4202ac3f907be2aec6ac8b90800b00042a786b900520a6414a800514122e6c5c9883501ee03bc23f8481028238bc55d8b21172e009c02a83fb043a2e5468284bf0abe39fc092405580b600ba013ca09041e08441048b5f16fe019c5b84005800200a414c829500b220d40138e6700aa0f4c0028c8d175d015614a8835053201547178bae80ab00141f983d9157e35645cf4005852a20d414c824f00aa2c440cb803516ea017453e87690ede1c3438380b5000a028c59280eb157e0824042405d886e315c0114055849e03c413380e9157e2d8c592820f0205009e14a80590b0620d400086b9053203dc07a80ef08fe12040a08e2f00aa009c4ab805908fe120400081410d720a5441a858301ee0a6471780f501de0154013805d00b6083c108820900c22c1c4d28b091616019e12f8265025e14c2030c481087222140ec890480bb0a5441a82991c5e03bc07a80f7154e2aa40178441158a09a432d85eb00b7032c0d88864804f0fcc10f83ef130a34142ee8ac1179e181401340559c5e2b0c5898b2900aa0fc410f805b176d01567178ac300aa))) (q (ReplayFast.packedGroup 6 0x22008c29711fd0036003805e80132464001805f00121c6c3cd80bf000e2552004c0030216000446f836900be021c0cc852f17aa38fc0cd84fd015e026c4aa80bf0e4e1c943d787190df20024305800d09e618ac2b0400d871604ac2a3807302e21f1425d80710d9a019c332400980be2ccc0ce80088017000c000837f1e3a1e6c3ae824d001a002c1b183c700221b3c02d82970eaa23c2008c6cf11a9002e1bf80031e3a1e6c3ae824d0002002c423812311a9002e006837f00063c743cd875d049a1c8c3a283610dc60f1c18c83230022218c42788510722002a008c36100be39543b686210c1602bc0d4825b052e05fa006c37f00063c743cd875d049a00343738183024624a2006c00300020d8c1e383230dce023c47682970eaa244a001c05f001a13d4001400f8eaa23ba001c82f00be000c23f86e710761b8c733883c801b000c004ce5f00bd000e000805f017a003c00480130022005400b8003090203dc077803f1c6202a4006801f00421f4400e40218042334c014401f8002006200ece411a0a2acc1a9400d871a003462280210436013401c82f5003a0064014401d8b66022c0f5401991be18644a3400380be32fc00c80150002005c07880310092033405380031e4203a401f838d1aee12841494019807e017c0908069002e006407c80950132023400f805900e9006600b80eb0062000c06f80db01d6017c0008cbf0112015c09b80a304ed005e02f85051c3e017a00ac0c300bd004e004800f00be02f400984f5011a03dc07880eb00be00040348121002a024c087813a802b0ca415080ad012a0d341a282d502e63c02009c0bd001e0ca43ce8011817202f2004c05f017a13d40078009017a025c195879c8013017c05e8033017a003c02f84f500220cac04b805f0122034c0e58039015201ec08b8b59004a0d1428280ef001202b2008c05f017215bc05c80110106049c04b832b0072072c14b800500020474559802119a6012c01440118172020c0938097065600e40e58091052e0014000805118ce192c01d801110fa38f401b802d160500465f58bdf00da2ba2007c05f017a13d405e800f002e03d468c400f80be38c400780bd0002005400b80f7006a00fc0098631003a363c09b85f9005600442f58289003100ae2fc802980562b140388ba4803b000400b8631006a03dc19785f900a600440218c7915662b342f54013817a003c00a803500be005c07b8005000237c400980290bf215ac00e803c80530cbc1b782210051007600e804f00c2017403e8bda80c30284576404f80d601c40318ae2803b00740278af900c22b92027c0dd00ca2f9a00ecbdd17f20074577403d813e300c579807d17c1004e55983c9030e041c009832e806b0cb40548297000a000443e894711fe07d446f402b95fe30240368bfe802f141402f400f80be02f40028001001e025c058802b090213e404e8189006a04040a1842702b2128c00b806f007a092a015c0b1017a003c04b802b017200d60028189007201dc0f0402b817a017c27a80bd001e025c0588297009e1e7402f802b1c66153c28f8034809f02f40078097009d00d62b5803b037a00d4582806d1809014e0298afb15ce01e457f405380a62fa402e8bee80a701f400e8c088097014c01bc03711fa012c46d40378c3200dc4674053810221aa016c01d00ca2fea007c0bd001e00b402f84f5013217e401f808d01ee03c4075805300bd01d6622804280a701a40908095188a010c00fc057003d00b602f80bd09ea02f4007802d017a013e08c8038805b017c0c48005007204040ac807500de00040cf80f9090217e4776805f0f3a00ac457400f80be02f400084f1007e013c02c848101ee03d40c4813d005a003c0048084805b04f40a384f10bf2078c012802d00a61f4456581aa80a713c42fc8052805b13c42fc81e31be200b40638acb011d016665f805e809f02f401f805f09e2122c02780eb01e203dc04981210129013e02f84f10f39001602f8005009d006e37388ec800b016431d805f0aa203bc60d838f08fe120400d8d4d000a050432580f700b202ac0524013859e004a055cac701562e9c3e88f411bae086402e8bbe815701b42748bb8814b2acc0aa8ac7174e01c40328bbf1ada2e6a051c4f70381028656f807915dd027e04f806b00c22fca04fcc0d00c62fb2029c043009a071a025c04b027d001e2a7800109c218840898007108221b40598888800f188404d837f0a9e188427080010a5e159404f8007108e239c4688529072a002c05088d501e602f2003c0010a9e138429785650c42027c753800710ae24241ca800b1242028405e831f00a60f1c49a8c7312cd0286278802a800f14bc2a785650c4213840008ea70166212c1ca800b109e13d471880bd000e216a04fc7550362239a04dc00111be214c733808788fe02cc4a3404380862e8c5db8061172d010e021806b00f22e42021cba100c62e5200fc0430a56007a004c5090011021613b8094803b0fc400e407f8bda007203ec3f3003901e61f7801c80e7137c00e407187ce0072036c3e5003901ae1f1801c80cf0f8400e406587b60072031c3d9003901861eb801c80bb0fec00e405b82b609c202cc17900bd00b62a9802c801701f400540138026338a029c31900a5015605d894a80a316b4050404b8e52059a01fc0010535) (q (ReplayFast.packedGroup 4 0x1c058894a8017000c19180108013002400581a9052e0034005801100021b8c0bf81a711dd00360058005005d002e00880050002002c4368899052e23440068ea70b22081a006c00100be188400d400b801a1b9c005800511220d840088003040e15240d3875d0f3631c4455829711ed002e0088007000a000400588c5111a23a414b81a71219002e1708007000a000400986e318e6002c007889280270a5c0094011800e000c0ad800900220a5c01388c500271b8c63988ca802300240018319000e0014008888d10ee31cc01740118012000c18c800700021b8c005875511d2091c63988ee8017243447b8c7302fd00260028001115e21f446f82970385001e002805f0012002c003802e8017001400480cf10f9002600580050006017c004847f025612c40ad850509e6004447f8297115e17e4011807f16a60584561401180020602004c0010016237c00489530c2e000c02f89470c6214ac008812300260a5c0fa88fe8027246446f815b008a22bc02d833703922f4a008c0b310a50026005805f0012214c31089550eda02dc07880af000239a400c89471822000c09180411232011c00887430efe1d44096892d00260ad447f401380020064001815b052e07bc457833715a20d5456540118002237c1b2825904b6004445740098d9e) (ReplayFast.packedGroup 2 0xd0162001c0c8800d0016003c002800701620004001888d10b607444b3400380060f0c02f4003800e02c402a400180020034058800703210006006800b0eda02bc09180b1000e000c0ad800111d2248c00481fd03920cdc78b400f8162001c00088e8801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21634 : (runProg 6 (evenMask 217) (s21634,get4 s21634 0) p21634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h64 h72 h80 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4681 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z6298 u16 16) u80 80),Z992,Z992⟩,⟨Z1847,Z7783,Z1847,Z1847⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z162 u8 8),Z5268,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1173 u24 24),Z6612,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u72 Z2074 72),(R u106 Z2978 106)⟩,⟨⟨(R u65 Z434 65),(R Z5541 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z6870,Z1404,Z1404⟩,(R u45 Z2306 45),Z3352⟩,⟨⟨Z607,Z5964,Z607,Z607⟩,⟨(R u29 Z1557 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2511 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4963 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1022 88),(R (R Z6340 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1863,Z2770⟩,⟨⟨Z194,Z5335,Z194,Z194⟩,⟨(R u93 Z1281 93),Z6692,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2180 106),Z3042⟩,⟨⟨(R u106 Z503 106),(R (R Z5622 u60 60) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1427,(R (R Z7072 u16 16) u80 80),Z1427,Z1427⟩,(R u109 Z2328 109),Z3460⟩,⟨⟨(R Z719 u80 80),Z6036,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7454 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2529 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5070 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),Z6500,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1943,Z2828⟩,⟨⟨(R u72 Z285 72),Z5389,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1333,(R (R Z6786 u16 16) u80 80),Z1333,Z1333⟩,Z2218,(R u64 Z3169 64)⟩,⟨⟨Z544,(R (R Z5706 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 Z1484 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3512⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6140,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1770 39),(R (R Z7477 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2576 49),Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5190 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1124 88),Z6552,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u39 Z1983 39),(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R u72 Z334 72),Z5467,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1360,Z6840,Z1360,Z1360⟩,Z2260,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z569,(R (R Z5786 u60 60) u124 124),Z569,Z569⟩,⟨(R u29 Z1502 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2482 u128 128),Z3617⟩,⟨⟨Z936,Z6224,Z936,Z936⟩,⟨Z1825,Z7739,Z1825,Z1825⟩,(R u113 Z2615 113),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4699 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z999,(R (R Z6310 u16 16) u80 80),Z999,Z999⟩,⟨Z1851,Z7818,Z1851,Z1851⟩,Z2731⟩,⟨⟨(R Z166 u8 8),(R (R Z5282 u60 60) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1181 88),Z6630,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 Z2121 109),Z2990⟩,⟨⟨Z459,(R (R Z5556 u60 60) u124 124),Z459,Z459⟩,⟨Z1409,(R (R Z6933 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2315 109),Z3372⟩,⟨⟨(R Z616 u80 80),Z5980,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2515 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4988 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1026 88),(R (R Z6344 u16 16) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1867,Z2780⟩,⟨⟨(R u65 Z232 65),Z5358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 Z2185 106),(R Z3047 u124 124)⟩,⟨⟨Z518,(R (R Z5650 u60 60) u124 124),Z518,Z518⟩,⟨Z1442,(R (R Z7076 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2338 45),Z3465⟩,⟨⟨(R Z746 u16 16),Z6052,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7458 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2549 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5110,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z6516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1956,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u72 Z289 72),(R (R Z5415 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1344,(R (R Z6791 u16 16) u80 80),Z1344,Z1344⟩,Z2225,(R Z3208 u128 128)⟩,⟨⟨Z548,(R Z5724 u96 96),Z548,Z548⟩,⟨(R u93 Z1488 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3536⟩,⟨⟨Z894,Z6160,Z894,Z894⟩,⟨(R Z1812 u103 103),(R (R Z7486 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2587 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5205 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),Z6572,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u39 Z1998 39),(R u49 Z2901 49)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5496 u60 60) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1380,Z6844,Z1380,Z1380⟩,(R u106 Z2269 106),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z579,(R (R Z5808 u60 60) u124 124),Z579,Z579⟩,⟨(R u29 Z1508 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2486 u80 80) u128 128),Z3635⟩,⟨⟨Z959,Z6244,Z959,Z959⟩,⟨Z1829,Z7749,Z1829,Z1829⟩,Z2628,(R (R (R Z4541 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4726 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z6318 u16 16) u80 80),Z1009,Z1009⟩,Z1855,Z2743⟩,⟨⟨Z175,(R (R Z5310 u60 60) u124 124),Z175,Z175⟩,⟨Z1193,Z6644,Z1193,Z1193⟩,(R u106 Z2170 106),Z2999⟩,⟨⟨(R u106 Z489 106),(R (R Z5578 u60 60) u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1413,(R (R Z6938 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2319 109),Z3413⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6000,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2521 113),Z3732⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5018 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,Z6420,Z1030,Z1030⟩,(R u109 Z1905 109),(R Z2784 u120 120)⟩,⟨⟨Z264,(R Z5372 u96 96),Z264,Z264⟩,⟨Z1316,Z6766,Z1316,Z1316⟩,Z2189,Z3051⟩,⟨⟨Z525,Z5666,Z525,Z525⟩,⟨(R (R Z1462 u96 96) u124 124),Z7089,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2359 109),Z3493⟩,⟨⟨Z767,Z6076,Z767,Z767⟩,⟨(R Z1736 u42 42),(R (R Z7463 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2553 113),Z3830⟩⟩,⟨⟨⟨Z87,(R (R Z5135 u60 60) u124 124),Z87,Z87⟩,⟨Z1101,Z6534,Z1101,Z1101⟩,Z1963,(R u56 Z2841 56)⟩,⟨⟨Z314,(R (R Z5428 u60 60) u124 124),Z314,Z314⟩,⟨Z1351,Z6801,Z1351,Z1351⟩,Z2238,(R Z3258 u128 128)⟩,⟨⟨Z560,(R Z5745 u96 96),Z560,Z560⟩,⟨(R u93 Z1492 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2412 109),Z3572⟩,⟨⟨Z922,Z6192,Z922,Z922⟩,⟨(R Z1817 u103 103),Z7516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2591 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5242,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z6580,Z1140,Z1140⟩,(R u39 Z2032 39),(R u113 Z2933 113)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5518 u60 60) u124 124),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1391,Z6852,Z1391,Z1391⟩,Z2275,Z3320⟩,⟨⟨(R Z587 u16 16),(R (R Z5854 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2494 49),Z3642⟩,⟨⟨Z980,Z6264,Z980,Z980⟩,⟨Z1833,Z7755,Z1833,Z1833⟩,(R (R Z2675 u120 120) u124 124),(R Z4549 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4932,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z6328 u16 16) u80 80),Z1018,Z1018⟩,Z1859,(R u56 Z2750 56)⟩,⟨⟨(R u72 Z185 72),(R (R Z5324 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z6664,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u106 Z2176 106),Z3018⟩,⟨⟨(R u106 Z498 106),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1419,(R (R Z6944 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2323 109),Z3434⟩,⟨⟨Z671,Z6016,Z671,Z671⟩,⟨(R Z1604 u96 96),(R (R Z7448 u16 16) u80 80),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u49 Z2525 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5048 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1034 88),Z6436,(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1931,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨(R u72 Z276 72),Z5380,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1325,(R (R Z6782 u16 16) u80 80),Z1325,Z1325⟩,Z2209,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z539,Z5696,Z539,Z539⟩,⟨(R u29 Z1470 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2363 109),Z3500⟩,⟨⟨(R Z773 u80 80),Z6092,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u106 Z1756 106),(R (R Z7470 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2557 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1118 u24 24),Z6542,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1973,(R u56 Z2846 56)⟩,⟨⟨(R u72 Z328 72),(R (R Z5451 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1356,Z6813,Z1356,Z1356⟩,Z2242,Z3263⟩,⟨⟨Z564,Z5759,Z564,Z564⟩,⟨(R u93 Z1497 93),Z7323,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2435,Z3591⟩,⟨⟨Z931,Z6208,Z931,Z931⟩,⟨Z1821,Z7733,Z1821,Z1821⟩,(R u113 Z2605 113),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5258 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1166,Z6596,Z1166,Z1166⟩,(R u56 Z2044 56),(R (R Z2967 u42 42) u60 60)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5531,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1396,Z6863,Z1396,Z1396⟩,Z2286,Z3333⟩,⟨⟨Z599,(R (R Z5867 u60 60) u124 124),Z599,Z599⟩,⟨Z1553,(R (R Z7417 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2506 113),Z3651⟩,⟨⟨Z986,Z6280,Z986,Z986⟩,⟨Z1837,Z7776,Z1837,Z1837⟩,(R (R Z2679 u120 120) u124 124),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4683 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z993,(R (R Z6300 u16 16) u80 80),Z993,Z993⟩,⟨Z1848,Z7785,Z1848,Z1848⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z163 u8 8),Z5271,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1175 88),Z6616,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u109 (R u106 Z2110 106) 109),Z2979⟩,⟨⟨(R u65 Z440 65),Z5542,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z6874,Z1406,Z1406⟩,(R u45 Z2312 45),Z3353⟩,⟨⟨Z611,Z5968,Z611,Z611⟩,⟨(R u29 Z1564 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2512 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4973,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z6341 u16 16) u80 80),Z1023,Z1023⟩,Z1864,Z2777⟩,⟨⟨(R u1 Z195 1),(R (R Z5337 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z6696,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2182 106),Z3043⟩,⟨⟨(R u106 Z504 106),(R (R Z5640 u60 60) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1430,(R (R Z7073 u16 16) u80 80),Z1430,Z1430⟩,(R u45 Z2331 45),Z3462⟩,⟨⟨(R Z720 u80 80),Z6040,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7455 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2530 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z6504,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1945,Z2831⟩,⟨⟨(R u72 Z286 72),Z5403,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1335,(R (R Z6787 u16 16) u80 80),Z1335,Z1335⟩,Z2220,Z3183⟩,⟨⟨Z545,(R Z5708 u96 96),Z545,Z545⟩,⟨(R u93 Z1485 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3527⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6144,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z7479 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2577 49),Z3857⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5191 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1125 88),Z6556,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u39 Z1984 39),(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨Z340,(R (R Z5470 u60 60) u124 124),Z340,Z340⟩,⟨Z1368,Z6841,Z1368,Z1368⟩,(R (R Z2266 u42 42) u60 60),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z573,(R (R Z5787 u60 60) u124 124),Z573,Z573⟩,⟨(R u29 Z1503 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2483 u80 80),Z3620⟩,⟨⟨Z942,Z6228,Z942,Z942⟩,⟨Z1826,Z7741,Z1826,Z1826⟩,(R u113 Z2616 113),Z4293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4700 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (R Z6312 u16 16) u80 80),Z1003,Z1003⟩,⟨Z1852,Z7819,Z1852,Z1852⟩,Z2734⟩,⟨⟨(R Z167 u8 8),Z5298,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1184 88),Z6632,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 Z2122 109),(R u106 Z2991 106)⟩,⟨⟨Z471,Z5558,Z471,Z471⟩,⟨Z1410,(R (R Z6935 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2316 109),Z3373⟩,⟨⟨(R Z617 u80 80),Z5988,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2516 113),Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4997,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),Z6408,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1869,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z5360 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z6739,Z1304,Z1304⟩,(R u106 Z2186 106),(R Z3048 u124 124)⟩,⟨⟨Z519,(R (R Z5651 u60 60) u124 124),Z519,Z519⟩,⟨Z1447,(R (R Z7077 u16 16) u80 80),Z1447,Z1447⟩,(R u109 (R u106 Z2356 106) 109),Z3467⟩,⟨⟨(R Z747 u16 16),Z6060,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,(R (R Z7459 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2550 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5112 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z6520,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1957,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z293,(R (R Z5416 u60 60) u124 124),Z293,Z293⟩,⟨Z1347,Z6793,Z1347,Z1347⟩,Z2235,Z3209⟩,⟨⟨Z555,(R (R (R Z5740 u60 60) u96 96) u124 124),Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2398 45),Z3542⟩,⟨⟨Z904,Z6172,Z904,Z904⟩,⟨(R Z1813 u103 103),Z7490,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2588 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5211 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),Z6574,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u39 Z2001 39),(R u49 Z2902 49)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5500 u60 60) u124 124),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1383,Z6848,Z1383,Z1383⟩,(R u106 Z2270 106),Z3317⟩,⟨⟨Z580,(R (R Z5814 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1531 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2487 u80 80) u128 128),Z3637⟩,⟨⟨Z960,Z6252,Z960,Z960⟩,⟨Z1830,Z7750,Z1830,Z1830⟩,Z2644,(R (R (R Z4542 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4727 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1011 u24 24),(R (R Z6322 u16 16) u80 80),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1856,(R u56 Z2747 56)⟩,⟨⟨(R u72 Z178 72),(R (R Z5311 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1200,Z6648,Z1200,Z1200⟩,(R u106 Z2171 106),Z3011⟩,⟨⟨(R u106 Z492 106),(R (R Z5584 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1414,(R (R Z6940 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2320 109),Z3417⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6004,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2522,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5026 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z6424,Z1031,Z1031⟩,(R u109 Z1906 109),Z2785⟩,⟨⟨Z267,Z5373,Z267,Z267⟩,⟨Z1321,Z6770,Z1321,Z1321⟩,Z2197,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z531,Z5675,Z531,Z531⟩,⟨(R Z1463 u124 124),Z7091,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 (R u106 Z2360 106) 109),Z3495⟩,⟨⟨Z768,Z6080,Z768,Z768⟩,⟨(R u106 Z1749 106),(R (R Z7464 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2554 113),Z3842⟩⟩,⟨⟨⟨Z88,(R (R (R Z5145 u60 60) u96 96) u124 124),Z88,Z88⟩,⟨Z1114,Z6536,Z1114,Z1114⟩,Z1969,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨(R u39 Z315 39),(R Z5432 u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1353,Z6807,Z1353,Z1353⟩,Z2239,(R Z3259 u128 128)⟩,⟨⟨Z561,(R (R (R Z5750 u60 60) u96 96) u124 124),Z561,Z561⟩,⟨(R u93 Z1493 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2420 109),Z3574⟩,⟨⟨Z924,Z6196,Z924,Z924⟩,⟨Z1818,Z7517,Z1818,Z1818⟩,(R u113 Z2602 113),Z4084⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5248,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z6584,Z1146,Z1146⟩,(R u56 (R u39 Z2033 39) 56),(R u113 Z2934 113)⟩,⟨⟨(R u72 Z392 72),Z5526,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1392,Z6854,Z1392,Z1392⟩,(R u106 Z2279 106),Z3323⟩,⟨⟨Z593,(R (R Z5860 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1535 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2496 49),Z3644⟩,⟨⟨Z983,Z6268,Z983,Z983⟩,⟨Z1834,Z7757,Z1834,Z1834⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4578 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4940,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R (R Z6332 u16 16) u80 80),Z1019,Z1019⟩,Z1860,Z2754⟩,⟨⟨(R u72 Z186 72),Z5325,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z6668,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,(R u106 Z2177 106),(R Z3023 u60 60)⟩,⟨⟨Z499,Z5611,Z499,Z499⟩,⟨Z1421,(R (R Z7068 u16 16) u80 80),Z1421,Z1421⟩,(R u109 Z2324 109),Z3451⟩,⟨⟨(R Z692 u16 16),Z6020,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7449 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2526 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5054 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,Z6440,Z1039,Z1039⟩,Z1936,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R u72 Z277 72),Z5381,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1327,(R (R Z6783 u16 16) u80 80),Z1327,Z1327⟩,Z2211,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z541,(R (R Z5699 u60 60) u124 124),Z541,Z541⟩,⟨(R u29 Z1474 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2364 109),Z3503⟩,⟨⟨(R Z774 u80 80),(R (R Z6112 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u106 Z1758 106),(R (R Z7472 u16 16) u80 80),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2558 113),Z3849⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5180 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u24 24),Z6544,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1974,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨(R u72 Z329 72),(R Z5455 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1357,Z6833,Z1357,Z1357⟩,Z2247,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z565,Z5760,Z565,Z565⟩,⟨(R u93 Z1498 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2457 u16 16),Z3613⟩,⟨⟨Z932,Z6212,Z932,Z932⟩,⟨Z1822,Z7734,Z1822,Z1822⟩,(R u113 Z2612 113),Z4253⟩⟩,⟨⟨⟨Z139,(R Z5259 u96 96),Z139,Z139⟩,⟨Z1167,Z6604,Z1167,Z1167⟩,Z2067,(R (R Z2969 u42 42) u60 60)⟩,⟨⟨Z406,(R Z5532 u96 96),Z406,Z406⟩,⟨Z1400,Z6864,Z1400,Z1400⟩,(R u45 Z2297 45),Z3335⟩,⟨⟨Z600,(R (R Z5872 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1554 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2507 113),Z3672⟩,⟨⟨Z988,Z6284,Z988,Z988⟩,⟨Z1838,Z7777,Z1838,Z1838⟩,(R (R Z2680 u120 120) u124 124),Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4697 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z997,(R (R Z6306 u16 16) u80 80),Z997,Z997⟩,⟨Z1849,Z7792,Z1849,Z1849⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z164 u8 8),(R (R Z5274 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1179 88),Z6620,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u109 (R u106 Z2115 106) 109),(R u106 Z2982 106)⟩,⟨⟨(R u65 Z447 65),(R (R Z5548 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z6879,Z1407,Z1407⟩,(R u109 Z2313 109),Z3357⟩,⟨⟨(R Z612 u80 80),(R (R Z5970 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2513 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,(R (R Z6342 u16 16) u80 80),Z1024,Z1024⟩,Z1865,Z2778⟩,⟨⟨(R u65 Z221 65),(R (R Z5349 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z6704,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u106 Z2183 106),Z3044⟩,⟨⟨Z506,(R (R Z5644 u60 60) u124 124),Z506,Z506⟩,⟨(R Z1437 u60 60),(R (R Z7074 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u45 Z2333 45),Z3463⟩,⟨⟨(R Z721 u80 80),(R (R Z6042 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7456 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2531 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5097,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z6508,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1948,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u72 Z287 72),(R (R Z5405 u60 60) u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1341,(R (R Z6788 u16 16) u80 80),Z1341,Z1341⟩,Z2223,(R Z3205 u128 128)⟩,⟨⟨Z546,(R (R (R Z5714 u60 60) u96 96) u124 124),Z546,Z546⟩,⟨(R u93 Z1486 93),(R (R Z7198 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2394 45),Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6148,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,(R (R Z7481 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2578 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1132 88),Z6564,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u39 Z1987 39),(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨Z343,Z5472,Z343,Z343⟩,⟨Z1369,Z6842,Z1369,Z1369⟩,(R Z2267 u60 60),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z574,Z5802,Z574,Z574⟩,⟨(R u29 Z1505 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2484 u80 80) u128 128),Z3632⟩,⟨⟨Z943,(R (R Z6234 u16 16) u80 80),Z943,Z943⟩,⟨Z1827,Z7742,Z1827,Z1827⟩,(R u113 Z2617 113),(R Z4513 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4722 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R (R Z6314 u16 16) u80 80),Z1004,Z1004⟩,⟨Z1853,Z7821,Z1853,Z1853⟩,(R u56 Z2736 56)⟩,⟨⟨(R u72 Z172 72),(R (R Z5300 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1187,Z6636,Z1187,Z1187⟩,(R u106 Z2164 106),(R u106 Z2992 106)⟩,⟨⟨(R Z483 u42 42),(R (R Z5574 u60 60) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1411,(R (R Z6936 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2317 109),Z3375⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5992,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2517 113),Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4999 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),Z6412,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1870,(R Z2782 u120 120)⟩,⟨⟨Z244,(R Z5363 u96 96),Z244,Z244⟩,⟨Z1307,(R (R Z6749 u16 16) u80 80),Z1307,Z1307⟩,(R u106 Z2187 106),(R Z3049 u124 124)⟩,⟨⟨Z522,(R (R (R Z5660 u60 60) u96 96) u124 124),Z522,Z522⟩,⟨Z1453,(R (R Z7078 u16 16) u80 80),Z1453,Z1453⟩,(R u109 Z2357 109),Z3488⟩,⟨⟨(R Z748 u16 16),Z6068,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u42 42),(R (R Z7461 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2551 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,Z6524,Z1091,Z1091⟩,Z1961,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z298,Z5417,Z298,Z298⟩,⟨Z1348,Z6795,Z1348,Z1348⟩,Z2236,(R u64 Z3216 64)⟩,⟨⟨Z557,(R Z5742 u96 96),Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2409 109),Z3543⟩,⟨⟨Z906,(R (R Z6174 u16 16) u80 80),Z906,Z906⟩,⟨(R Z1814 u103 103),Z7495,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2589 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5219 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1136 88),Z6576,(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2030,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z386 72),(R (R Z5506 u60 60) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1388,Z6849,Z1388,Z1388⟩,(R u106 Z2272 106),Z3318⟩,⟨⟨Z581,(R (R Z5815 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1532 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2490 49),Z3639⟩,⟨⟨Z962,Z6256,Z962,Z962⟩,⟨Z1831,Z7752,Z1831,Z1831⟩,(R u56 Z2647 56),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4918 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),(R (R Z6324 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1857,(R u56 Z2748 56)⟩,⟨⟨Z182,Z5317,Z182,Z182⟩,⟨(R u88 (R u72 Z1230 72) 88),Z6656,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u106 Z2173 106),Z3012⟩,⟨⟨(R u106 Z495 106),(R (R Z5585 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1416,(R (R Z6941 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2321 109),Z3422⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6008,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2523 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1032 88),Z6428,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R Z1920 u103 103),(R Z2786 u120 120)⟩,⟨⟨(R Z270 u8 8),Z5376,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1322,(R (R Z6779 u16 16) u80 80),Z1322,Z1322⟩,Z2198,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z533,(R (R Z5677 u60 60) u124 124),Z533,Z533⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z7173 u16 16) u80 80),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u109 (R u106 Z2361 106) 109),Z3496⟩,⟨⟨(R Z771 u80 80),Z6084,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u106 Z1753 106),(R (R Z7466 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2555 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5152,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1116 u24 24),Z6538,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1971,(R u56 Z2843 56)⟩,⟨⟨(R u39 Z320 39),(R (R Z5440 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1354,Z6809,Z1354,Z1354⟩,Z2240,(R Z3260 u128 128)⟩,⟨⟨Z562,(R (R (R Z5751 u60 60) u96 96) u124 124),Z562,Z562⟩,⟨(R u93 Z1494 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2421 109),Z3581⟩,⟨⟨Z927,Z6200,Z927,Z927⟩,⟨Z1819,Z7582,Z1819,Z1819⟩,(R u113 Z2603 113),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5253,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z6588,Z1148,Z1148⟩,(R u56 (R u39 Z2036 39) 56),Z2942⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5527,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1394,Z6856,Z1394,Z1394⟩,(R u106 Z2281 106),Z3325⟩,⟨⟨Z594,(R (R Z5861 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1536 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2497 49),Z3647⟩,⟨⟨Z984,Z6272,Z984,Z984⟩,⟨Z1835,Z7769,Z1835,Z1835⟩,(R Z2677 u120 120),(R (R Z4579 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4942,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1020 88),(R (R Z6334 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1861,Z2768⟩,⟨⟨Z187,(R Z5329 u96 96),Z187,Z187⟩,⟨(R u29 Z1255 29),Z6676,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u106 Z2178 106),Z3037⟩,⟨⟨(R u106 Z500 106),(R (R Z5614 u60 60) u124 124),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1424,(R (R Z7069 u16 16) u80 80),Z1424,Z1424⟩,(R u109 Z2325 109),Z3452⟩,⟨⟨(R Z694 u16 16),Z6024,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7451 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2527 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5055 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z6444,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1937,(R u39 Z2801 39)⟩,⟨⟨Z283,(R (R Z5387 u60 60) u124 124),Z283,Z283⟩,⟨Z1328,(R (R Z6784 u16 16) u80 80),Z1328,Z1328⟩,Z2212,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z542,Z5701,Z542,Z542⟩,⟨(R u29 Z1477 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2365 109),Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6128,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R (R Z7474 u16 16) u80 80),Z1761,Z1761⟩,Z2574,Z3850⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5184 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1121 u24 24),Z6546,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1975,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨(R u72 Z331 72),(R Z5458 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1358,Z6834,Z1358,Z1358⟩,Z2249,(R u64 Z3267 64)⟩,⟨⟨Z567,(R (R Z5776 u60 60) u124 124),Z567,Z567⟩,⟨(R u93 Z1499 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2466,Z3614⟩,⟨⟨Z933,Z6216,Z933,Z933⟩,⟨Z1823,Z7735,Z1823,Z1823⟩,(R u113 Z2613 113),Z4276⟩⟩,⟨⟨⟨Z141,(R (R (R Z5265 u60 60) u96 96) u124 124),Z141,Z141⟩,⟨(R Z1171 u24 24),Z6606,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u72 Z2069 72),(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u1 Z408 1),(R Z5533 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z6865,Z1401,Z1401⟩,(R u45 Z2298 45),Z3339⟩,⟨⟨Z605,Z5956,Z605,Z605⟩,⟨(R u29 Z1555 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2509 113),Z3675⟩,⟨⟨Z989,Z6288,Z989,Z989⟩,⟨Z1845,Z7778,Z1845,Z1845⟩,(R u49 Z2682 49),(R (R Z4611 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4698 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R (R Z6308 u16 16) u80 80),Z998,Z998⟩,⟨Z1850,Z7797,Z1850,Z1850⟩,(R u113 Z2720 113)⟩,⟨⟨Z165,Z5280,Z165,Z165⟩,⟨(R u88 Z1180 88),Z6624,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 (R u106 Z2116 106) 109),(R u106 Z2989 106)⟩,⟨⟨Z455,Z5550,Z455,Z455⟩,⟨Z1408,(R (R Z6932 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2314 109),Z3359⟩,⟨⟨(R Z613 u80 80),(R (R Z5972 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2514 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4976 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (R Z6343 u16 16) u80 80),Z1025,Z1025⟩,Z1866,Z2779⟩,⟨⟨(R u65 Z226 65),Z5353,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2184 106),(R Z3046 u124 124)⟩,⟨⟨Z512,Z5646,Z512,Z512⟩,⟨Z1441,(R (R Z7075 u16 16) u80 80),Z1441,Z1441⟩,(R u45 Z2337 45),Z3464⟩,⟨⟨Z722,(R (R Z6044 u16 16) u80 80),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7457 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2532 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5099 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z6512,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1951,(R Z2835 u120 120)⟩,⟨⟨(R u72 Z288 72),(R (R Z5409 u60 60) u124 124),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1343,(R (R Z6789 u16 16) u80 80),Z1343,Z1343⟩,Z2224,(R Z3207 u128 128)⟩,⟨⟨Z547,(R (R (R Z5722 u60 60) u96 96) u124 124),Z547,Z547⟩,⟨(R u93 Z1487 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2395 45),Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6156,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z7484 u16 16) u80 80),Z1811,Z1811⟩,(R u49 Z2579 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5203,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),Z6570,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u39 Z1996 39),(R u49 Z2895 49)⟩,⟨⟨(R Z352 u103 103),(R (R Z5478 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,Z6843,Z1370,Z1370⟩,(R (R Z2268 u42 42) u60 60),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z575,(R (R Z5804 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1506 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2485 u80 80) u128 128),Z3633⟩,⟨⟨Z957,(R (R Z6236 u16 16) u80 80),Z957,Z957⟩,⟨Z1828,Z7748,Z1828,Z1828⟩,Z2626,(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4723 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z6316 u16 16) u80 80),Z1005,Z1005⟩,⟨Z1854,Z7828,Z1854,Z1854⟩,Z2742⟩,⟨⟨(R u72 Z174 72),(R (R Z5304 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1190,Z6640,Z1190,Z1190⟩,(R u106 Z2165 106),(R Z2994 u124 124)⟩,⟨⟨Z488,Z5576,Z488,Z488⟩,⟨Z1412,(R (R Z6937 u16 16) u80 80),Z1412,Z1412⟩,(R u109 Z2318 109),Z3382⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5996,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2519 113),Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z6416,Z1029,Z1029⟩,(R u45 (R u39 Z1873 39) 45),(R Z2783 u120 120)⟩,⟨⟨Z247,(R (R (R Z5370 u60 60) u96 96) u124 124),Z247,Z247⟩,⟨Z1315,(R (R Z6764 u16 16) u80 80),Z1315,Z1315⟩,(R u106 Z2188 106),(R Z3050 u124 124)⟩,⟨⟨Z524,Z5663,Z524,Z524⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u109 Z2358 109),Z3489⟩,⟨⟨Z750,Z6072,Z750,Z750⟩,⟨Z1735,(R (R Z7462 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2552 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5124 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z6528,Z1095,Z1095⟩,Z1962,(R Z2839 u103 103)⟩,⟨⟨Z300,(R Z5420 u96 96),Z300,Z300⟩,⟨Z1349,Z6800,Z1349,Z1349⟩,Z2237,Z3237⟩,⟨⟨Z559,(R (R (R Z5744 u60 60) u96 96) u124 124),Z559,Z559⟩,⟨(R u93 Z1491 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2411 109),Z3564⟩,⟨⟨Z907,Z6184,Z907,Z907⟩,⟨Z1815,Z7496,Z1815,Z1815⟩,(R u49 Z2590 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5234,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),Z6578,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u39 Z2031 39),(R u113 Z2928 113)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5507 u60 60) u124 124),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1389,Z6850,Z1389,Z1389⟩,Z2273,Z3319⟩,⟨⟨Z585,Z5816,Z585,Z585⟩,⟨(R u93 Z1533 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2492 49),Z3641⟩,⟨⟨Z979,Z6260,Z979,Z979⟩,⟨Z1832,Z7754,Z1832,Z1832⟩,(R Z2652 u60 60),(R (R (R Z4544 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4931,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,(R (R Z6326 u16 16) u80 80),Z1017,Z1017⟩,Z1858,(R u56 Z2749 56)⟩,⟨⟨(R u72 Z184 72),Z5318,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z6660,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u106 Z2174 106),Z3015⟩,⟨⟨Z496,Z5592,Z496,Z496⟩,⟨Z1418,(R (R Z6942 u16 16) u80 80),Z1418,Z1418⟩,(R u109 Z2322 109),Z3427⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6012,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2524 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5044 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1033 88),Z6432,(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1924,Z2787⟩,⟨⟨(R u72 Z275 72),(R (R Z5379 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1323,(R (R Z6780 u16 16) u80 80),Z1323,Z1323⟩,Z2199,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z536,Z5693,Z536,Z536⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z7189 u16 16) u80 80),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u109 (R u106 Z2362 106) 109),Z3498⟩,⟨⟨(R Z772 u80 80),Z6088,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u106 Z1755 106),(R (R Z7468 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2556 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5162 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1117 u24 24),Z6540,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1972,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R Z321 u8 8),Z5449,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1355,Z6812,Z1355,Z1355⟩,Z2241,(R Z3261 u128 128)⟩,⟨⟨Z563,(R (R Z5758 u60 60) u124 124),Z563,Z563⟩,⟨(R u93 Z1495 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2424 109),Z3582⟩,⟨⟨Z930,Z6204,Z930,Z930⟩,⟨Z1820,Z7583,Z1820,Z1820⟩,(R u113 Z2604 113),Z4191⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5255 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z6592,Z1160,Z1160⟩,(R u56 (R u39 Z2038 39) 56),Z2953⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5529 u60 60) u124 124),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1395,Z6857,Z1395,Z1395⟩,(R u106 Z2283 106),Z3328⟩,⟨⟨Z595,(R (R Z5866 u60 60) u124 124),Z595,Z595⟩,⟨(R Z1552 u96 96),(R (R Z7416 u16 16) u80 80),(R Z1552 u96 96),(R Z1552 u96 96)⟩,(R u49 Z2505 49),Z3649⟩,⟨⟨Z985,Z6276,Z985,Z985⟩,⟨Z1836,Z7770,Z1836,Z1836⟩,(R Z2678 u124 124),(R (R Z4580 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4949 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1021 88),(R (R Z6336 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1862,Z2769⟩,⟨⟨Z191,Z5330,Z191,Z191⟩,⟨(R u29 Z1261 29),Z6680,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u106 Z2179 106),Z3038⟩,⟨⟨(R u106 Z501 106),Z5620,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1425,(R (R Z7071 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2326 109),Z3455⟩,⟨⟨(R Z695 u16 16),Z6032,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7453 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2528 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5068,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),Z6496,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z1940,(R u39 Z2807 39)⟩,⟨⟨(R u72 Z284 72),Z5388,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1330,(R (R Z6785 u16 16) u80 80),Z1330,Z1330⟩,Z2217,Z3158⟩,⟨⟨Z543,(R (R Z5705 u60 60) u124 124),Z543,Z543⟩,⟨(R u29 Z1483 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2383 45),Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6132,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R (R Z7475 u16 16) u80 80),Z1765,Z1765⟩,Z2575,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5186,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),Z6548,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1976,(R u56 Z2852 56)⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1359,Z6839,Z1359,Z1359⟩,Z2251,(R u64 Z3268 64)⟩,⟨⟨Z568,(R (R Z5780 u60 60) u124 124),Z568,Z568⟩,⟨(R u29 Z1501 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2472,Z3615⟩,⟨⟨Z934,Z6220,Z934,Z934⟩,⟨Z1824,Z7737,Z1824,Z1824⟩,(R u113 Z2614 113),Z4277⟩⟩,⟨⟨⟨Z161,(R Z5267 u96 96),Z161,Z161⟩,⟨(R Z1172 u24 24),Z6608,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u72 Z2071 72),(R (R Z2972 u42 42) u60 60)⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1403,Z6869,Z1403,Z1403⟩,(R u45 Z2300 45),Z3351⟩,⟨⟨Z606,Z5960,Z606,Z606⟩,⟨(R u29 Z1556 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2510 113),Z3680⟩,⟨⟨Z991,(R (R Z6294 u16 16) u80 80),Z991,Z991⟩,⟨Z1846,Z7782,Z1846,Z1846⟩,(R u113 Z2708 113),Z4620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21634 ok21634)

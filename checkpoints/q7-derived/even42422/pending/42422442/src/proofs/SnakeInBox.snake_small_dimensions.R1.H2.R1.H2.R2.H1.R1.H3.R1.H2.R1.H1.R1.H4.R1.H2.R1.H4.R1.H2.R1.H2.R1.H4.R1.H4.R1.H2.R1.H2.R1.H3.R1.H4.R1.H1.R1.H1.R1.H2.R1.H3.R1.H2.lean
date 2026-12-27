import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s25499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109956397858844) (lf 57349) (lf 57349)) (node (lf 3154485289) (lf 963882476215320652) (lf 3154485289) (lf 3154485289)) (node (lf 8191327264458147414166) (lf 8560036922513145774088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1144050111280365750)) (node (node (lf 9597722763) (lf 13690830878) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 85221278613512) (lf 1515577) (lf 1515577)) (node (lf 6510288977) (lf 9076770944255903072278) (lf 6510288977) (lf 6510288977)) (lf 3490077)) (node (node (lf 118209782145159) (lf 17046683688) (lf 118209782145159) (lf 118209782145159)) (node (lf 14295834757) (lf 1044920335634071572) (lf 14295834757) (lf 14295834757)) (lf 108807456308923179341512744) (lf 3539287)) (node (node (lf 1035927981531652258) (lf 117659421818926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028197523471) (lf 1130533261190987832) (lf 61028197523471) (lf 61028197523471)) (lf 1080995317913796782) (lf 95668451000366))) (node (node (node (lf 729663413244969092) (lf 1144030862041055260) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 16308920467) (lf 1135023662652096590) (lf 16308920467) (lf 16308920467)) (node (lf 119311374647496) (lf 9002749775282748817420) (lf 119311374647496) (lf 119311374647496)) (lf 8389566525)) (node (node (lf 13758472325) (lf 783720896249823272) (lf 13758472325) (lf 13758472325)) (node (lf 1548459) (lf 1130484879725854732) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 7969885242734605287460) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 1261038683465875464) (lf 9297978762848117375020) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 118210990497927) (lf 137998776270870) (lf 118210990497927) (lf 118210990497927)) (lf 16040943819) (lf 3228009)) (node (node (lf 7046897705) (lf 12080234548) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 1107994370387132486) (lf 1728595) (lf 1728595)) (lf 7584161873) (lf 1144030862041055299))) (node (node (node (lf 1220741) (lf 116553870016542) (lf 1220741) (lf 1220741)) (node (lf 101716973625493) (lf 138552693194836) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 6789149494732342476814) (lf 1728667) (lf 1728667)) (lf 8523849825)) (node (node (lf 1171593) (lf 12080021544) (lf 1171593) (lf 1171593)) (node (lf 4094074909) (lf 1071941932861472780) (lf 4094074909) (lf 4094074909)) (node (lf 16443613413) (lf 8781695104366632828964) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 10551960982613777399822) (lf 11543511084) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745161) (lf 972867689868099620) (lf 57730333745161) (lf 57730333745161)) (lf 130307900154029) (lf 3309943)) (node (node (lf 59926403915789) (lf 8855337975369133785142) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 1062968269717995608) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007157) (lf 6442696732))) (node (node (node (lf 13355786375) (lf 11677319198) (lf 13355786375) (lf 13355786375)) (node (lf 93696104703966975552176150) (lf 139654083887216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980353237) (lf 7305649325995941199894) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 98966046916740) (lf 131948912164904) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341855) (lf 85221681266702) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1108015258624950352) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 125906229502117) (lf 900815588220796974) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 1130531060959739942) (lf 59928820162573) (lf 59928820162573)) (lf 9298240007367613317292) (lf 548894)) (node (node (lf 3154436111) (lf 12214599734) (lf 3154436111) (lf 3154436111)) (node (lf 65427317907527) (lf 1108015261108060268) (lf 65427317907527) (lf 65427317907527)) (lf 1103514964915290292) (lf 11543085084)))) (node (node (node (node (lf 90119) (lf 112156629106716) (lf 90119) (lf 90119)) (node (lf 1369155862459154472) (lf 116561923440716) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 9076798001593970114710) (lf 8560262102494514708488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372058511608756486326)) (node (node (lf 13624270987) (lf 1080980466318344222) (lf 13624270987) (lf 13624270987)) (node (lf 3825639465) (lf 1044920334828765192) (lf 3825639465) (lf 3825639465)) (node (lf 942181) (lf 747687703466000420) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 963870385950048390) (lf 7527055302971760164908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554317000) (lf 1071941933398343700) (lf 125358554317000) (lf 125358554317000)) (lf 132506789404873) (lf 3490139)) (node (node (lf 2751782949) (lf 131953073193006) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644899552838074382) (lf 108862053679174) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1974385) (lf 12080930868))) (node (node (node (lf 2483101701) (lf 1144031961552699420) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 1144031961552699470) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 9076861010750892507148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054572732)) (node (node (lf 25840603750411) (lf 94563234840616) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564843) (lf 747682759690207244) (lf 1564843) (lf 1564843)) (node (lf 1089999768121016482) (lf 9076689887159191650340) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3506479)) (node (node (lf 1269787) (lf 8855355984270085161004) (lf 1269787) (lf 1269787)) (node (lf 1035945575462789254) (lf 1044920335768289302) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 68726792478797) (lf 3457387)) (node (node (lf 11745468587) (lf 963869282746941492) (lf 11745468587) (lf 11745468587)) (node (lf 16309199059) (lf 127553751547984) (lf 16309199059) (lf 16309199059)) (lf 132507192107241) (lf 786499))) (node (node (node (lf 1543577607) (lf 810742494416699422) (lf 1543577607) (lf 1543577607)) (node (lf 134702322458773) (lf 131955757547606) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 6125057704176870785044) (lf 1810525) (lf 1810525)) (lf 211114689265776)) (node (node (lf 10134659219) (lf 1135007169977434152) (lf 10134659219) (lf 10134659219)) (node (lf 11658900734476825231388) (lf 1130538755796418572) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16443547813) (lf 8560118003799113007142) (lf 16443547813) (lf 16443547813)) (lf 3506491)) (node (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 1071946881670430756) (lf 128107668906183) (lf 128107668906183)) (lf 139104396091597) (lf 3219847)) (node (node (lf 130303739125901) (lf 954863182198456374) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237781) (lf 1130538760896692312) (lf 121510599237781) (lf 121510599237781)) (lf 13724936101522781798452) (lf 95660598951964))) (node (node (node (lf 11208417415) (lf 12080021534) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 698134917183275016) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 8781388851895389683734) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 116560313360516) (lf 1135023662652096552) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819292335) (lf 1130531059349127182) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 9076897092324469669996) (lf 16577847527) (lf 16577847527)) (lf 3359055)) (node (node (lf 1026919682161262724) (lf 112161863598126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480331) (lf 1130534359494672422) (lf 15906480331) (lf 15906480331)) (lf 69826438324303) (lf 10939383848)) (node (node (lf 91277957943849737030778894) (lf 139650191573046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151126) (lf 1130538762373087342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975031351) (lf 954858784151683100)))) (node (node (node (node (lf 1204357) (lf 117653516173340) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 1135019264605683788) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 7969669056758351577100) (lf 6510288983) (lf 6510288983)) (lf 1007723)) (node (node (lf 42334217805837) (lf 1080981565829988382) (lf 42334217805837) (lf 42334217805837)) (node (lf 516157) (lf 1071941932593037320) (lf 516157) (lf 516157)) (node (lf 843811) (lf 7305739405685070168100) (lf 843811) (lf 843811)) (lf 3178789)) (node (node (lf 5972877333) (lf 95669054717996) (lf 5972877333) (lf 5972877333)) (node (lf 125358554316932) (lf 1130538756333289492) (lf 125358554316932) (lf 125358554316932)) (lf 128108541542600) (lf 3408225)) (node (node (lf 7046766631) (lf 100067638165556) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412361) (lf 1044943975603830854) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913489) (lf 13422362691))) (node (node (node (lf 9463472261) (lf 139646433230876) (lf 9463472261) (lf 9463472261)) (node (lf 93089501971846011145191444) (lf 1144046255204073550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 6789140487533087719438) (lf 2056413) (lf 2056413)) (lf 8523800687)) (node (node (lf 9961593097067773902854) (lf 900815587817930792) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466523) (lf 891797947766325260) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 1071946878650286116) (lf 7047258149) (lf 7047258149)) (lf 3309873)) (node (node (lf 1269899) (lf 11543363628) (lf 1269899) (lf 1269899)) (node (lf 57729796874311) (lf 1130534358420930582) (lf 57729796874311) (lf 57729796874311)) (lf 68726792233005) (lf 3162479)) (node (node (lf 15772016811) (lf 1080962874132398132) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 130852286480464) (lf 16309182611) (lf 16309182611)) (lf 16175186152) (lf 17046986878))) (node (node (node (lf 2617368583) (lf 963864884028997662) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 9372081014206750490710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321693) (lf 7969732111551181389844) (lf 6510321693) (lf 6510321693)) (lf 3219847)) (node (node (lf 1220629) (lf 13422362664) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 9076861025044543668262) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 1351717) (lf 8855247898978539700270) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 1130504672680280102) (lf 128107668906121) (lf 128107668906121)) (lf 139104127590573) (lf 3539325)) (node (node (lf 1062952877763674276) (lf 12214452278) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832803989) (lf 1130534363923857512) (lf 14832803989) (lf 14832803989)) (lf 134706483601589) (lf 327708))) (node (node (node (lf 1122313) (lf 963870381587218462) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 698140414741495816) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 8707610882799672016918) (lf 8523604055) (lf 8523604055)) (lf 3260687)) (node (node (lf 2080563207) (lf 131948912312360) (lf 2080563207) (lf 2080563207)) (node (lf 1548473) (lf 1107970730014720014) (lf 1548473) (lf 1548473)) (lf 16577781927) (lf 3342675)) (node (node (lf 88858040197222780681601030) (lf 11677581358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464460) (lf 891813891691561016) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140203907735787) (lf 810742501865848876)) (node (node (lf 131404458746023) (lf 13422411848) (lf 131404458746023) (lf 131404458746023)) (node (lf 122610110881943) (lf 6125057697579801018376) (lf 122610110881943) (lf 122610110881943)) (lf 140204310421719) (lf 98961281417244)))) (node (node (node (node (lf 1335431) (lf 139646433083420) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 139651667968076) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 738667310071709708) (lf 5973385289) (lf 5973385289)) (lf 2056427)) (node (node (lf 9887797121271134789636) (lf 786462) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 417835) (lf 1107970729612066824) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 8707691955289546227748) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 3825377289) (lf 8855247897879028072492) (lf 3825377289) (lf 3825377289)) (node (lf 98531217785703672605851654) (lf 1130504671606538262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449976939) (lf 3162467)) (node (node (lf 3825541157) (lf 918833286473154612) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192777) (lf 1071965573368102982) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761) (lf 131948912164899))) (node (node (node (lf 10000375941) (lf 95660598951966) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056415) (lf 8560027918612425900046) (lf 2056415) (lf 2056415)) (lf 1148555360443547838)) (node (node (lf 11745222791) (lf 1080959575597105192) (lf 11745222791) (lf 11745222791)) (node (lf 2056347) (lf 1044920335097200652) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 8781623046772594769956) (lf 15906709733) (lf 15906709733)) (lf 3506485)) (node (node (lf 10478164998020038606860) (lf 8855401020266358947884) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259986953) (lf 891802896575283236) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873101) (lf 3482023)) (node (node (lf 3020201997) (lf 131953475846196) (lf 3020201997) (lf 3020201997)) (node (lf 12544308438262711230546) (lf 135250333057104) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16577896691) (lf 95660598870044))) (node (node (node (lf 4765048839) (lf 918829986595848222) (lf 4765048839) (lf 4765048839)) (node (lf 30239992635415) (lf 16912449632) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369933) (lf 9076626827968315326484) (lf 8389369933) (lf 8389369933)) (lf 3482023)) (node (node (lf 5704491029) (lf 1144026463994478632) (lf 5704491029) (lf 5704491029)) (node (lf 4228309023) (lf 1130494775464869902) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 972886377069412422) (lf 7449927719) (lf 7449927719)) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 7896026214343152943150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 137999850012710) (lf 13758980235) (lf 13758980235)) (lf 9298240007368016167084) (lf 3244417)) (node (node (lf 1062952877763625100) (lf 963870382258569270) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106587207) (lf 1130538761970434152) (lf 48934106587207) (lf 48934106587207)) (lf 134705544077493) (lf 94563234840604))) (node (node (node (lf 13490004101) (lf 13422362654) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 828747552714588168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587351) (lf 8560262110191096102934) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 30238650327059) (lf 16107044904) (lf 30238650327059) (lf 30238650327059)) (node (lf 680003) (lf 891797948303196180) (lf 680003) (lf 680003)) (lf 62129454227529) (lf 3539285)) (node (node (lf 100617059360903) (lf 8855392014166615818286) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806791) (lf 1130522266074546232) (lf 61028331806791) (lf 61028331806791)) (lf 140203907735727) (lf 11544059948)) (node (node (lf 1071961176664260774) (lf 13422559304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211661586583) (lf 8707601867903835865096) (lf 118211661586583) (lf 118211661586583)) (lf 140204310323383) (lf 1144013269854748700))))) (node (node (node (node (node (lf 90117) (lf 109957605818396) (lf 90117) (lf 90117)) (node (lf 7583686701) (lf 13690847308) (lf 7583686701) (lf 7583686701)) (node (lf 9076798002144061571222) (lf 8560117987306438590472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1144050111280234678)) (node (node (lf 11476770955) (lf 117653516173342) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813353) (lf 137997836746760) (lf 31339772813353) (lf 31339772813353)) (node (lf 12986944728738600517712) (lf 9076861016248450646038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845)) (node (node (lf 100065692762246) (lf 1144052852273938472) (lf 100065692762246) (lf 100065692762246)) (node (lf 15369576581) (lf 1130531059751780372) (lf 15369576581) (lf 15369576581)) (lf 13282128667113555558440) (lf 3359067)) (node (node (lf 1035923583015338118) (lf 9371909855430677545006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465414) (lf 1071957876786708536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144046262788374702) (lf 11678277678))) (node (node (node (lf 1089541) (lf 1080981565829988380) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 117654187327566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564376776) (lf 9076536751577721241612) (lf 14564376776) (lf 14564376776)) (lf 114852565098911132447113276)) (node (node (lf 13758734477) (lf 810742494416699432) (lf 13758734477) (lf 13758734477)) (node (lf 1548443) (lf 698140415009931276) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 8560181053094384680996) (lf 1990891) (lf 1990891)) (lf 3506473)) (node (node (lf 1261056277933637652) (lf 7527172396562072010796) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 126458200129735) (lf 972859988789911574) (lf 126458200129735) (lf 126458200129735)) (lf 16040943787) (lf 3260777)) (node (node (lf 7046766601) (lf 954862083492184116) (lf 7046766601) (lf 7046766601)) (node (lf 5839167571) (lf 1130538759688732742) (lf 5839167571) (lf 5839167571)) (lf 925801) (lf 14362001475))) (node (node (node (lf 1351813) (lf 117653515862046) (lf 1351813) (lf 1351813)) (node (lf 134702591025317) (lf 139652204838996) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056395) (lf 7969885230639977381902) (lf 2056395) (lf 2056395)) (lf 8523751521)) (node (node (lf 1155209) (lf 900819985864507432) (lf 1155209) (lf 1155209)) (node (lf 4094009373) (lf 1130534357749841932) (lf 4094009373) (lf 4094009373)) (node (lf 1941733) (lf 9076843009546522525732) (lf 1941733) (lf 1941733)) (lf 3309881)) (node (node (lf 86441664369572064459407374) (lf 1135001672419639340) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14564270279) (lf 1044925283906158628) (lf 14564270279) (lf 14564270279)) (lf 139104396091621) (lf 3342711)) (node (node (lf 90673421238057828838834188) (lf 109963377180726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308438262711230484) (lf 1130533263338471512) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 68727329415253) (lf 131948911771676))) (node (node (node (lf 10134610055) (lf 98961281417246) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407757334) (lf 139654889193596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353229) (lf 738672807629848598) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 116558232961156) (lf 639016) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 137998239399950) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 9076861052532334362712) (lf 16577798375) (lf 16577798375)) (lf 3440973)) (node (node (lf 810742502000967812) (lf 109962840309806) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124504285802504266) (lf 1062940781927301158) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1957999) (lf 138546787147806)) (node (node (lf 7449468967) (lf 1144014369366736950) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 1130538762238869612) (lf 65426780905495) (lf 65426780905495)) (lf 1135041811574325428) (lf 810743593928343580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 167133283991592) (lf 117661435084876) (lf 167133283991592) (lf 167133283991592)) (node (lf 1777753) (lf 9076861008551869251592) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 14227767326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405154423445291048) (lf 1130531058946473992) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 827459) (lf 7969741127546529169444) (lf 827459) (lf 827459)) (lf 3473695)) (node (node (lf 117659959222406) (lf 783720898397323308) (lf 117659959222406) (lf 117659959222406)) (node (lf 116561924391044) (lf 1130534358286712852) (lf 116561924391044) (lf 116561924391044)) (lf 132506789388489) (lf 3539291)) (node (node (lf 22542605918217) (lf 138550143057966) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523156041) (lf 138001997496390) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946281) (lf 12080144436))) (node (node (node (lf 1409392645) (lf 131948912312348) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 786510) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 6051207674188580175886) (lf 1827037) (lf 1827037)) (lf 1139548160517701820)) (node (node (lf 43432789794827) (lf 963864884028997672) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564827) (lf 1130494775330652172) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 972867685371740196) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 237595) (lf 112161729380396) (lf 237595) (lf 237595)) (node (lf 126458200121478) (lf 1130531059885998102) (lf 126458200121478) (lf 126458200121478)) (lf 68727060930637) (lf 3506539)) (node (node (lf 11611234443) (lf 8855401024664405458996) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 138004279394384) (lf 14295916691) (lf 14295916691)) (lf 132507124990184) (lf 16107044931))) (node (node (node (lf 2617319431) (lf 918828887084204062) (lf 2617319431) (lf 2617319431)) (node (lf 6936804533563976614036) (lf 9298239994716249522262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 6789140490831622602772) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 12013707411) (lf 109956397858856) (lf 12013707411) (lf 12013707411)) (node (lf 1548469) (lf 698140415144149006) (lf 1548469) (lf 1548469)) (node (lf 1876133) (lf 8781478932684030279718) (lf 1876133) (lf 1876133)) (lf 3522875)) (node (node (lf 1368227) (lf 139649520484396) (lf 1368227) (lf 1368227)) (node (lf 15638143177) (lf 1098968479434702884) (lf 15638143177) (lf 15638143177)) (lf 139104396091565) (lf 3375485)) (node (node (lf 103915460010125) (lf 963870381587415094) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443449557) (lf 1062977065811017832) (lf 16443449557) (lf 16443449557)) (lf 13724904574675183108148) (lf 5234819100))) (node (node (node (lf 13355901063) (lf 918834384642424862) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 698136016694919176) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338127) (lf 6789149499130388987926) (lf 6510338127) (lf 6510338127)) (lf 3162383)) (node (node (lf 1237015) (lf 1080981565829988392) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 1062934733740933134) (lf 17114325175) (lf 17114325175)) (lf 16040911047) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 963865983540903982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 1130537658029604902) (lf 13758980237) (lf 13758980237)) (lf 61030076637231) (lf 131948911853603)) (node (node (lf 96218744414351) (lf 9372080996614564446262) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 1130538762775740532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13798732086116386390102) (lf 1080959575597105180)))) (node (node (node (node (lf 1335429) (lf 6443089948) (lf 1335429) (lf 1335429)) (node (lf 7717953587) (lf 1144026463994642508) (lf 7717953587) (lf 7717953587)) (node (lf 5973401673) (lf 6125057699778824273932) (lf 5973401673) (lf 5973401673)) (lf 2072827)) (node (node (lf 9887652997285959254020) (lf 14362001438) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 499763) (lf 1130534357481406472) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 828752496758816804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 3825393673) (lf 7527082324569524437036) (lf 3825393673) (lf 3825393673)) (node (lf 1630279) (lf 738675561106538518) (lf 1630279) (lf 1630279)) (lf 131957033582792) (lf 3440993)) (node (node (lf 31338833174537) (lf 900818887963639860) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 1130531063107223622) (lf 62128917192783) (lf 62128917192783)) (lf 7584211049) (lf 1080976068271767619))) (node (node (node (lf 10000343173) (lf 16107044892) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593337380) (lf 16912449614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 7305649321597894688782) (lf 1810587) (lf 1810587)) (lf 115457101795695841518534718)) (node (node (lf 9961593105863866925062) (lf 95662746484776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056371) (lf 1130512367516958732) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 1098968476817162276) (lf 7852630117) (lf 7852630117)) (lf 3375413)) (node (node (lf 33537050976269) (lf 1144008871808450604) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453641) (lf 1107970730551590934) (lf 44535120453641) (lf 44535120453641)) (lf 110016382146554406048989228) (lf 3244399)) (node (node (lf 8633859947400709554314) (lf 12080382004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 138004682096720) (lf 1744981) (lf 1744981)) (lf 16175169768) (lf 17046683715))) (node (node (node (lf 4764852231) (lf 94564442800158) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 16107044960) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 8560027921910960783380) (lf 6241820749) (lf 6241820749)) (lf 3293443)) (node (node (lf 1946329107) (lf 112156629106728) (lf 1946329107) (lf 1946329107)) (node (lf 16980091061) (lf 738668412469018638) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 9002983986652628320312) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 29140078370853) (lf 98967723868206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296258696) (lf 891803996086911014) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307497500845) (lf 3359103)) (node (node (lf 1062944631225090188) (lf 954863183003811894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443416725) (lf 1099005862830047336) (lf 16443416725) (lf 16443416725)) (lf 139104664461525) (lf 138546786926620))) (node (node (node (lf 4899282953) (lf 100062001020958) (lf 4899282953) (lf 4899282953)) (node (lf 135801968418983) (lf 738675560167014408) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054815) (lf 9002758787979561713686) (lf 6376054815) (lf 6376054815)) (lf 3375385)) (node (node (lf 3691241495) (lf 786472) (lf 3691241495) (lf 3691241495)) (node (lf 12752224440) (lf 1130538755930636302) (lf 12752224440) (lf 12752224440)) (lf 15503777959) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 1135002771931119662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 1130512370469748792) (lf 44535523139655) (lf 44535523139655)) (lf 132507192090799) (lf 1080958479508570156)) (node (node (lf 131403384938639) (lf 116561655005256) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303)) (lf 140204310421687) (lf 98962489376796)))) (node (node (node (node (lf 1204363) (lf 116554675683356) (lf 1204363) (lf 1204363)) (node (lf 16308936883) (lf 963886874261880910) (lf 16308936883) (lf 16308936883)) (node (lf 6510288969) (lf 7969732107153134878732) (lf 6510288969) (lf 6510288969)) (lf 2072701)) (node (node (lf 11610988683) (lf 16107044894) (lf 11610988683) (lf 11610988683)) (node (lf 94905178124558540946620442) (lf 1130538755527983112) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876131) (lf 8781478931584518651940) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 5972860937) (lf 98967589650476) (lf 5972860937) (lf 5972860937)) (node (lf 98531217821732469624815622) (lf 891797948437413910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 109412288176133265261412394) (lf 3195235)) (node (node (lf 2751766537) (lf 112162266251316) (lf 2751766537) (lf 2751766537)) (node (lf 12396716465226540220488) (lf 1130534361642156102) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7584194665) (lf 131948912164931))) (node (node (node (lf 11074117765) (lf 109955994943518) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025331) (lf 9298122900026426048596) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826971) (lf 8781388847497343172622) (lf 1826971) (lf 1826971)) (lf 1148555359906676926)) (node (node (lf 95667109314694) (lf 11677319208) (lf 95667109314694) (lf 95667109314694)) (node (lf 9224227824150015983770) (lf 1130531059214909452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 9002983975657512042532) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 10551816850382935736334) (lf 117659287601196) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333810761) (lf 1130512369127571492) (lf 57730333810761) (lf 57730333810761)) (lf 132507057873069) (lf 3195253)) (node (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (node (lf 12544200349672429731860) (lf 138005219033168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16577880275) (lf 98959536406556))) (node (node (node (lf 9597689991) (lf 95662746484766) (lf 9597689991) (lf 9597689991)) (node (lf 65424633159703) (lf 17046683744) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 9002983966861419020308) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 5704687637) (lf 116553870327848) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 1130504671069667342) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 8781623065464292442182) (lf 7986798663) (lf 7986798663)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 819750796135940142) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772246155) (lf 972868789379727398) (lf 15772246155) (lf 15772246155)) (lf 8855504637150434525356) (lf 3342721)) (node (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 1130534364192292972) (lf 65426915254343) (lf 65426915254343)) (lf 1135041812513980628) (lf 963864884028997660))) (node (node (node (lf 109960357789828) (lf 112155421147166) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17047478486) (lf 8707836062781040951318) (lf 17047478486) (lf 17047478486)) (lf 3391773)) (node (node (lf 47832446984211) (lf 1135039055815114792) (lf 47832446984211) (lf 47832446984211)) (node (lf 14295867593) (lf 1130512368053829652) (lf 14295867593) (lf 14295867593)) (lf 57731139051561) (lf 3359063)) (node (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523106831) (lf 1044936279022436408) (lf 44535523106831) (lf 44535523106831)) (lf 140203773485231) (lf 11543273516)) (node (node (lf 1071952929991475342) (lf 131954818023496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 6789149491433807593480) (lf 122609976533143) (lf 122609976533143)) (lf 140204310192311) (lf 100060793061404))))) (node (node (node (node (node (lf 286725) (lf 13422362652) (lf 286725) (lf 286725)) (node (lf 7583686697) (lf 7896161338824648720460) (lf 7583686697) (lf 7583686697)) (node (lf 9076770979996205891734) (lf 8707691939896383438856) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1112522164304265398)) (node (node (lf 13624254603) (lf 131948912164894) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 972862740790706184) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 6789149506826970382372) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 117657878806662) (lf 6641611587432091074604) (lf 117657878806662) (lf 117657878806662)) (node (lf 15369674957) (lf 1062934734143586324) (lf 15369674957) (lf 15369674957)) (lf 13282160193960348811304) (lf 3391835)) (node (node (lf 1035927981061849222) (lf 11677728814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100948774286038799349235726) (lf 1130534360702631992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788341934) (lf 11677491246))) (node (node (node (lf 872488965) (lf 14362001436) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1080981565829988430) (lf 1482805) (lf 1482805)) (node (lf 14564360392) (lf 8707691942095406694412) (lf 14564360392) (lf 14564360392)) (lf 1139548161054703836)) (node (node (lf 918828891447050372) (lf 900814488306286632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056381) (lf 738675560435449868) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 8781541981979301953572) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 1261056277933637640) (lf 7896107278036934131756) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 117661167575174) (lf 972862741730230294) (lf 117661167575174) (lf 117661167575174)) (lf 9224444023324234301610) (lf 3309929)) (node (node (lf 89464347826474012186542088) (lf 116560312827956) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 102158438002440724053245970) (lf 118757658394704) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7584161873) (lf 1135024762163740739))) (node (node (node (lf 1105927) (lf 6442778654) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 1080981565830070358) (lf 134702591025301) (lf 134702591025301)) (node (lf 1663131) (lf 8781623034677966864398) (lf 1663131) (lf 1663131)) (lf 8389533793)) (node (node (lf 9530605704) (lf 963870381587218472) (lf 9530605704) (lf 9530605704)) (node (lf 8389107757) (lf 1098963530625744908) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 9076861023945032040484) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 303139) (lf 1144008871808598060) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 1062939682415673380) (lf 15638012103) (lf 15638012103)) (lf 132507057823949) (lf 3449251)) (node (node (lf 95119232770189) (lf 7896125297933001785398) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 1071975468972752984) (lf 119311307530389) (lf 119311307530389)) (lf 68727329300533) (lf 245788))) (node (node (node (lf 11208351879) (lf 98962489376798) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 137997836312584) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553297895628) (lf 7969732112650693017622) (lf 138553297895628) (lf 138553297895628)) (lf 3326217)) (node (node (lf 116560313360530) (lf 1080980466318344232) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564847) (lf 972862741193359374) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 9076861061328427384936) (lf 15638257863) (lf 15638257863)) (lf 3457357)) (node (node (lf 1026919682631049378) (lf 918829986730311726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12249052440094493458444) (lf 1130533259983028262) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 69826572574799) (lf 94568939094056)) (node (node (lf 7449468943) (lf 131953610063926) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038939215151174) (lf 1130537662861443182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023543) (lf 819750793317302300)))) (node (node (node (node (lf 1106053) (lf 1135019264605519900) (lf 1106053) (lf 1106053)) (node (lf 167133283975208) (lf 1080976068271931468) (lf 167133283975208) (lf 167133283975208)) (node (lf 53332287348821) (lf 6051207673089068548108) (lf 53332287348821) (lf 53332287348821)) (lf 1024123)) (node (node (lf 1155085) (lf 1135023662652096542) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 1062934733338279944) (lf 12416639157) (lf 12416639157)) (node (lf 827427) (lf 8560036937906308562980) (lf 827427) (lf 827427)) (lf 3490079)) (node (node (lf 1543675913) (lf 783720899605282860) (lf 1543675913) (lf 1543675913)) (node (lf 125358017413252) (lf 1098963531162615828) (lf 125358017413252) (lf 125358017413252)) (lf 1080992019110461640) (lf 3318163)) (node (node (lf 3825541159) (lf 139649654702126) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412365) (lf 972886381565771846) (lf 53331750412365) (lf 53331750412365)) (lf 7584211053) (lf 12214362166))) (node (node (node (lf 2483134469) (lf 786460) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299797) (lf 139646433230926) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810643) (lf 7969669057857863204878) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700)) (node (node (lf 43433863667727) (lf 11543085096) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056383) (lf 828747552983023628) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 1044925280483409956) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 253979) (lf 963864884029276204) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1062934734277804054) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 3539307)) (node (node (lf 15772000427) (lf 117659824472116) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 129752774836304) (lf 16309215443) (lf 16309215443)) (lf 132507124990184) (lf 16912769148))) (node (node (node (lf 4764803079) (lf 94563234840606) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321741) (lf 7305649324896429572116) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 14161207443) (lf 963880277192015912) (lf 14161207443) (lf 14161207443)) (node (lf 1548461) (lf 1130485979371716622) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 972868784883367974) (lf 1892455) (lf 1892455)) (lf 3244349)) (node (node (lf 1400995) (lf 7527082325669036064814) (lf 1400995) (lf 1400995)) (node (lf 14564270217) (lf 1107975678689460260) (lf 14564270217) (lf 14564270217)) (lf 132507057627309) (lf 3391869)) (node (node (lf 130303739076749) (lf 100062001217590) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368533) (lf 1130533264412213352) (lf 14564368533) (lf 14564368533)) (lf 139104664576213) (lf 6442778652))) (node (node (node (lf 13356032135) (lf 100060793061406) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 698139315229851656) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 747680006884605974) (lf 8523620447) (lf 8523620447)) (lf 3211535)) (node (node (lf 2080563219) (lf 14362001448) (lf 2080563219) (lf 2080563219)) (node (lf 17114325167) (lf 1071941932995690510) (lf 17114325167) (lf 17114325167)) (lf 16040911015) (lf 3178833)) (node (node (lf 1368103) (lf 95663954706478) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 1107976778201088038) (lf 14832738445) (lf 14832738445)) (lf 69826438094895) (lf 1335336)) (node (node (lf 131403384971431) (lf 112163608428616) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 6124985639985762959368) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 13798732086116386390070) (lf 11677319196)))) (node (node (node (node (lf 1138823) (lf 131948912164892) (lf 1138823) (lf 1138823)) (node (lf 7717969971) (lf 131955086458956) (lf 7717969971) (lf 7717969971)) (node (lf 53332287332425) (lf 6789140486433576091660) (lf 53332287332425) (lf 53332287332425)) (lf 2089211)) (node (node (lf 9887797112474035109892) (lf 1144031961552699422) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 516147) (lf 1098963530357309448) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 7969822192339821985828) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 5972877321) (lf 810742496161595436) (lf 5972877321) (lf 5972877321)) (node (lf 98531217821735768226848834) (lf 747682760361295894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 131957033566408) (lf 3473761)) (node (node (lf 57728185999399) (lf 109963242962996) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750395977) (lf 1062958374113345606) (lf 53331750395977) (lf 53331750395977)) (lf 925807) (lf 13690830915))) (node (node (node (lf 11074084997) (lf 16912449564) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337364) (lf 17046683726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 738668409583337486) (lf 1827027) (lf 1827027)) (lf 1148555360443678942)) (node (node (lf 9961593105864873598982) (lf 963865983540641832) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1400987) (lf 85221547048972) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1107975676206120996) (lf 7315693605) (lf 7315693605)) (lf 3391797)) (node (node (lf 10478164980977407000588) (lf 116559775957036) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745223) (lf 747687708499165220) (lf 57730333745223) (lf 57730333745223)) (lf 110016824881924623227781164) (lf 3285391)) (node (node (lf 1417261) (lf 1135006070466150452) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 134150821412944) (lf 64327135158293) (lf 64327135158293)) (lf 1990771) (lf 2684600348))) (node (node (node (lf 2617434119) (lf 11543085086) (lf 2617434119) (lf 2617434119)) (node (lf 31339772698647) (lf 1135039055815114848) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 6789149498030877360148) (lf 8389369941) (lf 8389369941)) (lf 3326211)) (node (node (lf 3556941843) (lf 1080976068271767592) (lf 3556941843) (lf 3556941843)) (node (lf 16980091053) (lf 1130493675953225742) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 8707908139066776682552) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 29139809902597) (lf 819750794927980590) (lf 29139809902597) (lf 29139809902597)) (node (lf 5302231115) (lf 1130512369261789222) (lf 5302231115) (lf 5302231115)) (lf 139104127393965) (lf 3383707)) (node (node (lf 1062952877763674252) (lf 116560447045686) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 1130537662458789992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461493) (lf 783720896249823260))) (node (node (node (lf 9740205152082650513412) (lf 12214255646) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802505322663) (lf 747682759421771784) (lf 135802505322663) (lf 135802505322663)) (node (lf 6375989279) (lf 7969822184643240591382) (lf 6375989279) (lf 6375989279)) (lf 3424537)) (node (node (lf 5838725143) (lf 138546787385384) (lf 5838725143) (lf 5838725143)) (node (lf 581699) (lf 738675560972320788) (lf 581699) (lf 581699)) (lf 9076870068535266164902) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 1144009971320078382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139599) (lf 101165472284728) (lf 44535523139599) (lf 44535523139599)) (lf 140203907735783) (lf 1080958476085649452)) (node (node (lf 131404458745999) (lf 8855401035659521736776) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441649815) (lf 738665111048454152) (lf 119311441649815) (lf 119311441649815)) (lf 135805995245751) (lf 1080962874132037660)))) (node (node (node (node (lf 1335435) (lf 1080980466318344220) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 1080980466318344270) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 8560027917512914272268) (lf 119311441764553) (lf 119311441764553)) (lf 8389566573)) (node (node (lf 13758472331) (lf 16912449566) (lf 13758472331) (lf 13758472331)) (node (lf 1564861) (lf 698136016963354636) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 9076626836764408348708) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 5973155861) (lf 9371756731943835041836) (lf 5973155861) (lf 5973155861)) (node (lf 98531217821735768159698950) (lf 1130512368188047382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040960235) (lf 3178857)) (node (node (lf 7046766629) (lf 98962489589812) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078771784) (lf 1098987171132375110) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 925805) (lf 639043))) (node (node (node (lf 1155205) (lf 112155286634526) (lf 1155205) (lf 1155205)) (node (lf 103916265447589) (lf 14227865684) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728715) (lf 9002749776382260445198) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054)) (node (node (lf 9597722761) (lf 1144009971319816232) (lf 9597722761) (lf 9597722761)) (node (lf 1548349) (lf 1062934733606715404) (lf 1548349) (lf 1548349)) (node (lf 1908965) (lf 9076770951952484466724) (lf 1908965) (lf 1908965)) (lf 3408183)) (node (node (lf 10551960965571011592206) (lf 9298122878036193493036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933703852041) (lf 90170356006948) (lf 48933703852041) (lf 48933703852041)) (lf 139104127639757) (lf 3252619)) (node (node (lf 4094009357) (lf 139650057355316) (lf 4094009357) (lf 4094009357)) (node (lf 102762974726248130400632852) (lf 1044953871208480856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243) (lf 100059182252060))) (node (node (node (lf 10134560903) (lf 963865983540641822) (lf 10134560903) (lf 10134560903)) (node (lf 93694038668630720082395158) (lf 1144052852273938528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 9076861015148939018260) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 46732801187861) (lf 117653516173352) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 891797947900542990) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 9076861042636729712710) (lf 7986798631) (lf 7986798631)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 100067235512366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128656552321162) (lf 1130522264866586662) (lf 128656552321162) (lf 128656552321162)) (lf 9298240007368015970476) (lf 94568939094044)) (node (node (lf 3154468903) (lf 9298122883533751631926) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1099008061853302892) (lf 48934106488855) (lf 48934106488855)) (lf 1135041812513980596) (lf 94564442800156))) (node (node (node (lf 1138699) (lf 963882476215304222) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 891797947497889800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338137) (lf 8781623039076013375510) (lf 6510338137) (lf 6510338137)) (lf 3440925)) (node (node (lf 47832447049751) (lf 1144046255204073512) (lf 47832447049751) (lf 47832447049751)) (node (lf 13758963845) (lf 85222083919892) (lf 13758963845) (lf 13758963845)) (lf 13282160193960349040712) (lf 3408215)) (node (node (lf 127005338427527) (lf 9371900848231422787630) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028331806735) (lf 1130531062167699512) (lf 61028331806735) (lf 61028331806735)) (lf 140203773452463) (lf 1144008871808360492)) (node (node (lf 1071961176664260750) (lf 138551887888456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 747672310303211528) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383) (lf 100062001020956))))) (node (node (node (node (node (lf 548869) (lf 954875276826345500) (lf 548869) (lf 548869)) (node (lf 7583670313) (lf 954875277631717452) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061472918) (lf 972852292208951304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1144050110474928310)) (node (node (lf 11476787339) (lf 639006) (lf 11476787339) (lf 11476787339)) (node (lf 3825655849) (lf 1130522262853320712) (lf 3825655849) (lf 3825655849)) (node (lf 876645) (lf 7305658340891777351716) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 117659959222418) (lf 6715398563727063498796) (lf 117659959222418) (lf 117659959222418)) (node (lf 14295867525) (lf 1130533258775068692) (lf 14295867525) (lf 14295867525)) (lf 13282160193960214593576) (lf 3473755)) (node (node (lf 8486322024707295297670) (lf 1144009971320225838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 1107986673805738040) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983726) (lf 1135002771931029550))) (node (node (node (lf 1409359877) (lf 1135024762163740700) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412517) (lf 14362001486) (lf 64324987412517) (lf 64324987412517)) (node (lf 761939) (lf 1062926485121794060) (lf 761939) (lf 761939)) (lf 1139548161054703804)) (node (node (lf 1171471) (lf 918828887084204072) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 1130493675819008012) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 9002902910864219226148) (lf 1990819) (lf 1990819)) (lf 3457327)) (node (node (lf 1261056277933621256) (lf 918828888426643500) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 126457260597382) (lf 972859991139221526) (lf 126457260597382) (lf 126457260597382)) (lf 1941613) (lf 3342697)) (node (node (lf 1400875) (lf 9371900851529957670964) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 138003205521488) (lf 14430150867) (lf 14430150867)) (lf 925777) (lf 1335392))) (node (node (node (lf 1006706695) (lf 327710) (lf 1006706695) (lf 1006706695)) (node (lf 103915996881045) (lf 14362083414) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956932425629850) (lf 9076861011850404134926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1729451534465237088)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (node (lf 8389107741) (lf 1107970729880502284) (lf 8389107741) (lf 8389107741)) (node (lf 2007269) (lf 9076870031144286797860) (lf 2007269) (lf 2007269)) (lf 3391803)) (node (node (lf 319523) (lf 131952938975276) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 1130533259848810532) (lf 13490512009) (lf 13490512009)) (lf 132507057823917) (lf 3187075)) (node (node (lf 130303739125925) (lf 112162400469046) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832836821) (lf 1130534362850115672) (lf 14832836821) (lf 14832836821)) (lf 68727329169461) (lf 138546786844700))) (node (node (node (lf 13355835527) (lf 1080962874132037662) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669491) (lf 85221278965768) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 8560027923010472411158) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 954862087049461892) (lf 14227767336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2089151) (lf 1044920335231418382) (lf 2089151) (lf 2089151)) (node (lf 15638257831) (lf 9076870070726705397868) (lf 15638257831) (lf 15638257831)) (lf 3539277)) (node (node (lf 1026915284114751620) (lf 7896125293534955274286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 1071947981182058534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856700463) (lf 95668450738216)) (node (node (lf 61026049777679) (lf 138550679928886) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 1108016360619688046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 65428660084791) (lf 95662746484764)))) (node (node (node (node (lf 1138821) (lf 1144026463994478620) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 13690994764) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 6789077436038792790028) (lf 5973401685) (lf 5973401685)) (lf 1040507)) (node (node (lf 42333143932939) (lf 117654187327518) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416630964) (lf 1130533257969762312) (lf 12416630964) (lf 12416630964)) (node (lf 843843) (lf 8707610890496253411364) (lf 843843) (lf 843843)) (lf 3522847)) (node (node (lf 3825393685) (lf 8855220876281263800364) (lf 3825393685) (lf 3825393685)) (node (lf 125358554284164) (lf 1130537656821645332) (lf 125358554284164) (lf 125358554284164)) (lf 131957033582820) (lf 3375457)) (node (node (lf 2751782921) (lf 819754094670823476) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434573) (lf 1130522267014070342) (lf 62127843434573) (lf 62127843434573)) (lf 7584211049) (lf 1135007169977540662))) (node (node (node (lf 2483200005) (lf 138546787385372) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 16107044942) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 6125057700878335901710) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 9961448981879698046982) (lf 819750793317302312) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466539) (lf 1130504670935449612) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 1062939679261327396) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 1269907) (lf 94564443078700) (lf 1269907) (lf 1269907)) (node (lf 48933703852103) (lf 1071941933532561430) (lf 48933703852103) (lf 48933703852103)) (lf 62129722466349) (lf 3244397)) (node (node (lf 11745452171) (lf 9371909858729212428340) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 138004547862608) (lf 14430134419) (lf 14430134419)) (lf 16175186156) (lf 16912449603))) (node (node (node (lf 1543626759) (lf 954857684640038942) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759956) (lf 139652339056726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389402717) (lf 738671708118220820) (lf 8389402717) (lf 8389402717)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 1080973869248479272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072765) (lf 738668406630473742) (lf 2072765) (lf 2072765)) (node (lf 7449944167) (lf 8560262118987189125158) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 1466531) (lf 810743595673223214) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 828753601303609382) (lf 15638012041) (lf 15638012041)) (lf 139104127590605) (lf 3416479)) (node (node (lf 846771849111306380) (lf 1080963973643878454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771093) (lf 1071984265065775208) (lf 134704738771093) (lf 134704738771093)) (lf 139104664576181) (lf 131948911853596))) (node (node (node (lf 7305658333200028598407) (lf 954863182198259742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669463) (lf 1130484879457419272) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 7969741119849947774998) (lf 6510338079) (lf 6510338079)) (lf 3244303)) (node (node (lf 5838659603) (lf 1135024762163740712) (lf 5838659603) (lf 5838659603)) (node (lf 1564857) (lf 1130534357884059662) (lf 1564857) (lf 1564857)) (lf 16577781959) (lf 3244369)) (node (node (lf 30239724216359) (lf 1080959575597367342) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 1130538757541249062) (lf 15906480269) (lf 15906480269)) (lf 110620845065368920025317422) (lf 783720904101576748)) (node (node (lf 131403384971407) (lf 963880277192065096) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 7969669054559328321544) (lf 119311441748119) (lf 119311441748119)) (lf 13798700558169410289718) (lf 1144009971319816220)))) (node (node (node (node (lf 1204359) (lf 639004) (lf 1204359) (lf 1204359)) (node (lf 12282405043) (lf 138552156323916) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 7305649320498383061004) (lf 6510288981) (lf 6510288981)) (lf 2056435)) (node (node (lf 9887797121270128132100) (lf 131948912312350) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1007679) (lf 1130537656016338952) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 8560118002699601379364) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 5973155863) (lf 810742497369554988) (lf 5973155863) (lf 5973155863)) (node (lf 98530627489893313900199942) (lf 1130494776001740822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1925227) (lf 3514795)) (node (node (lf 57727112241161) (lf 7896125296833490157620) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192781) (lf 1130533262130511942) (lf 62128917192781) (lf 62128917192781)) (lf 7584211025) (lf 1144026463994478659))) (node (node (node (lf 1122437) (lf 17046683676) (lf 1122437) (lf 1122437)) (node (lf 93091568025198314593222676) (lf 8855401042256591503444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827019) (lf 7969732108252646506510) (lf 1827019) (lf 1827019)) (lf 1148555360443678910)) (node (node (lf 11745222795) (lf 95663954444328) (lf 11745222795) (lf 11745222795)) (node (lf 2056363) (lf 972862741059141644) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 8560262117887677497380) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 10478164998020038606868) (lf 963864884700430380) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964745) (lf 828752501791981604) (lf 48933166964745) (lf 48933166964745)) (lf 139104396091627) (lf 3309935)) (node (node (lf 3020251149) (lf 1144013269855109172) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610133) (lf 138005084799056) (lf 64327403610133) (lf 64327403610133)) (lf 7986913395) (lf 94560953024540))) (node (node (node (lf 4764917767) (lf 1135001672419213342) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508519) (lf 1144046255204073568) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 7305739396888977145876) (lf 6241820701) (lf 6241820701)) (lf 3449251)) (node (node (lf 3557007381) (lf 13690830888) (lf 3557007381) (lf 3557007381)) (node (lf 4228309039) (lf 747682759824424974) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 9076861034940148318264) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 88253503491431971867082756) (lf 7822239238048180518958) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15772262603) (lf 91269867634726) (lf 15772262603) (lf 15772262603)) (lf 9298240007368016167116) (lf 3506559)) (node (node (lf 8707709974640019669132) (lf 9298113876334496874550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1108013062084804712) (lf 1761367) (lf 1761367)) (lf 139104664330421) (lf 810742494416699420))) (node (node (node (lf 13490004103) (lf 1135007169977434142) (lf 13490004103) (lf 13490004103)) (node (lf 135801968320663) (lf 1130494775062216712) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 972859988790345750) (lf 8523603999) (lf 8523603999)) (lf 3490073)) (node (node (lf 5838921751) (lf 139646433230888) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 1130494775867523092) (lf 614467) (lf 614467)) (lf 1908841) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 954858784957300782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232238784583) (lf 138001057972280) (lf 52232238784583) (lf 52232238784583)) (lf 132507192058031) (lf 11543085091)) (node (node (lf 855780147877691534) (lf 117661166649416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (lf 140204310323415) (lf 12080021532)))) (node (node (node (node (lf 1335443) (lf 14227767324) (lf 1335443) (lf 1335443)) (node (lf 16308953267) (lf 14227767374) (lf 16308953267) (lf 16308953267)) (node (lf 14564376788) (lf 8781388846397831544844) (lf 14564376788) (lf 14564376788)) (lf 8389566557)) (node (node (lf 11610988677) (lf 17046683678) (lf 11610988677) (lf 11610988677)) (node (lf 1548467) (lf 698139315498287116) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 891802891542118436) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 5973155849) (lf 100067101294636) (lf 5973155849) (lf 5973155849)) (node (lf 127008023060679) (lf 85222218137622) (lf 127008023060679) (lf 127008023060679)) (lf 15906726059) (lf 3211625)) (node (node (lf 3825541129) (lf 1080962874132250676) (lf 3825541129) (lf 3825541129)) (node (lf 12396716473473078755400) (lf 1130537660177088582) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7584194641) (lf 14227767363))) (node (node (node (lf 11074183301) (lf 5234819102) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447573) (lf 131955623329876) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 9076536752677232869390) (lf 2056403) (lf 2056403)) (lf 8523849841)) (node (node (lf 1171597) (lf 918833285130780712) (lf 1171597) (lf 1171597)) (node (lf 4094074925) (lf 1130533258238197772) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 8707908128071660404772) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 1080958476085887020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 137999715794980) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639725) (lf 3277175)) (node (node (lf 7315234829) (lf 9372080995515052818484) (lf 7315234829) (lf 7315234829)) (node (lf 12544308436063486623764) (lf 1130531064315183192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9224480056519836713138) (lf 5234737180))) (node (node (node (lf 11208302727) (lf 95663954444318) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 6125057705276382412822) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 117110136283283) (lf 6443089960) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 1130512367651176462) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 1044953867785797712) (lf 6912794663) (lf 6912794663)) (lf 3375437)) (node (node (lf 99517413499013) (lf 9371765740242601426990) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140) (lf 548892)) (node (node (lf 4228243495) (lf 9371909859828724056118) (lf 4228243495) (lf 4228243495)) (node (lf 65426915254295) (lf 1130537662727225452) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513849524) (lf 1080958476085461020))) (node (node (node (lf 1006739467) (lf 112156629106718) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 1130512367248523272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321745) (lf 9002983967960930648086) (lf 6510321745) (lf 6510321745)) (lf 3473693)) (node (node (lf 118209782145171) (lf 16912449576) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369674953) (lf 137998642053140) (lf 15369674953) (lf 15369674953)) (lf 13282160193960349040680) (lf 3424599)) (node (node (lf 819750800901554310) (lf 8855401021365870575662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 43435743043599) (lf 1062950677531951160) (lf 43435743043599) (lf 43435743043599)) (lf 1144046262788374758) (lf 900815593925050414)) (node (node (lf 1071961176664227982) (lf 139651399532616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 7969741112153366380552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144050111280365782) (lf 12214255644))))))
set_option maxRecDepth 524288 in
private def p25499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1346ff80750cca1b3c36e82f51c1e38741a589c29c3b09dc0898c629c3732d470cc4e31bea128c2da84930ad632c470bc5a90b013856302827718c5181e6568d390c0d0f462728b3f167a01d408a811b004637546318c4f068a12f4187830d06520e9c1e8836b07f6111a709c67b0d0d37ae2728349064d181e6578cad193e181c6f54ded808237b2708c14709be05d2701c4e71aa1181e0268dff00ea199436786dd05ea181c6448e031c1f32d426d8dd30636318c1eb84e71aa2324c703c1191b6a313a701c607191201346ff80750cc61c343588e0318c6381c1368e0d8226324a705c4290e0a38263a787110905381e2738e0582960612701c4e7029609dc0c381db0b3a082a303c04d1bfe01d4331870d0d3e199436786dd05ea051c26f8607196a374c0ba8c6304a6380a6ffc023004e37fa701c4df05ea199436786dd063637e61eb81068c0f137c0a3804d1bf2318c70086630c0e1c34129869f02e9380603a810d004637fe62783cd097a37b61a5830e8c0f138c26f82f50cca198c6f686cf0e1a162436e875b0d3e0c6c6fa83d70b72181c659862f0c3a19226fcc3f71bf237f613781069bf3137c0a3804d192637e412981750d321d1c32e80750232008c6fdcc4f079a35ca6fccc9307ee046408480c9189d37de0f081729beb0bd40a384df02ea0c6c12983d70c0937ae6558de91bd637be08a8c629bd732ac6f58c891be209bc08d8dee9be7076c05d4ded89be051c17a865f0cca198c3a486cf0e1a1c6c36e869f063605cc1eb81db1bda18126f8cc9f09be051c655804d196a378c36d870d0d3e05d4129825b0236318c6f7cd1b189d37b625185b50b02124c28c8cb09bd732ac64f814b09ce37a46a8818518c609b41ee840511d937a66558de7823e324a6f2c0391ae5378e17a84db07b60c6a6f0c00d002e377e1e680e29bbb1c3434f460989d218241f8c4a30b0d0fbe1f883ef088d001e28180059afa1c72000c069191201ac64f84df00c630d40008005000e07840b986a10d9e1b7418d83d707b6041c1378cb49b0b078c0b94407868e3612202c405086a101a690c06d1a41376e2dc84c70951376626383cb1b0d375e12d80549bab00a40128c189ba7136c1f1831a9ba31c343314dcf80ba01ea6e6c4bb0a21372e027807f001501560a380549b93076c2c14dc7828e095c0ca81751b2a14126e2c14703c205cc0578dc38d3a370639e866e9b7f0fd41944dbd802200340814dbb801a041202ac4d500aa05d2686c06d1a1936e61f98322821710c421582eb0c71041e0858017020d178e0a4803b02c5177e06480e08ac3178c24c85de8abb158424b855c8d4b1ce43524db789a6140a13cc2e904f136d606481049a0b1b3c39341c1898634120acc145005a07040ac4db388720aea301c603093e181a6d8c2e51a2d1b2e14d86d10d951afe3a286be87530ea42df4daf8daa36b63a4873a9b5705340d580209b1f01346c74da984ae05d26d3c4df06330bd418c4da585ea016418d4da38082038a6d0c14b09da12a26cfc5850cb93676276805f03051a4e03a86930e92197a6cdc7210d5f1cf43574d998a02365e0b98d958b0a1c726c9c7470d5536466be86ec9b1f0bd418c8d8d80ea1b4c3a3865c9b170cfc1988a7e9b1306a40fb46f78e8a1bda6c3c34d1b0b00dc18745bb8952185c2dd84469b070d2c2864d8189c2143a6bfc6911afb1d1c3694d7b828a05626bcc1f70b0135de0d482ba9aeb175c3144d738192038a6b8c355089a0d926b7c61508f217ec31c4d6d9a0e09b40ff4d6b825a0b64079813e9ad304b416e80ad0281359e2e985cd0951359628e8d5e8c771854173863a87d30fa46b1c6570d11358631f8a5a8c57118c3154d5f8c2618a431585b9098212a2072c0e5002203a26aec149006a132412181689ab701041854d5980161946328864e8a4314841ae4d5780d6355a33ac7450ce9355e1fe84ef06553556176863c9aa712f41844d51829609ac0c24d4f8b26133c2824d4d896205626a5c2eb1a0d35262f784890a05351e10f82ba9a8b117c1b84d43808235061e980e69a7f0fd41954d3d8192042231ec6150c7934ee0a48043004134e61a286fe9a6f06a40e747318e8e1cc2576caef15da111a69acd2f0e3d34ce2658043061934c6275832a9a5f1d243494d2d8b72181237fc4e5064d022e098808a8d0b1bfc3424d2b88de11d44974d2985ca0bca68ccd190d090e161c28d278cb21a2a692c6150c75348e28e857e9a4313cc1934d1f89e2061268ec5bd0951346e06481029a331d543874d17835207f268ac28105e5344e279832a8cd31cf433446e98eaa1ba2397c73d0e5d34462dc85da8eb31cf43ac4d0f8c2618aa686c4f303091bee3aa86fa8dd719ec38846598cb21baa37fc7550e95195e32b86fe9a170b3467e4d098d6e1d1433e4d078c2a18da682c51d0ab114560d481f88a27144c24a85149a07125424b857e9a03149c67e4cff829a053c15d4cfd8352075267dc2a103f119ee3a7867a8d6b1d3c35a4cf987460fa267bc23919e533d610b8cf383520b4415d47198256117409b45858e8e1a622c1c583093a1612326c64d0e32124a353c7390d4d1d363a7874c99e31d54342468d8e2e1a323a9c7550ea51a06235846f110d196e32d868099df33b450a838d145d33b61c98397140533ae29282b5088d) (q (ReplayFast.packedGroup 6 0x15aa1e2c3c5088d137622f83d4878f01841934001800212f46564001800232b427284dc801f01b41934001801e011464f82f5195a00045fa805d00be016c6318c89186a051c26f866f09c2138c6588cb503ce0e041f1825b078d19be0008bf50e3632b2000c00f008a003464f8001065a32b459f8b3d066e32ac25e8e19061a0c3c627845f0eb6133427384e1191232c40a3818f03c604340b98c630d3a018c39e8c350cde0e04059807f18320dac6dc466b9b7e30621e3c17707a20c72007cc9f00020cb40078cab066e37745fa435d8e8e19aa183c73d0e65003e000832d1bba003a044c61d0a69003e000832d17ea32b425e875b09ce32242708cb11c32313c0868c630112127459f8b3d084a003c1e3830706ba36e2044c18f167e2cf4186830f08be36e41b48caf0b1a02223adccad00020cb4715409586be0252044c4df009a2cfc59e830d061e117c6dc836b06d2306465781bf011230d40f08df70d8b1d6c10440898d8a1a643a386ab011237c605d81db041136e61f784228d8b137c329c1471c2205cc12981db0206006c05d4033806601ea26ec001065a144212ac7550d8a0a6a0c3c3cd189d000665681870002019c61a806117ea01ac631806d19120114712834909ca063c70086630e1a1a7c6fb84dd1b7232d2000c187195a327c000805f1912016c61a81e1008a017463184df028e0bd412a8cab07ba0c6c36d870d0d3e05dc12d8cb509c61c6a12ac05f1912016c61a805d18c6030c60c82551bc2313a13cc4ab079a361a12ac0c70056194a000ccad030e327c13c8c8909be2fd412a8df100c630d4022818f1bee1a643a3865d00ea37fc0008caa9bef051c0c78df69beb03dc18d4df197ea318c08a8cab1bfe09e464f8c89008a063c1a8c07509be0bd433286630d9e1c3436e869f063603dc708427997ea01a46318e2500d2318c0068017021a377c62742559be2324c02e8c6304aa045c655425580be01741a88c891926318c12a82789be3324c5fa8e21192600346f881191bf537c67068c628ab712e428e85a90ab537b626b8381063137ae12a8e109bd3052c686464980b219220c3c18717ea32b41a78ddd806e01ea6dfc1bf195d194e26f8059028e0bd403f81e11b961954329864f0d9e1c343a486dd0d3e19b418d817701fa02ba210c3cd084136a605988c39b821b5a13ccc891926030461a818d03c2230c458827905d2364e15781f69b07030461a475b9b261a6238dc34f1c551b0e12a8174851700f414543f787ee37f2324cde307a218de0a38da88bdb0f5c301456b89ca15aa2e2c3c9084915ae1a48dbe891b1284010448b85ea096c6e98e1107a3377436d436d897200f41a2828b86de0c32137c36d06d6111a0c3ccad04de061c71481870956139c288819f19263544631834b1c4909d60268de2830f1234242871b030e37ac655828b04ea1c6c0c38deb1956139431b8de684eb121438d81871bd632ac24682750517322402583d084eb061c272814b1c1e061c6f58e2084e709cc13a82ba830f12342428c9f009a061c27384e109c632246588df11bfe01d4331870d0d3e36120c3cc9f0e360a2c0c38df1191218dc6f44187809a1c6c6ff8075030e15ac6444187996a01346ff80750cca1b3c0a586630e1a1ac43a184851b1e1c6c25584891b0616a470f8cb103b615b40c382530bd90a2e64f804d0e3612ac24684850516122c644850f0b1216a465881e302e61a643a386ab041515ae24684850cc61c3434f817303b6078c65885a90a2d122e0a58e211c1d0a2e026871b0956123424584851bfe363c03a86650cc61b3c38686dd0eb61a7c36186b106360f5c1458c8902e615ac6c1428b8296383c0a584ab1bda32cc6c185890b52387c65881db0ada061c32482530b8a0a2a6f6c5b91c3a181238dcd39195e12cc65984ab193e1c6c27384e3191237c41a583cb1bda313c40280d913e51c6e0268caf096632cc24584850e3632ac70a86650d9e1b746f18cb50b7237d270ac075023e045408d80231926318c62782450bbd37d624584850cca198c367870d0dba1a7c18d8df507ae0f7470a8c888e3701346ff834b079601d433286cf0dba0c6c1eb842084df32b470d826e89271d2438d84929c5b13941a28e2b897a144239bc6db0ade1c3439b4e1b833e324c70d8e29831e3222713c3d3048a178270dc4e71aa2318c70d8e25822a32aa70dc10d189e38661e684bd1bd909be6568d3904dd0f461e886630e1a1a7c0b9856b03b613940f18517196118de65a84b9167e052c0c2850f04d216a431b4da989ba36a2707cc930c0f09b40c2426f8c0e32b4707826f191115ae2d481e31961145e28e858084df327c70d8c930a2e009c6ff8c4f195637c413781151a36318a137c26f1bdd145e26f8147009a0bd403a8d8f0cbe199433187490d9e1c3438d86dd0d3e0c6c708817303b6386465a85e70926145c2b58cb11c4716a427085809c33137c0a3817303b60bd470c4e1b993e386c6ff8e209c37137c0a3804d05ea01d46c7865f0cca198c3a486cf0e1a1c6c36e869f1c2205cc12b81db1c35383e65684e70296181c25c8b3f1c1e324c0c2850f04da09a42d48cb50c6f18dc65886311201383e7078e21823e32aa707ccad09ce052c3038c9f009a12e46ff80750cc61c343588e0f04a6061c0ed8d831c3f16241054e0f993e) (ReplayFast.packedGroup 6 0x464f809519560cd408484d3051602546558109000206440c38c63193e0cd40a384d305ea3612145c7470e3a368a0c3c001193e025465583350212044408b830b0916313c64984af196a131c65940958bd6025462740d589860a2a04ac3fd065a01540008c9f006e194408481911bb232cc0c38df9028e134c17a80c30182306461a802b00fe07840b9869b07ee1d2465a864f0b6e002c06a80948ca304240008191028e327c26982f500aa318c06380c1018630d460c81e1005605cc6e586510d3517ae08480010322015464f83fd006e0cb46fc814709a613dc1e6830f092a125c2618caf0b3613fc38e87470d3205cc0ed81e3196216cc2c043fd80aa37e408481470002327c26981911baa36da185c14709a60bd46db871d0e8e1a643698df502e906561748cf4830f324c6fc810902da000464f84d300aa37bc1968037032a36546578c630986043c0c3830e812b00ac333873b0b960ecc06c809506150426084832d00aa322413cc05f1bb904266448d49189e04246f286db0e1a1c943a0827900aa000464f8733196a32ac1ed84d300aa017c0a580010b4617ac27e8cb1091213b46dc85ee84f3379436d870d0e4a000464f84d304f234fa0c2c05f0296367427681ed03e20612084cc4f193e324c6ab8cab022e318c06481090db61c3439283fd0001355e6498c4f04f2000464f84d305ea06846db871d0e8e1b4c18d83d71b7d352602a8c8900be052c0008c9f09a637ec3998cb51bca1b6c38687250e8237f465583db1aae35226fec0011bf234fa6f2c0550e6632d40008c9f09a60bd418d8dd307ae37926fdcc93023a32ac6f7cdf9000206846f74df980aa00042578dd9196537be0008c9f09a60bd402a8db70e3a1d1c369831b07ae0d34211473380be181a350c6cf0d410ff626981a10e65042602a805f00020cd426982f50636378c1eb8cb504ee04220cac0011912324c0ca80550b3613fc6ca871d18c61d1c34c83fc9a7f34fc27e4185830a379e13282ba84f309e402a4d978322051c6a781e31b2d375638e87470d3205cc0f08d829b4706443994d99828e078c2c98d989b2b00dc1a68dce9b0b1a6436981750636094c6fc4d5784d604446314d49830a13b465885eb8b1e18c427e84890bd518de0ca86371a6336542814d1f829609dc68f4d0d800a14025fac0c100a91d0e2f7848909f908fe0a5826d09e20602074c23f01d1181e0a586068e4f163c27f46f58e9e1bd2361c2f51bcd1086278826d1a5910760a3817487fb051c26a86c280ab2fd400081a300aa0d0421083d71a62327c6ea8d0d083a322408a8c6300d60ff465a811b189e1c9c1298d1a8e4f13540a381750d421b3c39387431a91107620e8dee9a6300041a081a305ea134c026831b0db61b4c38687470e4a19746fd8e15196510860008bf500aa0d040d18dfd0842343408a8c63083a322426a8d310d421b3c393811b189e032428184af196609146a1441d82961072698c00109aa068c6d18d85065510866fe800117ea01541a08c930226318c035842100d600046ab8cb509a2344c6448dc70b2634c46584dfd80022fd402a840b09ee327c1a98dd50002068c1a088cd07b632d41ee8dfd18c5379e1ee831a9bab2fd46f380549b0b13cc2758c891962356e0a38d848843012c6898c8880ab01546558bf51ab60cb421083f518c6043462783cd084910865fa8d5b065a01546558421189e0434631806b0649368e000806d00ce32241f78c349a1b012c686814b1911356e655805517ea00040d1834311a1343602580491912318c20ec26b1a190fbe26a8df680ab015465540e79c121bd202acbf5193e0134000833909a60bd40d183ef19121074649805507ae0c6c36d86d30e1a1d1c34f87250cba3844129828f1bf632cc1228d8d189d015664f800117ea0ce426981a300aa313c01380e70e67168c28240e7809a000419c8d5a80ab0154631841d19260fbc6448c9f17ea0134000833909a6068c06483cd0082039c1228cb3095e36dc38e87470d3238446fb8253186a018c0844055883a324c1f78c89193e2fd402680010672134c0d1848b196a043462784c7196612bc2d1850111da1c7407b87470d320152263c5b9098e389a20ecbf50226318c08c8c4f01920f346d143ef993e2fd402680010672134c17a81a302960fbc6498dd507ae0c6c36d870d0d621074631806904d606140bf84ed03b632c42c9820a883b000464f84d305ea2fd419c804d1baa0f5c18d86db0e1a1c941f78c93034604346278733083a01040748245196637ee2578db68c0f13c43034dd587de324c6ea8de58b8a318a6eacbf5021a313c6dfc3cd083d0fbe0a58c9f17ea0134000833909a60bd40d18dbf07ae0c6c36987470226046432e8c63189e01a41f7841d1bca375403a4dbf97ea044c63180691c0d36e612981849a7f168c0004cad89e634fa2e2c26b020d0fbe064804d167e2cf42e283ef195a008c6ea80850041363601380749ab7068c39286638e1a198c03a4d0580da344a399c001193e0ce426982f5034610841eb831b0db61c343928d05004637541e68d5b061e0dbc2558733195d34160008c9f09a60bd419c83d706361b4c3a3865d034601d2656c00109a60bd419c81a308420f5c6c6831a8ccb199468285008eb7341433247338b361402337c66304121c34358456b80d6))) (q (ReplayFast.packedGroup 6 0x19b60c686488c1300ac3368609069a322a304c02b0c120004336832d069e3234029837b0d33134c2d283190dae1bbc33bc481073919b6015834f00560cb430480010ca21b5c6e0805306f6078410a80b3032201fc0618c1c8c1300ac3048347190d1826000802b068e0d3c304464788222922304c32d0c11187e27084b90b52143a304cc890c1105de0c881768c1305dc65143d9869a0d1c65042eb85d60aea18ec6c70cf109e620888dc842b01443a341a584a60c6c61d82f5159e2b4c6f183d9187e13a43048d2d0c5e30f425784810c8e1874310861f0d320a6c3698215092505de62785a50b0a32d2087c51d1bb500ae13c802a81bf037c06740ef895e140a05ac6ef0e42141a015c0010e561cb40158c33016a32ac3a240b580561cac3968c33192230ac18e8001193e2cfc12989c280571cac27b831d192201c400088c305ea0dec02980b518be232c0618c1300fe043c0d286a30cee05dc058866d1b821b5c18c831709220f740778d590056049a0bbc07f00a60dec07a83170dae370437780b3040a318c5fa410f822e043c6458e19189102d6461800106f6324418e86510dba1a8446680b513de137c02980fd02ed233632886d71b82014c1bd81e1016601fc0618c0c91870004648872b0e5a31840618c1700fe347a395c31d19221cac6158c2f187206446a443d1883a0f4418d4755879a0c3a395c31d1922000465787550186230c1bd8ca3190e305c64484d500fe233407a872a91871d5402788cb1912230c6468c1309a601fc2d283190dae370437780b101660e6c07a820106be0d844fa8925006e323c2a3830c9187013c4618651016a1b7407986a102ef07840bb4cf5873614041af8cf48eab31841bd87549a9b16842834d49919a03d441d4cbd83c205ca18ec423063932ae270871a993f0d7c5fac037097a0c32461c4d509be328a18ec00104f20c745fa8c370e5a0cbc619473580be01ea18ec001192232bc39a8c9f097a013c0618cab00fe34c468f832f06f6322c65e84df03c20f8c05988c30639347e25e8d31009e321c0f08d1f1952096c0bb869d1b8202cc6588d3f89c21442698c4e30a21347e266851099eb12ac186400589a6169418c80050a0d1d5662f805118c2319c0c88754992f25ac07e89548e7b1cf464b8191190933ae1ee83df195132d638e85078a0e12142824c1b981a0f7460d4cb3818e00ac03f8d5882eb12bc0ba4cb186fa0dec6524caf80c20c924e1c87913ee03f44e1472d80c21cb2655cc17065e306a64fcc65065e3182649cb391676111a648c0371b9d2cfe18a8c2f167e18b426f86d70dba1bbc350839b040a05da3a4c749192102d602986510dae37040f080b49913328c0c88c8698c70d7c1cd4c19983218b2627c05103c213540b94c3589a6169418c8c199b220e725facc37067630e259fc62d07a218e259ec37b03c201fc26f87408eab137c0f0873f8e7e18b23a7c4c306191d260d08ca28e8f194426f81e10e7d1d161bd837918751d060598dc302e51cd639a8ca1066232da39fc6dd0d4205ca39ec1a1031a323239dc4ed03051ce62d28ca28e6b0cec1978ca2865313cc194472d89ca0ca2395c0511b891ca626a8dc68e2f0bac6b6428b89aa0a2a386c4d51b2d18de26a86368e17186467543ef808e0fba384c04b1bed122e02c848a8e0f0bd46e9470580b237aa381c1451a991b463098d748d9f0e346b84137825604da09dc12d0275050609681408c471834311415d828a05720abc14502ad056e0a2815a827304ac09c4135825604d20a1c12d028504fe096813e827b04b409e4177828e05da0b8c14702e10c6e17a831a82e7051c0b946338c1e18ca18bc2f5062d0c7617a831c8d1f1b4434746838da21a0a34cc7170d3119de38b86768cab1b3c32a46db8e1a1b6a366c7390d991b9639c86e48d6f1d1435b466b8e9e19aa325c74f0c951b863a786e08d8f1d5436346bb8eaa1aea378c7350e7d0b2639e82c88ddf1cf437746678e92199a005c7470015146e396851a8da71cac28d46cd8e52146a214c70b08511b2638384288d8f1c0c21446998e1210a2335c70508510e9637883a485931b34164429b8d920a6a325c6c70535002e325800a8cab1954005465189be01641bd83188c9f014c6f6463980b2384213ac33704e918d60a58d9c8753185c1d44159896a0562316c0591b4d18ae309862a8c5311d46b440cf825e033a2dfc6170b7d06ce0a681b28c4f185431a46258c2a18e20c1c14b030506060a5818082d705240b54169829205a20b2c14902c9059e0a4816682ff052c0bf45258c32149222fc6130c510ff6309862687f7184c3124223829e088a0b1c14902c50fe6309862c878f01a468f436b80d2380a1b4c2eb1add0c560298059185d025615782a904f500060008c9f012a014c1b5400789a60bd40038314800301540008347078d07662798368800301541a38c8900aa0ff402e8001064a0c9c1fc83fb092a13ac658819103b20dae5fa8c3486d3017419341d980aa000426a8147167a2cfc02881e702e61a643a386ab006e101c186845f088e0dac1b485930cd608220bac4d5028e34c40ba41d383a60a840ec43fd80aa318c1fe804f1b050ff602a8095068e0ff22f5c347064d0ff604a805507ef01846ee43c789e60f1c02a428b832236620c3c4eb064d042628e8556812b) (q (ReplayFast.packedGroup 6 0xe40338d3880fb13646ad40398d86339c0038c0b188e011c0f288cd19ae2cec56785851afa0d744f78cd109ce2494059807d00fe30a44fa8cdd00da37a40c1826903fa06a459f8039014a0d7c67085970e8e01d41cd86ef0cc12cfe62388cd19ae001c6058ce7159e16144f78cd106d62cf63508c82959f233466b8b3b000e302c02386c30cba01d40038c0b0e0a33743998c5d1c322b3c6714b3b800e302c0118029004e331462e8ad5897e2b4e1208168959f0cf467049f58e0a193a4f7c4d90e111d661158758924b0df467048cd800e302c461c11f0232338c70c8c5c8eb312dc0ad473989ae009439c474986ae14923a3c00718160ccc7168cdc8e8713941a28dcc8e7f01d46cf81728e77135c39cc3791b1d1b0e36180071816066c39ac04319890d2627283490a211cce0038c0b021a046c641856b19c51bc60038c0b17c62f8425f81690e5a320c378806903291cb60038c0b0226043466b824118b91cae1a2830c8e4713cc0c14705800e302c36cc33319c11b0e0038c0b0d86066c66246c3800e302c36c8cd70d861bc60c78cd08db3001c0cf8c0a8d87001c60581a319ca12fc1b5816919060904350c10d18b9072e11e81ca800f030c00346778b4a0cc4280400799c230a400386770d4200dc1a6807a8d430114030805f00b633746688b3d188d19de0038037069a01ec02f8cd1031206446628ce5097e144c28884e10b5d19c66868318805b00b40dc8d7a8c6b164c673439d899205a2029c37b19c1001e0298347000d0cd610481d99b36141a003c05300c2001c6628185806a01ea029c0c300a6001c662803503b205a4168818483b3001c2658cc4830b014c67e8ce319ba0e746728335030a001c66280350e6a33440ec819103c222c21ceccdd19c60e741978ce0873b07646708007198a12fc0c28cdd01860e721fbc03500be06521cec37b185201fc13c8d3f19cd014e0c28cdd000e331401a8ce30182311c6708053065e0dec1ce8ce5079312fc0b3439d89a6169418c86d70dde318c6994185830a33720ecc0c1188d06161968007198a00d45f18be109960d3c0b4816719ca338416885a509a60304623805306f60c6436d87250186141c61481a1032201fc66b8cd104f2061467340b59a5e1c7c2804007818233841fb8c830ce2311c67180b503b23374197837b19220d3c2088ce50962001a0eccce300ba0d1c20d81d919a205dc31a41d9868e076205ac05d016a01440298cd119ba13cc2f540b580ba19dc05a837b06fa0f2466e40b58cee017467180b519ca1bfc66e832f119502d6671833b0b4a02d41ce46998e4a141a1fbc0c307ed19de1968347069e3374672837b18690fde0a88c2903a606e433b8ce107ee03ac6718cdd080a0f7419789248cef30a40dc815103a603ac6718347069e33742028ce507ba06744554671833a06240cc8ce519a20dac66b46358dfe33920e5c1cb02c518261ee832f0635065627384bf1c0a060c0b4819502cd17be265816889b70aa40ea44898996059a1ecc03502c50f260c38ce6878f13540cb8172878b137c02c81e306f21cfa183c54d0b590696269833106321b5c6be86ef0e3a33d2058c1f30e75015e1e483c48057015c3614005800a0694015832d0002182461980b11856015c1838c37078e1ccc61f87070dae1bbc1ec8c3b0e8a165c33b43d995aa2b441788184878f00140588c2b060e30dc08b8c30860f0d3401540b180560d3c00281a5078e30fc3048c33000200ac1a68c3707b6017c61c85a501621d142d88a24816330e42768e0504d630c40d088ec800b00141a7802a809f169c1cd4005834a00ac1968001009e0dec02980050e66030c0588cc3183a136c03f83190dae370405981db0c6a079466040b1809e00ac00281a50b8a0d34000837b065a030c2d2805309a60c646be871d0db21bc436b83071b821ccc02f84fd090e12242b780b109da18d470281db04a602cc03f8c23183617ba058c05306321b6437886d71b82331c60f8cb918d20f6c03f85ef01e602c2041c1c90a3e020a002c02b069a00121bbc2e305e50016027805300020dec0d2805f00560cb40028cb70186307403f8279198213b40c18e0503b602cc6e086d7062e378c1ee8cc304ee319a13cc0530c9e07946d44005809e00ac002800106f6014c015832d0d310016029800106f60cb40028c94809f00ac027840b07b1013e0d2805f00560cb400082790e6601e43048b391676328c65087391952134402786a109da0614702825304d631846758111189a03a41e98ca7095e16dc27e85ef0de21c8a027c1a50186305c03f800100560cb40278ca503ca0ddc33b404f8e6632a4268805f09da18d470281db04a609ac630804f19d602cc338835d0de21c743a14279834a017c015832d000209e435084ed0656328c39c87490a0e1c84357818303b6082a36ec21f075109e6015832d000218246518ca10e721d2428387210dde09e41ce46d3836212a2351c37707351a866898cb08adf07942b740058342001465b4609834a017c6894377899e1bb437787310e4215bc24384fc8107020c0d94315831a1c120d2c609005606941a68c36834b1824617800100560d1c6198315034a0d3c61c41a5865a169c350837306f20ddc0c884df028e141438f871d0e4216146be8759083a05cc0ed81dd03be0692350c4811831) (ReplayFast.packedGroup 6 0x64c0038c0b00961b0c0f8872d0482320c62e8653000e302c0138039001e02c4668804b0d860c2e331869e83e3132c0e2c04302d1064e0038c0b0072003c0588cd100961b0c006806700c63374641819319ca0ce4396816909560c2a074cc83000e03a46054193801a12fc007806319061cb40b440b180ca02c2007c1f1001e33440038c0b188e011c0208193073e338c70c8ce507ca331401481c487cb003c66881f10082064c1cf8ce31c3233941e68c4709960214123830f06be33741968ce10ca20dec36b86ef0b420e6a0c9c1f1001e33440038c0b0316064c0cb8cc519ae2b54672439f83e20f946728ce113de0e7a1f2c00718160d041cfc39f03e201040038c0b188e011c03a8115023e00a46418cd707a633121cfc00f19a2001c6058c470cba16141cf83ef19c90e7e32e8d7d03e2003c6688c47000e302c67089ef0ca233741a286ff00d6045464142298452055a0f8cc5d03e20e7c67243cf899619921cfc00f19a2001c6058197004e311c02381c5989e1a7c6e881c500e907c60038c0b004e003c6688c47008e07c4662818b0e66337426f8cbd0d3e374436c807484e312041cf41f1897e00e427080071816009c0078cd1188e011c0c7873319ba137c38485110d3e0cb4331400f800e302c0078ce503e2335c1b58c830d42003c67281f119ae0dac1384327807e2b52138cc83000e302c70c832683e3001c605800f11863392007c007181600e4276800f18ba07c400a82238232335a0f8c0071816003c59e4017821a320a00ac0691aa1003e00780071816068c623803909da011c5f18be1002a01a406481831c0a07c40f6826b04e20aec66b8017198a00a425880750cbe34bc3ac815b19d208946a14017807e088a00ac00f000e302c62380471906005c1e78015004600a42f78cc4802b001c6058c47008e00540078c83002e0f3c0d180750cbe34bc1f28cc5008206543818c29036a001c60581a301ca038400d8ce1014a169417d88ce87cb003c0038c0b188e011c6418017079e00fc2f743cf99d212bc0038c0b03460894290865f1a5e0f940ad83ce87cb001c1f28c0a8a43001c605807507cb00a41e7c72d1989003e01c84ed000e003c60540179906001c6058017048a03a60898cd6802f010400b8d40819700fc264824902d1005e6418007181600e42768be317c2004400b80cb030638140f881ed04fa0aec07483cf064f045467143178dfa0f92123c3430ea9072e2d18506832b12c401640858996010c1884053810a148200ac589000e302c623801519ca33840298195198a066c01c88cd19ae13b4029818303b62cec0038c0b008e1d1c398419597c62f84003819500760312029c8cd19ae0dac64180071816011c006806d19ba0dec029819b0de23312029c00718160ccc59d80750cba35f418b83d707ba338c1a58422802b16240038c0b007213b402381a3002a072c0298cc5005205ac66e8327065a1a62029c043007213b40c181f11c0a0a040038c0b00a60a7c13e811918ba088e12385de8397001c60580690226320a029c03909da001c6058be317c207c40f682bb0226320c03482711c0900560038c0b0346162401c84ed008e2f8c5f08cd7002a06046f48e0503e207b466e8017001a05ac6628053057608e4111849902d1005666b80071816068c2c4803909da011c5f18be104d2099400a81db03da05e415d81cb0e6a008c0038c0b034605ac66e8327065a1cc603a86610d5e082a0e5ccd7000e302c0d1804700a63374193832d03963314014869980ea18d66e886988397001c60581cb047a30a40b180b3036a19ba2b7c6af0411014e0038c0b008e05ac66281cb00a630a20b5c4d3067215ba00ac26504d200e427680071816011c0c18015001a01b466e833909a605ac662856f805212c42b7416b97c62f8431a80531852072c0b5405389a6001c6058339004a014c6c7463582c6059c11e849703660aea282c5230365003e1968339001e3372243c4a3092e178205ac4b1099e164c05a802c816700940238074807300e46728ce70b2602cc6e88725090e339c01c8ce5099e1b0c28240b38c6a320c0038c0b01660114025804d19a233746568ce3000e302c08d811f18ba335c1358d1a8167121c0038c0b016630a401286c300e918d62438007181602cc61480250d86012403a8dd10e4a121c673803919ca133c3618505007218d4672466580860c3a2b7c66500e9121e01c8ce5000e071460540b3807233940038c0b0166071619f8ce0816702cc3618007181602fc623804700ea02fc6238ce70072339426786c30cba374439887250b26140424389250add05ae0e282ba8167339c67080b306fa02fc62340b3807233940118007181600a4662802718ba05ac67484af0166337467384cf0d86164428087210dde0e6c1af8d33068619c66718115023e320c66b83d38192069612080e082d7132c1e982490622028c0b540b399ce00e467284cf0d86001c6058313009a27d418c8d8f0dae008c01480270dde331462e84cb19c21644059839b034a12bc1af835319d20f3c18840b3899e16441bc86708073001c60580b319ba1b6467380b319ba1b0c01c8cd1078a338201ccce70166337426b8007181600e43618be317c2019459f8cc500522b3a59fc04303292b3e6c789f586f233824f7c00718160cf470c8ce28167)))) (q (q (ReplayFast.packedGroup 6 0x2ea42cd81a302d6022669d8000805b01341b08ba90086166c0d1816b0001005e0df80a9061a008c15182b503aa111421982b1121205440a284b5033600b43488c3306e2005c17a804d00720ccc5da804104a22bf411787d71226023c069800a802f30cc0cd84b5005a1a5439781bf00e2008c00b832d018a006c5c48b9d0b3e0d840444017833612d401686971ba21a5433481bf007202cc004809706c22b8400b8b88986730cc0df82a3056a0754222843306e224aa19bc33717120cf45c6433786660cdc5d24c33833612d40118361008230cc1968345007201345c44c3386c20d7c6a983cb15fa046c5d24909921206fc03882a3056a075422284331836307c1b8800106c2229a484c0a90e161d0e09881f301751c2e03880c481530c3415a82ab015207e4484870b0336010c619470b92120ad415580a903f207f4219843b088a1104385830d00260a8c0ea82b1186e30fc53481bf187a06740cc8a8914f2139c25e836b0c0e12a45388a990b7e37343a1834b14fa100454083e306f224b261fc2b5055602a406081fc986f030454849098152076c1868c37121230fc623c03714d130fe2c681bf04121ab46978159187b010c01b8a72986f0ad415580a903f2076c18680231836302c61984b51af61a54357859d041130ce0208af50a6704bc08c810d166e2c4c081c26b020502a660d8c370a66060c15182b503aa0c340548c0b186530ee0208af4986704c445081e501762b420c1ca73183e068c0c184e7168514ce61b8c1b0a66307c0cd819d0306139c544453398660a8c15a81d5061a306c05485191816163425a81590d2a1cbc29983610d5e30d409880bb15c130ce61b82a3056a07541868c1b0152302c5528a69033630ca61cca9f021a2a8a619c2a3056a07540988c33114130de01b830c986b079410440a998162d240548909806e2a42054cac10046066c0ac86950cd22b04222843306e22ec41b08445087610cc22081311212212c04b80a901762bb2619c1e501762a72605cc3318162af2619c1b9037e2d12618cc3103ca07845b34c31888a10ec219844115ae078c5764c2f826202ea60dc12f026234ea60bc12f0262305a186cc1b025e04c418681bb037e30ae69d8aa4985304c405d81db0e7d305e0a48020861b0a8c15a81d5182e04bc0988d3b00420c343b28c23983a0d3c60fcc1f0312066c53a4c1f966a063c5394c1d983a06740c88b34983b2d0c0c48b5e861b04c4097802109361114219830c98370a8c15a81d5182e04bc0988abd16c600840a48b45037206243b2430d86e20c3260bc12f0262052c0104c139a5e1c7c27f4c0b83762a925f1c0f502791b4623082d30da12cf604881388a7314e42a284a884470e3422680910272088c59e4b3f88a2148a59ec44d06cd2cee2a1853709512b562e785d509512b3e24f84950bc10ef61d1840f077907fe23c862483f707fc15481fa93eb149c68749ef8af22332492c09503f123361768d24918713c40c04759875e033a3aac2cf1a1d1d1e032817e8e6b11e431d4733898a059a398c179051d1cb626281648d531a34354436786aa0d9a382c5470dff14ec25446fd813e026c01046f1886e0dc2187c4c3061d10f621e83708db30d541b146d58d7e1a22361c4ed03011a862bc82ed03f21a4e03281fc8ce3124c36a466582f202e40fb46638d061be2329c475015a050a304c355070d17be03280208b47153405181d48b43349c1c3452381ae04da290c251055e07421f2c2a903a10f4617281fc844f089c0e1439f89ce0602111c6e50cfd07d62648164838b342411b4193897e05920c3c4bf02eb00d40b340c989be05ca01cc6930059005e1a2801a801f00a43498194800f03240038c0b0072003c0588cd100961b0c00b8cc5005201d432f8d2f02ea006c0c38c29032a0d146724175832633740e281750072003c0588cd109be03240038c0b002e3314014804b0d8601d432f865d1a5e16146bd8173040605ac1a58ce48327337401c800f0162334426f80c9000e302c00b8cc50052012c3618ce300ea19742c28d7d0c720c6c0158192838b05d400b8cc509623394670834b19c600e400780b119a2137c0648007181600a402586c300ea19742c28d7d0c720c6c304819384a60f5c0838c82830f02fc0074175802e331401c817519ca13840c384b71b9a33a20c3c039001e02c466880071816012c36180c9002e331401480750cbe34bc01680bf185105d600b8cc50072003c0588cd1000e302c02586c319c205d406486c30b42233a0bac58902d503260078039065a006c3828cdc8037019c0c340178072001c6058193002e0cb40c386d919b9005e0c98039002e33740c38343003631740038c0b007e19c200dc193002e337401c8187000e302c1a1811b19c5005e0c9800f02ea339425f8223002e006c11e804302ce34ec6d5808103a9006e0ba8ce5097e071200bc223000e302c0648c5d02ea339425f803909c2003c0c9814917c62f8400881690472090c11e8017003603342df84a90a460aec0fa80ba8447001c60580c904463172074c34b0a2103260ba8ce50072064c00780b119a200fc56a80e90192137c0038c0b00961b0c0828d1b07ae094c1e841758326001c6058039001e02c4668804b0d860e7c66b80e9023231740658d1b19d2094c0ba439f8072003c0588cd109be) (q (ReplayFast.packedGroup 6 0xa8c21d8433088204c460d81cf19261a5460f814b0a6630ec0104695809a009425c873900ea2d2432e85a90ab635f437686948e87139c28741838b2e0de41cd4049804a003c2588097025e04c40dc80490cba35f40c18d3b088a10ec219844119262cdc026869506d6181c589870716991a560268c1f0e85060e024865d1afa06e40da8025002e003c25880970972067c34a81830e72306c5a485a90ab61bb43a1cb350ca2137c6148ad08ddb138409781310296008417e850c830706e4097813103051a56258812f026201340c1cd3b167101260dc800f0962025c0c1804d009601245a98b391636305c1b5803f16e2046457c41838372009400784b1012e01d40c7819f03062d4c59c8b7106d60c9c195cb1b021a2be20c1c2070372003c2588097002e04bc098818307361bb46be831909ae34ec30f8b488307063c0dc812f02620de41bd8d3b166a2d240c181f315a10c365a48b83064e2c2204bc12f02622ae41958ab915122ea45c8812f02620c3434a804d06660094098819b0e7201d401c8bcf0cbe1214333809715ce30a405d81f316bd1a560268333004a04bc0988d3b1686066c0dc80750072198424286af1b1e0dec1c78df115cd12c600784b11a722a24098812f029600840208b01021a2ca4656811b177919a615182ab05e5141e357820c89a301d46cf807c899f010457e44b19a720c4c007812f02622ae45448ba916be00940c7804b09622f3c69d8b43018a034c01c8485185112c6025818f025e04c42cb81e300fa1a743578209065706e4186cd3b168509d6097803f034906560cf8b7a82d72aa45b38b5307e62b5a0adc19b033e2cda081c2a3086609d2058c029004a2a92007c0b1001e0cb40818a810662141c53e4103801e02c4196833f0672141c5c440b1825e04c469d800f016204bc098834103460cfc19c8ba5156a2ec40008b890b2606e40ca86950d5e08240f18b57029632b40108b1f008202d60868afc816329a45488a730b26133c258819d18260652007c15b0346040c0078ab7156a16944848c1b154a12c401489231ba21c9428084cd09a20cac334400f826204bc69d815b0346040c00780b102d6065405a87430d2e24a46e885a5061a2ec20b5c15b001e02c40b581a302062d0400085a50686233a283c01b0189003e01281a30262134c0268d8f001e000439c8c3282d7056c0d18103026216242838025173a306c05884d3009a05ac6c7800106f230ce1bd8b4915a230a405d81f3166902c60d18445087610cc2208c93001e02d4025804717322d4c0588adc973b056c0818507025e04c45ce87431a762d023a1c1a3001e02d40258047178a2d6c3a18ae4973b040c0ad850709ee2e742d84be18946157a5cec589034618d4186c025016601d40258049061a2c543a18aca9253068c0dc8195001e1a5402380490d5e08240ed830d185e2b2a283c58903462adc4848c1b154a00a44918dd10e4a16240d18506924701d4024830d1545242609781311a762a94558816b809a05aa145c05905150fce03f838104f10cae1f9832a8e5f06740ca415b94d204bc098815a83970bf40104103825e04c40818a6902b734ec539819d032a34bc38f8131025e34ec539819d0a0e16945404103834604bc0988d3b02062a94258802903961c7c697815b044a045408d8aa3153e1a4602085de8397141c2d28ab48207068c08181951a5e072a081c131025e34ec0d181031ba21c9428385a50001040e012812f00ea047c08a804b166e2c4c0818b348cd3068c5638b4d001e02d4025804717ce2db43a18af08a6b14d427684e916d914d65f384f116cd072e38f81ca896b14746d0448d806e04bc0988020861b04bc1fa810486131344281430382be073a13ac66908bd05760978131091905660fc80ba815316a42864017861a005c55e8023008600dc0208c0b168a2a34582819b0152056408d8bc1021a2cb40ae8bcb0e061a442c2812f023236f40828b7f04a60fd41358b950c722d8a0aec023021a2cb42b58b95009a01d41998bac82b3066c32f8d2f1af6055c25584b7044a2f740ac811b1781056615183cb061218ac2b040a9806e2a340218b4503360104582802306060c04054865f0cba34bc6be8d7b02ae065425b822517962f741a2834b172a2f0413a85e10b722f82054c32d00ea046c0268bc106862e5200bc30d006e02a4186801702b2311a04bc07f012d056654281bf05460ad40ea844508660dc454083610902249a054c2a3056a075418680a9002e311c0df8023088a10cc01b83711502167c1b080c5187a12d40208a6d02b2248c00d815d14fa1a54198872f151214d46a983cb0c3a2a520acc4b506960d0c5448a7d033a134c33b8d3502b1057625a8151037e05640ae8c1f033a08bc2768a891b9a2a52334c4bb0a19005e09781311a76005c55a859f00e20c340118c0b154a12d40cd8669181635ec55247d7809a04c405d81f31552063c016c4df1851005e00b81bf00e20c3401683611752010c2cd81a300020654334c6950d5e08240ed8c2f018900b6016844508660dc400b807101520c3401182a3056a075409880c50cd22ea45c481a300360cb405d81f316ae012c26a8c288cd306fc33440d3865a0cfc00d8b90805b11142198371002e06fc18682a3056a075401680d30cd3167c0a2c5b31251034e026812f0262) (ReplayFast.packedGroup 6 0x22258c4770281129602d8016870f019c61740d38666034a18acbb1059301f45ab4275965e04545e2425b88760aac6924259831e2d5c1bc8b52849b03f42f48b32845f063c5b3422d919622c4056883a84572b9c1988adc845306f40efc37d06f62e620e5c06d0e4506f6222843b086611045708aed06f22b720d2c37b11650576573819115ad05660978dde82af063c0d18b5e828b01940624129871a0e1a05dc19f169d02661998738812f044c5bf409385460ad404981d514d22a340df844508662a041b883611255024e04980970b2a2a4204bc0990012025c0948a6a81270264004809714d6019c032806314d2003405d8093028902ee25c8a7514fa003415a843b0556307c0b3861f152207e40f180bb09c634c4287832d0a962a04692837912ea30643208972828b0264004809714d6019453a804502662a44094c4e1025104ce0f186c500f902a625c84e1015104a62d4851d0172160204cc009012e29ac0338a7d00ca29d426f814705ea018c5388a6714d200640948a89032202640ef81e303ba2a44540833109162a6427481450a4e14742618ddb09522a542da84af0cee1c7c38e87211a5e124c2c28d7d0e5e0c5431c862d14e629e412c837304ea146c53686cb037a04cc1168621059105165448a810b4a29a422282b5054610cc0ea8a8d06e206fc1b08144813329ac0328a75151206440338a7d09be018c022801902e61a742c286af0e3a026454680b90176055c540819109be19dc1e284af15222a5428e84e91bb5055e53e8331150102ee5388a7514fa10ec15582b108822a6413f840907c6096c4ac4099837e166c1044093836a024a04bc0a70189024e0dc873314e500b609780270162069454f4009801200b40a5848c805b024c0164089888a10ec2198441156206e4649402d85460ad460d81cf0012005c15581f7012e02246188099183a02ec0dc80370059040e57381e116bd02ee59a81e115a1026628e8e228113025c15582b503ee02241518c1b039e002404c84a10ede06e42f58b3881331234004409785560ad40fb8c1b00122aa454e8aa5031207840978131006e1d9c01040899836022415a82ab012607dc04b8aa9153a2a940c4837b03c222ca04bc2b501260a8c60d81cf0112002400b82ab056a07dc04b812f026200dc0ae8021094a02646188e17183a1d943b481b906f62b4204cc77f18461d9a04bc12f026200dc0ae8021094a025c70b8c310ede1e040dc8744812f0a8c158832d06620cbc1878b43177a0f2c1e681b917a62c04128822f0ee1024e06080088113002409781310112052401a802081132d5c55a8009056a0a8c15581cf000206e40c480c103ee2b840f088a0805b04bc09887650041003e01a8c1680130ad41558131005a05640048a810962194455a800f012e0ad41518c1b039e00040dc8b890112139c0a5812f08761104098802101260dac3038409163e2ee41f188aa812700040dc8b89009a0a8c1588b7501260cb46e68bb5049a08ac4514093837201d432f8d2f0452133a044c12f0262066c044402d80122a0400b800f0962025c25c85a9005a063c3a18b56805b024c00b851d001e12c404b85a909c216040048a811712013432882b5055602640fb802d16ad026600b851d001e12c404b85a909c216040f980c4812712c40078097002e0ad409782a302620cb404c8d3b039d01260c784df1b1d002602481030ca214341c7838b06be003c2588097002e111415a812f054610ec1558433088204c469d81cf0ab614cc3378c931732066c0dc81cb06fa1ab43588add0cce34bc6e880bb02ae01d40fc80090296024c01080d700822be2337c445087610cc2208131009a0de41bd8b4915da066c0dc80bb00ea076c33745338a662ac2328c12f026234ec058450d820612c42868ab10666003c04b865109ae2b043eb80c48ca3363c0c7819b033e2aa45528aad064e0dac61c450d8206012400784b1012e005c15a812f054604c469d81cf026204bc69d8445087610cc220850d192606e4498450d86be156c155843b1a4a04c40978d3b066624c40dc809116921a5440c8631183e056c3038b4c820701241af800f0962025c00b82b5025e0a8c21d82ab026229a453e8d3b039e29cc2ad81b915220de40628d25017624cc0fc863102062a640cc860714f1012609781310092143469d8a728a1b012453484b114fa003c04b8017056a0a8c21d844102a206e40e7850d0332307c53c836b0c0e29c42048a9907c6187c496837915211436024810385460ad40a881cf14d206e42588a7d02062a441bc88a882b30564062410385460ad40a881cf14d206e400b800f0962025c25c812f026216a4270855b0a1a0bf43b98020813312e40814049802e003c25880970972111415a812f054610ec2198441026201241968333066e2ac470c8d3b15f2073c649819b037202640e58b99020714742d484e1020615620e5c1310b2e30d41048df315b9026601286ad0cce34bc04c80d702ad012600784b1012e04bc09880491562072c0cd8c2a8a670de456041cb825e04c4615804d002e12e415a82a302a200a40e780750cba19846be86ef03062b042d4855b0dda2aa432884df18522a72024c0490a66066c15182b502a2073c0e547738b4e1dca0e5c12f02621d9445381cb114914ce00784b1012e005c22282b5025e))) (q (q (ReplayFast.packedGroup 6 0x19401580bb01d200b403180d3004a009c5588aa302b62b0454f828b022612bc55684c71589034e0048045002a01d432e8585078e078c0048045002a135403a865d0b0a10741298d7d0556018c21d8b99165e122c18d8be707ae3494301402d8012011455c8b5f179e0094268402b805a003c28e80090e16018c03280bb002a034c267802b17222d7c594848b009e2f5a015c0bb0e16034c0048063008a003400a80f90d3e374436d8075004a009c5588aa3153e0564269802b156d03e600a80bb0e1600b406984cf001e1474004806300ca013c07c8b531636375c5d040f980121c2c0318065008a005407c85a516ae2c7c2458bb881a7034c5d48339171103e600a815b004a05a407c8b5f1652122c5eb415b95722a8c5548ac70672122a016c0090e16018c006815b004a2a8c089802d1559056e00a8009008a02ec385806500c616240ad819501f22d7c1a88b2883cf129431c41958b120024022801502d30ce434c415b97222ac45c48025067e1a620abc2a3086605166af843b05561892087c10f17a503a6074833901f30ccc5d440e997220cfc5c440bb801201c4059c0670189002e5708b1f156a2d5c059802500fe078400540b380ea02cc016401796ae07845704015801e02ec00b8157028a05c4004806d0176005c0a28171001203a40ab806500d20ad421d82ab0882068c5c88b2915ce056c00a820b03fa2f3c2048bd703ca03e20adcb9106f62ea20a2c1a303362d0a00bc0bb002e024c5448171033a29ca00ac0bb02ae13b407480150346066c5948b43098a05c4004800d02d209040868b0081d3068c0ca40bb82b605c40048017012603a40a280ba81d3079c27182590972056c0b88009001a05a421d82ab0882187c6988d25051a180c19080e90801079e12c815b02e2002400683c9097205a400b809302920ac4220822f033e063c5c38b6d0486139c2df81e684b3005c0ad817101260024034806b00c6187c039818f02d5079e25c81e6845f056c0b88017012610ec220833d09ca139c2708409045e0d74318825908450d76219844102b6005c0b88093067a139c05d832709720024006816904860f54270822f0c620c3c12cc4e109ce139400b815b02e2024c28482ab087618f411782590b2a28c219ec15b02e2002400683c9097205a40a482b108820cf433440bb831e02ea19ec2430b7e079e37f850e82e300ec0b8415b8972005c21d82ab0882307c0ad8a73033229e41b58a710c3e2a441058d2515022a6431881e7069229f4204833c83cf2a64538843b0882100c0f38a8482b7005c60f819b02b60dac58984b908760aac220861f04162d246928b4d0c620d741a4840303ce2d021aecb4d00022d245898445087610cc220840919260cf61f183791451082e15a82ab047e1a4c30341e787be18c452741df9486287c2b28a3e82e313140e6816682bb01dc07d4017802e19a205ec0bd0011023e64b885a802f023c07d805f00ba2c540c8818916522c4c00b8186811f023c018c00d0062002207dc0c30011023e04780fb00f612340a58c2281f7130c07582b508760aac220805b00be01840fb8c23183a187c6988409000a06246188b5715ae2d4c5b681df01f30f8c4b5408f856a10ec15584c51aba05a40b38241039a002402d805f03ee005c047851d01f215342c1804f0c4903e621984411a6602141a683d4811f002402d805f00c20aac15a81f700ee1d3c2a6815d1862023c5ab81911751023e0ef896f12da0e644b0404f89d2160200bc34f17ea1534289400f801e2eb2005c00b0cb9003e007801701862af2007ca8d01f2005c55e803d001e2d140cd808f15d6011c01480750cc21abc0278b950b4e025c5b181e10415025e0978131029601b4010404f801e2d14014819b011e2bac02380750cc21bbc0988017157a00f415a82a303a202941af837b009d003e09781311a76003c0f38b2c801f03ec5ca8097001e2d8c075808f02e22baa0f3c0fb172a025c0078b6300c601745758a8d031e08520b8c2b50556029c1bd81e100de07dc03b896081f701ac596806715d601845468097001e2d8c15a82ab03ee07840c788b1068604545e04097812e2a3407cc33f067a03e45e58bc1165a38640868b04812f306c1968017157a00ec0308b9506622f2c1e480a317e9003e04b8a8d00be003a04bc097025e04c41998b9500da34ea04bc017157a00ec60d806500be01b40348aeb151a2e54596837b01f612fc0b484e7012e12fc5968b95087610cc2208327048603a45828bdd07aa2f0420083dd076e286a07dca8d1796068c5ca8bcb09a62a341bd88cb1b1e0d4c0138de11609023e00b80bf1579005e04681e715d605c4247835d151a063c1ae8a8d03ce2bac0468017004a012c03a865d1afa161432f8147088a10cc046837100ce018c5ca8b2d05ea137c31c831b01fa03ec41e87b5011e3562252c0f70635123e5b18065001105c61ae8a8d011a05c21aec1e715d6023425241e7811a079c546835d06f62e54030801686bb0d745b180a7088a10cc0468371056a0a8c15581d503ee07843f389650122242a1aec1e7151a023402f801683cf029c046870a82e31114219837106660cfc5ca8bcb097a1cac006801681f30ccc19f833d172a2f2c2b58bc0815f079c26c837d0e81002e0a3835d0b0a05cc0b880af091e03e400544cf8172) (ReplayFast.packedGroup 6 0x3c0988029012e29d40f08c4f0d3a0dbc35780a5036a0822014c03d0125008e001802b002f005c02d80bc802f0aac15a800b01f6017c0fb8061002a005c5c68ae516b607840d28ba4802f008c07d805f00ba018421d84410016100415582b503ee0cb400a800f01aa00a45c48017163e0f7445a4029808a0cb400a800f065e0cec56e8ab116a62e4403f80a9015e2e62011c00b002a03ec15a843b05561104030807700be01740fb84011162352458a81e11595002e011800b00c203ea011c0290686002e0058003005a008a005c0fb0062002c0168015001e017c02d802f16a62e2456e8c4f03c2169434e86af0412130c06a81b502ce0222017c015005a002c155805f056a016c0fb843b088a017400c800f086611040178ae115ae2b2c19883c509162bb4578851d09d2161c26184a90be217cc4e1402f802a00b400582ab00be0ad402d81f700ba011411682f5002a003c1988b57163e130c6c380d5028e313c1e68ab50d3632cc57e400b80162e440018a89002a0ad41558ba901f6017c02d802f045607dc08181a4805b0574016402f80be016c5af821515cd00b6196800b000600540498a7d150200b453a8215017e29aa016ca8914fa134c0a5832d002a003c09781311502130c01e836f00420c44052804500ca0f340da81cd14d629b4539837b005e0562005c34b001500ae05f80928017002c28940298006008e00780d50125002e0018015001e0ad421d82ab056211042d48d250046139c27181f900160024049805b00ba102413f8c31107222f445a824d115d008e00784b90a21000e0018029066e003c0018029065a008c03880d51c320024062806300560ccc195402b816a2c7a014c071005202cc004402980060cb4005c0d5001d000e001810f001e002c0168b89007205c459c802900562e642cb814b002a003c097813106de0084052804500ca06d403a8add0cc207942b7402b801e008c005803909ce052c25c851d0b520dbc254802b0aad00e6001802d0016043c007803902a203a201cc02d00062d4c025800b001e008c00a8b39005201d432e858500fa2e6428e85a909c202fc15a82ab1af100b6005802306da003a005c071001202cc00a810f00060024005802d008a00640078023097201c4558802500ea19742c280c500ca2d4c03e8b990a3a16a427080ba801701145c4809700d6019c58f800b02262dd2016c35f001201c401c80b3001201140018023002a003c55880a9004a01d432e86610b0a1bbc016403986be00240228003004600541a2834b15622e3401280750cc21bbc2d38270805b01145cc859700fa0e6c5a980650451000e011802d004a009c00180b1153e38641938ab7023e2ab2001c00f0046043c0168029000612e400a803900020dbc05f80d3042a0dec13c8b351692052c273851d0b5202ee2bf80c70aad00e6007810f026202ea016c14500720134189810f002a003c0b880bf00ea19746be802d037a08a43278bb0805b013400a8075001e04c407c81b50059051601c800f004612e428e85a9028a155c0518558828b008c270800f0b52147401c84b9056a0aac0158581017e36840fb402b89c216a428e84a70055031e28e81568073003c011861f02d2013400a80750cba161432f800905ea008c222843b086611040a2815b00d205ac242849109ae2b045768b2f007201fc6ac80c702260c320b5c445087610cc2208d8f02d62bb41bd8bb082d70de41c08ae0828b013403a865d0b0a0024032814502d60de4164416b8012018c1a5827482d3013400a80750cba1614004802300e2003c05480c500ca018c18a873b1afa16140268b67165e137c0f3415b862605ac61880c8828b01246c784d716cd043e006803d001103e632f865d1a5e35f418c848509ae35ec5a44047817e0022015c2a3086605142bf4023801e00ac011832d01a9008e0158023008d01560a4803b0041011e00a800f025e04c4261803d06de035418880a5036a07345a18029008e2d7c0a5809700422e44022806500d201d45738b290cbe19746978d7d1af6193c38384b7179e2f5c29a810e808f00a4038804b00ea197c32e8d2f0b0a35ec24284b70e1205cc5e98ae703b60f2c1c38352804700ac038800f0262011c07c802300520dbc02a40f9808e03e4015815b02d200f404b415b802a0114036806702b62d5a0b4cb570096005426a8c2902b72b8418583ee808f00ac01e802b001e0dbc07c809702d200ac00a8131014a06d40ad87030d2e374403a804b008e02fc56b415b801e04c405281cd012e005459a804b00ea19742c283ef02b60f1a0b4c0f9005600540078131004600a404b85a506de02940da81cd166a05dc19a815b81a6076c1c340f9805601c400780f9004600a4013836f026202940e68af50986035418883cd06a5015605281cd00a903e60ad803d002a003c0988b89009a01d432f8d2f06de02940da870301f1056e01e801502b6197c03a804d008e02fc56e415b9a5e01c400a800f088a10ec21984410262130c1b780d5062202941a983cb036a07343818c931696013426984af00ea1d6c33b41598e0635fc18c40f986de04c405281cd000103a6222843b0866110409880bb1925034e0988ad101770dbc0e680a4805b0dbc052402b802a002405d870b00ca00ac074802d15522d4c5b3873916ad00b600a80090e16)) (q (ReplayFast.packedGroup 6 0x1b9e373868300fd1bfe26a85028de303640f783c88ddb15342d741cd8c2a073236dc0f31ad60a141f4403b848600ea019c05d00651b562cb813284a7094c2c286388da7012c0c7807489bf137c6d245958b2a26c2258c4b113610f1e16683c68d9b0b9c16582f28d9704d43758482877b0b3c1fe40e7889611a407383bc81f30b4415780f88d8b0dac709813e8d6b02c470980388d630b3c13146ad8a7a1d2234fc0ad0b41034e0d880d283cf113c0f343b185822cfa110c2210761103e15a80030a4e0a8c0ea402f881e00ba34ec0631b690c0618080df00411a6e208893a8d2f0b0c09c469588da11bc23488948d270f2c127468589e612a20aec36f02b90fe616983f88cef012c394466f8312066c5fe43ab829219ba06fc3ab01bd187e10d861e890b152c242432b8656067c0d18b7c8cdf05340e846698a4e000a333c0d902451986228844d0896201a32fc2dd12bd19461698ad507f10db61b68651032206845fd465186da30040c68c02893312645f0464f8c9e2ffc0c48bf68c9f066c0c78c8a8433028401040df8432037a0bac4c502e918f62278451089a203230fc5d107511846208841b13ed181e66c8cdf0672301a290c2d10a410576261815c847b346409f410f847a043a175c615042e0baa300c2af054209422f7c417083627ca0ebccff03ae0aea2f5c4171115175e20884171471170e64d86311939146e16e803889630a24478424b8866146c00a418b88c2359c22f41218422035c258824b03160482258c2110582035c15884b10461092e17080f3049516ee14983c88497092c15845b58cf202c2220c2bb04ca07da111c44104450c2616c8308899313242ee459b825604b43e043e581e60f92200c2db080114ce06b85328b2b23c40a9893e83eb07d439683fc82430b6c23b80f3024204fa2b9c4ef0b7515be06d83bc86131a2435f8308888b0b6417089e286130844142830887e3127c1f84235850a08d2105c20b1422250c2978a5484171114295820a888b111449f456b85aa0aea2adc1cf0a3a13142ab44918582124426345598a7e154407445559c2602c212fc28504bd152616080d7096f12dc05843b1876216fa200c471080114d62e086228a67036c40d402985aa00a2248c0dd092114b607a81228a4716e4300451b8a4e1d52286c2cf08bd139627284a88a0b18a449743e585b21aec678825d027605b405381f683df0f9433e408783de021a26cc1f702da097226bc21d0575134e709844689a3149c2d942338d6a08ca267c4e700c9131e160845701ba04da064c2d9019112de33e86b7046112c635b8688894b069c12a44919a1208d2197c45d058e0cbc016448f83aa074401dc03b07391236158848b9c2601fa081c57b0205059e6b98166891311dc170813e890b0b4c2eb846107f1111e17084b085930b244fc44458a622832220c0f701e6223a20ec4a3093a181220cc4f10c09103e0a6814b03f10f8e23c863c84971b5412e416784960f8c0b344018bd218ca1f7c2cb1a5105ce30b8172810f021c28243af875e111a1f4c68907cb19d409143e384961324127406788e6103c03341218d1219d409042df85ae0b7c4f1432f8d060cba1eec2e705e50f2622b80d9026d0f1e1f282f2874b184c168813103a210cc12183f8838f0b4411c81c687370a1c4f0439985a217542a883fc870f152c2d5436d833e068c0c78cc886a30d44344436b858e1c62033c3a300cd0d7628e813086a319d4092433d8bca07fa19bccf105610cbe3a88622838f071c15d432b94f606845454329855e073a18dc0d906350c862878d8109c6341a18dc66307790c5635d8678861b1b0c4618d06839b0bb40e6430b881e33e2184c0f304bd0b2620c8a3c856311dc6b542ab85a6098a13cc52707f907362be857b039909d62a681d284e3023409c42638a9218aa130c14f03ad096621586f0849b18640d682ba848f1a143114241825e0864679422f881e28f2116c4751ad508ae28e81d084530abc15082b50329088e4ec80f510e5085610d85be841714b449341e788b2117440441d7843200820e6c2d119e633fc10d84a8837b15e42d841b38b820942074c5f901d1069617686150bf217cc0caccff0da60aea0bbc03b079101960328e0482e7086c15d416b89321254302413185a204c20b4c16103a5057601e831082b7017c0bf415983520b440018cf7039d055e04381b2828b057c0e9413183a2043e11c82ba820715f425440f98472075a074c5f309510356079813a81a715ec3a440c981fa11cc09f40c78b86124a05ec5730aee12a2018c2e5006102ee1618222816b12bc18440b388e62f8a058c2c10a4502be17c83a481531844366407f858601fa016c2c70059025e02c80c88083010412340938322313a044c043091102061a78bf480db01b4194407f88b62cf2035c45501b20b1c09b406787d204fa01cc47301ea04fa018ccfb05e500be0fc81fd010217ba016c45d027100ae2a681d480531554315402385da15e4683401784c60a54130400f80ba34f2005c0f501ee21d2001c00f0006005c049802900160db453e400b802e000c540802314d6002c5428093002a04bc21d844102620c4c1bd832f042a29d40a5803d004201a4538840107ba2372014c0170006002c049800f00520d4c06a40298006005c5408a890b4a008c5358093002a) (ReplayFast.packedGroup 6 0x372419d409780361c0c04b80c7009a00ec30a809909c213a45e68b6117b205c40c780a900ea19742c28d7d0c72137c2f489008133013438184cd003606145b08b6901320de40cf831916a21b5c19386ef15ee060c08d835f16ba0d2c69941858076132c044801b0c32185c0a4818f078a2f6c5e8832d1a66153446740c7856e0ab453b8a8b09c207e4549837903c62584284896e812f006c04b80c714ee2a4c0c883c4818f13dc189870309ea00ec00d8615009a068c04c818500ea009405a8171018d061632e82530bd902d61e28ac2813300ec5b28b6902e20264555409789ee00ec381801b09d2025c02681a3016a2d940b880a90d3102d60d1804d0e0613a401d8147003602d4369414789ee132c00d8027015205c40038b070e5200ac5c040b5803618d2054c4cb00360094395802b0991025e38184e90ac60bd401d84cd03e2089404481b50996006c3058a6514ee2a6c0a3819100b21ca453d824300562a5c53785b7016a12bc04b871f0e3a07746d684931afa17242e584df0c5a11541da83e106e602a4364403b8e06132c0a48527007613540c28a8b0b320d041998a7e86832a2c15b82ad022a13ac53b85ad152607e40c883408667022429382b7054a075400d8703007613540c28a8b0b3212b426686130c2a0c4c27f8a7709560644274850115361c74051833289ff135401d81851516166429387030996186430b86151b4213c42d68a93153613ee1bc84f98c6228c20c2c0890a4e0adc152818489cb0edc50e44d58112149c15b82a503aa00ec38184cd003612fc27084e70b3e12ac051808089a30dec1bc8aee895729fc5498a770a320de40f187370c5900ee29384ab0075132655d8aab159219dc55744ab81120adc15281d50e0616cc28480a31a650d4e0c78b68807712ac0388527011206d438184c9067e167c26883530075134627084e309ce134426a8439087e0ffc5aa8b5d06f2017451244d58096063c2c644d1887210fc1ff8b9b17d22f1c5b4818f06e30f6c475403b8996006c2218431087e34cc1e788cf06e20cac01d802b09b913262cc808909a2068c26444d18a4e135404444b380560f52255c4b30956022429382b7054a075405f8338895712ac1a584d089ab0adc15281d4896712ac1a1834b00e2149c38184cd0112006c15b82a503aa16b42cf84d50346063c5b084f1065600ec25944d58112132647080a311aa0e3447844b397262f545e88bd905ea013425983790a3216dc18c87990ce112ae2938089088610c469980a306e1065e0cb84d50b4a1cca204c1e306750f2e0d08b788703076c0f181cb14ed0cee0c7804b0e7d0ce630c82b7055a18542bf858309da07da106c5070e4107660ec820c866735f42c282f5028e18e426f85e70bd21934481852911b10cb647c85090951061606181d4818f0f145ed405d87b62dba028c5690aca1dac06388e4807f016431b402b807e2b4a00dc32d1a66006c1968513005605dc15282b70b4500ae04482b7054a00aa00dc05d00a2006c1998a8a80bb006c0288d8b15060ce45c54051830a006c196808909961c0c69981b5055a0adc02d805f03ee017415286150b46160c0288b8b15be2d545cd837d0675014615682b703ee18542c1832d00a2023c58b8b21159a2cc41bd833b8b2e07844b7408f855a0adc0fb86150b06023c5ac8ad916d20dec2cb81e512dd023e30a8583011e2b8c577859703c60de44b7408f8c2a160c21c82ad056610fc0f0833117a22ecc271837b04fe1024047433183c210e421f838110b625bc07a859712d62eac698840880a30cc45718b5900a22eca0c2c32d0309006e196801b00c20cea1a0c1e31171006e00d833f897e0524265811516c202240c7872e80370cb419f83410796068c0a484cb0e0604542758b5917661c0c266872700961c742c2831300350f2e196861908860ae421c8431029212ac27d81150ae62d6415682b303e20f3c3558243079609ec5bc8bc904ae231a19dc4bf065a2a2c0448d33067613ec25684f9151e153447c433b8292132c08a8a770e0613ac54984390862186422182b90ae62a6c25f8a8b15060cb41e783b30e0613340f882250676164454383cb152e16dc2e58dad0e3e064427f43d3952629dc15b82ad03f206441e940518b260644028813280c301840c244bf829212fc27243d383c622ba08ac6190c2e1a12022c4390292132c218861908860ae42b98b6f067e04545ae84c9068601045b58af7016a009c3928dd1021a01d458b80450e750456021811502362c5c1e98af68e770fd419247398b4a2a0a049c70300fa1aac19f8d4c80fb01f419f85a50a0101f65c584eb0e4e2eca00dc09300fa2ecc5c5801b15c5132630b861309911cce280875b0da517b632e8d7d0bda137a264c24309910cce5c98333175516362c681328e5f1c0c2758bd1036a012c09985971755139630c861709c91cae012802715411c8e26586170c261caa2c5c7030996186422182b9087210c40a4857309d61c8c5f4858b000d1c8e38184eb0e5e2f6c5b484ad009618dc1a0872300820464585472f8b1616445d746938d260f3a395c3cb0bb51c8e5c78bc709d61c0a020c4cb00811aae2578bb6812f082435586af0b0a1c8404b84ff095e2daa38cc0c115bd1c2e0608ada8e130304579470796b201645c547038c32185c0a484cb0951))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc30c8617099636845d984e7099a0894044801b0c2a163c31884fd0e3e36b42e583b3010a361c1838a83034623f2019c703004a139c0038baa804b001c3818089004a2eac270834b1a661bb42894025804a001c5dd81f104862edc2db8b59099600ac57f8225003612bc0c886ff0e3e1c946d68dd10b960ecc1e78d8706862a0c3838d8c804b07c4121870309d2138c277800700362e2c5db8b5917562ecc257828a800f022400d82b7054a00940198007069a34cc2d185a513f5001e01987030096001c278805b0085001e381801b087210fc003803b11da234418f83fe8077001c019804b0e0600ec27b8439087e169402d84f307fe16c4524403b809600cc02f8702800f012c01987030086017c0038043009600cc265814900b1001e02e83d70076001a02cc059022a016a02fc4ed00b5010e021801b11a20bec46b88e3071a23ca02ec033009602240da801b079616940ec404b808600942658431087e3574259403b804a0d1c6574007804a00ec00d804b000e05c402e80c10ac60adc15681fd15be07944b8405d87b62b241f98708800f2e5c1ed80068097017c0124043806613dc0128089036a1c0c265801b0c32185c21c8615087e101c0428d870086368427885a5060e0ffc02588fd11c223ac02c856d0669012e21c84cb004a101c6c3843f0e06010c27883ff011200cc27b80850c32185c6d083070b4a012c02e8a3700c22f1c0d08b851aba00ac5f283b7161501862658025080e012c02fc37906fa1c6202ec439087e0ffc0d0805906f22dcc5c78ba307be171458e404b8872132c01284071b0e10fc381804309e20ffc044803309ee021430c86171b420c1c2d28a25009601665cd8be907b62f1a025c0330996009404280430c32185c6d085a5011213dc18381a106be07c400d804b03b61a8a025c15b12de0794146870a8087021401984f70112010c2d2830711f2022401984f7010a010c18385a5099600942038d870322016c5aa8b5d16d23574015837916d6139457b4043810a132c0128d87006600ec044804317862d742a685a5032223e2021c439099600942038d87087e1c0c27483ff010a00cc01d8089055a1854159804300b2012c015827b0b4a016c47c88ed118e24042a685e9000d010e21c84cb004a101c6c3843f0e0613a41ff8085006600ec26680890036185c30985db0085016621c84cb004a101c6c3843f07fe0214019803b0112185c30983b70bb6016202dc19103422d42025cafb160e2c440258af680b32e7c5ef8beb16d6012e2a685a507b60644475404380962f7c2a68042809712bc2d2804309fa153438e8b9716ca001c6be80591bc501162db8de31b5e172a021c5a511ca28dc0c8805d16a900ce012803b0e06132c0448431087e0114019834f069a2f345df80431aba00ac5ea83d5160602141db854d0096016c060833880b72d8415b82ad03f22f442cb81e312f1012e5df8b930c32185c21c843f1b4213c45e88bd907fe0de41ed8a1a80870094019834f069a2efc0228b930e06132c00d86190c2e10e421f8b7d00c22d846d084f117a22f641ff837907b6289a019c025008a00ec38181f109960224021801b055a0acc699804b00662e5c5c98b730a9a138427184e717362e8c13d8b550b2e095c4e04033856e0a9403a803300f6016c02f85a3011e0ce42688b17163206344654075854a0acc1278dd900ea144c2a68b81160e04745e1407596fa2c0c08e8bbe80c3063432483c517b213a45e8404b879e34cc01280450996022402182b7054a0ab421f8d5d005613746ca807b00b6017c2d181f70672144c5b08b9316562ba41988bd0808b0d1c03040258996025c012802b0132011419f8703099a006c5c98afb09c2139c0138b9b08122d52022c0990996009401581f10486025c38184cd011206d400d86190c2e01145cf8afb095e009c0d185a5032e01f45aa87211b421abc5cd8209186a04340ed8adf163a09ac3a340458292132c08a8099004a068c02287030b4a07c404c8149099604540d184390862186422182b90ae6009412180970076133400d804b028e01d46e887250125026604b8089036a1c0c265801b029229fc25f811509d62a2c53b85a5152606441c08334804b025c38184cb0c32110c15c8439055a10c41598149004a29fc53d84bf022a15cc2758a8b14ee09ec54d825707a5009604b8089036a1c0c265801b0c32185c01284e709e636841958b93173616941068d4e804b025c04481b50e06009419f8b9316e62d54270819f00961b545cd4025812e00ec38184cd003613dc195809902e202a45598b7316aa00942d2833b00961ca40f18ba309d22e6a054c4f70e06133404481b50996006c30c8443057210e421881490ae613ac2d280a9016a2e142048b50816b02d45b4833503ca2b640898119023e2c5c57b8b5d07ea1a7205ac04b0e5204cc5f44099811206d43818b9717022d94275858b009604cc5ed40978132186430b84cb012e368438184f109ce18542d880b517a22f642cb84fa816b02240da801b0b4a068c0ec40998c32185c26580971b421c0c27884e715162a4c54d85a506f216c430a84f8812f1c0c04b80990e72165c54584e11525026604b85890076006c2d2859701322f6c5b4835302e202d40128049072623ca04cc703099a006c30a84e1179a2d840b88abb004a) (q (ReplayFast.packedGroup 6 0xb741c243b786ae008218ec36b08ba0c7218bc3b7062d0e16056838487871bcc1dc438585ea0bdc23a838502810efe17c82f501fa0f9c380868f01910c5606c83ba822f0efc21383c28087010c08b405583520a7c10e81d100aa33f212fc0b1062a097a1dbc2f705f219aa1dac9b3147a171c52c427585ce0b3c231827483b30bb428a400980120762145c009051509d60048274860f0024183433b80120cea1a1c009068506c600481b08667002419942eb80120baa134c00904d1076e00481da8603002418043b3801219420c5c00903150eae00485588207002408140e9801203a21cec0090e0902f600480bc871f002459d4381801214e21bbc00915a9052e00486fc829300246ed40a58012359a03dc0091abd008600484a880270084004c0090026184c3b684a10936052c0a480a505de143c08f4009802601ec004414d817e07da009c009059a1db41d58527002a0534009437182a608da1b3c6c31186189a1a9c15f04c10d36121839c851704bc37e840e83b30ba40d481f702f2184c16a81d90dfa04bc26b41d985aa184c17481a9081e351c0ec4257881a095a0efc45703bd053e0a7828a865702341954229855208a21a3c00707ed044e1528112856f0ba422041c7800e071a087c007021d08a615b8228836311e46aa81b105d50d0e23c82eb0c490d0647c864312010cee23c8307859e0b9c13ac3070c7501ee16a807a8337028c13a414d829a053c30a82e705750636309856a81f70bb415d40a58682002203dc54b0755007e2378d6a803b03cc378400980120b943c1877904021db200cc5870b5d004e3d380130f59002600486150032004c3d340198012184c3d640138c821ec2004c013029a00640a7801d003e0b3c15d80030012149c31580a4803f1de400f807b029a00640a780fb057501ee165801f00f6030c24d84a7029217740c681bf0376308200fc01f0335067e0b78c6a8337052c0a6814f02920aec60f876c831b18743d6407b800601ec67f41179916064465b40e1993206e4612407b8296004c00c81490eda0bc408f801f069e01ea00fc2cb0eda1e2417882cb0296052400f8117031a067c5f8401f803e004c070814b02a606240cd833b17d90d060a6814f059a0eac33482ba867f17a412f41218512048219dc77101ae1d7219cc46f08ee11d4516425f8422097a19ac537066a349421584371a1e0a842924335853a0aa4687842f0a490cce0748d4a866317dc0ee432d871e1822195c0030a4e302a193c1fd096a07da18fc1ef06d50ace1598678836306c4356431989763442183c2690c490bae2fb85f109510ae62b1811c83b306a468b81f719fa07640e7413f87d204fa159ccf10c510ab634f862880cf03d4033428b89c63472134c4e91aca343a12bc3a308d20f9a11ec46f047a120a129c60505d617fa10cc219188a0dec66d421986f20df4621420d920a245405688488413001c1068209168d08360dd81b9157d08260df8aa683bf036409a41dd85ce0f8a0edc09d0431076626284b4802300446dd41b58dee1b8a0cbc6d1083d0436173810c830b0b9428a41838a9616ba0a3c2c3079104ce0998c99033e2fe2099c19903363012094c2e10071047e39e8199033a0624664411d85ce341a089c2b70225046e2af85ae823319bc0004117990a063c5f9404d85960132022c4170089045623680988227001c0e8410d859e0bca077c52f0175032e228809880a30bb402840c793ea02ea05ac6590e2a120a054c2a107b9026624186eb0761025e68c848281270b7435a408f81ee1bc2042c28702a608442a4407d851a1b3203ac355015a04a2030c62906aa02b41c685a080bf0b542a583fc80bb0e3c1b3405b88c201662a5875480a315e40fe404d851a0dda025c5310175011606c86ca808706740c48cce80830b946c4403f859a34a2015c0a7016500961348de68037147428f81fc801f30240ce8bf6800f10fc21c86170c32006c04484cb0e06001c0128ba700562ddc00783b3010a00fc5d581a1008213cc6d084f117162ecc1838bbb07fe164c1b840418082101c08f8a8280832d640d08b8b0e0e19243868bbb09d22eca01fc00700562ddc0128ba70e06006c25f84e309ce2e2c5dd866d16b1003e003802b16ee00945d3870308720ab4159843f007e2eac25f84e309ce0ffc13d8117023a2c8408f8aff001e2a0a01fc00700562ddc0128ba7007e032c08e8afe807f001c0158b770e06133400d8bb7007e0684077403f800e006c38181f1044a00945d38bb7095e010c5d9871f1b5a172c2db8bbb09de13c45c5828b16b100ae0128007174e07c411287030996022400d8431087e090c0158bb707aa2bfc04283b7007e2eac2578043060e0102021c4eb09da13a45c58707008a2eea020ca3f11ce164c0c88bb309da2d6201fc025000e2e9c0f88243176e132c0158aff076e10c421f83d5079e1c0c30a84e10a12077c5d9403b9202190447f403393fe19044fe4025804a001c0198baa804b00940f882a505660d2c70c86928067001c3918bb7095e13dc012800716ee1c0c26681f10996022400d82a50c26185415985c1049e01041e68b8b010a361c17a8a8306560134281871f0e3a35f418c8033176613b42748b59007e2eea019c4f70ac6164c18388fb00a223f2012c00703e2090c5db80330e0600942788bbb095e) (ReplayFast.packedGroup 6 0xddc22f44d599e218a451a436793ca01a451f40998f8a02644344343882e08f20e5c39905d50116226804482ff06b41a14045812201120adc2d30baa0ff202ac1a900a901be23c836906cd01a620b82f8801b072c3a3815b02fe0034034806e89a3071c12183fc899b15c4256418183021b0c27385aa89970b342a5805f03aa074c154834d05e5132644d8643113d131e4c686411315044e1ce8112898b106c4b144bf937a152441b44b388d6182208ac8351376045453144af93f619144fe413182260b3409882f286bb0b342c1861505ce0bcc027828f035a0d72256c2e7068512ae3208a16895328d43208a32894f105c50444a3883600ca115c1ad045507fe20c8641082e2902027c583009e07fa250c98b0c8a262224fcd0f07fa1184567449b9482191451f421f91f2191447f405582f2015460d82ba80ab087c0bd80548927043c0e740e38632038c290447d88a2011222bc839003e22ba080c51702021602229c1d50886155a00dc2e503520b3468584430036155a221c1d5098a073a220c3b9085110e66b5895486c70d5422686cf08720d8a11ac21101ae08d221fc41b047910e60468d00886f11e44f7443188c60eca1d7c103036104be09783ae820306b40ea40fb8c2a06a407d406f80de060424a831080c7018c68d40ff820203fc009442f88de21ea214c5530a8200821d6c3ad0b7d109e2a58cfc8833105c5214405882e287a10ec21d03190c4e1898404882b05bc12e44098d86230c0ee4407913a0fee322889a87ef227c1f9c64111390f9e1d889ac87ab00941dc80bd03f10f4e0748022879f179406e43cd9492190c52743cb8bae291a1e1c0bd0b5d0f062f28016877f154429f802084e709cc2de841885ef0bdc52843bb88de11ac44143b98c2e351a05ac0b50ca906164c08629144d0196293800309720b3401f81a91b62061429d84e700ca008430b802487130b641c3c0f301b21b121c2c45d0161094e0b98252866b1904527432d88a2209a18ece1307610c5e23a8a228613191452442f981e608f217bc641149901561ce805485eb138c2d841b588ea159c05686291a4e0cb20c5c28902a6170a07ec46d071a0d5431480ad0ada168206ec3091ad502d63af87a908a20bdc17c80b50f6611b4095860f0d8e1bcc1f3868303160c5c358879500fe1dec02c805f08c217043cf83d3077102d607e856303160b3c06e875f0f52114417381b50f560f2c2ba85710f2a05241a1879d079e02d20dac2e701fa062c06e87a90ec211bc1c2849f094605241a1879f079e1e8c0da83bf0a1a1e34074810a81fb037417a831d062e0b9c08e8343066617943b087a301fa1e3218ec18b0f521d7c358831d0c7610ac02c87550a4e1e543ce80bb0ef50c763af87a908a204ac17c82f70f66183c23683e70d8e1a0c379818b0d621e5417a875f0f52114417c807f0ef6016402f838708c217043cf81b507721054284879085eb062c3d4875f05ea0c5c31d811d085611e420e87550756149c29e831d0f2a1e74077877a863b1ea43af87930f3602ec3ba43178f660f343d442f5893a128c0c587a90d620e3c19a83bd0eaa170421784610a4a06b418e82f508da0c5a18ec3d30f510c5e3af87a908a204ac17c82f705ea183c36383c30f3d0bd63af87a908a20be43cb87a10efa0ee4331807e83170c743d483f70f3a11ac3af84510256062c2b8863b023a11e42f287af0c1a1e8c20883168317037418e82e706861ea41fb879d08d61d7c228812b05f20bdc0c5848105ea183421487a30d1e0c5c3b085e50c52008c3c242f587ee1e7418e83bb0ac615e43c387630f5211ac17a82f707110eee06e831d05ce0d0c3d287a9031612043ce846b06661d8c1df878e8317062c18ec7af0f5219043d9418b8f521e7423580dd0ebe114409582f905ea0bdc17383430f5e183436484290f46196434783830ec2158c06483330f190526167818a81bb1ea406e8481092e12543af845105ee0524167818b0f3e06d41de85270aa2153c3bd83bb0f2906d63af87a908a217041bb83c10f1505263d480dd090211f42058497092a1d7c228812b05f20bd417b87af0f3a1834320831d0d921ecc06886590706158c31d811d086a10ac23c83cf02920f5206ec75f0f52114409582f905ee0fcc06e879d08d61ebc3068e0a81bb06d424b8495059e0fa40c5837701ba1e7a0dac497092a0fdc167818b0f3e06d41de837701bb03743c541b5892e0fdc24a82cf03161e7c1f9875f0aa2153c3bd8795012203640da43f78f521ebc32287aa87e70fcc3ce43f5897616ca1f9c7a907260e341c887ab0f2a15143c883ed8a1616ca1f4c5430779029623080a507f50f9e3af87a908a204ac17c82f70c1e11b421443bb8dce0d8a07ec7a908d20be417a80fc871318a4056838881bb1ea43af84c701ba19f437b83ba87c70a341f7431d8ebe04ac17c82f706390ea6230845f07f60a7c2a7853d01d20ccc1d4810287830f0437c8683098d0f861d6821487bf15c419a43c18ebe0be406e83c08713349c1c440fd81fa03246b183ec87a7105c3cf43cf8f4610343cf43cd8c861eaa1ddc2f908960eea1c2c1030f0a1e741c98384866315d419840b588d60e3417a82f7016a0e0a1e5c2630f550f16230830686cb05bc00b41b585f20bdc0da431785f20bd418b41b588a60d940da83ba870b))) (q (q (ReplayFast.packedGroup 6 0x115e2a583a487e301341f843fb809a26fa1c7c009017e0e3a1f8c0b100fe24721b3c0f305b2137217fc61b001a0b9422684e508ae11e432283fb119a0da4312857b13ca0bac67780f305b20fc41b382ff095d1396006843708af186c0068641106e0fdc22b894b0a6202ec254445788de190430d82cd09520e3422b804d13d235ac1b1c6870dc20d8a22bc38d059a26f41d8867f0dca0d8a213c46f0906032c38789bd19e201346b589e887ab0e5c442435d835234dc2078443000e0f5215ac643106508fe32080538c86297a006c00d12d2003402982b5047e11e41e2836906ba13942138861089a11bc22b848289cb0ad4006838d072e25ba15ac23f056a014a11fc053001a128411f898b12e21fb4025891088af1c3c3888cf10cf635ac272423f86d211e431d84cd089a0b9c31285f70be20b342768169073a05841ee80c30b6608fc28584c509ea046422b846b116513d61ca838d12c1115e24181190e1e33c422b4053801a25a4226800d00a6131e4c486431319014e00684c7059e26343f6886100a62444048807f058619e433f867d19e21a9435b82b112ba0b8c02682f31176254c140847d82a6035c13cc23100c308dc14c85c104f2070a029c2e108da016c4bd841700a60e344b84053847a032c0798953009a257200cc44d08a2202a006c019001a113423e8660803318f4006c00d00a6006403082b509ee0b5c44082f988f20f1407984a7024708f46768a1480c3003450c801980c2048c02980191136080c1ae885480c3048c23c863b0ac6014c1b483c500320b7403082f909aa139e1cb881489ab1ffc034881e85f3048c23c863b0ac60184237801900a60be41cb836906ba11964a3807f0cf233c41dfcd6b139d0be623c83c508ca04c416e836906ce080c21381cb85f2247a098c47905ce18942fb85f1067610cc0e583bf035a04c2232c36908f20f141ae82dd08de0d9c10184270196246a1aec479067610cc31d836906b9048e006889f0032014c006883705ba048c368804d083227a4079823d072e298200cc05300320ad623c863b099a150c1fa83e88033003444f800d00320ad21f9c9e908ca252a15ac9010402252a00cc2dd00a6003402d805f0a96106400c82b501e60fcc11e42b5809a27a212fc9a7044f036409f4019959e121c00c41358c8a2852029c053001a286423c82e706d218942f2812f9016280c4e388810c520b5c079825f0d12266c35f82cb05e60a0400b816f11ad01d616285310c1a01fc04886790cfe0cbc12a86a5044d014e0298075080d038e4a48645128d01d6006805300ae11e417386250bca0da40378075059611bc4f38d6b01e61a2417986bf0502005c0b7821e80eb0b2c237864513ca35ac079868905e61afc140801702de23e2037c46f00de26ec06e89e680df11bc32289e501ba26e202bca610c8a298a029c07500a62274298888701761f12029c07507ee11e431d84cd01c60b2c037884710aa18542a3816102d2074402980c3056a16cc25d850b0a42139c32780570849038e07184ed10a9038e1b483f680c311bc0304075801a038c26a8135059611bc265847905ce18ec31283dd025e158c2f282810d0e1a2c344867b0cb21afc03f87ff01e6005c0b780750f95132e23789e9106e11962458d6a826b1354265846f08f20b9c31d86250ac6179409786870d1619ec32c807f0ffe037403a87f0825f11bc27a40e3801a135427d84fd026a119427f861508f20b9c31d84cd0c4a151c0b08169013e014c2d9812f01c513fe237883713d235ac343867b14c601ac52144fd859611bc48f894b1ad603cc23c82e70c4a0f7434485e505021afc00b816f115904d616e846f026a20dc23c863b099a158c17f87ff1ad603cc34583f10cb201d4400413588de13f423c863b099a151c0b085d902d2148404680d1026a19e467884f58c5213d227ec9e908de35ac34386e107e628d4156c355055a158c2d785270db113ee26a84cb08de11e4173862509da179448f80dd123513561b4804d099720dc091c123137910fe06583f3871a28d2091c0b109aa19e2006c00d0c8628541f9800d110210fc240847d024624ac10088d68247282402f854b101616bc2d980d909c2132c4e382b101e61a2433a8123050e235a265c62f009a121c2c3443f801a0fcc440846d08fa282420b8483087e1c3a23ec8810da2266c40583b10cf210fe678862914050fce320800d142d0fc61ca843e801b0034321889b01fa28ba124c4170195057e70982b0822b045411e804d01e6279a006c00d018f11b41f987c5110e0e3406385eb1116032c022847d10d22154046854b03a6057c26540c7859e016c23080c710a908ae29380ba801b190431780fd1466205c27e8a1f01b213ec167805f0a9616bc2d983f109c212ec2f088e30b0e013411589d1001a090c124828702de315227ec05b09f724c410088e289f31144224863d0676203a27bca1906d2271a27aca35110e35ac1b489d089e7105c49a44f192a20ec43f544ef90c60ec43df41698a8e05a2276c2cd051e0f72273c41b10f113963f2807f120d137e28485b089671f9c03f890a884f105c4bd893507fb080c51f433f871a12ca11ac2c104690b6e16d833e871f0b5421340e78822039a19fc0f7067d08561ef82d309ae0ddc21683fd0a860e3c175821489bb035c36244d785a6) (ReplayFast.packedGroup 6 0x97e3208129091620d212ac411089a095441b843f1379095632082e1106a1ad44dd40fd866a0bda06dc5c70add031e1b8800d01fa0164230800d083e175c063889f0a960164230805f001a1a5422680f501b6041c63d826506ea33c4387848306c216cc60884bb013e0c4206dc0f500b2118416a838f05c60134179828104aa20843f787f905ba036c09f425581ea095414882dd0de225f212ac0f50d6a097a063c0c700be170402c84610a9604a4343868d0eae16bc2b1840104f2013412a427982521a1c37a844d04f2207c2b787f684f304a434382e1089a1ad411f89a481fb016423085d70d2a113413280fd105222544c182dd04f208f406580f3135e01344ef40fd9126260407e8a2686e300341b843759ad6197c01c437186e220d41fb837105ee03d42088695089a0dd41c684a886eb08f406582e105b20fec4f5437187ee0cd432084a9082211341c68427106d0d8e1ef83d30a86343a1a1c6d1109d0c563e1822b1111085e1c6831482cf0b2c0838011042e0a340b342d7871a139a124c2d704910cfe30a82ed048206a416880510d4202dc145814b0606075a19bc22b10dd0c561cb8a2484e7017c02c83df06ee10ac2ba863a83b306a416682e70c2a15e40ec825b1a0e09cc07d4313859a06a40fb82b702f20a2a17fc7c5016221a217cc5c10a190a6e4a780d70fcd0a1e1f3882484f30e345144255890a092e3ff823f13a909261438414847f1bd4208844d04570e8c18a4213882214b20e5c9591ad621720c6c89f001621d42f48c80808b11ac217400d831a0114440804509f2003409a84f705b2286417c8a16831b0034022864314290036022818d001a10dc50c418d88da06340068045039611fc24086411102202c50b89c7059e09946b580f31a5224ac3438281058619ec37881550da228220e5c00d009a11b4307818d05ca011423f86411016285c44081551336280c09582c101ae184c167826505c219e433e83911a5224ac46b8cf10ea61adc4f682810496054c2238237046202ec1be83750b82083c31986c707d206542f283a10b7d06360068437008a286400c846d0c82285c440826505c224ac0c689c71ad603cc343823d0cf6129c3688154831b0994167804d1336235c0fa815b82a600020aac80b0162266a08ac94b0c86251a02bc23f00ad04464a58641129103c6368814902f60a3a05dc57709bd02ae1c683d480ab02dc05c801280a7001c02a4047908e054c42a4045801a0114023840700a6227c23c83c50bd6226c3e28681110e33bc07780cb10aa04c443440538c5e1322023c437018e227a022c2ff089a00340228047056a20dc23c8369102e0e3415a8837106a1ffc1e282d909a9011e21b8835106e0b3c694826508de0b9422687e1008e1ffc1588cf10e1e014c368881f082e205c037c38d0905014e17087ff01e60ac434486bf0d161964346860f050211bc09687f7057e03741088631053609740d3816d102e07dc053833e808f09943f082cf009a07d43e887f702a6205c1c68000808b0bfc006804500a601bc02380aa803b0b0c00e40af8e1e33c46b589e4815711bc00682e5089a03c405783f3015611e41e2863b0c4a15ec1758cef02b6149c088848309e602ec20241118e1e1c44678867b1ad601fc48f40f186d229844a582071201011e023800c81db03cc16c8226808f01bc237844d008e02bc27a80ab1ad604c43688cf114c210643878397090502be23783b10cf233c46b589e913ca11e41e2839704922752055c44d137a26e44c88479078a0e5c07982d906862692023c1a905ca0b3c179828106d2013400480b9017e011c0e7818d02a2083c25f406f85ca0b3c1798281089a190c05589e5009a01bc47c89b904d6251c16080d70cfe19f404881530d4a1adc13c40ab856203cc34386890cf619d405889b90da228fc20b866680df013400489b9014e134c1d8405388de0b94029805708f223341b486250af61794175806f0156038c03f867919e235ac4f340ab859606a40b084c303a10116237844d086e011405582cf04ca34a41408061859e0fcc4a583f1009a0b0c048867f0cfa26f448086a50d6e035c0a98061097d02ae21b8a62808b11bc08a82cf04ca02ac05786d1008a0e34498807f0cf233c405acd6b13a10116170846f089a02d403f80450cf20cdc4ea40b589e6072a057c46f089a09ac33c8cf11ad6247c057838d13a102be2378cf11ad601144ea84611a1e08ac4e840ab84ca0b3c694828108de1134026826b0cf219fc33e867b19e21a9435b8711091203c407683630906105c08880ab0586024418980bb0a4e0ef43aa85c108c2239c1b889a4815733c422380a7059e099402681f51a52184c170860f025a0f5c3bb88ad1236092c16082b7000224c40d3815506aa02ac12a86c7016a084c0574363889a09ac33e86b70cfe1a941c6893101220c4e16189a108fa238a135c0b100fe246a132c2cf1a520b940d4805f0a96115c247411585c210dc237844d14660d541c681150816128c0ff8265129201fc05d86790a4e33c437485b30b5e35ac244850b0ac602f44f380eb070617d41894265874e0e34166803f04ca279c1b182b084cb06a416682e506ba02fc020817904da0994135828b1b66100a0acc241074a149c2a8800302b205cc0a580b9064d13d64f4813113211396058807f1091)) (q (ReplayFast.packedGroup 6 0xa4433d818d0fc2081c3e8418d889a01fc13583c9031901860068099023601841c6846f05ae06cc0268464836706cc057c2810219018607a841108de04b42268483047a1c3c0578291052e07bc3ef881706aa1b1c1d1881d021a01343e7846105021fd40a9806083df113424187110cf607bc1e4807f031b1b4449a411b801a026408d893b104a03bc513411b88de113441189390c8e01fc33d8711042e120a04cc44d0236224c234841101560e5c24187110dea026436887c50456222a04cc411089a11a404c40ab81561f0c2088469089a120c065871110ce1bd4368831482370434140844d08de046c20880f5031a0e5c241823d0e1e1c4414882dd05b233c433d80b3014e083410986d1044f1ffc37889d484271ffc0658990841b0a34004824a831b1134086811b031a0e3407a841108de0a0416782e705ae06cc3688399051a107c1908107077e2c9463c868909a219d46328213033a036447241b3871a06cc33e86750426035c4cf418d81ea10442378483047a1c3c38882dd05b233c433d80b3014e2794146800909e1046e226811b072e11bc412818d13b6007c16c80f30d0e08f433d85d70da20f9a0c6c825021a0a344d680cb0bae11842868755031a174c2e683ab0206047208dc6471046113410b846f0906032c38789ab19e201346b589da8037009c025801b001a046c02841ef889a120c388867b019601fc48c411b81c6101c67780f5082211a42268483047a1c4416c867b00fe1ffc026811b0397191441a41b3872e0e3422682d70162267a00dc00d00a20b9c30a8cef0035046e33d8833016226e200dc40701ea1044234844d047a120c14882dd05b21c3c38884a119e219ec01f80b3014e0c4c00d82710ffd01461848a4c80970034013805700a21a5402583cd03660e5c53084c9072e046a0d9c44d0366120c388867b106e01fc08a41b3889a132407a82e10479012e01384c9001a009c02b80510096003402b8397079a046c530415b81ae07ba08dc1290d0e0b842268833047e1ad451f86d11371014620883cc80971a541e684c9089a03d4241823d0e1e0b7417082d919e202cc05389e90012131a023c2cd07b9009e02380510096003408382e705960f74140815b02360f7c368841f041a1044234844d061a009c1aa838d09061c3c388871319e21bd433a81b3039603dc5918b2718de0494335818f074621020e5c3370f7906ce06486290426255c06c87e4804f1044013886d10b620fc07b804982de31ba013c41108d2113407a8c6f03960e540d982d91ad604fc34486750cae0494013818f0092095c46d41b392aa1fec4e482dd044d046e0ad800d02360b2c1ee82e7020e0c340d9888710c2211c43a838d02de03dc63641b38822113407a81b3071a08f416e82d912b906ce07a841108d20a04165844d102e072c4e882d91ad604fc343868901a219ec3a686bf12e201fc2268a33058e00b44718931011a0d840b78249081e31c4311820f038e06ca0e5c483047a1c3c16e8cf10871056e16583dd05ce00340e583df0da2175c20f815b041b27bc2bc802308560bd426b415b85020c340ad887111062174421838d02de33320adc3bb089a08341c6809702b5083640889cb01da286a0e5c00d0776289c44981cb0237076408d41cb871a11340ad86870dc20ab44c0415b8c52072a025c051008e012c085c28f0219012e006804b04aa042c08dc579004610740b5811a82171044234844d04660e3440b88871342035c04986db12a9012e12a804a80a3011c006804d00a20b3c086828101520994234841101d207d4085838d02b612cc42d829b0cfa19d4109415b82b620fc100884c82b703d416e8039027e1a1c33d815b0fb208043e5415b81ae01fc48a410b882211a40868281089a120c387871119e219ec085835502b6083427287b8841b1044226846909061c4433d870f19e204b407a803901660a4414b86c7074609e43f1807f041909e606587d50fd21f240a9846100c30be4030415b8c5213943dd87b502b61eda085c7110cf61c3c67884b30a3613ba074c3df00b2152c02f810b07ea03a2132c18d01530b3c4f7842b06c501462268255009602a41c68817110e268405880d7012619e433e8cf10cea02cc10980a705020f744b882a100a102a620884690466120c2bc870f0e2233c433d82ff0166029c037c0510e2e02a2025c44d0776289c143867b0e2201bc34d8a4d0096209212ac44d059a07641ee8281031a1044119838d102e221c07a89a101ae024c18f89728467104423484830e1e1c44678867b04660bfc314824b92a602c43f64233882211a440b84ef019600e416e894e831b224c1438e130309031e07b85e906150186241823d0e220a541194047801a031c12a8279008e1a5412a8837089a0b3c44f83f300c20b8c68a4047801a104434a8255008e1b44026841f02ce002c301818d190204a42f4824b0d0d011e208844d05ee120c1c68817059e113413586790cfe19f467886bb0d4a1adc094885510d20b0c04880d705b621d417182f3008e0a0413242f78e1e1c44678867b02520bfa13cca4f089a24ec449882500fe024433c867f0cfa33c435286b70562276c47682e305860b3c02682f3135a0a040a980d704cb152411b82990b82070c29383bc84bf20d4320883684ab044407e869507ee095412f804d0995) (ReplayFast.packedGroup 6 0xb2c02781cb026e073620b84190c8628fa0e5c117026f1b4402b41178596015c0138463026e117c2e083fd020303640a3867d0dee045a027c00d05ce11e413a83690e6a189402785f706ae147405a86870cf604040dac1cb1065040622881010936351404680a30d2e038a05ac46f0c5202d2080c14703be038c0468100833700340cd86b107ee06b600684790c7613342a284bd0b65066e203800d08c60cec2644069889601a20cbc2d10a9a04c20c9c44f08a21f1a0a2c44f0659039e073895281670e8c07a8417089611bc0968393090608f43878711052e33c437d866b028a02ca0c8c6b10055039e073804d00561ac4430846f0fda11444c5897112ba03cc16c86c501b225ec17d84c512c60e4411e40e78942131c36887ed005611440148463067614342e0819112f626040738970832325e4487897f0636051a0c6c6451375060e4de8643137105fe4de86411375047e08f83d906d9057e1bc83ea81cf0e4c073415985f618420aac411118e1f4447380f702970b1c378414586fe095a09bc2d30052098c08a40e781b2039a098c6ed0b4616cc0d684e10b0d04be0f8819a806315e4018411b8702032208cc2dd0ca503a639681930b55034e14a85488193351418283b6815f01e403b801280130324014800880f7034c523405b813e0512004c00901920b54309805b03520fbc172815880b7002402d807b0da2278444c833901e635ac34386890cf61afc4c288f3105a28f42dd824880f70324368839905aa0434173813104e60164186832109a2107c078804311e5017e154817e80b701340044059886610ec0aa825a801326cc00481b500b20b9406481a9105a27841088a0f1132116c1f285b480130164064800901720a2c03d81a905aa052c0f881ce80b3016c05789b3019213b40da8985105a0b7c0648a5b0c1e0164224854b05aa017c108811880bf1124439812f0161016e06482d501d202bc2a5805b00be127c2438587030503a606480e9015d046606b82c10256152409b81510cf212940e840f1845e0f2a057c899015e283a064c18d01e20b4c13180c91281031e23880c681db0ce46b540c981e21b4402680c9113204644f040c981e2063406480ed14b50326078804d0da2226441681971c26032208cc119105903c607889408233057c0cb410b9c261222078c11b031a1ac416780f10322118422f85c1021604643f98865133212344db4119823220b411a86b30d7233c432d82b100fe21fa08cc8310232342411a41918d62042c52d882d032e19e467882b11131046e07889e0823320c403f8a1281e3063416781f5023625044d982cf05c60bcc14086b1057e23cc0a9819108c21d5422f84c10a6e17042e6814901e202f40fd80c1023202ec0e680d7046e1ae432d807f141d073640488130716200a0c8c8f302a60afc16782e305e60a043588533105a065c33f867d0d4a1adc1188237053217041de852703860244507411b831a1ac40c88917121a214c49387dd08b6046c0584191832208044c241918d6222dc42281910cf233c431488de831b063452941b5850a27820d9c96d02de237a0d8c98713c605bc47b4197828e01fc503419191a601fc3e6418d9282081c47940a5814a0ea429e854f0b9a040c19940d3882627e2052c0d3075202942e9857d066506260c4853d0a9e0ebc17585cf07c1062623183f901a610c42ea857d036105862398316819327840648a4682b7153c218415584d2189209acd9304fd02be0578a52825f0acc4e64129854e048e157821b064d046e33c8cf10a0903b61988214805f0b540d481d119fa0bb430a824102c200bc2be857b039a10cc1d940af945606d44c240ab853207a2036c06d064502a621b81d880f706a4174821c80db13ac03681fb01720c92037c411008b03d4055402b801a006c022880b08a2282c208888101ea00ac4e382d9024500ae006801b1416006401588810822202c228806f009a266a037c0f5015e02aa022c01b1016003400c802b00f60434140801b008a0b9c054810702361b440cb8273094e01bc076407b87be0b3c4f78579004610ac17a807a80df01bc1868c6f11ae063c0c8818917de31e40c38c6481db21f44e280ed1409046e0858018815311440868281009a03a4054811b082204a407a80ab129a244c10088be8253212c42c82011079046e43e89671402265c2aa862881330a24055402b8056003400d8019141618f4405804d020e271c5018a1705960f74140804d00de1044163888111ae1bc416c80c9141208f4343868b0d120e4433d86a70cea1afc4f68139024a023403880c5014e02644b480b701720c0204cc88105b20b9c124812f02de0a642f282b903d100ae006801b1416026401540ef850a02aa04cc63d1016220416c80988057003400d80190056282a055c15b016100ae44089c7101618f44cd8a1702aa024c09a867912d233c4015804a80df03dc07a886a80c312542ba8332809715e403740198096006c00c80611016220405586d114321044094868714121bd411540ab94320b8404cc6b5133501862558a188097003400d8a0a804f0ad441b401b8096009c00d800d0132018405587c5072e113407784690822120c388867b0dea139403f822b068503be42880ef110502ae055889080c3003404c844d08de046c20880f500c20e5c241823d0e22)))) (q (q (ReplayFast.packedGroup 6 0x227443c807105f6222a00ec91b003a051c17d89a4818f10440c987c5018e21d2067c3810b5d031e07b80ee8183029c025402f8c2a0bb40278241005e015429385510252000c67940bb85d22492051c6451ac1023e2a283ec8107175c0784077825e0222038c45501b501962d4806480db17bc164404f813e013a02cc2a300b1019e237816080c31274030401b844a006a021c2d9132100de2068a3e803b26841c889948017113c2288834800b0014112801b001600aa009c61505da090416880a30026103c07d401385a206a4051809d009e0754221811b0025002e16881a905ca0fbc051840f092500160158005044a006c00582ab003a00dc21b8158806f0aac17d84a2803b07fc21b85d6801f0d3c062400b801e002c00282ab044a006c026801d008603d40338037032d019e00e82cb1a520a04026801f0d1219d40928037055600ec30180730c3e01a4019404381fa00de01181bd02d6138c17d8510803b0b2c6948281009a0aac21b82fb0076065c01980f3003e01cc1a8400f80160014155801d07ae107c00580f5000a0aac112801b059634a40268281020e003c0de8579004631dc18c8c7d0bca31fc0218621044e03d423782d9003e019c3448037143d010e07a80430ffe275c0808920808703d423782d9003e019c3448a21006f195c0af401d88de0014112801b05960b94694804d0502003c21b8825003a28e41c489da803b277416c8136801f097c08881cf003a065a005c0050556089400d82cb1a52013414083f7086e008c0b58893037a138c28882fb001e222c3e2800b0295003e44688570f8e21dc161808e800b00ac112801b000a003c20b841b09360bec257400f8da2175c0c481cc800b089400d8005001e101c16582e505e6013410f828102b603cc00f86890cea049403984ae801f0b4c00286d10c5600dc112801b05a618ac23180050da2109422f83e30a260b9417982430c26149c001823b05760a04007816702ae07ac036864f0086169c04188ce8087181c4e18c76801f144c169862b08c6117c2e786d1084a031c112801b0312132408a802708de114416180cf02aa120c021800f00e634840f584b5043227c2002c2fb000a089400d840709360b2c17283e3027d00160918079044a006c04e807704c2030c04480af018201c4169846308be0b9417983e3050209140ae841f02ce001405d84c9079a045407a81b918210576112801b03121d6426480eb024a19cc678801f091227a2091c22500360b2c17283e30246101c24d813f827e0b640adc9e50c8a279a091c22500360b9416582f305020f8c309862b08c6117c293823b0486000c15d8123083e059c05d815d022a009c06282c303d6193c0aa4123844a006c17282cb0c560bcc231845f0476091414083e30312132408a802708de114416180cf0906169c0ab80bf02461d6407586f1147d055e1b780c482ab132447386f101e6231a067c70f0e2233c433d801f028e275205dc2e505960bcc231845f060e031c2e7823b048a10d408180cf0176076c091c09d015e031405c82fd002502760d780b706b20274045411b8172048a05dc0b90175045e23483ba82030b0c37840c7892a125c0ad40bb87a207ec0be8228816b10b421e40838722238201bc037061d01a605d838107da0f0a027c1a905a20c0a00dc04d009e039c00d80f508220f5c0838083005602d4301819700d2097c22883d705f6108c0198c81012e17a451a406985ba00e434486570d0e03d4096841108d20f5c20f81cf164e112c1d18257018e01a43358373146902d601583d7020e006c07a841105960b9c05a830d02aa040408b8b2518de078c0f08c7d185a15d404380bf02e6046a0aac2e7061a0f5c08382dd00721a2433a80f50822107c63783dd050204940c78155039502d61eb810700360b7401c86890cea03d420882cb016a0b9c01582cb022e0bcc1408125043e0c340c78c6e822f0bec21140b585ce0b74208813f0935020e02780e70da206440418019009e104408b80e681070f5c368841f020e006c01586130596118c31580290a1a14f4173841101ea2c9416e80390d1219d416583dd050208ec09282bb00e2020c05a401b809a006c1eb810702ae0fdc20382e7061a066c20f8101108e080442a419b8822002c43a8049108d055e00d86d10d62055c264401b803622020abc2e7059601641eb841f0c2a041c2088463005218ac286853d07ba08ec18682bb02ae002c61681e118dd04062a680a30dda0bec2d981690aea144205ac1570189013e02780b50202064407380fd03220eec44982dd0056209403e82cb05ce028c2a686ed02d209642d985750c4a34c438d82fb018a029c0a086870cf604dc16383c9147104de1e58a3b026e2772080c04f01ce24ec10088ec816b013c05a819b0202066c3228a4c833700a401540b5816a0d7c00d40b581ce013c05a81010c8a080c49e41018612292a05aca0b0da2118c28685c1016a24ec1e58203020228da05ac82304061f6a027c19b01ce013c02681ad0169065e4f4864113cd02d600686b1032e02d412f845105f600cc2518097095102d600686b10169025e23786290722025a05ac25f022202d4343867b028e073e52086411485072e46488e9026e1f4a09fc46f027e1914419838713c904fe41a89e7026f036423780f31a2a04fa027c0e7001a) (q (ReplayFast.packedGroup 6 0xbcc14f827d04f60b3c044869101ba0da4682800d0512065c07187e101c2048c22e80d7008a31641ed8c56832f07040cb40dd9a4603740cb80ef137218fc07341978512065c0a98133189616740d040dd81c6037431f80328343035c037419d833a06640d08cbe833b33540ce8c9883470ba4332409583da02520cdc289032f030c00f413585d204d207bc42500da334a04dc0d901ed022e0d5809b01160d6c229419581b6054c006419383260a1409f419385020f74165800c831f12f426185b2813f0b4415d81d706a6027c0c7419180c2081400d418f853e0ca20c6c62900ad0006000853280f7000403d4189800206ca0c2c001036100260008008830700041da417f800212c20bec0010b2905ce000822282d700042cd4167800211120b0c0010415057e000839a82bb00044ec415b8002217a0acc00114a9055e0008a5882ab00045084151800220ba0a5c001141d0526000895a828f00043fe41458002263a09fc00113c104de00089e2825f00044e94127800225da092c0011479048e0008936823f0004523411b8002291208bc0010f810456000887282230004432410d8002225a080c001122d03f6000899881ef00044d140f1800226a2077c0011369039e00089b681c700044a140e18002214a06ec001127d036e00089408197000442240c7800223d2060c001106102f60008808816700043f940a5800220b204cc00111ed025e00087cc811f000447940858002204a039c001139901c6000896c80df000441540618002294a02cc0011339015e0008a2a80a7000452b40518002284a021c00114b900ee0008a5a806f00044c3403380022512015c0011325002e29385470006002a014c1a90ab633f2013c0bd045207f2011c29d09b5007e07081bb037e305200dc001130900660008898801b00044d9400b83520ba41dc80bd03520ba41dc851502f6014c1ce81d0800b06a41668d0b081e1102000c00b000a00340008071030600ac13a8479135900360008005003605fc358800d0031006e00280011182000400d8047000a006421b83690149006e000800500320da41474019801626b2000c0010036007c1a0801900520a24013811500a211440428060803f006c011810c803700040118057043e00dc03782e708f2056c3128211050617dc2f8800d036a11442a4808502a2038c21483c68003064401182250016006c07e803b04be003414483b101ae04bc03b867d022219d40a980011896120407282fb024e01cc019401b8016010c0478043108e11bc471800b012e006c1d884370cf233c4314801f12b9010e0118047001602641b48059104a051408b804302a60da45268385051219e42a48cf1052a061406081408133008c0238225012e026421b80a58e6a102426684bd023d0266228800b008602144ed409785ce002c40b87ff104a1f14235833d01b9008e112800b0502008c14780510682023e1b488ec80a301bc1678051003200a42318027022a117c16083b101ae054c2e081c480a301bc1b4805100560ec406b802908c619f4021850d0d6e170400e406f80ae0da401b406193d2190c4f240518016209201bc00b00a1008e14082250046003414786b1025e01dc1b4825f022200ec1fb845102a60ec406b854908de000433c867d052a120467886750282049c039803305f6023c07284a90346314c628837b06923132011c00b004603f435880188047089430a82e7006e008c2bc825b051e01842f9826705e206542d784b90b6100de0058825006e0164037831d0c5101be0058a2680b3002c4494043801624ea01bc00b1301007615f8153051208da00dc8ef10860d9c462400b8016006c00e802700ae0b9422882cf05e60a0400284c900de060a00ec01b0016007401b8059000a1fdc43489a108a2104401580b301ea0e4c4d2823d014a010a02cc00500e100de00e800b000a26e200ec01b05da0f5c1128037003a01642088096803b00dc228801d07ae175c04b810d01960a040224037803a006c0058469036a1f1440b82cf005602cc315853d103e0524052857d0ffe0f3c08e401d80360894176800b07ae007401b8647012e01661678059021a118422f8d0f09821734081811d084207e415781a5051d025e228800b080e03d404c821e806f00742288225001600dc0728097021a0a04022889a812f0f5c20f8037044a158424d80d718b6171c52f401d801620ca00dc01b0016036c00e80c701cd007600580db003a114407780cb0822024c07a8096819711a420880cb0726221a077c00b01b60f5c00e84510c8e226c04980f5013222e206dc01b001606d4250807108a2024c20340c7805600a44dc8203123501c60c689b8803b1fb401580291066080c3f0400b8322002c00e82cd0352168c015401d8016104400e825f08a200140bf83f701ea026401d401d8056104401185790bca16c42d7800509c60e042f980710fee21a407a8451000a264400f82d90d0e007411e4071882211a406380f501ba1ffc2288099118d002e00d800b025e00aa005c01b082200ac00587f701ce21a422882dd01ea08f401c8687003b19ec00e400b81b603d401586b10822002c03887ed012f026445d407180561ac4005841105ba024c01c88350d0e1bd440b8071012e207c17d880481b700ac358841103261f14058867d0dee11a406588870722) (ReplayFast.packedGroup 6 0x37c16586cd0a22094c17d855f0016071c0d581c904a202bc06280d1014e0dac33c8cf10d76004409e8017006e009201cc5b1023a138c2d784b90e6a001420e8021000200240c98173020e00e4023849905f601ec2118c7480730014147403782de032a008c01102290096012815a804f35ac08c846703120f043124005809a001400d800d014a007c1c2867900ae33c40134035830e05d42d9403385b20352018c2cd03520fbc172810f1a6d009e3148018800300c4000802902e6041c20f8083032631d2000c281000200cc00f802900fa020c0b980a5004e1bc40924001803e186c0148183083e0002019c0310052041c0b9801f083e020c05482e70326029416386f1024e04bc047830d009100c600f861b0052107c03e81830003020c000402f8036036c100808e805311e431d818f0999008e04681690041004600881488003158400080e518b500561668149022a0b7400f8039028e1a1c22e86b50cf605140168015011a023c02d81d503a605a402f834d020e05cc09f801f0302008c0b7801a804731c430e8c72802b023c01182ef059a005406185b30b5e103c07c84e1049a161a00ac2cd026201340b3802305020b3400a808d03aa069c0148037030a04dc07985af018a158c053813b0d5207a2014c01b005204fc07982b10d161a2435386bf002e18c40f4802b815a015a014c16f027d005602680230502002400a802b0035005600480c1030a04dc19c801480470b3469482f3004602340148018805711dc09f80a502de0052014c0a5003e006c016867919e20632013c2c7058a1f82012c22d00e1004e030800902ae004c0478025001a0064052845d004e00141b4801b0126047a013c019004a015c23a800d014a0d9c09f40258b1200940058190804b081c06d401d81ae0b6407983390d89004e2c480248003000404d80b2802318a4039400b809e1854176824100aa06a40fb802f00260b4419f808b0022068c68b8029011a05b400583ef0502015c00c8475027e005616c80f31ad61a1c344867b0d7e00b412e81550526116c09c400b867e0184027861505da090402a81a9005e004c168808b0022068c68b8029011a021405e8151012e051c08b84590a560b6400a805d01f61b7c107815f01e6002a008c28b013d002e67886bb09b2029c0a184750109001601380050016007c00883e300560074052816b0bca117406d808f007600640ca847705c20e142a486b50cf20a6408f875300ea17d42fe86330296158c067401d835200fc0d1801c80570f8c0064027800a009600f80a300c10016002803f004a023c06d820700c1009600282e505e60af401f80110bf617e42f9800b003e0f8c01885790c76012c13b80cf08ce029c05f808f03ce029406d8025022203c407e80f50122303a012c0d70162054c25b8679052a33c40a08018800b0024008826d000a007c01a80a480170f8c0068289011d001600882e5059a06a40208515017e02dc2748d0b088600140058108803f00240ab4011801200440ab401d85e20b940d48025029a0d72008c3e30056003405180a5070a19e4678801900760b84244844701d6029c00f813500c205ec0088281014a0b1c22e83e3001a035c1c2867d0d6e023c33f86a5006604ac174802501b6065400e85490b82187414c86dd038601d4013808d02961514064402582f60ba40d482cd05160ee4089802480570294008802b006b0da422e828107c600340478019023e065406986b480670294008812507c6186c0c1856101ca0b1c14082e901b22c34587806b05e219f435b800d011e124411b820f1aee0652015c1a9059a0ba40d1828b0772004430a811d056e040c05f8442803f00441f18731017204d2008c01107c6002400f802b01de26e431f811d01cd00ae00f800900220f8c015803f05d200cc0ac817d021a05fc22e83850a9219e4107829519e209f401c80eb023612240ee805280670ba401a803d0c7e341c1038032807b047431f8098806b031c10380e28057007c008806f00560474060402b801218fc0a8401f8012004405d817b02f20ba41f1803f1a0e0bcc074829f057a0a8413e83d101d602fc2d78527003e033c06e85c1005603bc08880b301ce117412384888057002401e802b012e062c060402b81ae00ac0218099070a342400e402b8316031c01580ca803f00f402c801f018e025c06580990057035c19c82e10d89007e1448153182a170c060809100a1004617483e3007e0bcc14f82cf04f609f40f980eb011e01140088579006a00f400f85df0055016608880b301fa039c085807e805701a400681531896035c052401f87c60ba401f82f3059e0a7c13e809504f607cc0478045002200d400f849909860c9a00fc0eb0af200f400f8133018601e40cd802b016603f402c80910716309a00fc0eb0af200f400f828901de14c407e401f81d615e400f803d81c61f840708101006634ac17084dc803f00f400f403582c6178c01a80c480d30a24006401180d2058c0b2801106d2340a034c55d02c206740408132808b0ba41f18095034600fc179829f04f605ec0f980450af2027413e82a5054601a40368ddd018901b605081db01fe033423d826e80d30bec17482f3053e09ec1f18095034600fc0bd804500ee09f416781830ac2037403480f700da10940cc8cba81bb0eb41108104808b))) (q (q (ReplayFast.packedGroup 4 0xb1409f80190c461d2c006ccf101d9001e0448003000a007c06d800b059600242d4800d0476138405282ef01b604fc00c80f31b9a148c007832f000e14c4083814b04b202d41a2834b07fd003e06d820906560aec043800e800f30340dd832e8007007c06d800b0596002430e8003002e001c11c801d05de0aec0438035018900760b881770b65005e2e0800d800a007c162813f0032002c07982cb02ce04b430680a5067235ac362868701a219ec128802d041e06dc325400b800a006409f801f001a00740524009811e005c0028009003e002c165813f003203cc0b385af0a4e16c417780a5058e1174015801b00ca0ce46b586c50d0e034433d874d005a188c04685c10066133c0fc80890c0100ce2938003097204a40fd80c5068e0942015c0050012029400b82ef003e002c165815f027e00640b385af005605bc22e82c701e6149c00180330d0e1a2433d874d0d7e0dac311820104ba03442e080db041e00960e38250802f0014004801f00160b2c0af813f003203cc2d785270b620bcc69482a700360e7c052816f058e11746358ccb03ca00cc620868700c61d3429a824e801704fc00c800d014a048401d4009800216bc29380030b6212e4002801f00120b9c08e863b0e6a02942f2841d029e138c23380210b72064c0b981070072) (ReplayFast.packedGroup 3 0x15d42b88579000a007c00886870cf600b41b5808d01a205a420784cd0042057410d85d1004a0052003c003001215e400580070035002e00180a5001215c400f86bd0d8219ec346802d1ad6023403381690959001e079808f000600140c982e70002029400485750ae215e400f802706ca1a1c2f2867b0c3e008c0164003800a002c00180a5027e006400f80f302ce00242b18057067235ac343868b0d1219ec35386bf005a02342078031003602b4047816f01560922001c08f01b6002c16580031a52080400d40038006001400f80db027e0064052845d001e149c2d98007011a1a5c0068678801f001400f80a508ba)) (q (ReplayFast.packedGroup 1 0x242bc80050d8600040c98007051e006c0478173020e067a003c0290005000600180090af200bc00080070031000600186cd05ce000405282d10012) (ReplayFast.packedGroup 0 0x130002001409f40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25499 : (runProg 6 (evenMask 217) (s25499,get4 s25499 0) p25499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5149 u78 78) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1202 24),(R Z5790 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2237,Z6812,Z2237,Z2237⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R Z5998 u104 104),Z1413,Z1413⟩,⟨(R u64 Z2452 64),Z7381,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3456⟩,⟨⟨Z558,(R (R (R Z5416 u60 60) u84 84) u124 124),Z558,Z558⟩,⟨(R u98 Z1753 98),Z6210,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2651,Z3724⟩,⟨⟨(R Z984 u84 84),(R (R Z5574 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1996,Z6516,Z1996,Z1996⟩,(R Z2836 u103 103),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5177 u78 78),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1299 93),(R Z5821 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6956,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u72 Z286 72),(R Z5313 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1486 93),Z6036,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),Z7532,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5452,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1800,(R Z6264 u104 104),Z1800,Z1800⟩,(R u113 Z2719 113),Z3795⟩,⟨⟨(R u24 Z1007 24),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,(R u64 Z2857 64),Z4671⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5201 u79 79) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1347,(R (R Z5850 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2324 109),Z7096,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1506 29),Z6086,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2553 113),Z7553,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3578⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5500 u60 60) u112 112) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1838,Z6374,Z1838,Z1838⟩,Z2770,Z3856⟩,⟨⟨Z1114,Z5668,Z1114,Z1114⟩,⟨(R Z2161 u34 34),Z6634,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z2946,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5232 u60 60) u79 79) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1384,(R (R Z5870 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2361 109),Z7311,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5393 u84 84) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1569 29),(R Z6138 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),(R Z7810 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨Z927,(R Z5543 u103 103),Z927,Z927⟩,⟨Z1940,Z6428,Z1940,Z1940⟩,Z2786,(R (R (R Z4243 u60 60) u79 79) u124 124)⟩,⟨⟨(R u24 Z1154 24),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2206,Z6682,Z2206,Z2206⟩,(R Z2996 u124 124),(R (R (R Z5099 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5160 u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5799 u60 60) u124 124),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2241,Z6863,Z2241,Z2241⟩,Z3051⟩,⟨⟨(R u65 Z233 65),(R Z5294 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1427 12),Z6006,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2492 49),(R Z7493 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3463⟩,⟨⟨(R Z562 u76 76),Z5422,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6218,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2660,Z3739⟩,⟨⟨(R u24 Z990 24),(R (R Z5581 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2003,(R Z6570 u104 104),Z2003,Z2003⟩,Z2840,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5182 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1321,(R Z5827 u103 103),Z1321,Z1321⟩,⟨(R u45 Z2312 45),Z7029,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z314,(R (R Z5319 u84 84) u103 103),Z314,Z314⟩,⟨(R u93 Z1490 93),Z6050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7537,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3542⟩,⟨⟨Z618,Z5477,Z618,Z618⟩,⟨(R Z1815 u97 97),Z6270,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2742,Z3806⟩,⟨⟨(R u93 Z1070 93),(R Z5638 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2115 109),(R Z6606 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2867,(R (R (R Z4699 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5209 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1353,(R (R Z5857 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2329,Z7202,Z2329,Z2329⟩,(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩,⟨⟨(R u65 Z434 65),(R Z5361 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1526 u32 32),Z6096,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2557 113),Z7582,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5506 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1852,Z6386,Z1852,Z1852⟩,Z2774,Z3868⟩,⟨⟨Z1131,(R Z5680 u103 103),Z1131,Z1131⟩,⟨Z2175,Z6648,Z2175,Z2175⟩,(R Z2968 u60 60),(R (R Z5074 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,⟨(R u45 Z2383 45),Z7316,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5401 u84 84),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1590 93),Z6148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z7846,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3680⟩,⟨⟨(R Z933 u84 84),(R (R Z5556 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u98 Z1956 98),Z6436,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2801,(R (R Z4282 u84 84) u103 103)⟩,⟨⟨Z1174,(R (R Z5706 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2212,Z6696,Z2212,Z2212⟩,Z3018,(R Z5108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5166 u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),(R Z5809 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2249 12),Z6925,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z267,(R Z5299 u79 79),Z267,Z267⟩,⟨(R u29 Z1468 29),Z6014,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2498 49),Z7513,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3488⟩,⟨⟨(R u12 Z569 12),(R (R Z5428 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6228,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R (R Z2678 u84 84) u124 124),Z3759⟩,⟨⟨(R u24 Z996 24),(R (R Z5595 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2035,Z6578,Z2035,Z2035⟩,Z2846,(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5186 u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1328,(R Z5834 u103 103),Z1328,Z1328⟩,⟨(R u109 Z2316 109),Z7084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z322 u8 8),(R Z5330 u84 84),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1494 93),Z6066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),(R Z7542 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3550⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,Z2754,Z3818⟩,⟨⟨(R u93 Z1083 93),(R Z5643 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R Z6614 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z4726 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5216 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5862,Z1358,Z1358⟩,⟨(R u45 Z2333 45),Z7208,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3320⟩,⟨⟨Z459,(R (R (R Z5379 u60 60) u84 84) u124 124),Z459,Z459⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z7625,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩,⟨⟨Z883,Z5517,Z883,Z883⟩,⟨Z1864,Z6408,Z1864,Z1864⟩,Z2778,Z3879⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z2180 98),Z6660,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z2982,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5252 u79 79),Z141,Z141⟩,⟨Z1400,Z5966,Z1400,Z1400⟩,⟨(R u45 Z2394 45),Z7327,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3386⟩,⟨⟨(R u12 Z517 12),(R (R Z5408 u84 84) u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6162,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u113 Z2616 113),Z3706⟩,⟨⟨Z957,(R (R (R Z5563 u60 60) u103 103) u124 124),Z957,Z957⟩,⟨(R Z1974 u104 104),Z6498,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2815,Z4318⟩,⟨⟨Z1192,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1192,Z1192⟩,⟨Z2222,Z6793,Z2222,Z2222⟩,Z3037,(R (R Z5119 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5171 u78 78) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1286 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2257 12),(R Z6951 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z273 u8 8),(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1477 29),Z6022,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z7517,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩,⟨⟨(R u12 Z579 12),Z5439,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1788,Z6252,Z1788,Z1788⟩,(R u49 Z2682 49),Z3765⟩,⟨⟨(R u24 Z1000 24),(R Z5620 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2047,Z6586,Z2047,Z2047⟩,Z2852,(R Z4633 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5194 u79 79) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1335,(R (R Z5840 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u72 Z332 72),(R Z5336 u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1498 93),Z6078,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),Z7548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3569⟩,⟨⟨(R Z695 u16 16),Z5495,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1828,Z6366,Z1828,Z1828⟩,Z2763,Z3830⟩,⟨⟨(R u24 Z1107 24),(R (R Z5647 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2157 u34 34),(R Z6622 u104 104),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u113 Z2921 113),(R (R Z5059 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5226 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1374,(R (R (R Z5866 u60 60) u112 112) u124 124),Z1374,Z1374⟩,⟨(R u45 Z2337 45),Z7246,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3335⟩,⟨⟨(R u12 Z472 12),(R Z5389 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1565 29),Z6120,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),(R Z7769 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3647⟩,⟨⟨Z906,Z5526,Z906,Z906⟩,⟨(R u109 Z1906 109),(R Z6420 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2782,Z3889⟩,⟨⟨(R Z1147 u88 88),(R Z5693 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2191,Z6668,Z2191,Z2191⟩,Z2992,(R (R Z5094 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5274 u60 60) u79 79) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨(R u109 Z2420 109),Z7377,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3451⟩,⟨⟨Z524,(R (R (R Z5412 u60 60) u84 84) u124 124),Z524,Z524⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6198,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2640,Z3715⟩,⟨⟨Z979,Z5568,Z979,Z979⟩,⟨Z1983,Z6508,Z1983,Z1983⟩,Z2822,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5780 u60 60) u112 112) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,Z3043,(R Z5126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5152 u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1205 24),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2238,Z6833,Z2238,Z2238⟩,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5286 u79 79) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1415,(R Z6000 u104 104),Z1415,Z1415⟩,⟨(R Z2457 u16 16),Z7390,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3458⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5417 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u98 Z1754 98),Z6212,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2652 u60 60),Z3733⟩,⟨⟨(R Z985 u84 84),Z5576,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1998,Z6518,Z1998,Z1998⟩,(R Z2837 u103 103),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5179 u78 78),Z35,Z35⟩,⟨Z1304,(R (R Z5823 u103 103) u112 112),Z1304,Z1304⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6957,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3183⟩,⟨⟨(R u72 Z289 72),(R Z5314 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),Z6038,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3514⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5464,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6265,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2720 113),Z3797⟩,⟨⟨(R u24 Z1008 24),(R Z5633 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z2084 45),Z6596,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 (R u24 Z2858 24) 64),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5202 u79 79) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1348,(R (R Z5851 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2325 109),Z7138,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5353 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1508 29),Z6088,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7555,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3586⟩,⟨⟨Z750,(R Z5501 u112 112),Z750,Z750⟩,⟨(R u98 Z1846 98),Z6378,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2771,Z3857⟩,⟨⟨Z1120,(R (R Z5669 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z2162 u34 34),Z6636,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z2952,(R (R Z5069 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5239 u79 79) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1385,(R (R Z5872 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2363 109),(R Z7312 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6140 u104 104),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2603 113),Z7825,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩,⟨⟨(R Z930 u84 84),(R (R Z5548 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1945 u34 34),Z6430,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2787,(R Z4247 u79 79)⟩,⟨⟨(R u24 Z1155 24),(R Z5701 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2209,Z6684,Z2209,Z2209⟩,(R Z2998 u124 124),(R Z5102 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u32 32),(R (R Z5804 u60 60) u124 124),(R (R u24 (R Z1226 u8 8) 24) u32 32),(R (R u24 (R Z1226 u8 8) 24) u32 32)⟩,⟨Z2242,Z6876,Z2242,Z2242⟩,Z3105⟩,⟨⟨Z244,(R (R (R Z5295 u60 60) u79 79) u124 124),Z244,Z244⟩,⟨(R (R Z1435 u32 32) u60 60),Z6008,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u49 Z2493 49),Z7494,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3464⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5423 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6220,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2666,Z3741⟩,⟨⟨Z992,(R (R Z5584 u60 60) u124 124),Z992,Z992⟩,⟨Z2031,(R Z6572 u104 104),Z2031,Z2031⟩,Z2841,(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5183 u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z7054,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z315,(R Z5321 u84 84),Z315,Z315⟩,⟨(R u93 Z1491 93),Z6052,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,(R Z7539 u104 104),Z2522,Z2522⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5478 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6272,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2748,Z3808⟩,⟨⟨(R u93 Z1076 93),Z5639,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),(R Z6608 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2888 u88 88) u128 128),(R (R Z4711 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5213 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1354,Z5858,Z1354,Z1354⟩,⟨(R u45 Z2330 45),Z7204,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R u65 Z440 65),(R (R Z5374 u84 84) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6106,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7584,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5507 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1858 98),Z6390,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2775,Z3873⟩,⟨⟨Z1138,(R Z5681 u103 103),Z1138,Z1138⟩,⟨(R u98 Z2176 98),Z6654,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z2970 u60 60),(R (R (R Z5080 u78 78) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5249 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R u45 Z2384 45),Z7321,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3382⟩,⟨⟨Z512,(R Z5404 u84 84),Z512,Z512⟩,⟨(R u93 Z1592 93),Z6150,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2613 113),Z3684⟩,⟨⟨Z934,(R Z5560 u103 103),Z934,Z934⟩,⟨(R u98 Z1957 98),Z6440,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2803,(R Z4297 u84 84)⟩,⟨⟨Z1186,Z5707,Z1186,Z1186⟩,⟨Z2214,Z6704,Z2214,Z2214⟩,(R Z3020 u60 60),(R Z5111 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1261 29),(R Z5810 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u12 Z2251 12),Z6946,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z268 u8 8),(R (R (R Z5300 u60 60) u79 79) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1469 29),Z6016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),(R Z7514 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨(R u12 Z573 12),Z5434,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1765,Z6238,Z1765,Z1765⟩,(R (R Z2679 u84 84) u124 124),Z3760⟩,⟨⟨Z997,(R Z5612 u112 112),Z997,Z997⟩,⟨Z2038,Z6580,Z2038,Z2038⟩,(R u24 Z2847 24),Z4607⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1329,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1329,Z1329⟩,⟨(R u109 Z2317 109),Z7086,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3237⟩,⟨⟨(R Z323 u8 8),(R (R Z5332 u84 84) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1495 93),Z6068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),(R Z7543 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3563⟩,⟨⟨Z688,(R Z5487 u103 103),Z688,Z688⟩,⟨Z1825,Z6286,Z1825,Z1825⟩,Z2757,Z3821⟩,⟨⟨Z1091,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1091,Z1091⟩,⟨Z2136,(R Z6616 u104 104),Z2136,Z2136⟩,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z4727 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5217 u79 79) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R (R (R Z5863 u60 60) u112 112) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2334 45),Z7209,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩,⟨⟨(R u12 Z460 12),(R (R Z5385 u84 84) u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1533 93),Z6115,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2578 49),Z7715,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3642⟩,⟨⟨Z894,(R (R Z5518 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1869 u104 104),Z6414,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2779,Z3880⟩,⟨⟨(R Z1144 u88 88),(R Z5688 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z2182 98),Z6662,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z2989,(R (R Z5086 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5253 u79 79) u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1401,Z5974,Z1401,Z1401⟩,⟨(R u45 Z2395 45),Z7329,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3432⟩,⟨⟨(R u12 Z518 12),(R (R (R (R Z5409 u60 60) u84 84) u112 112) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6164,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R u113 Z2617 113),Z3707⟩,⟨⟨Z959,(R Z5564 u103 103),Z959,Z959⟩,⟨Z1978,Z6500,Z1978,Z1978⟩,Z2817,Z4354⟩,⟨⟨Z1193,(R (R Z5771 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,Z3038,(R (R Z5122 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5173 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1287 93),(R Z5817 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2260 12),Z6952,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3158⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1483 29),Z6024,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),Z7518,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩,⟨⟨(R u12 Z580 12),(R (R Z5440 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1789,Z6258,Z1789,Z1789⟩,Z2705,Z3767⟩,⟨⟨(R u24 Z1001 24),(R (R Z5622 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2053 u8 8),Z6588,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u24 Z2853 24),(R Z4635 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5198 u79 79) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1337,Z5841,Z1337,Z1337⟩,⟨(R u109 Z2321 109),Z7091,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z5337 u60 60) u84 84) u124 124),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1499 93),Z6080,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),Z7549,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨(R Z745 u16 16),(R (R Z5496 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1835,Z6368,Z1835,Z1835⟩,Z2764,Z3843⟩,⟨⟨(R u24 Z1108 24),(R (R Z5650 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2158 u34 34),(R Z6624 u104 104),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u113 Z2933 113),(R (R Z5060 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5227 u79 79) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1380,(R (R (R Z5867 u60 60) u112 112) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2338 45),Z7275,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3337⟩,⟨⟨(R u12 Z475 12),(R (R Z5390 u84 84) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1566 29),Z6128,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),Z7778,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3649⟩,⟨⟨Z907,(R Z5527 u112 112),Z907,Z907⟩,⟨(R u109 Z1917 109),Z6422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2783,Z3892⟩,⟨⟨Z1148,(R (R Z5695 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2197,Z6676,Z2197,Z2197⟩,(R Z2993 u124 124),(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5277 u79 79) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z7378,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3452⟩,⟨⟨Z528,(R Z5413 u84 84),Z528,Z528⟩,⟨(R u98 Z1749 98),Z6200,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2644,Z3716⟩,⟨⟨Z980,(R (R Z5569 u60 60) u124 124),Z980,Z980⟩,⟨Z1984,Z6510,Z1984,Z1984⟩,Z2828,(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R Z1197 u88 88),(R (R Z5783 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2233,Z6807,Z2233,Z2233⟩,Z3044,(R (R Z5130 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1208 24),Z5796,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2239,Z6834,Z2239,Z2239⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5288 u79 79) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1416 12),Z6002,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2490 49),Z7490,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5418,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u98 Z1755 98),Z6214,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R Z2653 u60 60),Z3735⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5578 u60 60) u112 112) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1999,Z6520,Z1999,Z1999⟩,(R Z2838 u103 103),(R (R Z4411 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R Z5824 u103 103),Z1307,Z1307⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z6987,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z298 u78 78),(R Z5317 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1488 93),Z6046,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),Z7535,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3531⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5467,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6266,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2731,Z3799⟩,⟨⟨Z1013,(R (R Z5635 u60 60) u124 124),Z1013,Z1013⟩,⟨Z2107,(R Z6602 u104 104),Z2107,Z2107⟩,(R u24 Z2859 24),Z4687⟩⟩,⟨⟨⟨Z88,(R (R (R Z5203 u79 79) u84 84) u112 112),Z88,Z88⟩,⟨Z1349,(R Z5853 u112 112),Z1349,Z1349⟩,⟨(R u109 Z2326 109),Z7154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3278 64)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5357 u84 84),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),Z6090,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),Z7559,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5502 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1847 98),Z6382,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2772,Z3861⟩,⟨⟨Z1127,Z5674,Z1127,Z1127⟩,⟨Z2166,Z6638,Z2166,Z2166⟩,Z2964,(R (R (R (R Z5070 u60 60) u78 78) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5242 u79 79) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z5874,Z1388,Z1388⟩,⟨(R (R Z2381 u78 78) u112 112),Z7313,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3359⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5399 u84 84),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6142,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2604 113),Z7835,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩,⟨⟨(R Z931 u84 84),(R Z5551 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1946 u34 34),Z6432,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2795,(R Z4254 u84 84)⟩,⟨⟨(R u24 Z1158 24),(R (R Z5702 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2210,Z6692,Z2210,Z2210⟩,Z2999,(R Z5103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5163 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u32 32),(R Z5807 u112 112),(R (R u24 (R Z1227 u8 8) 24) u32 32),(R (R u24 (R Z1227 u8 8) 24) u32 32)⟩,⟨Z2243,Z6918,Z2243,Z2243⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z247,(R Z5296 u79 79),Z247,Z247⟩,⟨(R u96 Z1440 96),Z6010,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2494 49),Z7495,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3465⟩,⟨⟨(R u12 Z567 12),(R Z5426 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6222,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R Z2675 u124 124),Z3756⟩,⟨⟨(R u24 Z994 24),(R (R Z5585 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2032,Z6574,Z2032,Z2032⟩,(R u24 Z2844 24),(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1326,(R (R Z5831 u103 103) u112 112),Z1326,Z1326⟩,⟨(R u109 Z2314 109),Z7061,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩,⟨⟨Z320,(R (R (R Z5324 u60 60) u84 84) u124 124),Z320,Z320⟩,⟨(R u93 Z1492 93),Z6058,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),(R Z7540 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5482 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,Z2749,Z3809⟩,⟨⟨(R u93 Z1077 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R Z6610 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5214 u79 79) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,(R (R Z5860 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u45 Z2331 45),Z7206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨(R u65 Z447 65),(R Z5376 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6108,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2575,(R Z7605 u104 104),Z2575,Z2575⟩,Z3601⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1859 98),Z6394,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2776,Z3874⟩,⟨⟨Z1140,(R (R Z5682 u103 103) u112 112),Z1140,Z1140⟩,⟨(R u98 Z2177 98),Z6656,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z2978,(R (R (R Z5083 u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5250 u79 79) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1395,Z5962,Z1395,Z1395⟩,⟨(R u45 Z2385 45),(R Z7324 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3384⟩,⟨⟨(R u12 Z513 12),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1594 93),Z6154,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2614 113),Z3689⟩,⟨⟨Z936,(R (R Z5561 u103 103) u112 112),Z936,Z936⟩,⟨(R u98 Z1968 98),Z6442,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2807,(R (R (R Z4302 u60 60) u84 84) u124 124)⟩,⟨⟨Z1187,(R (R Z5758 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2215,Z6751,Z2215,Z2215⟩,(R Z3021 u60 60),(R (R (R Z5112 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5168 u78 78) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1267 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2253,Z6948,Z2253,Z2253⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z269 u8 8),(R Z5302 u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1473 29),Z6018,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z7515,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R u12 Z574 12),(R Z5435 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1786,Z6242,Z1786,Z1786⟩,(R (R Z2680 u84 84) u124 124),Z3761⟩,⟨⟨Z998,(R (R Z5614 u60 60) u124 124),Z998,Z998⟩,⟨Z2041,Z6582,Z2041,Z2041⟩,(R u64 (R u24 Z2849 24) 64),(R (R Z4611 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1330,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2318 109),(R Z7087 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z325 u8 8),(R Z5334 u84 84),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1496 93),(R Z6070 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R Z7544 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3564⟩,⟨⟨(R Z693 u16 16),(R (R Z5491 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1826,Z6350,Z1826,Z1826⟩,Z2760,Z3823⟩,⟨⟨Z1095,(R Z5645 u112 112),Z1095,Z1095⟩,⟨Z2146,(R Z6618 u104 104),Z2146,Z2146⟩,Z2893,(R (R (R Z5057 u78 78) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5219 u60 60) u79 79) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1368,(R Z5864 u112 112),Z1368,Z1368⟩,⟨(R u45 Z2335 45),Z7216,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3327⟩,⟨⟨(R u12 Z462 12),(R Z5386 u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1535 93),Z6116,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z7718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3644⟩,⟨⟨Z897,(R Z5524 u103 103),Z897,Z897⟩,⟨(R u45 Z1873 45),Z6416,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2780,Z3881⟩,⟨⟨(R Z1145 u88 88),(R (R Z5690 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,Z6664,Z2185,Z2185⟩,Z2990,(R Z5088 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5255 u60 60) u79 79) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨(R u45 Z2397 45),Z7346,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3434⟩,⟨⟨(R u12 Z519 12),(R (R Z5410 u84 84) u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2626,Z3708⟩,⟨⟨Z960,(R Z5565 u103 103),Z960,Z960⟩,⟨Z1981,(R Z6502 u104 104),Z1981,Z1981⟩,Z2818,Z4355⟩,⟨⟨Z1194,Z5775,Z1194,Z1194⟩,⟨Z2224,(R Z6798 u104 104),Z2224,Z2224⟩,Z3041,(R Z5123 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5174 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1292 93),(R Z5819 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2270,Z6953,Z2270,Z2270⟩,(R u64 Z3169 64)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1484 93),Z6030,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z7520,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨(R u12 Z581 12),Z5442,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1791,Z6260,Z1791,Z1791⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨(R u24 Z1002 24),(R (R Z5627 u103 103) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2055 u8 8),Z6590,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u64 (R u24 Z2855 24) 64),(R (R (R Z4639 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5199 u79 79) u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1344,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1344,Z1344⟩,⟨(R u109 Z2322 109),Z7092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩,⟨⟨(R u72 Z380 72),(R Z5339 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7550,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3574⟩,⟨⟨(R Z746 u16 16),Z5497,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1836,(R Z6370 u104 104),Z1836,Z1836⟩,Z2768,Z3854⟩,⟨⟨(R u24 Z1109 24),(R (R Z5651 u60 60) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2159,Z6630,Z2159,Z2159⟩,(R u113 Z2934 113),(R (R Z5061 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5229 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1381,(R Z5868 u112 112),Z1381,Z1381⟩,⟨(R u45 Z2339 45),Z7285,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨Z478,(R (R Z5391 u84 84) u103 103),Z478,Z478⟩,⟨(R u29 Z1567 29),Z6134,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z7789,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3651⟩,⟨⟨Z908,(R (R Z5529 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1920 u97 97) u103 103),Z6424,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2784,(R Z4130 u78 78)⟩,⟨⟨(R u24 Z1149 24),Z5696,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,(R Z2994 u124 124),(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5279 u79 79),Z194,Z194⟩,⟨Z1409,Z5994,Z1409,Z1409⟩,⟨(R u64 Z2441 64),Z7379,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3454⟩,⟨⟨Z531,(R Z5414 u84 84),Z531,Z531⟩,⟨(R u98 Z1751 98),(R Z6202 u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R Z2649 u60 60),Z3718⟩,⟨⟨Z981,Z5571,Z981,Z981⟩,⟨Z1987,Z6512,Z1987,Z1987⟩,Z2831,Z4367⟩,⟨⟨(R Z1198 u88 88),(R (R Z5786 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,(R Z6810 u104 104),Z2235,Z2235⟩,Z3045,(R (R Z5133 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5158 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1214 24),(R Z5797 u112 112),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2240,(R Z6856 u104 104),Z2240,Z2240⟩,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1421 12),Z6004,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2491 49),Z7492,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3462⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5419,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u98 Z1756 98),Z6216,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R Z2654 u60 60),Z3738⟩,⟨⟨Z988,(R Z5580 u112 112),Z988,Z988⟩,⟨Z2001,Z6526,Z2001,Z2001⟩,(R Z2839 u103 103),Z4415⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5181 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1316,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1316,Z1316⟩,⟨(R u45 Z2298 45),(R Z7011 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z300,(R Z5318 u84 84),Z300,Z300⟩,⟨(R u93 Z1489 93),Z6048,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),Z7536,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3540⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5476 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6267,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2734,Z3800⟩,⟨⟨Z1042,Z5637,Z1042,Z1042⟩,⟨(R u109 Z2110 109),(R Z6604 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 (R u24 Z2860 24) 64),(R (R (R Z4698 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1350,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1350,Z1350⟩,⟨(R u109 Z2328 109),Z7165,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1510 29),Z6094,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7562,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5503 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1848 98),Z6384,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2773,Z3866⟩,⟨⟨Z1128,(R (R Z5677 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u98 Z2173 98),Z6640,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z2965,(R (R Z5071 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5243 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,Z5875,Z1390,Z1390⟩,⟨Z2382,Z7314,Z2382,Z2382⟩,Z3373⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5400 u60 60) u84 84) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6146,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2605 113),Z7844,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3679⟩,⟨⟨(R Z932 u84 84),Z5553,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1948,Z6434,Z1948,Z1948⟩,Z2797,(R Z4258 u84 84)⟩,⟨⟨Z1167,(R (R Z5705 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2211,Z6694,Z2211,Z2211⟩,Z3015,(R (R Z5107 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5164 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R (R (R Z5808 u60 60) u112 112) u124 124),Z1254,Z1254⟩,⟨(R u12 Z2246 12),Z6921,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z256,(R (R Z5298 u79 79) u112 112),Z256,Z256⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6012,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2497 49),Z7496,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3467⟩,⟨⟨(R u12 Z568 12),Z5427,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6224,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R (R Z2676 u84 84) u124 124),Z3758⟩,⟨⟨(R u24 Z995 24),(R Z5593 u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2033,Z6576,Z2033,Z2033⟩,(R u64 Z2845 64),Z4507⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5185 u78 78) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z7082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨(R Z321 u8 8),(R Z5328 u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1493 93),Z6060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R Z7541 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5483 u103 103) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1823,Z6278,Z1823,Z1823⟩,Z2750,Z3813⟩,⟨⟨(R u93 Z1082 93),Z5642,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R Z6612 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z4723 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5215 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1356,(R (R Z5861 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u45 Z2332 45),(R Z7207 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3319⟩,⟨⟨Z455,(R Z5378 u84 84),Z455,Z455⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6113,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2576 49),Z7612,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1860 98),Z6406,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2777,Z3875⟩,⟨⟨(R Z1142 u88 88),(R Z5683 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2178,Z6658,Z2178,Z2178⟩,Z2979,(R (R Z5084 u78 78) u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5251 u79 79),Z139,Z139⟩,⟨Z1396,Z5964,Z1396,Z1396⟩,⟨(R u45 Z2386 45),Z7325,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3385⟩,⟨⟨(R u12 Z516 12),(R Z5406 u84 84),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6156,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u113 Z2615 113),Z3691⟩,⟨⟨Z941,(R Z5562 u103 103),Z941,Z941⟩,⟨(R u98 Z1969 98),Z6444,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2810,Z4314⟩,⟨⟨Z1190,(R Z5762 u103 103),Z1190,Z1190⟩,⟨Z2219,Z6772,Z2219,Z2219⟩,(R Z3023 u60 60),(R Z5114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1281 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2255 12),Z6950,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z270 u8 8),(R (R Z5303 u79 79) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1476 29),Z6020,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),Z7516,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩,⟨⟨(R u12 Z575 12),(R Z5438 u112 112),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1787,Z6244,Z1787,Z1787⟩,Z2681,Z3763⟩,⟨⟨Z999,Z5619,Z999,Z999⟩,⟨Z2044,Z6584,Z2044,Z2044⟩,(R u24 Z2850 24),Z4619⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1333,Z5839,Z1333,Z1333⟩,⟨(R u109 Z2319 109),Z7088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u72 Z329 72),(R (R Z5335 u84 84) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1497 93),Z6074,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),Z7546,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩,⟨⟨(R Z694 u16 16),(R Z5494 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,Z2762,Z3824⟩,⟨⟨(R u24 Z1098 24),(R Z5646 u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2152,(R Z6620 u104 104),Z2152,Z2152⟩,(R u49 Z2895 49),(R (R Z5058 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5220 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1369,(R Z5865 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2336 45),Z7239,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3333⟩,⟨⟨(R u12 Z471 12),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1564 29),Z6118,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),Z7725,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3645⟩,⟨⟨Z904,Z5525,Z904,Z904⟩,⟨(R u109 Z1905 109),(R Z6418 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2781,Z3885⟩,⟨⟨Z1146,Z5691,Z1146,Z1146⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,Z2991,(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5256 u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨(R u45 Z2398 45),(R Z7370 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3437⟩,⟨⟨(R u12 Z522 12),(R (R Z5411 u84 84) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6184,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2628,Z3710⟩,⟨⟨Z962,(R Z5567 u112 112),Z962,Z962⟩,⟨Z1982,(R Z6504 u104 104),Z1982,Z1982⟩,Z2820,(R (R Z4357 u60 60) u124 124)⟩,⟨⟨(R Z1195 u88 88),(R (R Z5776 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,Z6799,Z2225,Z2225⟩,Z3042,(R (R (R Z5124 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6955,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,(R u64 Z3170 64)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1485 93),Z6034,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z7531 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨(R u12 Z585 12),(R (R Z5451 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1799,(R Z6262 u104 104),Z1799,Z1799⟩,(R u113 Z2714 113),Z3794⟩,⟨⟨(R u24 Z1006 24),(R Z5628 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2056 u8 8),Z6592,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u24 Z2856 24),(R (R Z4663 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5200 u79 79) u84 84) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1345,(R (R Z5847 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2323 109),Z7093,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5343 u84 84),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1505 29),Z6084,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),Z7552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩,⟨⟨(R Z747 u16 16),(R Z5499 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R Z6372 u104 104),Z1837,Z1837⟩,Z2769,Z3855⟩,⟨⟨(R u24 Z1111 24),Z5652,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2160 u34 34),Z6632,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z2942,(R (R (R Z5065 u78 78) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5230 u79 79) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,(R (R Z5869 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2360 109),Z7307,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨Z495,(R (R (R Z5392 u84 84) u103 103) u112 112),Z495,Z495⟩,⟨(R u29 Z1568 29),Z6136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),(R Z7797 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3671⟩,⟨⟨Z926,Z5531,Z926,Z926⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,Z2785,(R (R (R Z4179 u60 60) u78 78) u124 124)⟩,⟨⟨(R u24 Z1153 24),Z5697,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2199,Z6680,Z2199,Z2199⟩,(R Z2995 u124 124),(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5280 u79 79) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨(R u64 Z2449 64),Z7380,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3455⟩,⟨⟨Z554,(R (R (R Z5415 u60 60) u84 84) u124 124),Z554,Z554⟩,⟨(R u98 Z1752 98),(R Z6204 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2650 u60 60),Z3719⟩,⟨⟨(R Z983 u84 84),Z5573,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1990,Z6514,Z1990,Z1990⟩,(R Z2834 u103 103),Z4382⟩,⟨⟨(R Z1199 u88 88),(R (R Z5787 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,(R Z3046 u124 124),(R (R (R Z5135 u60 60) u78 78) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25499 ok25499)

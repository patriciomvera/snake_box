import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s20646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 1130517865075179532) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108003719927611542) (lf 936830092259754004) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277077)) (node (node (lf 40133852274697) (lf 10469212184) (lf 40133852274697) (lf 40133852274697)) (node (lf 65425170161703) (lf 15838576667) (lf 65425170161703) (lf 65425170161703)) (node (lf 1585320401457348696) (lf 17181573200) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293529)) (node (node (lf 97316511015053) (lf 1008893184392478750) (lf 97316511015053) (lf 97316511015053)) (node (lf 1728707) (lf 1107993270875504708) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 140753058463832) (lf 16577847527) (lf 16577847527)) (lf 10939170840)) (node (node (lf 990895282651873428) (lf 14362001462) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14027415695) (lf 8707601867903835865096) (lf 14027415695) (lf 14027415695)) (lf 69826975162455) (lf 95668450787374))) (node (node (node (lf 1597579) (lf 702640708586242064) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 891797947900542990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778323) (lf 1062931982679998486) (lf 778323) (lf 778323)) (lf 3227941)) (node (node (lf 13624270987) (lf 123151745204248) (lf 13624270987) (lf 13624270987)) (node (lf 2056383) (lf 90170356072484) (lf 2056383) (lf 2056383)) (node (lf 942147) (lf 17181868148) (lf 942147) (lf 942147)) (lf 3260777)) (node (node (lf 46731190509587) (lf 11543150636) (lf 46731190509587) (lf 46731190509587)) (node (lf 98531217821732469624815622) (lf 140754334302278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 139646432993304)) (node (node (lf 417827) (lf 116561655005256) (lf 417827) (lf 417827)) (node (lf 53331750363153) (lf 1062924286098604040) (lf 53331750363153) (lf 53331750363153)) (lf 2105589) (lf 10939187252))) (node (node (node (lf 10000343173) (lf 711647910256951312) (lf 10000343173) (lf 10000343173)) (node (lf 7010555477762724118670) (lf 936833944576983060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9224371956932425629850) (lf 11140792358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 774704907278172292) (lf 86871887822876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 499757) (lf 1071947981182058534) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 8781695110963702595632) (lf 1876069) (lf 1876069)) (lf 3375485)) (node (node (lf 47832447000599) (lf 1008901980485500974) (lf 47832447000599) (lf 47832447000599)) (node (lf 48933166964745) (lf 1071984265065775208) (lf 48933166964745) (lf 48933166964745)) (lf 17114718383) (lf 954848888547205148)) (node (node (lf 10847144912192639614982) (lf 16845438984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 8560226075896518934540) (lf 1744981) (lf 1744981)) (lf 141304358953199) (lf 548918))) (node (node (node (lf 4764852231) (lf 954842291477315600) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526737) (lf 11141341222) (lf 97318524526737) (lf 97318524526737)) (node (lf 8523604055) (lf 13154058308) (lf 8523604055) (lf 8523604055)) (lf 3293509)) (node (node (lf 6420178585566483398790) (lf 9371846795140289593372) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114325167) (lf 1130537658700693552) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 1044943972181147718) (lf 16443547813) (lf 16443547813)) (lf 774708755769425936)) (node (node (lf 48929945346057) (lf 442420) (lf 48929945346057) (lf 48929945346057)) (node (lf 114912455614601) (lf 82472499068936) (lf 114912455614601) (lf 114912455614601)) (lf 7986896947) (lf 963859941058854942)) (node (node (lf 11879620745) (lf 1130533257969762312) (lf 11879620745) (lf 11879620745)) (node (lf 9003002017000365523092) (lf 6124994653782087483412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3285391) (lf 117658683621440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033172035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1071941932861472780) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106603545) (lf 1153055654958497812) (lf 48934106603545) (lf 48934106603545)) (lf 3391773)) (node (node (lf 9740205143287027277830) (lf 954849988058529816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11437512784544503578646) (lf 16509747227) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 16375513176) (lf 141302345490641) (lf 141302345490641)) (lf 3539291)) (node (node (lf 114908697043081) (lf 1008893184392560670) (lf 114908697043081) (lf 114908697043081)) (node (lf 125908377215173) (lf 108862053744710) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 1153051262549065832) (lf 16577781927) (lf 16577781927)) (lf 10939269144)) (node (node (lf 10551816850382935736334) (lf 13422362688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16040730767) (lf 8560172030501967134728) (lf 16040730767) (lf 16040730767)) (lf 13798700558169410289718) (lf 95668450885678))) (node (node (node (lf 1089541) (lf 79168327057424) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 137998239465486) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810643) (lf 1153051257046138902) (lf 1810643) (lf 1810643)) (lf 3211559)) (node (node (lf 24740957921293) (lf 117653516058648) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056363) (lf 1098968479434702884) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 7305793455477668479024) (lf 1990885) (lf 1990885)) (lf 3375473)) (node (node (lf 46732801187861) (lf 963864884029161516) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503909063) (lf 1130533262801600592) (lf 15503909063) (lf 15503909063)) (lf 15906717924) (lf 774708756574732316)) (node (node (lf 1466531) (lf 9371900862525073948744) (lf 1466531) (lf 1466531)) (node (lf 14027399313) (lf 9003074032256896827400) (lf 14027399313) (lf 14027399313)) (lf 2089211) (lf 1335348))) (node (node (node (lf 11074117765) (lf 6420241635954756255760) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 738675561106538518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510321693) (lf 107763951239216) (lf 6510321693) (lf 6510321693)) (lf 3473723)) (node (node (lf 25840603766799) (lf 7822203199355556839452) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564735) (lf 1130511270421233712) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1153052358302613552) (lf 7047258149) (lf 7047258149)) (lf 3506557)) (node (node (lf 47832447049751) (lf 963865983540789294) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120437257) (lf 1099009161364930670) (lf 44535120437257) (lf 44535120437257)) (lf 7449976881) (lf 774708756708950046)) (node (node (lf 1035923583015338118) (lf 792718755695558664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135043605) (lf 96766553096206) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334) (lf 117660831105078))) (node (node (node (lf 9597689991) (lf 954842291477413904) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 16845766704) (lf 3691421747) (lf 3691421747)) (node (lf 1843423) (lf 135253084520516) (lf 1843423) (lf 1843423)) (lf 3227975)) (node (node (lf 44531361898509) (lf 139648446742556) (lf 44531361898509) (lf 44531361898509)) (node (lf 175926223028284) (lf 1130512371275055172) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 1153049061244076102) (lf 7449944167) (lf 7449944167)) (lf 10939924496)) (node (node (lf 237595) (lf 139646432968756) (lf 237595) (lf 237595)) (node (lf 128106595131529) (lf 90169080578056) (lf 128106595131529) (lf 128106595131529)) (lf 16577880275) (lf 1144001175226966046)) (node (node (lf 1450121) (lf 698136016963354636) (lf 1450121) (lf 1450121)) (node (lf 65426915254343) (lf 91269397528596) (lf 65426915254343) (lf 65426915254343)) (lf 3547567) (lf 139648916504640)))) (node (node (node (node (lf 1335429) (lf 1008922877850550356) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 1130484879860072462) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287332425) (lf 130851950936086) (lf 53332287332425) (lf 53332287332425)) (lf 3359007)) (node (node (lf 13490004101) (lf 95661001654296) (lf 13490004101) (lf 13490004101)) (node (lf 516123) (lf 2097307) (lf 516123) (lf 516123)) (node (lf 140752589668572) (lf 134155988795496) (lf 140752589668572) (lf 140752589668572)) (lf 3440993)) (node (node (lf 936845489248256136) (lf 123155906297886) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 954873085387358340) (lf 1130533262130511942) (lf 954873085387358340) (lf 954873085387358340)) (lf 15638257865) (lf 1335320)) (node (node (lf 105014031999119) (lf 14362001472) (lf 105014031999119) (lf 105014031999119)) (node (lf 1071978771065159878) (lf 891787498916200456) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16577781975) (lf 900827139535339566))) (node (node (node (lf 4630585349) (lf 954842291477086224) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 1130537656418992142) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827027) (lf 127554355527716) (lf 1827027) (lf 1827027)) (lf 3326247)) (node (node (lf 86321394720901) (lf 954873077803057176) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362575925) (lf 882796796832153638) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 8560181059691454447664) (lf 1990887) (lf 1990887)) (lf 3178869)) (node (node (lf 85771907383428) (lf 117659287601196) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535120453701) (lf 1130537660848177232) (lf 44535120453701) (lf 44535120453701)) (lf 130307833233580) (lf 89620667170844)) (node (node (lf 11611185285) (lf 123159664394326) (lf 11611185285) (lf 11611185285)) (node (lf 1728595) (lf 96766418878476) (lf 1728595) (lf 1728595)) (lf 208914994659388) (lf 123158389325876))) (node (node (node (lf 13221798021) (lf 94567664025616) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 936833944711200790) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101305045) (lf 127555160834096) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 10671497359) (lf 10469408796) (lf 10671497359) (lf 10671497359)) (node (lf 8523358271) (lf 1130517867491098672) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 8560226106682844512324) (lf 7852564517) (lf 7852564517)) (lf 3408255)) (node (node (lf 86871553228934) (lf 117659421818926) (lf 86871553228934) (lf 86871553228934)) (node (lf 57730333810761) (lf 140754334629998) (lf 57730333810761) (lf 57730333810761)) (lf 7315726417) (lf 89620801306654)) (node (node (lf 15637733541) (lf 891797947497889800) (lf 15637733541) (lf 15637733541)) (node (lf 117112149942421) (lf 9530179598) (lf 117112149942421) (lf 117112149942421)) (lf 17249067233) (lf 109955995164736))) (node (node (node (lf 10134610055) (lf 7896107262643771342864) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412517) (lf 13288824902) (lf 64324987412517) (lf 64324987412517)) (node (lf 17114587351) (lf 127556637229126) (lf 17114587351) (lf 17114587351)) (lf 3244363)) (node (node (lf 26939175837705) (lf 8264916051025648255006) (lf 26939175837705) (lf 26939175837705)) (node (lf 1597507) (lf 138001863344196) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 1098992666073038928) (lf 7449927751) (lf 7449927751)) (lf 1008895936393117712)) (node (node (lf 1269907) (lf 14227767348) (lf 1269907) (lf 1269907)) (node (lf 1044945627757707400) (lf 108860778528776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852679221) (lf 94568939159596)) (node (node (lf 1044931881714614408) (lf 738675560435449868) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 103366625961301253300994070) (lf 114359142055956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326217) (lf 13423370312)))) (node (node (node (node (lf 1335431) (lf 1008923975214694486) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 747682759824424974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12691760790363645214744) (lf 1153029266813255702) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3490079)) (node (node (lf 1006739467) (lf 4295393304) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 792723704772952100) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 17181802604) (lf 843877) (lf 843877)) (lf 3228003)) (node (node (lf 14161207443) (lf 783720897457799212) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1130537660177088582) (lf 1630279) (lf 1630279)) (lf 1908937) (lf 116553870237720)) (node (node (lf 8191210140077751713934) (lf 1008922871206674496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1071978771065127054) (lf 936823495189987336) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17249001705) (lf 963865988708352046))) (node (node (node (lf 2483200005) (lf 7822122127965194256400) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 792718756500865044) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728715) (lf 96768163708966) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 6346382602072256233604) (lf 17046683672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094074925) (lf 91269867700262) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1044931877553242160) (lf 1925315) (lf 1925315)) (lf 3277175)) (node (node (lf 116558702747780) (lf 11677368366) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933703852103) (lf 138004682096728) (lf 48933703852103) (lf 48933703852103)) (lf 17114718443) (lf 10940022812)) (node (node (lf 56628540203047) (lf 698136016694919176) (lf 56628540203047) (lf 56628540203047)) (node (lf 16309215443) (lf 134149814779916) (lf 16309215443) (lf 16309215443)) (lf 1720444884563640382) (lf 4496818230))) (node (node (node (lf 1543577607) (lf 95667175669776) (lf 1543577607) (lf 1543577607)) (node (lf 4362477613) (lf 140747891458070) (lf 4362477613) (lf 4362477613)) (node (lf 1826911) (lf 135251742343216) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 96217938911367) (lf 963856087936139292) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228243487) (lf 1062946276330831899) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 140750642413636) (lf 16443613413) (lf 16443613413)) (lf 13086654499)) (node (node (lf 117658348609670) (lf 9371900848231422787630) (lf 117658348609670) (lf 117658348609670)) (node (lf 114912455614661) (lf 81372987424776) (lf 114912455614661) (lf 114912455614661)) (lf 1657385143260282928) (lf 10940039198)) (node (node (lf 1368201) (lf 85221278679048) (lf 1368201) (lf 1368201)) (node (lf 1098999269653364932) (lf 135249460641806) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195139) (lf 1597504))) (node (node (node (lf 13355901063) (lf 139647641436176) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 1269848) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 17114587295) (lf 13959364688) (lf 17114587295) (lf 17114587295)) (lf 3359063)) (node (node (lf 10035389090457605750796) (lf 10603626526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 680003) (lf 1071964473856475204) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 8781695128555888640080) (lf 6912794663) (lf 6912794663)) (lf 89620801110040)) (node (node (lf 10478164998020038606860) (lf 524342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1486246156182241290) (lf 129751499767816) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 16443547861) (lf 11544059948)) (node (node (lf 15772016811) (lf 882790748511567884) (lf 15772016811) (lf 15772016811)) (node (lf 135804116066455) (lf 130851816718356) (lf 135804116066455) (lf 135804116066455)) (lf 3162383) (lf 1144024264971190339))))) (node (node (node (node (node (lf 90119) (lf 14362001475) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 85221547114508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553853078) (lf 1044916484390453268) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277079)) (node (node (lf 9739988966106397196292) (lf 954848888546885656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424633159703) (lf 15838961772) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348688) (lf 15570108504) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359067)) (node (node (lf 114908697059469) (lf 1144001175226859550) (lf 114908697059469) (lf 114908697059469)) (node (lf 1613893) (lf 140754334285892) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1071986461069115480) (lf 16040911047) (lf 16040911047)) (lf 13086654488)) (node (node (lf 990895282651873420) (lf 15033172022) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14966988999) (lf 1153011673687425032) (lf 14966988999) (lf 14966988999)) (lf 69826975031351) (lf 107214061076526))) (node (node (node (lf 1335443) (lf 711647907975200784) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 1130512367651176462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 778267) (lf 140747555405846) (lf 778267) (lf 778267)) (lf 3260709)) (node (node (lf 1155085) (lf 109955995140120) (lf 1155085) (lf 1155085)) (node (lf 1466539) (lf 1044925283906158628) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 17181884534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309929)) (node (node (lf 29139004497941) (lf 954857684640104492) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736550504384708614) (lf 114359611883600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 893035) (lf 139651063988248)) (node (node (lf 1351843) (lf 117661166649416) (lf 1351843) (lf 1351843)) (node (lf 5436416017) (lf 140746615881736) (lf 5436416017) (lf 5436416017)) (lf 2007273) (lf 10939269172))) (node (node (node (lf 11074084997) (lf 7379409277394614468624) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 85222083985428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1810525) (lf 130853024677926) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 499741) (lf 1130538757541249062) (lf 499741) (lf 499741)) (node (lf 7315726437) (lf 1153049059767681072) (lf 7315726437) (lf 7315726437)) (lf 3391869)) (node (node (lf 30238650327059) (lf 1144009971319881774) (lf 30238650327059) (lf 30238650327059)) (node (lf 57729259986953) (lf 1099005862830047336) (lf 57729259986953) (lf 57729259986953)) (lf 1144045712696983726) (lf 1144003926019784732)) (node (node (lf 88859811120685952352403462) (lf 738675560167014408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327403610181) (lf 8707908114877520871436) (lf 64327403610181) (lf 64327403610181)) (lf 141304358953151) (lf 116559171977270))) (node (node (node (lf 2617434119) (lf 9664118800) (lf 2617434119) (lf 2617434119)) (node (lf 11879702673) (lf 16845684774) (lf 11879702673) (lf 11879702673)) (node (lf 6376054815) (lf 127556503011396) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 1107982275759226928) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 1062958370959065158) (lf 15369543845) (lf 15369543845)) (lf 89619861766160)) (node (node (lf 48929945329673) (lf 524340) (lf 48929945329673) (lf 48929945329673)) (node (lf 128106595147913) (lf 7674521149379438624776) (lf 128106595147913) (lf 128106595147913)) (lf 7718199347) (lf 963857187447791646)) (node (node (lf 1351817) (lf 1071941932593037320) (lf 1351817) (lf 1351817)) (node (lf 1098999269653250196) (lf 7674521155976508391444) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293443) (lf 117653516083264)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1130534357749841932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53332287348809) (lf 96767089967126) (lf 53332287348809) (lf 53332287348809)) (lf 3440925)) (node (node (lf 9740205143287027277828) (lf 1008893184392282136) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 516157) (lf 16510050422) (lf 516157) (lf 516157)) (node (lf 141302345474257) (lf 16509747288) (lf 141302345474257) (lf 141302345474257)) (lf 3318163)) (node (node (lf 114910844559501) (lf 109961766567966) (lf 114910844559501) (lf 114910844559501)) (node (lf 117111478853765) (lf 138001997561926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 1153052362060709992) (lf 15503777959) (lf 15503777959)) (lf 4496818200)) (node (node (lf 10551960965571011592206) (lf 954873077803057216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16040681671) (lf 8707745983091911983112) (lf 16040681671) (lf 16040681671)) (lf 17114783987) (lf 900815587817930787))) (node (node (node (lf 872488965) (lf 79169132363792) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 1044920335231418382) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810635) (lf 96768029491236) (lf 1810635) (lf 1810635)) (lf 3227943)) (node (node (lf 80999653353768227677749252) (lf 123151745286168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2056347) (lf 1130537657895387172) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 882802289893998640) (lf 1876163) (lf 1876163)) (lf 3408241)) (node (node (lf 83418980840614172431630340) (lf 1008900880973955116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14430036103) (lf 1071971070926241872) (lf 14430036103) (lf 14430036103)) (lf 130307833233580) (lf 878297595318222876)) (node (node (lf 10773348923200854310916) (lf 117661971955796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206673) (lf 1153055654153191432) (lf 15101206673) (lf 15101206673)) (lf 2056435) (lf 548916))) (node (node (node (lf 13221601413) (lf 774698304234946576) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 747682760361295894) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 108863462883376) (lf 761941) (lf 761941)) (lf 3506491)) (node (node (lf 81604190059559036492267526) (lf 8264925057125391384604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362592311) (lf 891809493645049904) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 8707755023276515573828) (lf 7315693637) (lf 7315693637)) (lf 3539325)) (node (node (lf 84023517438318590189256710) (lf 1008901980485582894) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57730333745221) (lf 1130537662861443182) (lf 57730333745221) (lf 57730333745221)) (lf 7449944145) (lf 783715955963707422)) (node (node (lf 11879637157) (lf 1130500272620437512) (lf 11879637157) (lf 11879637157)) (node (lf 102762089264516544363790356) (lf 107761669537806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445881521099733975230) (lf 123156241842230))) (node (node (node (lf 10134560903) (lf 1143993478645547024) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 13154607172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 17114603743) (lf 17181474884) (lf 17114603743) (lf 17114603743)) (lf 3260743)) (node (node (lf 26939175854089) (lf 774706000816341022) (lf 26939175854089) (lf 26939175854089)) (node (lf 1441187619047702576) (lf 936856485035114564) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986815079) (lf 1044949469739286608) (lf 7986815079) (lf 7986815079)) (lf 9664225296)) (node (node (lf 253979) (lf 13422362676) (lf 253979) (lf 253979)) (node (lf 128107132035209) (lf 91268592222216) (lf 128107132035209) (lf 128107132035209)) (lf 16577880243) (lf 1144021518340046878)) (node (node (lf 1908913) (lf 698139315498287116) (lf 1908913) (lf 1908913)) (node (lf 48934106488855) (lf 96766955749396) (lf 48934106488855) (lf 48934106488855)) (lf 3178761) (lf 139646432993344)))) (node (node (node (node (lf 1597573) (lf 1144030864524427348) (lf 1597573) (lf 1597573)) (node (lf 130304812916909) (lf 698140415144149006) (lf 130304812916909) (lf 130304812916909)) (node (lf 53332287332377) (lf 135249997512726) (lf 53332287332377) (lf 53332287332377)) (lf 3408159)) (node (node (lf 13490069641) (lf 95661806960664) (lf 13490069641) (lf 13490069641)) (node (lf 11584834534455200006170) (lf 2097403) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1153045214564942032) (lf 135255500439656) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490145)) (node (node (lf 936845489248239752) (lf 139648580960286) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1026930679425286276) (lf 1071965573368102982) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1908967) (lf 548888)) (node (node (lf 999886538786652302) (lf 15033172032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 999913480043151502) (lf 8560181037701221892104) (lf 999913480043151502) (lf 999913480043151502)) (lf 1144050111280365782) (lf 11678277678))) (node (node (node (lf 1409392645) (lf 1143993478645219344) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169894) (lf 10403086356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1827019) (lf 129753378816036) (lf 1827019) (lf 1827019)) (lf 3309867)) (node (node (lf 95117487743109) (lf 14227767320) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362575917) (lf 891803996086911014) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 8560226095687728234544) (lf 1892547) (lf 1892547)) (lf 3277173)) (node (node (lf 116558702747794) (lf 123156845821996) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933166964805) (lf 127553751547992) (lf 48933166964805) (lf 48933166964805)) (lf 15906668716) (lf 85766403784732)) (node (node (lf 1026915284114751620) (lf 139652339056726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 114358605185036) (lf 5839167571) (lf 5839167571)) (lf 208914457788476) (lf 139648916504628))) (node (node (node (lf 7231862348606289805445) (lf 7822194185559232315408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477615) (lf 85222218203158) (lf 4362477615) (lf 4362477615)) (node (lf 15101304989) (lf 129754184122416) (lf 15101304989) (lf 15101304989)) (lf 3440961)) (node (node (lf 11745239183) (lf 10469425180) (lf 11745239183) (lf 11745239183)) (node (lf 4228309039) (lf 96767425839152) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 8707800059272789360708) (lf 6778560549) (lf 6778560549)) (lf 3441023)) (node (node (lf 963857191810515078) (lf 123156980039726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933703852041) (lf 76974940848136) (lf 48933703852041) (lf 48933703852041)) (lf 7315726385) (lf 89620801388574)) (node (node (lf 1450151) (lf 1130512367248523272) (lf 1450151) (lf 1450151)) (node (lf 134705007206597) (lf 127552879132686) (lf 134705007206597) (lf 134705007206597)) (lf 17249059040) (lf 109964249595968))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 16845946950) (lf 64324987412501) (lf 64324987412501)) (node (lf 14967038111) (lf 129755660517446) (lf 14967038111) (lf 14967038111)) (lf 3293515)) (node (node (lf 44531361882121) (lf 95668115193886) (lf 44531361882121) (lf 44531361882121)) (node (lf 565315) (lf 1044942876092203076) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1107999865461997648) (lf 7449927719) (lf 7449927719)) (lf 1144003925214478352)) (node (node (lf 1269899) (lf 14362001460) (lf 1269899) (lf 1269899)) (node (lf 1044949476249747592) (lf 114358336749576) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7852433461) (lf 94568939175980)) (node (node (lf 3154485291) (lf 747682759690207244) (lf 3154485291) (lf 3154485291)) (node (lf 103367511432038939215151126) (lf 9932832788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765) (lf 954873077803057219)))) (node (node (node (node (lf 1597575) (lf 1144031964036055126) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 792718756098211854) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691792317210438467608) (lf 1153030366324899862) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3522847)) (node (node (lf 9597722763) (lf 109955995041816) (lf 9597722763) (lf 9597722763)) (node (lf 2056381) (lf 882795697320525860) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 135255903092846) (lf 942181) (lf 942181)) (lf 3309923)) (node (node (lf 1220629) (lf 7822203208151649861676) (lf 1220629) (lf 1220629)) (node (lf 12027736550504451858498) (lf 1107994370387132486) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7449960491) (lf 117653516083224)) (node (node (lf 303139) (lf 1144030862041055296) (lf 303139) (lf 303139)) (node (lf 1071978770662473870) (lf 8560226073697495678984) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2105591) (lf 963865983540813870))) (node (node (node (lf 4630683653) (lf 6420178585559972954128) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 1130500273425743892) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728667) (lf 107763280150566) (lf 1728667) (lf 1728667)) (lf 3277107)) (node (node (lf 702640716170477700) (lf 1144030862041055256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094074909) (lf 137999850078246) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 1062946276331159600) (lf 1925283) (lf 1925283)) (lf 3449251)) (node (node (lf 1237015) (lf 95661807026222) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 17181139032) (lf 57729796874311) (lf 57729796874311)) (lf 140203773485231) (lf 10469531676)) (node (node (lf 10846928735012479320070) (lf 1130481580922486792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430134419) (lf 135249326424076) (lf 14430134419) (lf 14430134419)) (lf 1720444884563509310) (lf 13086752822))) (node (node (node (lf 2617319431) (lf 7822203192758487072784) (lf 2617319431) (lf 2617319431)) (node (lf 3288702993) (lf 140754333909014) (lf 3288702993) (lf 3288702993)) (node (lf 6510338135) (lf 17181311024) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 10671480967) (lf 1144000075715313692) (lf 10671480967) (lf 10671480967)) (node (lf 8523341871) (lf 1062946279485440048) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 1153049061109858372) (lf 15906676933) (lf 15906676933)) (lf 1597475)) (node (node (lf 963857191810515078) (lf 9371909855430677545006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 128106595147973) (lf 7674512142180183867400) (lf 128106595147973) (lf 128106595147973)) (lf 1657385142991847472) (lf 10603749406)) (node (node (lf 1908903) (lf 137997836812296) (lf 1908903) (lf 1908903)) (node (lf 990909030104334484) (lf 17181032462) (lf 990909030104334484) (lf 990909030104334484)) (lf 3219847) (lf 116559171977280))) (node (node (node (lf 13356032135) (lf 9371900831738748370960) (lf 13356032135) (lf 13356032135)) (node (lf 30239992635415) (lf 2056280) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 127557308317776) (lf 1843297) (lf 1843297)) (lf 3408215)) (node (node (lf 10035389090457605750792) (lf 1008893184392462366) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1614019) (lf 1130534361507938372) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8781713142954398154832) (lf 16040927463) (lf 16040927463)) (lf 86865915133976)) (node (node (lf 103914386137229) (lf 116553870213174) (lf 103914386137229) (lf 103914386137229)) (node (lf 1925323) (lf 134149546344456) (lf 1925323) (lf 1925323)) (lf 134706416615636) (lf 13087637548)) (node (node (lf 8633859947400709554314) (lf 891797947766325260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568553951430) (lf 134150351650836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244303) (lf 1144024269602144328))))) (node (node (node (node (node (lf 286727) (lf 14362894422) (lf 286727) (lf 286727)) (node (lf 59926672416805) (lf 1044920335097200652) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 140747421188116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537)) (node (node (lf 9740205138888510980100) (lf 86864908501016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437260579116744491030) (lf 15973179502) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1585320401457315920) (lf 15838576728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 97316511015049) (lf 10603724830) (lf 97316511015049) (lf 97316511015049)) (node (lf 11953940559313576148996) (lf 936857584546742342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 8781713156148537688168) (lf 16040911015) (lf 16040911015)) (lf 4496736280)) (node (node (lf 8117414155484147122316) (lf 17046683702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16040730823) (lf 7674728314962298044424) (lf 16040730823) (lf 16040730823)) (lf 13798732086116386390102) (lf 95668450803758))) (node (node (node (lf 1597587) (lf 774698303697911824) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 936833944174329870) (lf 1433647) (lf 1433647)) (node (lf 12765570287955020955674) (lf 8707908120375079010326) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309861)) (node (node (lf 15944059559947) (lf 524312) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466523) (lf 1062939682415673380) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 8707908128071660404772) (lf 1892581) (lf 1892581)) (lf 3342697)) (node (node (lf 46731190542357) (lf 11543167020) (lf 46731190542357) (lf 46731190542357)) (node (lf 14430052551) (lf 138002668650576) (lf 14430052551) (lf 14430052551)) (lf 893029) (lf 734173611149213724)) (node (node (lf 1368227) (lf 123158724870216) (lf 1368227) (lf 1368227)) (node (lf 6510223377) (lf 8707908112678497615880) (lf 6510223377) (lf 6510223377)) (lf 2105577) (lf 13086752820))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (node (lf 8781442908838841073806) (lf 1044920335634071572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510321749) (lf 135251071254566) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 1171471) (lf 783712101364776988) (lf 1171471) (lf 1171471)) (node (lf 12684992669) (lf 140748629696550) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 8781713125362212110384) (lf 7852597349) (lf 7852597349)) (lf 3416479)) (node (node (lf 47830836371475) (lf 11677466670) (lf 47830836371475) (lf 47830836371475)) (node (lf 48933703852101) (lf 1108013062084804712) (lf 48933703852101) (lf 48933703852101)) (lf 7449976937) (lf 1144000075715338268)) (node (node (lf 11745419399) (lf 1130493675550572552) (lf 11745419399) (lf 11745419399)) (node (lf 48933972254741) (lf 81373390077966) (lf 48933972254741) (lf 48933972254741)) (lf 141304358887615) (lf 116553870237750))) (node (node (node (lf 4764917767) (lf 1143993478645465104) (lf 4764917767) (lf 4764917767)) (node (lf 11879686289) (lf 11811553307) (lf 11879686289) (lf 11879686289)) (node (lf 8523603999) (lf 129755526299716) (lf 8523603999) (lf 8523603999)) (lf 3162439)) (node (node (lf 9346855575561) (lf 117658213859356) (lf 9346855575561) (lf 9346855575561)) (node (lf 1441187619047702576) (lf 140749300785200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 140750776631366) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 89619861782544)) (node (node (lf 1261056275853262868) (lf 116553870213172) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 128107132035269) (lf 8707538817509052563464) (lf 128107132035269) (lf 128107132035269)) (lf 16577896691) (lf 1008895937332641822)) (node (node (lf 1908901) (lf 1130534357481406472) (lf 1908901) (lf 1908901)) (node (lf 1761367) (lf 1153003977911222292) (lf 1761367) (lf 1761367)) (lf 3482023) (lf 117660831105088)))) (node (node (node (node (lf 1138821) (lf 17046683715) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1098963530625744908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287348761) (lf 108861718052886) (lf 53332287348761) (lf 53332287348761)) (lf 3490077)) (node (node (lf 9731907719) (lf 94562295316504) (lf 9731907719) (lf 9731907719)) (node (lf 499755) (lf 16846340214) (lf 499755) (lf 499755)) (node (lf 1153045214564942032) (lf 2097240) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375457)) (node (node (lf 792713258540826760) (lf 116558836432926) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 125907571875973) (lf 1044943975603830854) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 1153052362329145452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 13086752792)) (node (node (lf 10551960982613777399830) (lf 1008916274136809536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16040681615) (lf 1153029265873731592) (lf 16040681615) (lf 16040681615)) (lf 16577880279) (lf 900815593925050414))) (node (node (node (lf 1409359877) (lf 900799095143333904) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 1071941932995690510) (lf 25841409253391) (lf 25841409253391)) (node (lf 2056413) (lf 108862657576996) (lf 2056413) (lf 2056413)) (lf 3260711)) (node (node (lf 9887652990688889487364) (lf 139646432968728) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227824150015983770) (lf 140748495478820) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 8560172052492199690288) (lf 1876131) (lf 1876131)) (lf 3457393)) (node (node (lf 117108525670547) (lf 109962706092076) (lf 117108525670547) (lf 117108525670547)) (node (lf 8486466154191170060422) (lf 1130534362313244752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233580) (lf 89620667072540)) (node (node (lf 10773348927598900822020) (lf 123159530176596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 123709085524113) (lf 78074720927756) (lf 123709085524113) (lf 123709085524113)) (lf 2056427) (lf 116559171977268))) (node (node (node (lf 11074183301) (lf 774698304369164304) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 792718756635082774) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820701) (lf 114361021104176) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 9961448974183116652550) (lf 85766202359836) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362592303) (lf 1130512369932877872) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 1153030369411907652) (lf 7315693605) (lf 7315693605)) (lf 3359103)) (node (node (lf 118208171532435) (lf 109962840309806) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933166948361) (lf 1108016360619688046) (lf 48933166948361) (lf 48933166948361)) (lf 7449944113) (lf 89620801290270)) (node (node (lf 1368229) (lf 882790748243132424) (lf 1368229) (lf 1368229)) (node (lf 102762974726248130400632852) (lf 108861181181966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445881521099197104318) (lf 139648916504630))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (node (lf 16308920467) (lf 16845930564) (lf 16308920467) (lf 16308920467)) (node (lf 15101321375) (lf 114362497499206) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 44531361898505) (lf 774706001621647390) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223028272) (lf 1130517868833275972) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274567) (lf 1062963868517204048) (lf 7047274567) (lf 7047274567)) (lf 13087408144)) (node (node (lf 1286299) (lf 954873077803057204) (lf 1286299) (lf 1286299)) (node (lf 1044949476249747652) (lf 96766150443016) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9224480056519836713138) (lf 783720904101576748)) (node (node (lf 15637815433) (lf 698140415009931276) (lf 15637815433) (lf 15637815433)) (node (lf 65426915254295) (lf 107762072190996) (lf 65426915254295) (lf 65426915254295)) (lf 3211529) (lf 139651063988288)))) (node (node (node (node (lf 1138823) (lf 1144030862041055299) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 10403037198) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972287513) (lf 17181098006) (lf 48933972287513) (lf 48933972287513)) (lf 3440927)) (node (node (lf 900799099506311300) (lf 11677319192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564861) (lf 747687708499165220) (lf 1564861) (lf 1564861)) (node (lf 140752589668560) (lf 17181769832) (lf 140752589668560) (lf 140752589668560)) (lf 3514795)) (node (node (lf 1543675923) (lf 8265105202209998159902) (lf 1543675923) (lf 1543675923)) (node (lf 8412670170696942895236) (lf 1130534361642156102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 1597464)) (node (node (lf 999903581552459926) (lf 17046683712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1071971074081079438) (lf 8707754990291166740488) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17249001717) (lf 11677491246))) (node (node (node (lf 2483134469) (lf 702640710196887568) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 738675560972320788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2056415) (lf 135250937036836) (lf 2056415) (lf 2056415)) (lf 3391789)) (node (node (lf 95118293082253) (lf 14362001432) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362575901) (lf 1130512369261789222) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 8707800048277673082928) (lf 1892515) (lf 1892515)) (lf 3162487)) (node (node (lf 116558232961156) (lf 139649520484396) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259987013) (lf 138004547862616) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 107212853215260)) (node (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 9395961868) (lf 14430150867) (lf 14430150867)) (lf 1711431637323710524) (lf 139646432993332))) (node (node (node (lf 1105927) (lf 783705504295010320) (lf 1105927) (lf 1105927)) (node (lf 3288719377) (lf 1044920335768289302) (lf 3288719377) (lf 3288719377)) (node (lf 14832803997) (lf 130853695766576) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 96217938911371) (lf 10469507100) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228309023) (lf 138000521166896) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 1044942872669519940) (lf 15906709733) (lf 15906709733)) (lf 3506559)) (node (node (lf 117658348609682) (lf 139649654702126) (lf 117658348609682) (lf 117658348609682)) (node (lf 57729796874249) (lf 7674476113383164837896) (lf 57729796874249) (lf 57729796874249)) (lf 7315529777) (lf 86865915412510)) (node (node (lf 11879637129) (lf 936833943771676680) (lf 11879637129) (lf 11879637129)) (node (lf 121510330671253) (lf 129751902421006) (lf 121510330671253) (lf 121510330671253)) (lf 3162371) (lf 1335360))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299813) (lf 13959913552) (lf 64325524299813) (lf 64325524299813)) (node (lf 2089183) (lf 135253218738246) (lf 2089183) (lf 2089183)) (lf 3424597)) (node (node (lf 44533509398541) (lf 8264925058224903012382) (lf 44533509398541) (lf 44533509398541)) (node (lf 581699) (lf 1062957274601717828) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 140751447720016) (lf 7986798663) (lf 7986798663)) (lf 1144021517400522768)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 1044949476249731208) (lf 9127526408) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13724904574675183108148) (lf 94568939257900)) (node (node (lf 90068884478223274941366282) (lf 1130494775330652172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211661586583) (lf 127553281785876) (lf 118211661586583) (lf 118211661586583)) (lf 3195149) (lf 954873085252239432)))) (node (node (node (node (lf 1204363) (lf 1144031961552699459) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 882790748645785614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 778333) (lf 936831191771381782) (lf 778333) (lf 778333)) (lf 3178789)) (node (node (lf 13624254603) (lf 426008) (lf 13624254603) (lf 13624254603)) (node (lf 1564843) (lf 891802896575283236) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 17181818990) (lf 827459) (lf 827459)) (lf 3178857)) (node (node (lf 15944596496403) (lf 8264925065921484406828) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027664485213765386246) (lf 1130538759688732742) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040960235) (lf 117660831105048)) (node (node (lf 319523) (lf 1008923970718318656) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 8707800026287440527368) (lf 1712209) (lf 1712209)) (lf 2023657) (lf 1008901984982138926))) (node (node (node (lf 4630814725) (lf 711647909451644944) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 882790749048438804) (lf 131403519221903) (lf 131403519221903)) (node (lf 2056395) (lf 108862791794726) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 774698310208405636) (lf 1008923970718318616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499765) (lf 1044926383417786406) (lf 499765) (lf 499765)) (node (lf 1990819) (lf 1071953475720118320) (lf 1990819) (lf 1990819)) (lf 3187075)) (node (node (lf 30238650343447) (lf 11677384750) (lf 30238650343447) (lf 30238650343447)) (node (lf 44535120453641) (lf 1062977065811017832) (lf 44535120453641) (lf 44535120453641)) (lf 17114718439) (lf 13087506460)) (node (node (lf 10847144912193109418018) (lf 698139315229851656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16309182611) (lf 17181016076) (lf 16309182611) (lf 16309182611)) (lf 1720444884026638398) (lf 109955995164726))) (node (node (node (lf 4764803079) (lf 7895990169053459496976) (lf 4764803079) (lf 4764803079)) (node (lf 4362477585) (lf 11007123492) (lf 4362477585) (lf 4362477585)) (node (lf 8523620447) (lf 108864805060676) (lf 8523620447) (lf 8523620447)) (lf 3195205)) (node (node (lf 11745222791) (lf 109961632350236) (lf 11745222791) (lf 11745222791)) (node (lf 8523341855) (lf 1071953478740197424) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 936857580050448454) (lf 15906676901) (lf 15906676901)) (lf 89619861536784)) (node (node (lf 13745439023113) (lf 9371954891426951331886) (lf 13745439023113) (lf 13745439023113)) (node (lf 110514274869385) (lf 8707529810309797806088) (lf 110514274869385) (lf 110514274869385)) (lf 7986913395) (lf 13087522846)) (node (node (lf 15637733513) (lf 1044920334828765192) (lf 15637733513) (lf 15637733513)) (node (lf 1098999269653364884) (lf 8707908115977032499214) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227907) (lf 116553870237760))) (node (node (node (lf 1122313) (lf 85766202163224) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 15570526312) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332690018385) (lf 129756331606096) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 10035389090457605734408) (lf 10603642910) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1630403) (lf 1098986071620747332) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1062977062656868440) (lf 15638257863) (lf 15638257863)) (lf 94568939094040)) (node (node (lf 846763051944411276) (lf 117653516058678) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663115) (lf 135249057988616) (lf 1663115) (lf 1663115)) (lf 2023543) (lf 963864884029186092)) (node (node (lf 1417261) (lf 1130512367516958732) (lf 1417261) (lf 1417261)) (node (lf 999917328870719638) (lf 135249863294996) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457297) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 1062934733606715404) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287348821) (lf 8707908119275567382548) (lf 53332287348821) (lf 53332287348821)) (lf 3375389)) (node (node (lf 9740205143286557491204) (lf 10603446296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512784544503578662) (lf 16846274670) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401323098192) (lf 15972810840) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490139)) (node (node (lf 114910844559503) (lf 963857187447767070) (lf 114910844559503) (lf 114910844559503)) (node (lf 97926681115941660810297348) (lf 1130517868967493702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 9003074085033454960744) (lf 16577781959) (lf 16577781959)) (lf 13086670872)) (node (node (lf 1302559) (lf 1008923970718318646) (lf 1302559) (lf 1302559)) (node (lf 14027382927) (lf 882780299661443080) (lf 14027382927) (lf 14027382927)) (lf 13798732086116386390070) (lf 107214061092910))) (node (node (node (lf 7158066364012550996100) (lf 783705503086870544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 85221681332238) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827037) (lf 1153049058022850582) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 15944059559941) (lf 116553870213144) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400987) (lf 1071946881670430756) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 8707908129171172032550) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 46732801155093) (lf 11543248940) (lf 46732801155093) (lf 46732801155093)) (node (lf 118210990497927) (lf 1044949473161969744) (lf 118210990497927) (lf 118210990497927)) (lf 892973) (lf 878288799225069596)) (node (node (lf 1400995) (lf 139651399532616) (lf 1400995) (lf 1400995)) (node (lf 15101206729) (lf 1153049057083326472) (lf 15101206729) (lf 15101206729)) (lf 140753999134952) (lf 109955995164724))) (node (node (node (lf 10000375941) (lf 9371657637358869921808) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 1071941933398343700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 794717) (lf 17181229094) (lf 794717) (lf 794717)) (lf 3391803)) (node (node (lf 17043571204107) (lf 95667980976156) (lf 17043571204107) (lf 17043571204107)) (node (lf 12684984476) (lf 882802294390292528) (lf 12684984476) (lf 12684984476)) (node (lf 7047258181) (lf 1153051258790969392) (lf 7047258181) (lf 7047258181)) (lf 3441021)) (node (node (lf 47830836371463) (lf 954858784151830574) (lf 47830836371463) (lf 47830836371463)) (node (lf 57729796874309) (lf 1071986464089030764) (lf 57729796874309) (lf 57729796874309)) (lf 7449976913) (lf 1144021518205829148)) (node (node (lf 15503515783) (lf 747682759421771784) (lf 15503515783) (lf 15503515783)) (node (lf 64327403610133) (lf 91268994875406) (lf 64327403610133) (lf 64327403610133)) (lf 140204310388927) (lf 117658683621430))) (node (node (node (lf 4765048839) (lf 9664200720) (lf 4765048839) (lf 4765048839)) (node (lf 97318457409680) (lf 11812429872) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321431) (lf 134153572876356) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 26939175854093) (lf 123155772080156) (lf 26939175854093) (lf 26939175854093)) (node (lf 1441187619047702576) (lf 891820488761327684) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 8707908146763358076998) (lf 1892455) (lf 1892455)) (lf 89619861864464)) (node (node (lf 1261056275853262856) (lf 123151745286196) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 114912455598217) (lf 1153003977105915912) (lf 114912455598217) (lf 114912455598217)) (lf 16443662547) (lf 1144003926154002462)) (node (node (lf 15637717129) (lf 1130538755527983112) (lf 15637717129) (lf 15637717129)) (node (lf 65426915254355) (lf 90169885884436) (lf 65426915254355) (lf 65426915254355)) (lf 3514795) (lf 123156241842240)))) (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 140747891376140) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106505241) (lf 10067050518) (lf 48934106505241) (lf 48934106505241)) (lf 3522845)) (node (node (lf 13490004103) (lf 11543085080) (lf 13490004103) (lf 13490004103)) (node (lf 516147) (lf 2097179) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 129757942218856) (lf 123709958095056) (lf 123709958095056)) (lf 3408225)) (node (node (lf 7674638247921714299016) (lf 117658348077086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1026937276696404162) (lf 1062958374113345606) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1621353597059760200) (lf 109964249595928)) (node (node (lf 10551960982613777399822) (lf 14227767360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16040648847) (lf 7674737322161552801800) (lf 16040648847) (lf 16040648847)) (lf 17114783959) (lf 900815587818102830))) (node (node (node (lf 2483101701) (lf 9663873040) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 1130534357884059662) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810587) (lf 114360215797796) (lf 1810587) (lf 1810587)) (lf 3309863)) (node (node (lf 95118293049483) (lf 13422362648) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548349) (lf 792724804284579878) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 891809489148756016) (lf 1925351) (lf 1925351)) (lf 3482023)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (node (lf 1646665) (lf 1098992668690514000) (lf 1646665) (lf 1646665)) (lf 15906717868) (lf 89620667088924)) (node (node (lf 88255274414894044026257412) (lf 139652204838996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 123159329702032) (lf 81373255860236) (lf 123159329702032) (lf 123159329702032)) (lf 208914994790460) (lf 123156241842228))) (node (node (node (lf 13221666949) (lf 774698305040252944) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 891797948437413910) (lf 3288719405) (lf 3288719405)) (node (lf 761885) (lf 11811881008) (lf 761885) (lf 761885)) (lf 3375425)) (node (node (lf 96217938927759) (lf 900805692213329948) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362592287) (lf 936845489918836784) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 936856480538820676) (lf 7852564549) (lf 7852564549)) (lf 3383707)) (node (node (lf 118208171532423) (lf 116559910174766) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259970569) (lf 140753461534830) (lf 57729259970569) (lf 57729259970569)) (lf 7449747505) (lf 86865915314206)) (node (node (lf 11208532105) (lf 1130511267736879112) (lf 11208532105) (lf 11208532105)) (node (lf 134704470319301) (lf 114358739402766) (lf 134704470319301) (lf 134704470319301)) (lf 9408965512754617893054) (lf 139651063988278))) (node (node (node (lf 13355786375) (lf 7822320286348798918672) (lf 13355786375) (lf 13355786375)) (node (lf 133052920774802) (lf 13288128539) (lf 133052920774802) (lf 133052920774802)) (node (lf 1827031) (lf 13288276038) (lf 1827031) (lf 1827031)) (lf 3342663)) (node (node (lf 44533509398543) (lf 94568603549726) (lf 44533509398543) (lf 44533509398543)) (node (lf 175926223011888) (lf 107762542116932) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047274535) (lf 1071971067906162768) (lf 7047274535) (lf 7047274535)) (lf 954852740864573456)) (node (node (lf 1302683) (lf 1144024264971190324) (lf 1302683) (lf 1302683)) (node (lf 936859236700815496) (lf 107761266884616) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007157) (lf 878297596391964716)) (node (node (lf 1908873) (lf 10403020812) (lf 1908873) (lf 1908873)) (node (lf 65426780905495) (lf 108861583835156) (lf 65426780905495) (lf 65426780905495)) (lf 3293449) (lf 13422362691)))) (node (node (node (node (lf 1204359) (lf 1144030866671910996) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 738675560569667598) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287234073) (lf 8707655918795945803798) (lf 53332287234073) (lf 53332287234073)) (lf 3473695)) (node (node (lf 1138699) (lf 954858784151683096) (lf 1138699) (lf 1138699)) (node (lf 1548459) (lf 1130494776941264932) (lf 1548459) (lf 1548459)) (node (lf 140752589652176) (lf 135255768875116) (lf 140752589652176) (lf 140752589652176)) (lf 3539297)) (node (node (lf 10134659219) (lf 9371909846634584522782) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276495052932) (lf 1098987171132375110) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1908965) (lf 116559171977240)) (node (node (lf 999903581552459918) (lf 963886874261880896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1071978771065159822) (lf 1153030365385375752) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2023669) (lf 13087653934))) (node (node (node (lf 4630618117) (lf 85771570872336) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 747682760227078164) (lf 97318524477583) (lf 97318524477583)) (node (lf 1826971) (lf 17181212708) (lf 1826971) (lf 1826971)) (lf 3359023)) (node (node (lf 95118293049477) (lf 15033171992) (lf 95118293049477) (lf 95118293049477)) (node (lf 532541) (lf 936839992360697894) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 8781587024572645507120) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 954848892909928580) (lf 8265105209906579554348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 40136939708425) (lf 130852286480472) (lf 40136939708425) (lf 40136939708425)) (lf 8523735087) (lf 900827138327379996)) (node (node (lf 30239724199943) (lf 698134917183275016) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309199059) (lf 129751768203276) (lf 16309199059) (lf 16309199059)) (lf 2089087) (lf 10939269174))) (node (node (node (lf 1006706695) (lf 7379481334988652527632) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605713) (lf 1071941933532561430) (lf 35737416605713) (lf 35737416605713)) (node (lf 123160135106716) (lf 134152230699056) (lf 123160135106716) (lf 123160135106716)) (lf 3506497)) (node (node (lf 10671480971) (lf 954848888547180572) (lf 10671480971) (lf 10671480971)) (node (lf 8523341879) (lf 1044931880975925296) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1062957271447437380) (lf 15638241477) (lf 15638241477)) (lf 3539327)) (node (node (lf 117657878806662) (lf 7896161322331974303790) (lf 117657878806662) (lf 117657878806662)) (node (lf 57730333745161) (lf 78074452492296) (lf 57730333745161) (lf 57730333745161)) (lf 7047094321) (lf 107212987432990)) (node (node (lf 15637815463) (lf 1130517864806744072) (lf 15637815463) (lf 15637815463)) (node (lf 134704470204565) (lf 130851414065166) (lf 134704470204565) (lf 134704470204565)) (lf 3187075) (lf 548928))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 720923) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826975) (lf 17181491270) (lf 1826975) (lf 1826975)) (lf 3539285)) (node (node (lf 44533509398537) (lf 86865713987614) (lf 44533509398537) (lf 44533509398537)) (node (lf 614467) (lf 1130533261996294212) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 8707908152260916215888) (lf 7986798631) (lf 7986798631)) (lf 89620666875928)) (node (node (lf 10478164998020038606868) (lf 17046683700) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663051) (lf 127552476479496) (lf 1663051) (lf 1663051)) (lf 16443662549) (lf 900814494413422636)) (node (node (lf 11745468587) (lf 792718755963994124) (lf 11745468587) (lf 11745468587)) (node (lf 135804116164759) (lf 129752305074196) (lf 135804116164759) (lf 135804116164759)) (lf 3244301) (lf 963880284506996808)))) (node (node (node (node (lf 1335435) (lf 1144037461594194016) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1130511268139532302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 761883) (lf 1153035863883120662) (lf 761883) (lf 761883)) (lf 3195173)) (node (node (lf 11476787339) (lf 442392) (lf 11476787339) (lf 11476787339)) (node (lf 1564827) (lf 1130512369127571492) (lf 1564827) (lf 1564827)) (node (lf 843843) (lf 135256305746036) (lf 843843) (lf 843843)) (lf 3211625)) (node (node (lf 29139004465171) (lf 94562295382060) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736542807803314182) (lf 140750777180230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943819) (lf 123156241842200)) (node (node (lf 352291) (lf 1144031961552699456) (lf 352291) (lf 352291)) (node (lf 6510223433) (lf 1044909887320686600) (lf 6510223433) (lf 6510223433)) (lf 17248985321) (lf 1144009973803499566))) (node (node (node (lf 9463472261) (lf 711647909585862672) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 891797948303196180) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663131) (lf 114360350015526) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 774704907479523466) (lf 711654506521411612) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094009373) (lf 1062940781927301158) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 8707908134668730171440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 47830836387863) (lf 954858784151748654) (lf 47830836387863) (lf 47830836387863)) (node (lf 57730333745223) (lf 1130533264412213352) (lf 57730333745223) (lf 57730333745223)) (lf 140203773452463) (lf 954852741669879836)) (node (node (lf 10847144907794593103878) (lf 10402988040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929188018558074372242) (lf 936825694213242892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14093884494345342271550) (lf 1335350))) (node (node (node (lf 2617368583) (lf 9664102416) (lf 2617368583) (lf 2617368583)) (node (lf 11879702701) (lf 16845668388) (lf 11879702701) (lf 11879702701)) (node (lf 6510338079) (lf 114362363281476) (lf 6510338079) (lf 6510338079)) (lf 3227973)) (node (node (lf 11745353871) (lf 7822320292945868685340) (lf 11745353871) (lf 11745353871)) (node (lf 12819226783) (lf 1130534360165761072) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8560226107782356140102) (lf 16443547845) (lf 16443547845)) (lf 734172510832263184)) (node (node (lf 48929945346069) (lf 4295409716) (lf 48929945346069) (lf 48929945346069)) (node (lf 128107132035271) (lf 1153002877594271752) (lf 128107132035271) (lf 128107132035271)) (lf 7852679219) (lf 954852741804097566)) (node (node (lf 1450149) (lf 1062934733338279944) (lf 1450149) (lf 1450149)) (node (lf 1098995421161226388) (lf 82473304375316) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260675) (lf 116561319460928))) (node (node (node (lf 40133315338247) (lf 900805692213133336) (lf 40133315338247) (lf 40133315338247)) (node (lf 65424633258007) (lf 16846225512) (lf 65424633258007) (lf 65424633258007)) (node (lf 12986944728738600517712) (lf 135253889826896) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277145)) (node (node (lf 79724190736521) (lf 963857187447685150) (lf 79724190736521) (lf 79724190736521)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1071984262045827160) (lf 15638257831) (lf 15638257831)) (lf 94562496643096)) (node (node (lf 990878240020267148) (lf 13422362678) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027415751) (lf 17180983304) (lf 14027415751) (lf 14027415751)) (lf 69826975260759) (lf 1008900885470511148)) (node (node (lf 24741897609229) (lf 936833944040112140) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951382) (lf 17181081620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490065) (lf 14228676692))))))
set_option maxRecDepth 524288 in
private def p20646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac1904de7833a379a707c4ef1be5383604e84409c1703c40424e09898a371a703c51d0a511a9635285f09c0b15045e54e039b42020a1fcc2fd00f20fe41964e01809e0c4a5eac2d1073311745ea4395872a10cc1cc45f98d7a17e2322c6cf0c8a0a4a6f9c19d1be519a626a8d46863b0bd418e43e3808202521efc3df08520f8a18ac2fb062917ee06685fb0cd137fe22a817e9bfb10e421983fa9bf70bec02583129be337c40434df985fa1354025835b06251ad6278831e811701746f740898d7a1ad2000c0890002022a6fbc2f300620c1a6fac4f91b31367630486128cbb367432e44cf8062133a6f9c227037d37c62f8864d0cde36aa6f7c2f509ea0fa4190421185c611e409c420f8422083c1564403880618c210ac215017937b6261850e9bd7143c6f4cd890d39379e11481be899f0bcc26783c3060d100e326866f063d10062008431080537961da83fe9bc7159426f84be9bc30f141834d2985f634a26ecc2831bb1377e27a83ef064137766e3805d0d46021c2f7c68b0bdd37660ce8dd88c5718ac2fdc6b70bf5376e007800b02a1054e00581529bb313bc03181c08c071a9c3014dd7875636026eac58f02a9374e0b5845d05ba16ec68b818c9ba311bc19283fa9b9f11446abc467091d05661708d5682ab056400b81549b9b328461b827717fd372e5ac8b7b04ee2da26e4c2cf08be30ea299c117026114be228848e894f14cc253852e9b8f13b42874dc589c606ca1e8c3d10881370e28e85429b83035c0134dbf894a129c2a14cef99de33ac2a28cec8d4b19343524dbd89b6351a6ddc4ef00ce36e628785d78bae1a720d5c19b006a08240d54db7813603826d9c46f088132de04d80bc996732d465b85451965364e1498d930d8134ee0b78d3b088114260968db28393069428481c8892f109c24b4db588d2123c24bc42b07210c5e17d8451062d125624b842709291b4e14486bb8da6190e35d86429b6711540c0419785be065a0c1c16d030536c6236848e9b5f05cc0b680ba9b3301746cc4dad8bd6175e2eb8665063d36ae27c831f85ea0c7a6d4c2f500ce0c826d3c6230d671a9c3594da585320a9c10c4da3834a141425f4da18c4e17aa6cfc0850c3f187c6cec6bf0bd9366e313869c9b330bd418f80850cca1af42f54d978d8e19d635d86749b2b150407083928ad312fc2d585690881364e36786449b230b341734d8f856e16ba182c2f30609363617a831a9b1718746c4c6bd0cc9361e0cd81aa9b0b01ac04a45678b56159a6c1c5f70c413606234848e8acf159c2204d7f898e0d2c28745cd8b9a03d40738bce8b9b2eb40778bb2818711e417185cc817f02fc00680c2987730ec2404d7d82d60b5409e818c9ab30b342734c3f856e111c22d8c3d890630ee17581958d261a5432b413982de0652099c133001e04e22edc04f0621176600485db0bb130b604e80bc97ab120c5e9c5bd179b1b3434646058d7618125e5c2e1000d19fe26b830e87a713240d543cf879e0f4c22045e185fa0d7c27e832c8b9f013c09a44e7856e0baa11cc6bd0d3908de2f0867f0831075e0fe8266839705b461d407f822e055a003c5a90b9d001600380f100fe016c02e805700aa00140008bcd189630f411b81a50392129425784e709fe072c6388c2d0992143c34f85db0c3e06ac0fe82090a5a31ca003c0f300b6015c0038c3f070e2f1a003c0f101e6015c02a8d55000e313411b8bce800f01546aa80f101e6016c02e8057000e2f2c6ac8387070a075c12f8bd717a615145ea84db0a65001e02a8d5500fe015c6be8239046e075c5eb800717a535f607880f300ba015c6ac4d7b85f60c5a6bcc2fb034601440134d778966129418b4d75878210626b9c4db061d35c61bf838307ea1102517ca2f145a11026b7cd6b0d3d35b627180510625198634586609ad71afc30f4d69878a22c26b3c04d0269357e353867e9877110414d81848c370e1c1c282468bd3186c24185e90d2d18466af861097972f2c6248237187535960d281c89ac7045c0a842ef88a60bba6b0c1f704be091a6afc6cf0d193576097812d004d356e1c4838f18d9353e6a784829ab331345e483871895065e23b816f01be065a6abc5a908ea15042e64d55834a142c0e4465f8cbe17de35b85f6800f13a400346018d4e18026a9c6bf0cb919e636786789aa3182434746358d8a18d26a7c6c30d1d19f634a867c9a9b198434586249a9714641ba4007800e000426383050a1e352632e86bf0d3d351e28e852a8c7b18f435d86c69a8b07dc12146ad85da1b222f2c5e50d5934d615f8d349a871b343604d41834e06a41564d2d859634b269fcd3105d134f632886098d8a18222ffcd3105cd179e2f385fe9a7704640ca4d3985fe0c042204d3787660fca106c527041934d622785270b6534ce0b4844f02ed34c636186509a5f04d40bf4d2d84d20a22695c44f0b6134a626f83149a4f1874313c6bd0c4d19662f486588c731abc31c46378d9e18da692c117004d348e0b781969a430ed41ee4d1f8ab216cc35586c38d8a1b0a68ec16b04ba0b3c175818f1a37193c68cc6cf0c21345e36a86198d2a1862366c6cf0d9934561758d138d9a1b3c32742ef858a060a176c5e70c1906060b6818085170bbc14582ec9a2305a422482b502ed121e0b5845f059e0632242c487083a1212687c2cb05d9) (ReplayFast.packedGroup 6 0x27c2743c0871d0e01744f4838713f508de1f482371bdd3b862238d3f0b653b7e165828505d23b7632186528a3f16b428f84409db7069c0d2824081431154050809b08820a6c0c14ed9889218f276bc14d029e009a76ac45d02d2112431d4ed38892365c6a884829da310e421983fe9d9f063c766c61109013b2e3668d1905ba3b040c78535018a0e6a764c3b508de0c946e883fd1ba715f409d8dd29b2f0afc05481788b6b112c2b985b51b2e3b1e1d98409079912de25b857a9d8b0b84124c58f08e2172a122c249053a0912761c58f1bd53ade2a085d29d573aac2d94d139a2616ea363ceb70d8d3b0616e84650b793afe2298dd69d7b01dc6b14ebb88a23a5275cc46b0ba2124275bc6750799128e2f184a29d6b0b442dd4eb383ee034c1204eb1857a15cc2d84eaf83ee0984069854105c2091a756c5370b793aae32386c89d530b9c753cd310b651aee14486bb0b7509e615e82790b613a9622981808bcb0b142f246778c1e19da2f2c4531d1d156e2f2855a9d470ed41fe4ea1816a05f274fc3ab09293a762288dd69d3711a42484e9385be3a4a31ec12302ed09e631e82789d330a7410d4e978b0616ea74ac46709213a4e06786bc9d231144248467d8cfa1b52747c0b503053a3602786c49d17114c0c14e8989a63932743c05701d6020a742c4d70d3134960388d249d0713e40df4e819c9a03c46cf4e7f80e61412149c4c9005e17b42f58d6b0c4e0f4c0d68ddd057207cc1494e7d805e03c46cf8e6a9cf711cc09c4005810e0014000429389de016c6ee8e1b04d20b4c11a8639052539e6277850e9cef02640dd80cb0286176273ac02d069a391a732c4e31cc939ce26882770106187c0d64e71822202fa737c04b062139b60758d989cd713247264e6989c601446bd4e678056366270bc02b00ae385a732c0510629180630081ac9cc708c46ee4e6186b237ea72fc4d31c8d397626b83651bf534a60278d289cb713447264e4f89ae393a6f3c4f31bcd396627986869ca313cc01580e51ca1395e26983048c0318040954e5589e606fa729c4f300b603b4728c231010a36840df4e4f86b60c4a2f9c5d50be602b2725c05f1c95393601a82031b0d392e04c80e70c55392621383fe9b670ed46d94e1f876a387a723c3c5060d35361a58d4c9c8b010c10e4d4d89a6361c6a683069c8721c4416813f108508de11b866a9c8311bc1fd46018c02188a717c4ef1c5d19062ef8641051138fe02d8e129c7b13e403382290c61141611f85051ac90f5603283d49c77120431d868e8bf7018435a822b0bf507e60fc84be9c7310dc21f83929c6f13547034e3587ae35ea719c4af0a51197e2658099006e081c056865f060938c66c48daa9c5f131c28746858a3a1a12716c4c50a1d38ae2ab8c2e9c530114707462b844e18aa707c4d706253826219848e9c0311b40c94d2987ae34a26f9ca9d153e11026f1c4770325378668c818c9bbf017c7074ddd89de06fa697c50306591b3e030866e8c6318c46d546c589b60c4a35fc43108720e4a35ec46d1a451ae62e884948d6f114c0bf462b819a18ac0df466f9b5613e411386318cde18c40df46af88ee0b8c69146a78c020022285c50b06591a6e27e832c8ccb360423486648d330bec700469586863772349c16d1a5d0836160820c8d170cfc704468980ae383a343c05b1be51a1617d8de28d070bd46ef43d383360f4a0bbc16902ed06260b58188831f05ac0c741af833606ba0d6c19b035905e60b48178831b05ac0c6418b82d6062a0e1c19d038506ee0ce81ba86430bd419041bf833a06fa0dec19d03790c8e17a83228cb70d2c6f0460f8cb6183a323c6950c8d193634a86928be319342f846338d1618ca2f1c68b0bc51a0634586808cdb1a2c33645fd8d5e17f231dc6c50c75177e36285de8c931b3c324463f8d9e18fa135c6a704d519ce35386b886f31adc1bc45f58d7e17d22eac6bd0ba9128e34d84a28ce31a6425144258d121092324c6830849191e34384248c771a1421243798ce20de2319c67306f10a4e32482928bbf191c149426b8c7609aa0fac63303e900262ef80088bbb177400445d58baa00222f1c5e30011388e25b852a9bff05b46ff46b580c21ad2702c4531b61022e1a0808a9b8b068c6e241ab899a06aa6d5c0671b55176e17d85da9ae70bec6b9467f85f619fa177c16d05dd15b62d5856c83f7069c0fd45c98b5217222e5c5a90b9505f60b6817c82ff05b40bf418582da06120d9c1a303650c4617d8310865b0bf4196426f835209ba1dfc301077d064e0b78192833305bc0cc4d2b858634aa189c2fb06250c3e17d830e9bd711d470243f98a0e0fe2061c5a90185355603d8d549adb0bec6b6431b89da0bd46f5831a9c430ed41fd42238696388a0e0c4ef033a38840e0421d843a0a5c1114de180763782713c4270ccb10ac1c9423989da199411c8dc68c97136c6fd460d8c1a0a4c34a864a8c6319343184e2588520fea332c2f50cca0c841f28156880713b42014bcb88e22f2a2ebc4ed0bad388e01d8d7f1a923782710cd9b0a1d36e626384ed1b71387e23783fe9bc30bcc2638de08d4b016c28786a51c25384669e82e487ab0bd470843d187aa0f4270ec19d046206fa183c2f3060d386e0ce81c09c3313b46d64e1781ca02120e4c07703913856276831e9c2700b40b180869c23)) (q (ReplayFast.packedGroup 6 0x1b642ec465f806e299c2828621010603c432f408382e605c46bc8a6713f217ec5048031010518862828a67006e153433189f1141200bc041c38513f63bb404186208cc7299c2a68505006e00ac07889b7070a2a12282ca670a0a19862ab89fe8a0b141400184dd1c0e299c2ab854d1655141653380370cc2001432f85050cc638ac53349b79dda141621f8437085e10ec6f98e7d0a9a016c02b8b131566141451046639cfa153402b8b37071e289a330c0f701e227fa32fc02b1dd9188607580f113d117ee2a68a668bef10fc21b8390806f299c01b854d13c50c8604c80e70bf500de01b89cd14ce0c842ab89d486430e144e883891b7201844dc4037936e299c0b8817306410016533817102e600dc00289b7139a0c866bc89c31cd615346b589e30d3e05cc0b88d79138613246e3865e800b00145354053870a2b9a002ca6700060a9c0b8829902da05cc6bc821900a627c401783210d4617bc002816102c627b44f58533809e14ca190c17302e235e44f884c90a9a371c2ab8a0913f60e144ff405389b6014c0b981711af2136c2a68d47154d088e6b783e0800b3a1c00240539cd639f42a6862500ba17bc2ab852d00a6147458940058002001407b89fe806f299c01b8002809b01741904037806e17b42f78d530d4617dc6bf4037806e131c0268d530d3e15346bf8dc70aae13bc02989fb16262acc70b8e7f1441014e02989ff1656385c1c78a2480a70e141c38a091c2e28b2026c031098e0c0c32d830707820134078808500a6016c0b68133146d014e02680f1010a01740b88173034a07341118a3f00a61882111c16d026501360b6813313d500de4db803709de271c0e689c31cd6189433085f6806f00dc263817102da143c111869f137a354c6b583071d120f044e1804d026d197e4e885570cbd188617e80268bef13bc27684eb09d2155c31085f713c6274432fc38513a917de26785f70cbe2d241c28b2e8cbf136432f8e071699197e26c85650b2a2d3c562851d1b4517de58d85f7163d188617e89d116362c7c26785f78b2a2c5a2f8c4c709922b1c0288a98899717bc35183e189d6143a08ec4b90a51043626a8528812312bc298400394ce2a0c2f88299054e087c3318003021a024421d842f008a01041ed811d040e132c496892f0bee290c1f08345147e0e1452045f7878a29e2265c04514d50f86199892c821b17c4331800305320a9c10f811d07c2081c1c489b901ce043442843e1840e0a64153821f13aa03d4552411d936e011402180411392154c502811d0b3e283a08ec9eb13e227e4217843b141a0f8450340038cc6000c08e89fb070a3bc208ec0030cc617c42fb89e9023a0d04501411d805203ac02e80850bda354c6b584cb13e2133408e44cb82e205cc6bc804d13f227ac2658e75140517de01480830aa628141c489ff067a01740428d990bda126427c8d6b13e6074408ec9c91b0e27c2041c0f7071227fa001c6630be2000c5568adb0106154c1c48a2a8107017417a80f1040e00a404c85530cbe2bcc028804f154629140cd81ab0c3a188431285d50bee17bc055811d0105197e07883370cbd2b6e1c2855316192afe1aa838f16192ab6078820700fa0a64153821f154b044c4284003840e198c2f8802905320a9c10f8aa5099a168c55f800300ba3a0419b833d15d62cbc0278a4104ee2482001c5a301e2081c03e802905320a9c10f800310a2043c1c78aac8007133472686210bee03c41038e81000602b255fcaa5099a393431285ef0cc617c40148385157e3a0470b805d0712288255fc5a3155a0d042d28b3a955b0a6410382a7043e2c5c217843b16120d34573804f147e0f7413b83c712452a9610385f105320a9c10f817102e62a946bc804d02da230c490842f08762ab409483db125d2ab651e8519125a0d345214aa58b4a2ab232ec3050cba0212503c3c904ee248a4efc38716551e5e22f8ece8cdf016c6f346638a922a122f8c17102e619bc33181a30be2009c77b8797040e277a3cbc2a7053e2d1c5038243157e08a43cb4a0783a2153459e466385320a9c10f866313922c3a4efc549141127264e48ee3140d2726101820715491dbe3b7822b044e2b023b7c43f086e10bc21d8a19045228ba331c299054e087c56d866313ed19be14c82a7043e19bc56d89f70be2198e54c8209161d17c64fb8adb05320a9c10f817102da05cc0d18d79004e2b1c17e84cb006e2b2c3bd873d01521bb43b787f1060a024c33189c90be23ba23b7c335066e2b5c0f389c88cdf0a64153821f02e205cc4ef8af51de61dbc0d18d79004e0bf477a89f313d227e44fd805f0cde0cd419b8a0503ce26da3b7c29f05320a9c10f89df1de6090457a8ef513e627a44f88227040a1dba77bc299054e087c5874ef395ea0a64153821f1de63bd61038b0e9de70e24778c55513fd3bbe6d080849dd70b3c1744b0f82e205cc3bc877b004d2bd614c82a7043e05c40b98af5161e009a773c35d06b607c2587c1a3154a281c101877895eb0a64153821f140e2bd47758aa495eb12ac0d949df82e205cc0d2802705f60bf47738a0715ea2c3c01b8eeb154a073c0e889df167a03c41a78eed89da3662775c2030ef53ba602e80849dcf3b9c102877a9dcf3b9c103877a9dcf27c40e8855314093b96504854d13ed1dbe0b881730ede1db40134ee3840a) (q (ReplayFast.packedGroup 6 0xf5c5508a49155227246cd868a816705b40b980b3017e038c05d40bf8aae02cc7768a8302da05cc5828daf0206030451081fd042e015c54e80850c3e0f4a059ca830a3a02fc024800b03fa02cc11f8d6b07a6297211fc23f0cce3854538423f82e605bc02e805b00ae2acc510823f01c102fe0248047009605b40b780bf01c60c7c2f6808500ba01646ed8a4e863f2a0c6b5831f147a2a6c26481ad0a5a09dc26c8afc863f354c7768a3f0cb62c22041ca8302da05cc565805d01060c7c04285ed0bde35ac3518321018217c46e34321950607f410b83d315310c7e0b681730641020e02e816d02e6038c04180290175020e071816d02e602ec071831e806f032c01b80e301062b2c02e8daf00520c7e276816d00922a6405f81fd063d020e071816d01060174276854d1b5e02fc014804903fa2a9c18fc3d31b160c7a01bc0cb0cc2213c01b49ef83fa0302341c16d02e61a0c05d80c1020627ae10b8c2e909f2a0c014802f0a9a213a4f4c43f02da10dc217843b02e6071c6f9484f82da05cc0e38aa68d0705b40b981c7142d19860658a8302da05cc54a8321805200bc54c81c7842e0302065c003038e01cc19080cb13c62aba065c003038e01cc1908a8301961984341884f00563b92427c4ef0006015400280850bd6189c6ee884f04523664565484f89de00146cc8b128d07000c02a800515ae281455e8b410056213a330ca030cc22b8c586466186861a0a190c1c70712000c0e38073019600141908661161a281455e802b1be9198606581c7064200144f484ed1b3200ac33089f693d3032c565855716090c8651b8b2706862c120e3c0cb000601540028a83038e13741908b0d159628844fd80990d06385c2f585f9019a08ac342ce0716251a0e197834f1ada2b9a190c00300aa0014190834309da399c276834313d236b44f74305898e0c12190ca8315ae28ac5028ae306422d040e384dd1c0d071e065800300aa00145418137140602142f68d6b038e1a0a0e2c1c504811a0e5868acb13d60f4c54e41c7800a04dc54180cb14063bb4001807d03e2071c03b800500aa04dc54180cb140602142f58d890bda35ac00c8ad7154628145158a551d123a04190868315e613445a08b450d0a2d0a501cda514062b8c586834f15ce36f40414ae386860d045994add942e1ad45534a9594062b2c56b8add09d23662065c00300fa01ec06581f094372b5c1a78ac693f313cc6f381bf0462286a065c00300ea01ec02a80cb070a29444fc8add158e2abc50d8ad713ee0d3c72849f993f22a54516854d14552a564f785eb0c4e278c3448e59168129461ac8d6c93f30cbc6b689f913ff2bcc1a68b328197000c0028ae3019627fc1aa8357164527fe59383531665032e03a807900f601540658a0514aa28ac55e89d11529032e02a807b00f201d42ab8a2514a227fc55b89ef0056026411380ca93df385c4f74ae3853e000c03a82a700f6090403c8a83155e286c56b89f7149a2b3c01583551ca6385c56e85eb0a3a140c3138dd915c6150c2e08ae495b7353c2d94abf956e089c51246638cc62aba524c4db05f62a841ab81a5087e05c421b842f087605cc0278a45004e37cc03b84ed149205841f583d50cd6357c6ba8d7a955b03fc0828002954b05c40b984b90976009a300c4d104ee180254ac02b1c2e0264065c0cb0bd5294e153829902da05cc05d80bf0092086a522c17102e6069403d80268bab134c01e81bb9b3e361a0a1c05b0109032e0ce85f90c4e06fc0dd80cb093e050c2ea4a4388ca063a51bc33d157d283e5678b2b1bce2ada506c44f058616ca503cd1b05d1280e56b8343159527e61a7835715dd26e6207813f14a51a9e21f8437072d04ae353812a8bb3163c1fd40058006299c4f780e701e2285403489be8007000c14c82a7000a176402189b893e327e44f8833506962c224fccae715e60cfc57749f193e22c322ecc17102e6176425584ad004d17660b981710bb2009c25c80030a5a0014153829903c608622ecc003054e0a640d184bb0bb127ce26d804506ce0c4a4f8c333166527b601382fd072516d609385b493d710fc21b842f087627ec1018df293c72af42a68ac093a328ac1138abc939b2a541138a16938f12b44e349c9952a377c55149c7897614c24e1c3190bed26f64de8aef06922c8a4dec34d06a62baa4dcc219094d26de26a82a50876147425f85a30b3a15b2427c0851b42379a08ec05b1c06379a002c005023a29f2331c9f315822acc1908a18823b05cc0b88299054e198c10c81a3000613540d8811d004d2126015803113f11b6636c8253049e213a36cc84904b22152315c05f0c55198e2538002815b360c056465f9a4e06fa2fac5f506820cdc57745f595ce0d345844137805e00ac4f8404d87ca0132002c003054e05c414c8173000a04dc2fa86211af208646de4621870a18841a7834300a518864e88335139917d600181370a3a00141538171053205cc28284db1af2176610c85308a0b14141a7835515d514164ea8347139904de533854d150900de7768082800b00dc53380050243153459b40ab80ae289a041c54d162500de01b8a670a0a188404180f1005605cc0b88d79000613740d1816d0a3a197c02982f3098e0e241c28a210132015c70b85ed1aa617d418383c10a5a07f40d880ab004e04dc51f81210252) (ReplayFast.packedGroup 6 0x16ea0e3c44b024a0b0c0bb41c588c23a5a0d9c45d090105ce09e8486826f116c224848082571b342de85b9084609f4322411d813200cc095410d88c604fc0c6410388ee034469140dd88f20b8c2e540c1832a120a05fc44f02f102ae2e8846b0107163c2e440498092020a047c02f09921a52046c05b1bb901ce0278e3480530d8c714400584ee06b2000c001137e00140148069155900a654180050052023419780c102e210dc2178173000601cc325848f011e0bf4522802714ea29ac14f82a704820d145698a271572089c1cf879c811f023c5848b05068a2b9a047c08f15de0ce4575408f86660cc4591406d94d629e41998a7080530014060843f02e210dc0b9808d000601cc04989ed14ce285414f81a51db61e341138a60800b03040028daf000500160478a83054e10dc14f843b01ba000c002806f00da01a4035824107fa00a405f810315ae2b2c5268ad301560fac438410381ba000c002829f00da0a9c0348241017e00a40378437087601ac1fe8a8302de27440558e431496089c50940ab93e227cc055833b06a22c2205fc06f086e10ec03583fd02de215c42e883b1372209a014c0dd000601bc54180bf00de00a206ecdaf0183002c01f80028167019c08e40ab957e2b3a039c1091b5d00de01e84d31b0d00a621f843700d20e6a000c00100522a0c0f28da5094d00a6014832f1506192c00085a514d60d3459d402994ce00a45418001054e05c40b6829f02e601cc0598103006e0bf4522835f070e09041c2876f0f1a009c02a8079015636bc06080e303fa085c0e240ab853e0a9c120876f0f161e3c00280850bda17ac31385f9015627e42d28ac4815710fc21b842f087628245608a2f1cee295a039c073006f00dc5384073805201cc5528001021a2a0a039c07300022a0c6fc82fd0052291453382a702da0a7c0b9805500ea090406e81c70155037600c84fd05fa135406e40ab815604dc2a78aeb141e00c4777413782da05cc5538af913de1752039c13714ce00dc001800500aa2a0c00084d513f600ac04285eb0c4e38e40398ab31bce1a1209bc003000213f403a80030032006c54189b70d4d037628e854301ba12fa01bc001006e06cc0f28136836700dc0178a5d150600a40b68173038d040e017803102da05cc0598849038e2a6a01bc05d00520004541816d02e606cc01b823f016636bc08180c101c607f410b80850bd6362456e85d5143a1ad457c423f806e270a055c0f70155071653585d514b906ce54180010632000c05f805d000a02142f5862714ce06cc0ed83190cc61dbc74141b380ba001404285eb0c4e000c0398a851bce298205fc01900361354153829f0a3a13ec25f80dd0a8602fc1c481c481bb10dc14f82a50876162c2e5859f0ad902fe21f84370a8603741c940b386ca1b12014ca670002076c0144037950638dc0004029817e00dc54180011c6e002c001804b15622acc19b8029158202cc2788e6d143102fe0058003009600dc2fa8a83000238dc05f411d89f218c205fc1b50052002c05980bf144238f451640bf80b603ac04285eb0c4e36246f38dab162502ce153829f0486000c0b9816f0bee040c07040378016000c00080bf0166016c27e8049008e012c014801100262a0c26a89bd006e047451a8a4101ee02142ea85eb03fa189c6f38669148d047602589bd00b601240148a83023a17b42f58d530c4e379c0d980f7047e39d45508b370baa07f4334423f80922a0c2698e37154d06ce6178e5f164504760428e1301ee2c8a01bc9bd00b62a0c51e8a9b15d62bbc01b80f71c26047473985eb15f22bf4313851d097e159458084f70d0e0e3c50e412182c635a2065c0cb1052049441a40cb8252049c41040bf8002076c53040b3801605c421b843b02de17842ce815107fd014e30d8d54806f058c577400180fa2a0c0658001065e192c50d8037069e1414310823e806f00040658a83065e192c4ff400194fa032c541816d02e600dc05f8001005200c401780b301820c7c4f54001817e00dc06580010366048417e8319148a012c0298aea8367032c01b800105fa06cc522804b158e08fe2a68af88367032c01b80bf00022a0c0d9831f1656153456741b3958e2ac411f805b158e287407581b301090c7e26d8e6083672b1c3b7831e800302fc01b80cb150605b40b980010366002c02a80750be20e146d780c101c607f410b80850baa2a644e6831e8be32b3c2f88ab68367000405f8037036604861c28ab700b604841c2838f0be328940758eef0d1106ce00080bf006e0bf4065807d03662abc02d85f1009207c22f8c17102da05cc6d780270182038c0d181fd0baa2a620d9c23f0ede06cc02b831f064303ac042431f8bd6189c6ee89e2847f03140d9c54d0365000605f80370002299c18f80eb047d0c7e1c78385159e02ae0758a248003032c01b82fd148a011c05f8001147229042a68385148d000601b82fd148a032c02480bf00fa05b400085ed1aa635ac32d80ab071e0e1461783d303fa39c2090c385159d02ae0908ad280030214000805702c602ac1c7823f8bf606ce21f8437085e10ec4ef8a2e817f155c53340b395361374041c217036500de065807d150600dc04180b3005200c4017802d13d202fc1ce816d02e6030410b8a9b06e6192a05fca8302da05cc34180c1042e2a6c51a84db1af6)))) (q (q (ReplayFast.packedGroup 6 0x14fc07580ef16e52b9615a8dc895c711d400382e307f204e256ecc4f18f2155c6414ad799ba33ac1a18b988c43136c3104a5381d6039c5a9400394a6000a074cad701d22ecc0728b7281d303a40768b528c2318440c64ad7979e2eb40798b568a7f2f2429f8c4c95a7117c766818c81eb03d45d980f116e503d607a80f716a518f6626863d16d912c619684b1077d2b3e1da8db306fe0ff2559cab307b52b2e115822718852b1e698828a94e30adc2ff8940949f120c308818e948310e41cd486f882621ba2f3c5e70515186e00a861a944f115418f428585b205ac14245778aee293a41ac0d10d5d18fe16186090d8602fc41a80a314810a1668c863f0c8a0624116828489b3350c2d944b789b212dc29449cd8a4e10ea3b7c9cd144e056453846a78ede1a9a557c2d5155d187e043861f1b0d2afe22a8182801b01a40068094939b273462d4a2d80ee35924e6ca2702b2038c13381fd03a6077c0f581e9188e30dc64a8b7f005e13bc26483d31ad61a7c287832f0746286a48acabf14591dbe48a876e836306c44e64ac585c609240ab4a5d85962972560cbb116da03945e44abf803a005c0704abd89be15ea2b5c56b04dd2a9e68a81c4847f115416280b7047d16fe16b85be84670b6c1194a27936a264c553825d144d2ae6237829e954f2ae412f8aa69573264c12e8a2712a625d44c982b105a20974145864f0d9a14dc2dc857d099e107432886c303d616c42b785a6956f0adc2d94ab3809632da1dcc58d07720fea2b4c4551b65141e28385689563049c7634aaf8c2a190c1444aad83e60ae42ef428984d20a22525c46f14961592554c6c30b5e082e31a85df04e2082a553c4a70d2a3262330c661086d0a1e13482cb13723b741434aa59a3626e2551c3890d5d2a86091813117d52a7600f801901c12a6e2c78de49483148410e4a3985ba29022b6c2d114710d861b08094877b0ef42b64a9984d23b7a54aca7d0b7909e62b9844b024e09e2542c3af072516fe23085be94c334cc695811b14c11ab652b86ad06bd29f6161888a94eb287421b4a7184ba09544a546d382821b4a11ec0c3047a1aba27ec4fd097d29862b78d208da70b5c2c186d3038929766968edd05c9295e15d844d025205da52ac6511371175616a85d4949f15e425f4a4d86020bec1ec453f81da2db229dc53b0a7d292e1cd8325075d292600a800b0179291e23282dd0319290e16e8a42948b376c6c24a4185d2346c4e14a3f8ba6129c64c4a3d881e26724dec46f137924560a0813d122928e644585bc946f069c0d28242946b0dec6d945bf8b0616fa13fc2d708ca085c13f818c945f0eec2204a2185660baa424c807109118de2be8404894728842d9412b85b618dc09541b985a20baa0dbc1b9036e128a516c07102a128ae2398198944f174c62d4a259a6234aa07ec3a301f9288620e85bc943b34f41744a1b875e320250cc1f704be086a50ac44d1429285e22682b5142b04940bb4a13858634ca42ec2dd08ca21747604a0f82be2d7a504c13900e2348a502cc39179208c462a4a03884e10ac1cd49ff80d605424fdc32508de0e424fcc03f0129003600680e0823b0f1c08e49f788c60b740e2814910b9277e16c89de93e332146438545190527be035815693db148452949eb9a2e133a4f4ccbd1972151465d49e3865e143a4efc5370466345c76049d188c2133a4e6c0b7043127262048d36851304f414449c388ca35f24dec6bf07f926e616582e8936f04f460549879b4e15d24a0c2b70b610dbe192836e920302a45d848bd8afa37aa450ca931a81197e031865e911717d436b4871864a0e5242ecd170319215e30482570ca20baa343c6ad017d18ce2a0868684671194319412b825608ca2f3c5e701f5213e29381f30415212640580269077384469940db81b6370241ac44f0b6520a616c818e81b3113c161882902ed035606c80d490531ab469548219b6e002c65b478f9a3606223c6cd1b05d51e2e16682cf11e90a8e12e81fa852f327464a8545193107e61518297054e07e23b7c8bd0292222a06ac0d5004d1ad609c8d3b02ad1a9e4508987027e240234ac52712651a2622788e68d0f0b8406f8d608d0b163c5e545e78bce195a331c1810cc6060a0fccd4103f20ab2341c2cf0596240232dc2cd0cb5198e02380bc8cc334f414545cd8b9a2ec462680e91791196e16589408c7b03cc5d846338192063a318ca071af918860258d7a8c3700740ab41fb84ce316a04fc09f03f5001e23c82e3000d17ee2938c528a7f14fc25f45f784a2356213ec45504f917d632c82e88be334ac08d856f07bd139618484e48bc3118c0c745d58292118c0c645cb9a6a113c3568d968b6b149c64c458b8a4e331a2b2c46f072d142e192840082430d3409040a182da0282282c2b71dc113ee01e8d4c89ef0cd46dc44dd89be0c3a267c2db1d5910fe26283e0800b1344002443b857a16d221bc2bb0c7910be1ab8e3e8847016c731403b8076391a10ac04b042909ae0d0826a83eb067c0fa437985ee0de21b4c2f70c65085e2328216838b0b5c0e240bf858602fa1b1c03d1cad0d7e2258eb086630d34267431f858a3a3a024c4dd009101ce26f807286330da4714407b80f6142a152c0511b890a7e16e8d190d9a119410b818d0afa04ec1ff427d8302060c04d8d5c847f04bc0c2421785ba) (ReplayFast.packedGroup 6 0xea400986db0dda17c422c847508de11dc06c84831316203c402875d0d1a14942918bcb05ba101c1d9857f0b021e5c3248671018e0de22f8c68709c2004c227817505f6282c34786090d8617c45098d2b08ae1ffc1e38a0094170bf4180848308b6117440285d9101d004e012801b002600844244a0195e22bbc69c40d985f61164343844f084e0364241868f13af17c43ff40d98d0e138417d83010f621ab440880d9149913864eb84e105f612242458a6d14d634e24f1c68713af0bec62f46878d0e1fc24e5c2fd05fe11dc4e543cb8c1619d41e549cb81a20e4a4ddc2d105d11a1e1ce82fb05fa187e28c836c8be3182436185f11425175e30486c314260f24695450785f60c04228850701b30f6c2b7811b01b1141e17d830117990f163438a0c87870f0c1e280d889c30bec63544cd899a187a0ddc05701da0d54042405d80ba00bc0dd443d8582149c22385b286630cc46418c79067631ba1f5c3eb181a0fb463a43eb87d60fa4609442f885e2fb41e18bfa885f0f1c1e28c66880713346894331866231ec19f8c6c86630d4419c8c70860f00f41834305858634fc5064303891e174a155c0611c29019e0e68066846f175c345406794c635a40f182370606274c6a7823703c635a4155869d0606274c0338d42860708dc0f181df139635a4155869d0c4e377c4dd838f046e078c4f281df139615346b442ab846e078c15589cf09c635a427785ad060637b429489e0860708dc0f182ab139e0cbc6b642ab83c6077c11b89cb1ad213bc2638d110a1e274c1a3854d1a9a275a11bcd69046e0aac1a1805b08050aae11b86270d3a18bc2f786291aa635a40ef82ab060610bc6984303860a0aae1558303087a2b2456a833115c110f657f8e7906ae0d3c2a68d60860716ac270857b0782168458184c7069e37da155c39d0606278c21e82ab0b42141a4f1c4ef13c635b2286c553162110be2178557159910be5688b070a062cb2182c30506aa0d3c5764305860a2b242ab8aec860b00c4182423780b635a40ef823706ae0d3c1a1842e8a0f2c7469d8b20887b13145988a51163110be56a8de71ac108de6b48237087a16845818031085d10f66b48237087a141c02d81df1ad208dc534869d1bce377c57d8a1f071e38c457445079ad208dc21e80310d3e354c182443d95fe39e2217c4c70b5613842bd83c1060e352473c423783be08dc53442ab89c616ac2bd83d7147610bc56a423780b635a46f382371a5a08dc6b4805b055638640158553087a01242ab8a00887b155c59442ab9a62140c699423780b6379c6b48ddf1a6208dc34e86a30bde00ac1558503087a0e24511443d9ad2016c2eb82368557138c5058e611c622c5211bc05b1bce34c427182fb1ad207940ef85ad087a0aac21a842d034608dc2808507162a2ce43458597169508de2a98ddf1a62138c2d6850d0a0608dc2948c968a1b34c4528850c846f10fc698805100b614346bb8389078228c41eb8a111a2e288c0b182369ad3079453f44fd8b5a16ac17e84fc9a77140c6988d3a9ac32c2c5788b390a0634c26a7c33f13b535361c289e49a87362470a4d3b870a2bb2596c54d165934de2c883fa9a67155c5834b5196a20cd419f8af096a32c2c1a58ae8963b15345a84adf9b562c72415c25510552b362a58acd0a062b7a698c5ad0b56068c17d84e3097d34b62ab8b2c964b2cd44f98b249a2f2aec56a8ddf14512bfe26384c515fd344e1028d869a23131c19a8dc6864701941f7832299bb0dfc6d9428d859e0ac413482e5050a193a11ac2cd04a60bac1468234999f14dc1cc4a4f874a03245274cbd859e117c61e4cbb8582149c4c54a4f88be111c527461f840a187a5cbccbb197a2e5a666c011062532f6666834d19c932ee65d8ba3066e336265dc33306822e32034c069012900ae0158e0a996f00bc0424c5589f236a20d7c03d035d30ee171813897a738446884bcf85a211846898b0e979b11441ec4bcb88be120c5e6821697930e7c1d2886c976704f416a8ad2830b114c0c24bad88a234825c3ca131b3a06325b6c4371b3a0432369c2690da52d5e1d38d80944309645104b5388ba0adc16884830beb17d434b46c7856e09642938ea7144106560ca84848d130d7c2b986c6877b111c344400580720012153c2bb1db109b613683bc85330a9c00085210532087a11cc06704712b6e15b8eaa93371194765498b888e2b6a451c99b1316104c451499b882e104445348ad9336104c4564b47856a2d1a5a7c45d17a612024a1c2d1059a0b2c4a14b4d970e0d1c5cf4b49857e05e25a3ca1d02f12d1622e845f08b6245a5a1c44709012c3622e845f108d2b9e167810c905303244144a4188de0ff2218c43114812b0603c832c8c2318442414a539582294c5ab80f1175920b6586882c8a7f14fc5738b5701ee2f3a5a0c45d18792cf619f831a966f12941964b2f887210ac1ee4b2b890a2c7e0ca828a8437068c10d4b1b886a10f41c84b178102059a437c34f199d20b6437882c8437069c10d4b13888a263a587c2b703712c3620b841110612c2620989a089ef017427b4b059056104c4344b0189ae0c5257ec2d114e12be6224844511c518f622e82d1056e30ea07ac0f50c7917a615b8eea8317117c2f4818a95eb0c4c00884be812312940484af3859e0baa575c045062503a605d80e895cf)) (q (ReplayFast.packedGroup 6 0x1542988b51073a27cc286833f0aa62c945a8405583ae014c18182ff152616842cd8435085a1a746c4805515be2b0a02ac30700ce10b434f869d1ad6189c02a8a9f156a39ac6ef89fd1446042401f806880ab362402a8e311575015603383e91bde315402a8a9705f639ac4fa405383ae092c1818a9300ce166c0ec8053011627144f389d3099213ac2988dc713b61a741f48d891b19022e18181d70496014c211808a80a70aa4150805281172a4c2cd806714be2a345398a7b0992022c6f483e08a63353c4e9442386ae0d0c58541d794d22a4c181857f0a6216040eb842303d2175a211c357068600bc5858385167217642118387145117663148d6b1b0e15140fe84a71669175e2d689db067e0d2c4e989cf070a27942a289e109b614a20ebc4ef0a1e1a7c34e86a31ad6189c2f781d703d227020ebc05b005e023465b83d3044a038c0eb458183a6298a2bfc06714bd14c62d0843489b30bfc53f4489955a194221ac06709921314555442d9cf2143c2758ac286072a4c21a842d0b520c0a22cca870a9a29fa1f7c1fd094d0e462568528860f092c03381f085ff1694549403d807a354c6b583070ae606b217ecde90d150bee08489f8846701046c24153876a0f6206cc5f71a3608ca012c25d074a30f2010c00f02a5006e1f78c6e802715fc06c85d70042004c39b801b05f61d1a009c013004a008417f801b0912136417dc4470a320bf417d836d073a2d4a009c56f0036008422389410d821b2436586cd0c9a19644e5801308ba1f3a009c02105fe175c00982fd05f6120c1ce83910c3e1f221c8c01b0bb20e9437a402185fe036438687350826006c3ef87ed004a11743d2856f057a111c2d886c10d923464326802109050c061d2825d16550bfe22c87d88043008417e82ff073a0e44237847706011166298801300361bd4223825d163e1162298c2d1088e12e615b84ab895606cc5a7868f0d8615242d944ab888e18f222cc02105fa0bfc240848508b20e741c844898e46104c40b440b874a1212203c0cf05be10160fb8261048d0c7e15882e886031c343f687570c721f92036c4730911004e036801300360c042e98580860315fc18087d3080e006c3f6875705ba1c3401082fd05fe0ea44fd83950fca111c062840d0f2d0c0625587f100420bf418083a9092d0c0600d847b06020c7c205430185fa00841d4839501a603141808404895711dc393440b897212ac29885d308151c9e0b7801b0042122420387fb0f220b443d884470a6e2a1c5a78d3908aa136238ec2b513751c0e0628702880b1c9c202872b13d6290a38ac2db199d1c3e6228c9b04622f62381cacb1409086605a82188cef0afc50a44d98bae136231cc2dd0219185e22583b3024e1a222bfc06d002513663fa84130e1d0e6616b8398896715cc6044489819e122223ac4d91d81102e3bd8c98880b03643a3430188ba117c3b540218a6a008425c84b30a86065c202880b0daa1864036801308ba0bf4180875d05ba063409d8a41100a043438a44058042203a012c455149900860368013003700841718479027215fc012801b02ad08d606786ae81f7097407d4021804a006c0108151080a1d7411a87030e1908d623a875d08be16a417e82ff0cee185c68c86390c9e1a3420583930722031406985350f061c743dd82350f0d1e0e3d282350f051c763fb8707856226e2381c7070e061c741588aa5954a1752536cae71a363baa3e4c7c90e1d101617e830108e2163c2024a519a3635623fbc7570fca1eec20686ed888e2eca33bcd7d0dda0b3c3dd447f82923052205c39d075219dc23f840b0f9310343fb46ed9afa04343e44677888619dc0b68d388043008437687d880430e7401046ed8dda1d7412e8a3a949f112415a8cbc9477111c15b8cbc8b030bec2c08c6a8e570364395402188ea0bf400d82ff004236541c8472781b21c9a518cac51875287e17182488e7b0b645b6467788921cf21e6ca570cee0f32508c57317f5282e09e8bde940310bc5f949e3866e2dda2ffc2bd0bfe0d7a4ebcd3d02ed272e15b89b88bb33ad42be85d89023117475a480b9d821d723ffc38909291ec606c87368ef7149c3bd461187d6303a205c40b082e1c722ebc6110ffe0cfc3d882fb0bae318a3ffc2fb0f620bf462e47b18c220ccc1a582fd0bae31c236dc46d08a61242308c6110bae320a343c5d31919184630882fb0ce30cd4630461185fa31ba2f8c4710881176617e83011c8115fe238857e89c3117c16a861089130b7c691406d81b201b4229873c80db36041d387f105fa0bec27085d900da12222ecc2fd14e60cd42eb8a7e8913176424482fd0bae0cc2244c2ff0602122424584408bb313842c0c2fd18ee0ccc64644e189c20bf417d858081b30bec2ec82fd18ba03642eb8c63067e31822ecc0d90bae176419983351905176606c82fd0bae31c41a58c6e8baf0bf42eb85a518ed175e2eb83330b4a32322ebc2fb0b4a31aa2c0cc5d06723182283c25d05150f0e16c8a4e85e3094c6ac40d985e2036428388110d5a1ec206cc50701b21a1c2c085d707861ffa2ebcc79091632322c0c0d90b020f0c53d8a7908d234e22c0c7ff0a0f141c178880a8aff0bf418085d8880f0ea44e542f18d0e113c178848308b2282a178c0d905f61a3c2eb89d681b31a1c3f882c3089e05a417884e113c6) (q (ReplayFast.packedGroup 6 0xa9a01ec1a50022006401181a309f606543498c5b1872315c615859b0b4a134462c81f118a20254197843f0d3e1a7401e8627189237647738c0b0472312a0cac19501761ebc3bf86830f960a1413482e5049a1e7414789b914ca12220cac683032a1c42147c2cb059a1c041728784832b12ec25681a5034614ac3af81f101260a3c3b987771372105c1cf81948ebf14643a181a30b4a30dc62d8c8d040a105c3bb47438b4a3262147c52704b2314a13cc4b3051e09e22bdc26904f113ee25684bd0af60f0400881a3003e16842d18743017a13ea3a1c1a5034607c43a18109192a316c2ab8c808e8712b425e857b0782068c27dcdff07ae30dc5de8c9518b63234635820309f51cfe51282e88ddf05bc377471f856a287450b47179746308c0ae8c04849b1dfc126879c8e030b3c16587508def046c5d642e5834a069c16f82e48d070ac41598770850b1ebc3e5871f0d061d94158831f04d229b409e8a390c9e206440f858f050a37ac3ce46f383e614dc095444588261112377c5a905c63502110c6ef04421c5a377c7d30de61eb2349c69304ba096437046938dce096c3ba44e789ce1db412c878889cf093c129877489b3149c3bc43178b7a151c24142e5819e0902110c70102521bda05dc0bb05ca1b9c74e87090f4612b40088023097a15ec09a82210fb50b9617280bb09b10b9605d84ad0022008c25e813109ce15ec3ec86930dde1cb43d68125142e0b943048e93062e19443c087b304a62c3a377c6ef024e1bce091873e8ddf00640118bfb0ae61e842e887fb02a21f0c505875e8d271b8c36f86ef02462842273c0bb08a23ae474e86e30dba1b7c31e86f289b3114c6eb86e8862f17443fd4221824e284207cc45316ad02ee05d846d02de0efc2e880e3062e123c3f680f900a6174418b84bb096a12b425e84d90d2633743a140f981c6004400c87ed017611b41df85d1062e123c1ce84bb096a12b401184bd003e136434981571c0204e40628295059203e4331880481f312ec2568529034e068c10d82210496028c07c85fd0caa139c3ea4805826220123f6c3bf0ba22d5c18bc4ad00220c5c22884530fd91a4e0088023003e04d4409869303020b1405e474382a6165427540bb895a004405d831716ae02ec2568ccc8177202c1df85d101c6004400f87430fd21d4c4ef8789017602f412f87f68e870efc2e887111016038c3a180110046007c05d80bd08a60b140c081350b42054a405c3bf0ba200440118469101605b422986931d16360414d801900460544567880e902f149c5db480f8faa1c443a1c7430f51202e1df85d10022008c09887ed100b16841ef47ed8046004409884ad097a15ec3ec8805101d0efe07187ed08d2114c74a816d0022008c25e8e91026a1a4c1df818105360b1461684408fdb202c3f688138046004409884ad097a15ec3ec880f1af62012407c7db0f421eb2405c46b1d221f6425684bd0af6008c0088131034635ec4028dcd0f5920163e98a008fb31f6438b47fb8032008c2368a308fef12ec25687f5858a1fc6294821a8fdb11a474847e588a23ae23efc63f14a91e9616582cd0f091e8639f863d10251d362e88a1e8e870ac43a18761103628e43e34743856229b43b386d30ea11c9616884b38f4a0d7a246c45109190b963ec82e50ba212cc22686ad0f461a243d944b38e5a1cc43928743056228e439742e58fb212b425e83c10af6008c008813105ca12cc39642e5834a006401187df0f461d3415a8a17059e181c3048d190ca21e840a8813d13862f840c482e50f66089c0ac87808fbf15cc25684bd078215ec60447d98e021ab437b47d3824a049c39647cf97da2fbc1998bf28f9311a41d3848c8f77080c37e47b1857629d235dc3fb07fa15f409d86ba8f4b1b2c32c831e8f2f11c454d47298c9e10746f046fd8ee21bf409187288f2303945bf4207840e30cc1018c52840f08241038c2a848f149c42840d5848e28dc06a4015802a002c05d478f940e06323c3c2cf04a21e3441446f185be1af22e4c5d108d6163c2e48eb9092a10a4378422b84562f6a3c1c13f081a2b4a3bdc0d11bc51dae16f85d88ebb114c75c4757853e193a3a3c0c90f1d0e564de8395027614d442e4737881a120239ac4770e57348c504827c8e4f0eec0a683fe826f103409b472388d210041ff838508521232386c2b71d5102a615a80a910ae2d2237ac32514811bc61c283fa8d130ad44eb871c8a6718243618a6087b30f7429983d88cbb0ed46e845c988e2172231ec2d10c730ac42278a748bb311b435e80130271175e1d38494879b113409483cc8b0314f429c84228aff1dbc3784577842614aa2b3c6bf1ba114ee018834900b61972023c09b008e004a28ecd23052a060a190c0570641140e28e8503084514c62b383cf0af5143663f8bd901da2df21b4c36903e91116222848089d7119c71040138026349226cc01315e912fe009857688b3004c29d40db8026036a06ac01301a907e600981f884fb004c13e443580263b5a216c0131ab9108e00984be804f004c013429380b60a4c045408388e2020a1f0c04506ba0c4a183c0ed1b310c0e225868885ff011418840cd81de03320ebc52712410156470896f0d5a26a2029c4d900a6075c125806705fe015403e81f08117016c65b405583ae0c0c17f8055070a116202ac1d70606) (ReplayFast.packedGroup 6 0x31fc2a78c9a815b02145be808d177600fc02f831518ea0e140848c9b09e6379c3148d6b006e07f405e80970c550236269820301ce02640564085810a31a4269802f062a31d40468bd9070e31fc07b853a86b719a464b408d81d60232191c31518ea0ae62a6855707de326a042c05b062a31d415c8c93010a379c6ef8c9b071e2f62042c02f0c52189c6b580851cd6100c19782ed9776192c64b42b9805e016c18a8c7506b60ae41768bd9044e0c842f685eb1ad6189c20181bf192e12643258e4d17750bb618a8c75070e0e3c63f82ed19350ae66458353064631fa046c227062a31d42198403006e325c0fe808d0572324a046c05b069e02343138084857319a464d82b9069a322a219c05b0c3a189431385ef1bce0c8464d834907df0e1463f4323862a31d41c38bd91cba2eec19183ed870a326a191c4f31c950c56191831516fa0d04645431586460c54634833319150c5618c831487230e2464d4323862a0c8c0f78b7c864700bc1c88c7f06462eec0788df4872300bc07b8df4864700bc18a8e5d18d2134c718861d0806361c1f78c96862b324c18a8c93067e322a042c02f099217ac30e808504b6361a18ac4c91b750c161c3824485db03dc15cc08b1b4219ba155c16302c22ff40238c12853b003c0058156852f0b0412c8ac70b650a261678a210e521b1a143c2d108ba2a52141c2b50c9e194468c8609090e057c0bb427b85620a1a124c4330dbd08ee1588a6c8057016c0154219849e0862118c4730e4d054e228815284170cec155418f853a063a0dbc2b9041506760ce81b6845f282435a42258562297210dc2b115310866160884e83f30b54144418f855207e20bac64f063d056e2fa848081c3056c07081a30496063c10d821d058a1f54051824b0e7202ec0ba82cd044905d639c81a304321e120adc7d501c208bc125815b052a0b2410d85210609056e117815b0496113c0ba8521141a1b2417687a9086e12220bac1a7034a090c0ba80bb0022008c0d1821d014604c43d480bf0c1e1b2c695856f1d6e3732117c4bb095a092c3fa873882b7069c0d1824b01da1ce412581a3056a056c15a81a305ca1f7c3a8422d85c20ab2112c0110032008c00f8b470892212210cc2b50fbd063e25d839082b73bac31f865081db0b1410c40e18496132a041c2e10ded018e166822504a6018c0418103034e2a4c54881a9055a316c0d18c3704ce0b1405d87a90e72188c2bf408395222a4c25d84b5034e006401181a900c60ab40418c9d0a8609240ad8c1501c21d843a881410df1038607084631001038615b82531ab2193c68c81a5188e2a3c166818f045a191413d87be8107069462384bb095a006400f82290462316c5ed80e1020e32042a385771931018e0d7822501da14d400c802300c61acc17180830ea61edc3f0815b08fd018e0d28c4701da06bc1188bdb0a6e08bc1148a8f0a6a0b2400c8023056e35643278d190c8a018c60a818903221d9c041815a80c703b40d28c4709e6018c13d8e1b0c5a19cc14b85610b0d06be0d28c470476328c0d78283062906be07685350b86305419181af07d90c8e076801900461acc16f8150835f06bc3c943158f6e0fb43c281af844a0b840d78297994608ee0768535097612b42ce8529052d070e19f8c94835f0b7c0d28c470032008c0d7828302a230520d7c2df056e03b40d28c4709e60b2414a87cd0ea206bc5238d190c9e0bac510824b04761dca0d7c46f0afa0f940d28c470276018c0e186290c5a18bc6b586730cda1624191849b18ee0c946f281a3186e12b400887c3062a112c2598c6b0d8e06ba1f6c1a501da14d42e18c47096a006401184bd0b8a0b7c0ad8593182a328c14187c707da32322e2c0ed0a6a170c14a879f0f3217145e7824b0476139a2e2c5830f09170e17082e301061e143a580190046056c23f879881db03b464e80ed034a310c00c802304ae0b8c2e18c9b0f7e0a0c0a88c1081db03b42e2825681db03b464a81eb052a12ec25687f1034630dc62d84bb095a14ac64c8205099706543ba40ed852a12ec25680ed18b608ec2958553193108ee25d84ad0fe103b60d18c37034a311c25d84b50476150c17185c7194607a45bf802f0e5a132c0718267153a07f45ed83d301da18746408e31070a31da265c1a3186e132402d802f0e5a132c042472d86860d5463b8385190102b601a80ad1b0d1c0e3818a0517ae08a45e346fd8e621e8c008802315421c2237bc54104851b9e15a8bd28dc70ac401246df88720e2c1fd46dd85a22d022b3c3250acd1ace3c485370fd11a0e3db82d30f1119761d28cce850b092c13282850cba1a0c3c486e707861d4a341c7590dd20e9451d465d85c2174a142c2850fcd188e161844717a609dc538460d8ade1bda27dcd3504b22b1a244c25d0db910fe06187ff0d5d0b1e2c7865c84af02ec2e9422387da0632110c5270ee50806008801f01721cbc37289010ee506560d280110032008c0d1801f007a065405c8131044216842cd85a5040207c404a832f04ae2fec5fa8be717fa2ebc26882231cb5095e37e82570dba1b8c09186de8443008c0088131034630dc62d8bff0f762ef2100cc57007a008c008813117d608841e086fd14ce068c6158a6514d21a0c2688277000a1cb431186b30aea271c2af82c718a6081c6a08201017e0b24306424d8c12))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa406a8037034a038462d8c390b820a040144063806e1ce40fe81a301c218fc328828a80b735f468d8d0e80a31abc2e94037806e099402880598176201a028c4470ef21efc3ea82cb0d8d013616d865c80930e9465d403f827618da01bc03704961f5439c844f0f5219843884037806e00fc05d82c502da174c2d486ef050a350201fc0370dd200fc05d876f074a3204024825f0f120f0c3a9804d193a030c359404d897612d455185428093068c61b8a9315220694623824b03521ce403181af1a82083c1098bbd0f5232640d586230c3a0b2c313828b037a195427784f30ab500fe01b816d058a1f5403181af114100de3748037077e00dc13384ad097614ac374824b00920adc64c8527007d01262da8774806f00dc0b68267095a12ec29586e9049602ec2e985a905c2350415780490eea1f9c2938447074a347c29a86850fc2116c65d40498b5205b41708d41055e1ba4125803f0092065c38040498a4e16a40b682e11a82092c15781a318662a04175870d0ca2111c36187af0b5e06dc13b81ff17ee05ec5db403f8efe111c1d2803e806f099c37480bb006e1dd42e58730806f092c39c85cb0efe0e945278036807f32f401bc1970e9100c6223870c805712fc015402f97b61e445de402d876a11bc1948d36805711542168d20805300ac0148c69005e324c1a58c8a805700a4634802f1926131c015850f007e025c0738c7e8057014463a802918d200b45be8031005e324c35185ef0056013463f402b805a2df434e862700a231d40248c59006e0e1c1c281d30055012635185ef00a231d4014804918d101460148c69005a2df401784f7192501360dd8bd9071e014201fc02918d200bc64984c71b8e143c01f8c74809300b45be803106420e1c5ec403f805e324c27483ec806f016c046402d805a0764622402d805a30d40f08c59006e31d401f86cf17b100fe0178c93005a30d40f0803f18b100de0168c3503c2316401782b9192500b60178c93005a1a7c0148e2f18d100be0568048805b354c014836318d100ae6228c9b0e1e3952014c02b16fa00a4649802d03ba3112016c029192600ac5be81ed03ce316401b8c34805300b461a802b16fa01641b38c7f005231d4017869d1b12082c5ec809b188a0754073402f805a30d42648059065e00a46e38c74805b00b40438059065e00a463a84ed191600bc60982fd07a900be0158b7d005e073c622402f80562df402c802d022e00bc64f84c500d60cbc014823918e900be1eb8d66805300ac5be802906ba0164649402b8056324c017804983ca30d2017c02f005a00ac64984d7009e393c1898c7506ca31fc0248c4509f203cc05e8bd8809300ac0ed8c92805700b402c832f005631140758c7509da01cc64f8c8b009230d4047868b02c21a746098d8900ee013403f404980560734622402b81ee016c02c832f00fa00b40158c35011601241ac8c8b18ea01cc11b8c9e809331fc04d850c8057016419781df18b200ac5dd8049192e077c04240f789de0164197802d0bde01cc3518e2d193d03ae02c835918fe074c073c55718b1021e0398c9e810b154c62c4059805a34a464f84c500b230d40d18e650782077c0f181cd191631645be8c4506ae39e42a6869d0d421a8c64d86271abe17bc6ef802b17b22eec1c7804705560fac20c4059810e31140ec8b7d005e074c62c8085005a2a2c5468c8b01ce304c02c81611cfa133417640e7834a013c08b8ebd00ee055c01384730bb60df41e84087810a00b46948c9f098a2a24277803718b207a45be802f00b6322c73c81c10d3e1a743518d6b0c4e17bc1e981ad037e021c138827505a607cc0b08640810b039c622803718b207a404240e783b202165be8357191501462a58c9a805b00b462c808501ce324c0168c59012e322c0288b7d06ae2ff426480eb0d4a3112075c02d03a6316204bc4ef011b074c622408583be30d2028c097005b00b45ec80e7192600fe2ab8c7f0a9a0e42016c0e7192601440168b7d06ce0232016c051065e00b461a80e719262ff401c8321010a17b464b8d6b09b60f4c0fe8d47007d02160738553192501460168c3501ce324c0288b7d00ae154c64b864b177639f42ab854d068631fc64d838518e901460228553010900b60738c9317fa138c0288033005a2eec5be81cf188a377c317866d01d631d41058c7f06ce37ea028c05116fa073c0288b7d01ce324c6228ddf0c5e19b40758c75041631fc1b38d6c81d7138c1f0405189c601440738c9301d607346228ddf0c5e17bc0a1832f062503ce19e830681cf322c0568c3501e6039c63a40f380a2393a073c0ad186a079c5be81d1188a2ff40b1802d00b60d046f840ad815a076c62240cd822a180205ec09b192602b601b81eb18b1026e01b8c59015a2eec04d8101042a154464b40ad818a00dc54480ad16fa0d54079854b052502b601b809783d23162042c6c5192d00de18a8c75010a2df401b8c6900520c8c649408d8aae31fa01fc54d193500de01b803f18fd00de01b8bd9062a31d42a7838f193500fe01b8bd9062a0e1c63a4037862a31d402f803f01de31fc1c28c9b1bce18a46b5825b006d00fe0428b7d011a2eec01f805f044e0c5463a806f015a31fc2ab8c93017a039c01b861d0bf2033404b8555192e328c07084d50b3e140c136802681cf07f4102835a817b) (ReplayFast.packedGroup 6 0x7ac0b5845f0c92036c327861303ce1c6c2ea870483d71bec206876283cf10342f487e283c3163c073417f837e05fc401840d0e2503fe22e85b7088e03fc02d85d3151d070615b82d108ba111c01240ff85a203fa0bfc1bf0e26105c0bf84130f8a07043ee40f38b7616f42be853501e5070620984170fe6117422382f905ea0bdc4e5864f0c920c94537417f88ba111c17c82f702fe05ac16e863b0da207020bfc17f05ae1d6c04e87bc83bf09a435d417f88ba05fc32786cd0383074c2dd417f838202743d3831f0fa1027623983b508aa05b40ef8d2103020f6c0bf8579052a0a6c18585310272027401341df88e60ed4096812f03260284013801f064e03aa0c9c473076a11540b681931a46147401382a11c1907063a7831f0ea906fe0e081bf035d07761628ea0837f111c22e82f905ee06fa0e9c57d01cd073e165815a8383070440687d700b6074c40481cf0eb620d437541d3835e074c0e7876308161a3c34b86c30cb210f42fb877d0c661e6a0e9c58f1bd6074c2fb879483a7195c326840a839f117c0e741d1858a05f20e7c16b05ee0be42238e3a839b15245a741c1835e116c17c82f7088e06fe53b8e3a837b174c3b741af80b620220d3c32b0129016e02d87d682871abc1c78ae282131b0c3048a130c1a34aa076c4671bc9016e02d8ebf0e26042407687ef101a1cec23585d11d22050a084c3ab1d7e03b43f7873b02121d6c236852f0287069c3fe41099d7e1cec232844f0211016e37581af0e261d6c12e80ed0fde0e8c0a1880d08ca016c3e0414381da1fbc04085d1028603242f341af8dd61c4c07687ef01020e8c0b7825d035e103c20a88030ffa00b422883b500a636cc2f3837d06f60314031815307ba013c0138e00835f1c4c07681af0fdd06ee0298440832b113c0ca4109856e0bdc17c816b0c760422042c2c505de02bc0c080b7010906be07182f305ea02045ba8c61035631ba0d6c311061e002c59b41ab808a01bc04a41a9856a384421b41a7882a0402076c3a701d906960a082248347114c16282ef008e0602080c2f305f2113409283cb142d03b608080ed0ffa1ab43d540ed88a203b46d8875a832b0b4415b86890c1a1cfa07cc46d08a6124a076c0ed0bad03ce1928dfd13f503b607685d101e6119423180f90e8a1fac16781950e3e2052079c0ed0ba2068c0d280f90e8a069c22580f30e81069e167816b01fd06960d180f90e65068e0b582f905ee113c16186490c76181c32786c10c26284c50a85b1023615bc0d1813f1dd61f745d687e28347291c0c682cf0fd50656161873f05d215bc32886091426046c5d6880282af114c247414382b21e52098c58f1ba103b63eb80ed0bad04263288eea81db0b3c076816b065e11ec5ab84430262174420d86810d4604245ab8429065e127c24e82f5064a37442cc850f18e104c65ab8453088611a41d3852f02d60be417b84630c92181c36089410262174440a8745078e284a098c2f702d62d5c22182f908c618ec30986d1059e088c10b410196ae114c39d40ed81da0bd408088028213207423280fe82030c9463740ff85f20bdc212864715b6196436a8b0f0a9216f207bc325072903b623182f905ea03b41f881490e0903b60b582f905ee19ec076863a81e711445ab40ed88862d5a075c4731d450386016845502da0c9407040e7805a11bc22a816d076a0fec6e880e18656014c6d9837b06fa004206dc2f705f218ea06ac2c313150336209835f06061b24210864d088902f600f8131026a02bc55f40bb858a060a05cc6570c9a193c36682d108ba111c18b8030815b0b841308d44813715244c540978d521aac36686c30945023e047809710fe04a445840978246049c46f408f919e226c092896c811b09dc015c98703590046008802a8117004439a40478022011a043c0110b010216008876a80fb00442ec407780221caa009c011002501ce00884fc80c7004425f40598022116201ec01101b500de008827c804f004421a40238022108a00fc011004d00661e38039019900460088019003e008c01b81a7034603b417284e6804700dc0d380110346007c07680590032008c01b84bb095a06543ba852b0b15008e23d88350ba5007e011801f0021008e008801900b200dc3fb8775032e1e240f982c1004600dc25d84ad00ee1edc3d1852b04d2149c21e8ad91b25008e07081fd0d25007e01b87f70329006601b81a70022068c00c80ed097612b42958011006e007c62981a70346006407684d8803f004400f8037034e068c00c80ed097612b40d2802303e214ac27382e101c2090410380ff102d008e0088037034e068c00c80ed097612b429584d90e85006601b87f7006e12ec2568019004614ac3498c53007a05441108753136e1c2200fc257095a12ec01b80110fee14ac00c8023032a1d4c3ba85270e1205443db813d1851004639c801f00220ad401b81a300c60bac328863f006e0652031c03701c207f40ca401f8e6200dc25d84ad0346007c01b81fd01c21bf200fc7750a56149c10383c48023018c01b801105960a3c100825d0dc9004601b80770022007c3ba87310f6e0b5416b87530fd208d403986930172240203bc7a50d0501ce01b84bb095a00440d1801f046a1b8434980b90a56081c5d8406380c61edc01b81fd059200440d3802305a60b5416b87890ea6)) (q (ReplayFast.packedGroup 6 0x3945e8416988be062c270848301922c7c49d412d91f2372c0b1888681b7007c09980db105a2fcc065c0cb107220c4091886081b7007c06d412182422f12072c0e5176904865ac80e5175d036e23d858f1d8604cc5e483af17e2023c06d8c790822105c44483c3112d036e35780070286356c1988c790cfe0ccc62f40bd8b5207dc11640bb864a27ec1b7816906e502de16c8854813b11ec1d78bc918f1007e04e801f0f2e163c23883b507f601e422a823f058a02dc09680bc816f0b140c0401f813a163c238847b0176036c0ef83af1792007c03c817d016e39bc04a8bf118f22dcc0908c5e82fb027405d80db03be074200fc2c507f605f41dd86bf00e2007a0efc47b03be01e40a18d6283bf163c23883fb0446011c1d786be81b7163c11a40bb813a163c2388401044e0ffc19583bb0175027606d8879013a036c22381df040a08dc11c80ff047b210c20b882284730adc16884aa846f111c11b4205840a036c22381df013a08de15b82d108ba20b40ad41df81b6219a04ec0db046e077c4358833056e02745868847059e1e3c09e886483bf08dc11f845501b60b1411c8509030202f4193845d076a11bc07f8841107e20f416881de8473027411bc0db046e08e4419841310f508e611a80db046e2c14168845d056e15f444585ba846f11ec3434235840e374205dc01f0175089e2148e48844710a405d420f8742269a0f3c5110a2a008a066c127019905d60fb825f02e907066fe8371150906c6168845d0dc6083a0bac2c5036102be1da80e11481007e057801e81b7070406d81751172117c073857d12ee079c4c241758382036c4ca82cf08be22e40ba86970cb20c7c4bb4175888a26ba07fc3b502e9036e0e080ff01b5081e1628429077602ec07bc181016e04d2077c44701ee03bc44e40f7888e088a06dc1c1040e111c06d86190daa074c10b40db9486031406d839d074203dc4c440db88be120c06d868c840f070458982070d1a34643668a47042e15f411342219626081c110868e844f04ec23d84010d0e0c94451422580de0d8207fc44705ba117c0ff40ef844a03bc07f42259486184c30c86c30daa2adc2a38ec08447117c24186970cb217a2110c6c3131e0d7c4b141c18442244c0e08905044311ec1f28473040a0e942e98c81075e0cbc19283b918ee146464a831b098e131410acc6b157a3282109c47b0ba63234456847b088e174c38a81971126251c2098c8c841f22744b8845d088a1a5c32c85f71271082e15b86dc840f1174240898f08262292102c2c508aa02ec01bc0370301005e00b800b0269007e05b801e840712a4711412b8a6e07cc09586c08403166428b81b7810e001a07cc8b5132206dc02680f9035e0adc4d9890f147226020f6c2cf040506de0cb80f8810b114c042419d847a316a02dc05b0339047602d811c8307016c2ee400980b6002207ec05b0bc503e64c88875009a03e4253826704ba17ec49840f981f2113c43a825d0cc225ca07cc87501f225444c0890f059a0bc409e874681f321d407c88e508a60b140c1894301462d5c15b825d05d619542fe80fd134503e62e888e505c616a4236845301f208bc1c086ae81fb020407e415982c2305207dce6f0bb61ada026c04d136103563618ab71b1e107c0db404d916a2644026808b888e07aa026c99110ea01340ac808b01aa18cc498408b90ea022c06ac25d01d626ca045c875126225442fb86570c9a102c20982c505c6022a026c8b502b2065c4a8815910ea013435780c511ca264416182cd04a217dc5e986550cae17f432683a501f6058c205404d832e111c472804d03da256c22e83a501a907b62fb86570c9a0e940f6404d933e01344a4408b811626aa0f6c447090611744d94159936207b41008deb0b360562101c2cb11fd08062238875168a080c100887504062d14223899f11520e94241868d1a32270c4be4203968a111c4838917056e0b4401241ed90ea111c487845f03da080616781ff856e00920f6c3c31291079e5578d7c837f0b441298d15099d02e612980b905e1035616180d50dba15245ea417b8c1205ea0d7c5d102b105ee02d82c3089e284c0bc8115006617ca09bc2dd02d63464366827f0c8903fe16e82b101720baa075c0b9161d016e07f880d00b61f5c4e587c081130ad44dc405b8e26016c0d786570c9a04dc401849f094206bc02d86570c9a04dc07f849d01d60f043288609089210dc3618d2b0aea1ac404485850b1e00a2075c6510c12016c16180eb0fba285438540eb835e016c22486510c1203ac38c84370f5503ae075871282d3135c04340ff835e117402d844905f20bdc76a868f09060e740b48e3b0da203fc3858137082e1f8c3e887b905ae03ca07fc0ff035d04062c8858d004503ae0d7805b0826040206dc3b5157101d615a814908c61e3a01bc17b025e064c023803700ea03aa02dc05b01b620220ccc473004e066206dc0db0e7505fe768856482eb039c0708dd31481036e0df817f01b61c4c20987fc81b7111c17c82f701b605d4390870b08f20b8c0f380770e360b1422d86ff0d8e149c1488ada82eb111c20b840d02ea11e41718077058a079c3f1877d03d7149c14b41e788f202742c783b503c3050c1fd41758ff2027440e40db888e0be417b80db0ed21fac3da816b08be0b3c324817481b7078422382f905ee) (q (ReplayFast.packedGroup 6 0x11bc01383e5065e0c9463b8c8d08fa104c05b83b500c20fea05bc0b7037e253a006c02f001a08840138227073e088c0c9890b05e208540bf4227801a009c1ce80ba801b00bc013800d0d5e02c40b4c19302d20782058c027001a1abc1ce80b084470e7c46e4221804e0e74017889502e602e445c80bb112a00bc05c88b9043b009c0b98325073a003435f8130841f083c43c407585aa01d210ac4490505007e12e801e81eb155407a420b82da15a2102c4090c2d036e16780da8403005407c41ab86ba06aa0ffc2c30a6507ee2378ace83cf0b3c3c741e1873e269a0c9c39f129905a622e839f11ba0ad40df40b7928625544748253016e1b9a006c02f01a200541338169001a316a0bfc39f129a242c46e825308922b920b9c39f115d05a612e86d8818b1b4430982171d82291c521857d0a6a04ec062817e805f009c0178071873e2622017c027073a229401780bb08f6174c6468413120a01c44c740bb88de0c941dc858f0262142c6fe83bb13fe02ea017c027010e00ba0a1c123170d00be23983a5073a219c1cf898901a20c940b48871072614041244027804e050c017844711e6117c0b94143888e1c540f08143004e064c48941e18286009c0f08449162624144ca80ff11a9078638a8995028700bc0a1845f03c2111c0b9c4830d1a346444a8173127907860a1802f088e064e22f848302a31a5c32c82f0828700bc013888711e60bc432b864d090a105c209890b058e2432060c09306e500be223802f08be120c3468d19006322946be8978805f2414013c143005e009c22380c110b22554168845d03fd009e0a182cd005e00540138253048e00c2060c02f001a287a017c143005e111c41a8955127a117406089ca805f050c41a8151088e034423d85d303262f54115802e83270bc432b864d090a105c20989a7135e0ea4016816882a320d422387151171050e4a28151106a111c0a14151804e219a0a1c715132904860928964816305a42c88566810f287c41a800c80a31154239819301621472017c4470415009e00a800d004e007c0fd4027802a0034151401f84aa096c48c400d88de050c00683b9065e081400a83e508f6174c2c781310a160eec09086af086205444ff8539010e29240f384c114a61b64017400d82860814028801508f60ebc5e481e1001a0054253847b0ba6035c108802708de0f9400f83b9040101460288143040a11bc00a847b075e2f240f086bf0a7e29141fe405188f60142109c59b0801081e2cd8dfc8287081c1c38325040a005423d8bc90ba607840a1800d90420032103c32508f60ebc102832b064a00545e481e10a7e27e42e641e1894e1b641238cb4802300b4008401f98f631f4636801f03c1081600a8266800300044f6829883fb16b451a4169864a38e40b441d1885e07420b4c32508de21c40e386bf02d10786261831a83bf39ac27482290cbd07061da81c11ba107466278c4118de38f464341c98b5217c2020c3b50082072404a4041808a01041ed41c980d601bc75140cd819a26ba0e3c3251c4d03364bb80cd117107062ca83dc836311bc09c814d0079069e2528e328317280464483c918c106066378671190505f665980f519ee153467d40f58a92154c67c400d801a03d20b8cc011732057460e41698a3e150a0a5c3b5040d04b637a81a7148104666aa859909fe28b420040ef86ae0d2c5c240e9829a09ba072c4451aa2071a06dc2d10596240a05bc9af024a22e204ec2511b2101e6732821c80e33b244ca401f98da31ec19a834318be01145b9401d808a1b1200ac015076a0f9400e801f065e0c946e88c8d18ee0186038831d1b5636340308c4709e22f6c73f8c9c80e319b4351859d0b2e32543458ca0803f11ec038401d802a0ed423d801d0262174a00ec47b08de005403c801f01b6007203cc7970ba5007623d809d17920ed4237813b0ba6375476183fb088e007411e845f09061a3468c818d090e02da00ec07908f60ebc6ed891502a2025400e80e881b70ed42e9858f03c101c65e48a1a80cb0194038833513c501c6638834f16e1019662e8c6306862dba02ec3431a0100ee0b88a2e805f312c18d8c50802b007c23d813300ba039400f847b01b60c9402e85d318ee04cc5ff8c8d065e0f9400a8c15022a057c032831d0cd6180c0a588b901de088200ac01f08f6115c06d832500ba174c63b8a911526323423783b9065e0f9400a802f02a20eec1fd844106f604040f384c106363252017c01f08f6115c06d832500ba174c63b8a91152604cc5ff832f08de0f940cb812d005e328c0e483f7188e11046d5837b06fa199c08080271aa61304186803b18d500be27a8d8d0cce19ac6a986730232161200ac01500e201ac017412d888e01740cb81b1074a084a08cc49b0aba00ec10a40db80ba007c099847b01b6039606585d317fd036e02e801f026611ec22385d3074a32345ff88a3011e104420b88831176097416186dc80bb036c192832f003e04cc23d846f03fa163c761850b1ba237f41dc811902421abc2b38a4b02a20e7429c808700d6079c26081c101ca39a40658be717de01745ac4121922a001c01e83890a72021c18681e706d9039657c858f0a16374408c813b064a11bc1dc8dfd1d8604cc23d86af1496054429c8087002a01ac0f38a53024207041258e6909be05a447c812d1b96) (ReplayFast.packedGroup 6 0x224c12e88268093094c4154027916e2294013804900ce20d44434067913e0b2c033888f0d8e0a24225813b029222cc3cb88b480cf227c2f2888100ce2254178864f0ca234642ea88b5021222cc356889c80cf1794440889f0ba23b1403a88b480b70b1403b4049905e019c4438087112a0adc12e889f05960bac32886c30c12174406e857d00922204227817702f2283469580a7014a1494291889d04f6047c2b8805a80931744061874d08a60122043c067110e09742e8819c80cf0adc12e889f05960bac3278d190baa22d40d788950192062409d85d10b1e1c8c055406182da0b1405e402f8b1e02ac09d8722804f22e4452806700c20b4445b882f04ba2c3c32786510d9a1b0c44f81c501f2009c4438197112a14dc2dc857d01ce00bc459402784ba2c3c32786cd056e11a4168816b08ca347406c81371d82009c063851b01c222cc14f844b07621b1c1b4864880cf229403082d1116e179444786c7089611a41d5852f1165018603388b7114a22e4440889f010e20bc12e8b0f0c9e1b340e28060810f0adc7498895037e11840304067916e229445c8881113e221c4fb8061916a227435681951165012623c82e30b521abc1c6822e804b0034054806101f2103422d8015009200944b08963088e0adc0e7402581f210340338141004a1c1c32b864d010d009607c840d08b6111c04d8867057a009422a868d0d1e1a4433c86c30c0a16c458b81650ade262408d83df07ba0c241d883b707e615f40db406792f20c04431406180c202a400a800d08f60134223840d004a1a3c34b86090cb2019c35780df011502a6024883500290236268808c80930034057840d016a02a402480b0816b258437688f88163103422d82b1088e056a054c0a9120902be4c0890f12e60af409e845f03ce2642030c00d088e018420680250d1e182405d8bb30199026e4c88963040a263a045c08b05e224e2045c31f059a0c0442c4087888e0092038c06d11a2049c471406d824604944b84015801a00544d98995081a116c15b8b430d2e19644dc8984802b111c006801500da009434686cd038a1a3c361840d00e225e2036c9910172065c4a84015888e01b42068015004a1a3c361890500e30b4407581cd156d01b622e800d121e0b744c882b70c622602030c8e5121e01844c8406783c22352018c1410b062722016c5731561009622d8736803f007c36c401585ba1e0a006c0b1001a22e400688a505a2117422382b7002a003444f88a5056e111c22e80eb004a026c1cc4025801a0e740b983250a32030200ac025105d00360068ec3006202bc0368015056e00b4223806708ba022a033c15b08260094439402d80e200c40368015010e129c0b6845501ce00b40fe80110b3a0404031806709ca014a057c2d105962612036c00d1d8600c4006806d015e021e06d82b7010e1174174864f0ca23464361843d01fd021e06d8087122502be006806d001a01c401881f7016a0b14130821f0a420124282408b811624d2024c2cb059e23f2018c031002a249c433800d00923b0c22e899480630034057807108be25e401886151a32190c3468445131e258c0e981f8815f01b448240a9888e2ecc4bc4071815e01c405480150326003406281971181031622f82cf0c62234a054c071015e003403081970892005442288ef01520b2c47e40af80e200540068867124e23542248d970c12065c482845f1da63b0c1ce80c5132901c6006807101ca0b7c0678a2b027602bc0798193118605fc0a8865081e7234c0fb8261048206d410d88d0815f00340728071015e03cc0b482cb1d8626120b4c4491d861b1c49a40f385be033c515813b03ee098412081b51d8605a2057c07108ba1124057848308ba0ad4075854f0ad90396038800d01ca03cc76188e881e70184761891280c30ad4224845f059e01840ad40e580e2039446088d314720ac446840e580e2112405781b280e32354006807105be033c0ff897908ba0b5c10589271a6a32ec360839d073e1b34079898880e32354006890508be03944c7807103ff3b0c4ca407188be11240ff84831d9201c2105c97905ae117420285350b7a258c12686d083ff0ed4346868f053e109c0ff41b388ba082c16882b70366083c4608a3911a5083e3d8806111f1082e46a89050062184c30481e1886e258a0c9c2b3056a230a0bfc9b9124a09641454169932a261410d897682a31b0c21e41438092223a07fc8ef1afa2492066c961054e234a05dc8c1086e23e205bc02d00c502c6761800c815f1a5c32c871c80c30ad410a8eea80a304f416a8142807f2134425857b10a500be1af889c804f1b3468c846f1336291c10b8439007d0036006802f004e018402880af0442111c4a181e10162105c209890b01fe2682058c1b3169e1a3c3618547156d02be028802f00c2250c0068027073a0884057845d01e61b5436b864d0cb2111418f80b101fe23e2058c5e9121902be48982b7010f117c318898480a3003411080b100a60044223816900a100460b68455015e082c0fe814f06fa0042028c027001a01840588051005e250c25c4051841e034402880cc80c30034013839d005e018404380bb0b1e064c05b80e7088e05440b4c4171611054622f8151090102de1cf890a80c3009c1ce821d017605ca006c02f004e00340b4847b001a174c0178221056e)))) (q (q (ReplayFast.packedGroup 6 0x35c0e4814d007a037c1d3814f08e60f94245844107ee010c6b28119094a12bc0d3830f013e015403281d50439015601389a110da262446e894d089e049404e4043874e0eac02a83a7075608cc022808f00860114013802903de16840c080cd082a15740ae833f06963172047c9a103d216840e840558452009c099808f00aa02e45f78bf90a6e02ca114c02702661694113c227019702040658bef06820d0c60142278b4a01946b685a10435088e73d81a101861af202ec05d19ca0d5c674405d86820172110c4511b65029e05381a0843f095412e8946843b27e472240e981d22c6c0d083a700a5072622981a30cc5030e0d0816f000e030c1fb8db50702122c0e440e982de0ab42398139077203a210dcb6916ea2dec5b88b7709a22cf205ccc4101722fa2107ce2509210686107820101e216a40248ec30022068412e821581fe021e2ff8086841f03fc0138197023601240d086388403074c072412b8a4e04ac2d9409d856a275c04e41d3832e08040e9820b8366129c0458c528403065c41a80490ba609940ffcc5b04a6047a0fec3bd0236047c129866101fd07e60f5833b173d07ae060810106a20ce45c9410186aa0d4c08040c181822b5c1ab834119bd0576618803917e900c64c78979132a00c44c840c5818a07ac0ae8163181d07ae5ba815f16c1078615b883a83bb10ac7044135876a0eec09a415184a606840a886391271074e0e9815904a6067a0e9c24f04b2050a0e2c835004e07144c489a7027a022429b82cd04a60adc173864f0d9a16f420e8ea90a4e24b20e2c13d0bca23744c4813d01120b3438f813d08da071429789a0838b0eac09e40799ae601e2044ce9303a6077441a81eb12b2251c4ab893f05a2071436b8659011228840f088c883d711b41d5852e83c3179448d41dd83a63a4c1d58dcf129d074e01381d31d263afc4638a170c1219440448e931279074e7498944839f0b3c3c685e0839b149c49a41bd8a4e230a0dbc52711dd03d607a817d0a9e155c682400d801a1e2a05dc00d0175022e006808a804f003401341b5801a1a9a0d9c00d0d290686006865a833f003448e419d801a23d20ccc00d133106560068936831f00344d8417f801a26720bcc00d11f505ce006890882db00344554169801a259a0b2c00d11e1056e006893282b300344954151801a232a0a1c00d129504f600689a4816f02dc690406d80da23a446a88d10e4a238a09bcd0119b20cd467240a196fe0564646407d88da1af4050807c804716ac2d6802282530ad47088a16824301bc196411f801a254a08dc00d11cd006e1f5801b005103c600681bc816f07f405b40cd98ce32441a58c88817b2dec62b80f1177101de05e80cd023601dc1a48cd482370d54437410f801a1dba07fc00d12e903ae293892e81cb003443b40e1801a26d2068c00d1305028e0068910813700343ae8876811b149c4934087801a26b2024c00d132500962318786802b0ed41ec8e1e801b0034012889c801b00540128049001a03e2024c45b010e050c0438049004a111c0f58824810f01241008025088e116c07f84830d2e1964383889e80ff097412c885280cf019c090804d8246049c46b40178766021a00ac025114a009444e80e5004a005422f82b1026e227a00ac025110e065c41a8025002a005c23d85d3004a225404d813d18b5005e0268a27002d01360128887009a0094452807f004a023427d888e811b0094440407f8c66009444084070a6a056a026c025002a229401282b1009a038404d82cd05d61944361811e809b0994012804d114a0234012888101ca034423c802508b601fc1ce8895059a0e7c12986ad14e222bc37380eb0ade046c5a38b2f07be028c1c9835d021d01fe012889509060b34094404d804a0394452804d05a20ac40128881011a05441ce807e82a30b4422e815082b70a1c45c407f88b611dc0688a7d02520a1c40884810a6a0f9c1cb83771daa19441744017801a077400b807f0ef504f6125802501ca22e4452813d113d005600a888482a3120c094c2bb0be903fe07f802680b711b402d402d889600b2046c025025100ae268802a807300e40464149876e008a09ec2b1015d04de0a481e681cb003407241298892220208fc88f1a6a2202080c33d19c103fe1d2882e81e727a407985490a9a33f2079cd030aa633fa077c4a9094a164a075c0251165039601288b4814b149c16080a4802b00540128898809300944524015802a20d40244015802a2272070c0251129013601288b88093009441780250092224416683a508f6003461f804c81bb113c0d440db831e090a06cc2bd1551033e16780b5889e1b1a045c97504c6022c12582650d2a24cc4c982b712a6250c05a81f301aa194205ec0cd0179022e41a808a819b03340778076819b0d141a883531711031e6428b7902c62fda045c265011503165f98bdf02c22d62060cb9b15ae0cfc5c740bd969a2e62045c0bd0d2a092c04540bd804e092c4c9891112a6260c09e828d12e900c6018867d0b7d02ee51e898c8173058c5b5403188c200c205ac2e71b220b444ae40b186fa0662057c2d1154d02ae0cf81a10c8902a61d38325014f125c6ab40a58a6e11d204dc253049e2232045cec31bd6375425386a704c6305a043c573079901de6688ceb069a2e6a033c87d114e04a444c40498092) (q (ReplayFast.packedGroup 6 0x4fc1f2803d075611a4297802d1186231401588da807b009c018814502aa04cc01e8bde828f0334671413195ce0adc68c864f15e500b6013803d027e118c5c38a1305ba0b5430581310cea00b44bd4131804e0994466891f12d20afc0a2895f12ca35f46ce8a14802f005c013803104ca022c01a88c3117e149c21d8e9d1219005e0188131121a009c204803104ca051c50b860f0d96005c69a88ea828f009c018826511da273447b41458fca022a015c5270055050e01286c5027504f653c8a6b0022041a09dc13b027a035c06f8ba0827b2e5405e8ce282772e9467e80db19cd04c604584511bae022a061cb7f18d6030c63b40f781ee2e545d080bf171503de07b8cd701b6332a07bc0110186338a044c0f701da335a018c8350262022c2368027011204ec16682650496123c7028443006206f40d481d6827720d4044808d006104c61d5808a811b099404640998132230a097cb7501ae2dc2083cb77020e2dd2036c98f135e01b447140f59cde0bfc089406d856a01b204bc12f091603d404b412382da050c0b4873d02fd046607480ab02cd0306091811901820404657412b977e2d5405e8bc082172e9c0808b8c820f04045b740d984b609740ac40cf84ba09540a1409f808a0c4c17f84a5013d02962cc805c812f318c0988c82806302940188995059a025c474824b019d025e045846d020e055a018c0a505b614dc06c80970061041e045845308da042c083851c812f022c236824b056e025c2ac839d02ad00c604580d908a614dc16d80a508da099412589270582025c2ac839d0a5e355c018802681b3099412580d9124e235415f844f025625e206cc53705b6022c052846d04ca092c0c980970ab20e7429780cf1186238c225812b11a5033e227870c814b099401a80a5019e241447788c105b602d2067c2650496033c0158926819f11940c981be814b099449a891311d2033c4ca40359d7e022a015c1f30a6e3b0436886c30c6a05ac16d82c1014a036410c820d0bbe16bc22580350abe00aa09cc46708a212442d08bac826f10bc0c54127824e31c464180bf18c503d609b80f5020231e209bcc6100fa317a098c0b318f504be6468c6b02023252093c12701ae040462e412798de0304630412596ae0e9c0e34123995a32c405f8cb8823332ac06b8ca8821f02040784109803603e2008c34d0021040e1a7801082030d2c00840fd8746004207bc349002103d61a3801081db0d4c00840e9881e004206fc3430021036e1a0801081af0cfc00840cd867a0042065c33b0021032619c801081870cdc00840c1866a004205fc333002102f61ab801081730d54008407d86a2004203cc12f00f9017e7378078809b017c02640898112074a036c465089e01b434440b3868a0042040c5c90166012407280270102097408d80ff077a1982040c0b301ca0124761825d0172052c0988011075e0e8c6268027010207a45b940b98366129c1338c5281673b0c08f81d3009200342c78253004e07f407382148163105400840af821e039200dc01b0c2102ae040801080ab03d40be805502fa152c2a88cc4815305c4054815f02c62d8a054cc0117c605845ad407780ee0dd400840a7814e314c63e8557191d029e05385510aa63132053cc510aaa31ea04fc06f06fe0884196408f811e004204ec155036a305a04cc123024a248a02ec37300ba0042032c55d007100960328011931200444d38099004a04f204cc94d013206bc09e40998022269a019c2d1063e193c36684650476085c04e81e68023014c04f82d1027a00cc46e84530132097401382b7161e193c366897f147202bc48580f9032e253429b86f30b7224b42be8011058a0bbc11880f6806700cc04cc09f10d900ce04c8032813f029c04f82b512fe28e401340a7838a242a04fc13d1d7e237204ec13b0afa03b407c40998c12194438e403381c61c74328865900661b5c04c4033827a118407c81090065026675a8033027a042407c858312fd00ce4b58a57134100be0628026804b174421f85d11d3e174415b82cd05e2193c436890b1a3203240128189005e03e2004c44f08c60b3c0b582b7039e0bac0f0870d14e2193c32885231a3202ac304818d017e051c0a28099006600240bd80fd030600940fa83790bbe18ec2b1827304d501b60af81e680cf0adc160815880b30b8402c80da80bb03040f5810103f22e4202accbf0a8e3302026c4f31c39007e0d0801f140611cc1cd82071d29007e0d0801f0322011e520842904263a6a00fc01f0362007c23980b1073500f6033804d1199007e0058197034211cc09c86bd0152040c01e804700aa068c36d84a70b42007a02ac1a10152040c0cb8054808f068423981390d7a040c01e8047034202a40618233001627e435b8045004e01b43e74047834202a401e8047172e19fc02e8b7e808f06840548103007a0f9401385a500ca03ec0278226803f009c02a81a3003e099c04e83e3008e314c12381d701d615cc05e409d98a6075c5f5812701d500f601e829b034205bc11086bd0702373a021c153009e2eb201ec1a10d7a068411180a7074e0eac73d814d01d20aa4239816f07ca035c06f803d070207241108043041e027404f8133004e165c2ce80651ada032c10d409f81be015204ec0550b3a0114047c137038631da021c16f03420aa41c082210756) (ReplayFast.packedGroup 6 0x665d0807d173a00b44f08a83012e325c1c183f916ca35b45c0837f016606b41e880f916ba03a400c40b386fe0fe4072802f8bb600ba04bc55d174201f45ce89e1150635b45c08097078200e45ae80a3811a0dfc1e840979ada2e045d085db010b2d741e3803880f3319401380b9017a2a0c59a8ced00f20dfc07285db018d01e659a8a83011a0dfc0d683d1018d014664180cb18f100b6046802d00b2005c04d80f4805b0164016801715ba00b4028807900b2317a03cc05900a2040463d405180fa02cc631802d80b200b201ec079007a014203cc03d1a110146686854d198d00f601e85450aa6332201ecd0b0a92330a00fc30f0d320c4c01780ef0539007601e80511a02040c66c4007800e01e2009c0a30026007404b801f024e166406c8108803f025c0518013034e02140358095001e0a744ff81971b86007a04bc0970146004c00e81a7070e0484020804980de0f8c1c285a103d2076409b80490e06253a04bc013013a007404b40138b4a004c03b80ff1ae5004e2cd80290b42169405181a700a601d400981051d1a010e0838043017a040c63040439906004463140138a42004c0a18d73008603e406f8c8307d231c206fc12f017a037c6374105805e00d4560813d01de35ca051c059020a028c04bc5a5012d041600486c480830244045804081ff022c04e40fd81d203e2057c08d015d03662008a410b3210a406c40fb804a33ba078c8d515fa23a2016c5a50105001e0168006812f025c00340ef8272001a023c047000d027e04f800681d736d400340438086001a072c221000d038e35c800681c3123400340dd83ba001a06cce95000d035607d800681a3068c00340cf89d6001a05dc6f1000d02d60a98006815f3a4400340ad9d72001a052c665000d028e6eb8006813b3604003409b8a5e001a048c467000d02362348006811711440034087874e001a042c5d1000d020e24a800680f3124400340758916001a033c453000d018e636807d18e1018606480d718f5016e0768cfc80b30eac00340558e2e01545078b6680ab058c0b08be480930e141824031800e1794162808508a605d4024803113fe01ac08b8095030a1f241d3832500b6187c3108e69143100c6003804902ea179409681350061012600381750bca114c02482251b01012600380850bca055407c81f704be020c0ba82c508a6078c50c80491c0e03bc00d4049800e09145ab80688063001c1628ea4804b03f4019401386e20092006cb57000f0184006800701ca3abc01380810062004c15b80628027004c003800d00ea0392009c0270026046c0a8844f00f100c60098155036a001c0728017181500360d98a3f0092001c072800d004e00c400980170a8237ac2538055075202046ea80bb036a3082024c11f02b6093c003820b01c900360098059001a0124030808100ce06d4144819d03e6149c0098a210ca203540bc4067802601640068049004e05940cf819514a2043202cc00701ca0124033801300b2005c29384a70139019e761806080b30184013801302ca019c5368ec30329012612c815a8063076c01885a50092001c072801703fd00c600380e5002e01640f2808700623aca043c15b00b2149c3a1405989aa001c072806100b2381c0564059800e039400b80910406016203cc12302e501d6513816d011605fa031c013014629b40c7405d83e2355402e40618092009c00982b70146034451c80e080971a6c0058e0e8027001c1004009802e01140254007804e001c0c38008800f012407f800701a2038c05785d304ba043c07c88bd0349001e071810f01f2001c0a080d0800f141c071810f01f203fc32986050c9e1b3412e80130232034405180a5059606942be8007011a021c22a85390a7a018c1ef83dd06120522004c0e30011004e071801300130024078401380260844078401381e2043c14e861b00261aba02dc45503810026072808101f2016c08d804904ba0024051405b810203e4072802700b6097406780d901160b1403085090ad637aa02dc027010203e402481310145002603a85cb0011014605e801119b500f60858ba2806f00dc01e8b27017a275201ec0ed00fa277201bc03d13b100ce42f8027006e211401988790102218c43a846300a2026c4334033857a00dc42280e510ce09e40198872806f219c42f802710c602d443c80e50c7a15ec41b86d310e6114c43a83b500b60a5401b8e8a80b7114c02d86bd00f22acc35b40b581ca174405a409b81ca20dc06e884504221abc0d1809b10a1037615b8081154a03e205ac43f01c9026e06e809b016a20da06ec2cb10c5012e0258112814b047c4e880e0811b046c06e80fe811706641028168806b35c45604031852a3a62016c48b0375005e0458469075614bc00b8031005a099401380351252265c46c86770c1e1b2c00b8265005a34d44944031802e00b401a89ab11ca00b4018801703da009c125812880db02e4044867f19f900b60458dd704ca129c0458ebf005a009c018842908a2020404680a5190a02c4036890c814b022c1d581251ba20c9408280a4811b0204214808b1d7e119c0188265049606dc0de808d039a0b3c161875705d500b6016808b092a0994253802701160eb464680b101d6326201ecb2301722cca016cebb011500ae0a38ba0802f00d4131824b004e005c04582650262))) (q (ReplayFast.packedGroup 5 0x9c0148e6f0bb635cc002802500ee0a940488c2f025602a410483f50032007a014c08b00a636ca011c01501b9007e004803f013200760558b5a800f00240038830802b005400e83f9002100760118017002a169c00e84df003d008e00b80150b4e0e140f48009008212dc01e401580120e1c00b859b0b4201d40298015004606ac024401581ce0052011c09106fe00ec01383290086035401185cf00e228cc01a40239c3e00ba00bc017001207bc2d2802301f2009c055802a8047169404185170a26008c0f281ef0b4a168c2ce8027002202ac01489bf17462eac5c180b10aba00e45af8e85016a030c0998067006900ae0748ba2802f16940158082801300b402c80091a96024c016400980b2038c016808d013600246bd801706ba029407580d31b7d005e02c8009011a026c6bd84d71cd2005c08880d300b9004602d808300ae012c00881e903c60764047838500de0bec64a8c4718b630dc64e81df1779016e0f7804a80af012c02280af0621015604b85a680970284013401180ae307c0438c230022309c02b8c1f14b2296c08080d7017a306460d809f16cd004602b8c1f00220dac18c8c19184602fc02a8c1a8023015c60f808716ce296452d8c230022036c60c8c1b0cfe012c04581fa80af0e74041405580b2308c02a81ab183204040f78c2680ab308c5b38011017a30646138e8500aa009a028c02d004a148467785a519e9008609380af004e0c44022804f00420312026c0df16ee320c06d8c70805701640194007800e20e200cc0670395002e02082fe800f21a443d863d10c1000e001806100a1000e0318c6e80030dfc02c800f001612c41968007094a12bc00180010a59001600280190056033463e4005800a31ca015c00500322e545ce80c90055006664280050032036c639401980b200145ca80f702762e842d1859d1752325c00c855d1cca2c045c0804f0109006664b80cf07d203e2002cb79000a004464240058032001459f8af709ae01ca002c07900322a0c026837f18ca025c002832901ca015c33f80b3006a01d42d340059506025c6b68387070a01ec0d6804b0146001202bca83012e35b41c3837f01ca39bc2ed867f19fa2f0c6038ca517ba341c612811502c6066c02b82770239013602680790112334a026c07900322a0c02d804d01ca19fc67b80ed00d9016e03c801900fa0136025805a800b32945ee8d05194e341c603804d1a4e001203ec42b00f20064541807d00b7016c67b407d8cfe3a1405b407980322a0c5c58ba513c2135c18783130116002c34d8db306fe027200cca8300f22e2c4f08ba100fa2e7400c8ba9012f1374046837f079d) (q (ReplayFast.packedGroup 4 0x2401940038ae62342000c0170002000c0048001002e003c00281e903b2009c07480b101f2010400580c1000e004a005c009000a003c01380e9001603e2003c00901d203e402080b1002203044c78009008201fc12e8031000d004e004821f10b6094c43440118012020407e8026801f000400b804d0012005c000800f0022004c022809500d6011c07c801b0b360082009c0170002049a008c0bb001201a40228126801f00140008017001e022c03a82ff011d003e00b8001000a07a4007812713e603ca007c001002e02b46df8aeb024d00160008017009900060048005002e00540098043044a003c00089ef00210006004806f07c6005411281e9000a004c04685a100ea0f7c00040138012001407c8015002e009c1c280e90032004c4f8401980a6004459d83f900a900560048017002a00dc03b8005035a009c6b6808d0782038402980f901d2166c2d08013004a33cc6788c2f00ca30041e8838b19dd00560048005002e01bc0908d2f01f2009c0d380e901f5001600b8015000a07a40418013014d001601180150122005c03b8037000a013c09a81bb00ce022c09940058032005400b8023001200dc03b80910102009c0148d73061e017c002825f004a36fc054839700a203440588071003a001a00cc009002a005c01b80770046) (ReplayFast.packedGroup 2 0x6001c0458067000226bc47486ad12ed000607180870001000e00180070116019c4c788d50d5a258a001c005000e097400182b5037219440138443056a18240bb808b00ce01c2001c00504ba16dc003808b0886019c078800311c5001e0068000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20646 : (runProg 6 (evenMask 217) (s20646,get4 s20646 0) p20646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h80 h84 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4598 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,Z6072,Z1102,Z1102⟩,⟨(R Z2239 u108 108),(R Z7265 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3417⟩,⟨⟨Z159,(R (R (R Z4912 u38 38) u76 76) u102 102),Z159,Z159⟩,⟨Z1378,(R (R Z6329 u16 16) u80 80),Z1378,Z1378⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3730⟩,⟨⟨Z382,(R Z5253 u91 91),Z382,Z382⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5674 u38 38) u91 91) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z2007 103),Z6801,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3016,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4733 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z6134,Z1146,Z1146⟩,⟨(R u45 Z2302 45),(R Z7378 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3491⟩,⟨⟨(R u65 Z233 65),(R (R Z4997 u76 76) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1492 93),(R Z6374 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2502 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3797⟩,⟨⟨Z466,(R (R (R Z5434 u38 38) u90 90) u102 102),Z466,Z466⟩,⟨Z1789,(R Z6600 u64 64),Z1789,Z1789⟩,Z2734,(R Z4119 u76 76)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5754 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,(R Z6864 u108 108),Z2048,Z2048⟩,(R u124 (R u92 Z3091 92) 124),(R (R Z4422 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4773 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z6202,Z1195,Z1195⟩,⟨(R u109 Z2328 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨(R Z298 u102 102),(R (R Z5064 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6434,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2522,Z7674,Z2522,Z2522⟩,Z3873⟩,⟨⟨Z522,(R Z5527 u91 91),Z522,Z522⟩,⟨Z1827,Z6658,Z1827,Z1827⟩,(R u103 Z2833 103),Z4163⟩,⟨⟨(R Z960 u20 20),(R (R Z5972 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2136,Z7010,Z2136,Z2136⟩,Z3242,(R (R (R Z4479 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4831 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1230,(R (R Z6298 u16 16) u80 80),Z1230,Z1230⟩,⟨(R u45 Z2394 45),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3639⟩,⟨⟨Z347,Z5156,Z347,Z347⟩,⟨(R u93 Z1594 93),Z6484,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R Z7776 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3990⟩,⟨⟨Z574,(R (R (R (R Z5589 u38 38) u90 90) u91 91) u102 102),Z574,Z574⟩,⟨Z1851,(R (R Z6764 u16 16) u80 80),Z1851,Z1851⟩,(R u49 Z2908 49),Z4230⟩,⟨⟨(R u84 Z1027 84),Z6012,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2187,Z7175,Z2187,Z2187⟩,Z3324,(R Z4530 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4603 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z6086,Z1114,Z1114⟩,⟨Z2246,(R Z7291 u64 64),Z2246,Z2246⟩,Z3452⟩,⟨⟨(R Z166 u20 20),(R Z4930 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1383 u28 28),(R (R Z6341 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2469,(R (R (R Z7471 u16 16) u80 80) u108 108),Z2469,Z2469⟩,Z3741⟩,⟨⟨Z392,(R Z5263 u96 96),Z392,Z392⟩,⟨Z1752,(R Z6574 u108 108),Z1752,Z1752⟩,⟨(R u113 Z2616 113),(R Z7836 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5708 u38 38) u96 96) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z2013 103),Z6842,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z3023 u60 60),(R Z4378 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4738 u76 76) u90 90),Z35,Z35⟩,⟨Z1155,(R Z6144 u108 108),Z1155,Z1155⟩,⟨(R u109 Z2314 109),(R Z7391 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩,⟨⟨Z261,(R (R Z5006 u76 76) u96 96),Z261,Z261⟩,⟨(R u93 Z1497 93),Z6390,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z7643,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3826⟩,⟨⟨Z478,(R Z5458 u96 96),Z478,Z478⟩,⟨(R u103 Z1808 103),Z6612,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4130⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2063 103),Z6875,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u109 (R u93 Z3147 93) 109),(R (R (R Z4434 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,Z6238,Z1199,Z1199⟩,⟨(R u45 Z2333 45),(R (R Z7424 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3594⟩,⟨⟨Z308,Z5108,Z308,Z308⟩,⟨Z1553,Z6456,Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z7684 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3878⟩,⟨⟨Z531,(R Z5536 u96 96),Z531,Z531⟩,⟨Z1831,Z6690,Z1831,Z1831⟩,(R u56 Z2844 56),Z4194⟩,⟨⟨(R Z988 u91 91),Z5982,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2156,(R (R Z7070 u16 16) u80 80),Z2156,Z2156⟩,Z3258,(R Z4492 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4852 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R (R Z6304 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3645⟩,⟨⟨Z357,(R (R Z5164 u38 38) u102 102),Z357,Z357⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6536,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7786 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5607 u90 90) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1860,(R (R Z6779 u16 16) u80 80),Z1860,Z1860⟩,(R u113 Z2933 113),Z4251⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),Z6030,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2197,(R (R Z7189 u16 16) u80 80),Z2197,Z2197⟩,Z3339,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,Z6104,Z1135,Z1135⟩,⟨Z2253,(R (R Z7303 u16 16) u80 80),Z2253,Z2253⟩,Z3460⟩,⟨⟨(R u84 Z183 84),(R (R Z4966 u76 76) u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1475 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7476 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3760⟩,⟨⟨(R Z404 u80 80),(R (R Z5280 u38 38) u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1760 u102 102),Z6584,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u124 Z2662 124),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨Z767,(R (R (R Z5719 u38 38) u96 96) u102 102),Z767,Z767⟩,⟨(R u103 Z2024 103),(R Z6849 u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 Z3033 124),Z4384⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4744 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z6160,Z1167,Z1167⟩,⟨(R u109 Z2318 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩,⟨⟨Z284,(R Z5014 u76 76),Z284,Z284⟩,⟨(R u29 Z1501 29),Z6410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z7654,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3842⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5475 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1819,Z6620,Z1819,Z1819⟩,(R (R Z2785 u102 102) u126 126),(R Z4146 u96 96)⟩,⟨⟨(R u84 Z921 84),(R (R Z5802 u38 38) u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2083,(R (R Z6934 u16 16) u80 80),Z2083,Z2083⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4804 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1209,Z6262,Z1209,Z1209⟩,⟨(R u109 Z2356 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3615⟩,⟨⟨(R u103 Z335 103),(R (R (R Z5118 u38 38) u90 90) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1557 29),Z6464,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z7742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3882⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5553 u38 38) u102 102),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1835,(R Z6700 u64 64),Z1835,Z1835⟩,(R u56 Z2852 56),(R Z4206 u91 91)⟩,⟨⟨(R u84 Z1019 84),Z5994,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2171,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2171,Z2171⟩,(R u124 Z3296 124),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1316,(R (R Z6314 u16 16) u80 80),Z1316,Z1316⟩,⟨(R u109 Z2420 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3665⟩,⟨⟨Z365,Z5217,Z365,Z365⟩,⟨Z1659,(R Z6544 u108 108),Z1659,Z1659⟩,⟨(R u49 Z2587 49),(R Z7800 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4030⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5618 u38 38) u90 90) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1868 u108 108),(R (R Z6784 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u62 Z2953 62),(R Z4318 u90 90)⟩,⟨⟨(R u84 Z1038 84),Z6046,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2211,(R (R Z7194 u16 16) u80 80),Z2211,Z2211⟩,Z3359,(R (R Z4556 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z6118,Z1142,Z1142⟩,⟨(R Z2266 u60 60),(R Z7361 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3465⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4980 u76 76) u90 90) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),Z6354,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3769⟩,⟨⟨(R u65 Z447 65),(R Z5420 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,(R u124 (R u84 Z2674 84) 124),(R Z4095 u76 76)⟩,⟨⟨Z776,(R Z5733 u96 96),Z776,Z776⟩,⟨(R u103 Z2028 103),(R Z6856 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 Z3083 124),Z4398⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z6186,Z1181,Z1181⟩,⟨(R u109 Z2322 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨Z294,(R (R (R Z5028 u38 38) u76 76) u102 102),Z294,Z294⟩,⟨(R u29 Z1505 29),(R Z6422 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z7667 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3855⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5512 u38 38) u90 90) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1823,(R Z6640 u108 108),Z1823,Z1823⟩,(R u103 Z2827 103),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨Z954,Z5958,Z954,Z954⟩,⟨(R u109 Z2121 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4471 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4817 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 Z1216 56),(R Z6290 u64 64),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2382,(R (R Z7432 u16 16) u80 80),Z2382,Z2382⟩,Z3619⟩,⟨⟨Z343,(R Z5142 u96 96),Z343,Z343⟩,⟨(R u29 Z1567 29),Z6473,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3922 u90 90)⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z5571,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1845,(R (R Z6749 u16 16) u80 80),Z1845,Z1845⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z6002 u108 108),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R Z2183 u108 108),(R (R Z7080 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3319,(R (R (R Z4520 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4875 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2424 109),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3716⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5238 u38 38) u90 90) u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z7804,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4054 u76 76)⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z5654 u38 38) u91 91) u96 96) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6788 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u124 Z2986 124),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u93 Z1083 93),Z6062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2235,(R (R Z7198 u16 16) u80 80),Z2235,Z2235⟩,Z3382,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4599 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,(R Z6074 u108 108),Z1107,Z1107⟩,⟨(R Z2240 u108 108),(R Z7272 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3427⟩,⟨⟨(R Z162 u20 20),(R Z4914 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1380,(R (R Z6330 u16 16) u80 80),Z1380,Z1380⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z383,(R Z5257 u91 91),Z383,Z383⟩,⟨Z1712,(R Z6568 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7823 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4072 u76 76) u90 90)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5675 u38 38) u91 91) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z2008 103),(R Z6805 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3018,(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4734 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,Z6136,Z1147,Z1147⟩,⟨(R u45 Z2305 45),(R (R Z7382 u64 64) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3493⟩,⟨⟨Z247,(R (R Z5002 u76 76) u96 96),Z247,Z247⟩,⟨(R u93 Z1493 93),Z6378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3799⟩,⟨⟨Z471,(R Z5436 u90 90),Z471,Z471⟩,⟨(R Z1791 u39 39),(R Z6602 u108 108),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u62 (R u56 Z2736 56) 62),(R Z4120 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5755 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z2049 56),(R (R Z6868 u64 64) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 (R u92 Z3093 92) 124),(R (R Z4426 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,(R Z6206 u108 108),Z1196,Z1196⟩,⟨Z2329,(R (R Z7419 u16 16) u80 80),Z2329,Z2329⟩,Z3575⟩,⟨⟨(R Z299 u102 102),(R (R Z5093 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6444,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2523 49),(R Z7677 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3874⟩,⟨⟨Z524,(R Z5531 u91 91),Z524,Z524⟩,⟨Z1828,Z6662,Z1828,Z1828⟩,(R Z2835 u120 120),Z4186⟩,⟨⟨Z962,Z5974,Z962,Z962⟩,⟨Z2150,Z7022,Z2150,Z2150⟩,Z3244,(R Z4486 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4840 u38 38) u91 91) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1233 84),(R (R Z6300 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u45 Z2395 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩,⟨⟨Z353,(R (R Z5158 u38 38) u102 102),Z353,Z353⟩,⟨(R u93 Z1595 93),Z6486,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),(R Z7777 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3998 u90 90)⟩,⟨⟨Z580,(R (R (R (R Z5599 u38 38) u90 90) u96 96) u102 102),Z580,Z580⟩,⟨Z1854,Z6771,Z1854,Z1854⟩,(R u49 Z2913 49),Z4231⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z6014,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R Z2188 u108 108),Z7180,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3325,(R Z4531 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4604 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1117,Z6088,Z1117,Z1117⟩,⟨Z2247,(R (R Z7295 u16 16) u80 80),Z2247,Z2247⟩,Z3454⟩,⟨⟨(R Z167 u20 20),(R Z4932 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1468 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2475,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2475,Z2475⟩,Z3756⟩,⟨⟨Z395,(R (R Z5268 u38 38) u102 102),Z395,Z395⟩,⟨Z1753,(R Z6576 u108 108),Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R Z7839 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4079 u76 76) u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z5710 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z2015 103),Z6843,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z3026 124),Z4381⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4740 u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z6146,Z1158,Z1158⟩,⟨(R u109 Z2315 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3501⟩,⟨⟨Z268,(R (R Z5007 u76 76) u96 96),Z268,Z268⟩,⟨(R u93 Z1498 93),Z6392,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R Z7645 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3827⟩,⟨⟨Z483,(R Z5459 u96 96),Z483,Z483⟩,⟨(R u103 Z1809 103),Z6614,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2782 u120 120) u126 126),Z4136⟩,⟨⟨(R Z906 u20 20),(R (R Z5796 u38 38) u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z2065 103),(R Z6882 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4435 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4800 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,Z6242,Z1201,Z1201⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7425 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3595⟩,⟨⟨Z321,Z5110,Z321,Z321⟩,⟨(R u29 Z1554 29),Z6458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z7736,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3879⟩,⟨⟨Z534,(R Z5537 u96 96),Z534,Z534⟩,⟨Z1832,Z6692,Z1832,Z1832⟩,(R u56 Z2846 56),Z4198⟩,⟨⟨(R u84 Z1016 84),Z5984,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2158,(R (R Z7072 u16 16) u80 80),Z2158,Z2158⟩,Z3260,(R Z4494 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4858 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,(R (R Z6310 u16 16) u80 80),Z1278,Z1278⟩,⟨(R u109 Z2411 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3647⟩,⟨⟨Z359,(R Z5209 u90 90),Z359,Z359⟩,⟨(R (R Z1630 u16 16) u64 64),Z6538,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R Z7797 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4015 u38 38) u102 102)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5608 u38 38) u90 90) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1863,(R (R Z6780 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2934 113),Z4252⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z6034,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z2198,(R (R Z7190 u16 16) u80 80),Z2198,Z2198⟩,Z3351,(R Z4551 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1136,Z6106,Z1136,Z1136⟩,⟨Z2255,(R (R Z7305 u16 16) u80 80),Z2255,Z2255⟩,Z3462⟩,⟨⟨(R u84 Z186 84),(R (R Z4968 u76 76) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2485 u80 80),(R (R Z7477 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3762⟩,⟨⟨(R Z405 u80 80),(R (R Z5284 u38 38) u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1761 u102 102),Z6586,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u124 (R u84 Z2663 84) 124),(R (R (R Z4087 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2025 103),Z6850,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3051 u91 91),(R (R Z4386 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4750 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1170,(R (R Z6174 u16 16) u80 80),Z1170,Z1170⟩,⟨(R u109 Z2319 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3524⟩,⟨⟨Z285,(R (R (R Z5022 u38 38) u76 76) u102 102),Z285,Z285⟩,⟨(R u29 Z1502 29),Z6414,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z7661,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3847⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5476 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1820,(R Z6630 u108 108),Z1820,Z1820⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z4147 u96 96)⟩,⟨⟨(R Z934 u90 90),(R (R Z5806 u38 38) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u45 Z2084 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4466 u90 90)⟩⟩,⟨⟨⟨Z87,Z4806,Z87,Z87⟩,⟨(R u56 Z1210 56),(R Z6266 u108 108),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2359 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3616⟩,⟨⟨(R u103 Z336 103),(R (R (R Z5129 u38 38) u91 91) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1564 29),(R Z6466 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z7743,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3883⟩,⟨⟨(R Z560 u76 76),(R (R Z5554 u38 38) u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1836,(R (R Z6716 u16 16) u80 80),Z1836,Z1836⟩,(R u56 Z2853 56),(R Z4210 u96 96)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z5996,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2179,(R (R Z7076 u16 16) u80 80),Z2179,Z2179⟩,(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4869 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R (R Z6316 u16 16) u80 80),Z1317,Z1317⟩,⟨(R u109 Z2421 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3668⟩,⟨⟨Z366,(R (R Z5226 u38 38) u102 102),Z366,Z366⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7801 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4046⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5619 u38 38) u90 90) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1869 u108 108),(R (R Z6785 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 Z2965 62),(R Z4322 u91 91)⟩,⟨⟨(R u29 Z1044 29),Z6050,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2212,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2212,Z2212⟩,Z3372,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,Z6122,Z1143,Z1143⟩,⟨(R Z2267 u60 60),(R Z7369 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3467⟩,⟨⟨(R u65 Z221 65),(R (R Z4981 u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1488 93),Z6362,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3773⟩,⟨⟨Z459,Z5424,Z459,Z459⟩,⟨(R Z1786 u39 39),Z6594,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2694 49),(R Z4099 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5737 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2029 103),Z6857,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R u92 Z3085 92) 124),Z4399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4770,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,Z6188,Z1183,Z1183⟩,⟨(R u109 Z2324 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3559⟩,⟨⟨(R Z295 u102 102),(R Z5041 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1506 29),(R Z6424 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R Z7668 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3861⟩,⟨⟨Z512,(R (R Z5521 u91 91) u96 96),Z512,Z512⟩,⟨Z1824,(R (R Z6650 u64 64) u108 108),Z1824,Z1824⟩,Z2828,(R (R Z4155 u38 38) u102 102)⟩,⟨⟨(R Z957 u20 20),Z5960,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z2122 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4472 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4819,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 Z1217 56),(R Z6292 u64 64),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2383 45),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3620⟩,⟨⟨(R u103 Z344 103),(R Z5147 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1568 29),Z6474,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),(R Z7758 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3938 u38 38) u102 102)⟩,⟨⟨(R Z564 u91 91),Z5576,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1847,Z6756,Z1847,Z1847⟩,(R (R u56 Z2865 56) u64 64),(R (R Z4219 u38 38) u102 102)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z6004 u108 108),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R Z2184 u108 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3320,(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4888,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1374,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1374,Z1374⟩,⟨Z2435,(R (R Z7462 u16 16) u80 80),Z2435,Z2435⟩,Z3718⟩,⟨⟨(R Z378 u16 16),(R Z5242 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7808,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4055 u76 76)⟩,⟨⟨Z714,(R (R Z5656 u91 91) u96 96),Z714,Z714⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6790 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2997 u90 90) u126 126),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z1091,Z6066,Z1091,Z1091⟩,⟨(R Z2236 u108 108),(R (R Z7199 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3385,Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4600 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,Z6078,Z1108,Z1108⟩,⟨Z2241,(R (R Z7277 u64 64) u108 108),Z2241,Z2241⟩,Z3434⟩,⟨⟨(R Z164 u20 20),(R (R Z4924 u76 76) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1381 u28 28),(R (R Z6334 u16 16) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3735⟩,⟨⟨Z385,(R (R (R Z5259 u38 38) u96 96) u102 102),Z385,Z385⟩,⟨(R Z1735 u38 38),Z6570,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2614 113),Z7833,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4075 u76 76) u91 91)⟩,⟨⟨Z722,(R (R (R Z5679 u38 38) u91 91) u102 102),Z722,Z722⟩,⟨(R u103 Z2009 103),Z6840,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3020 u60 60),(R Z4374 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4736 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z6138,Z1148,Z1148⟩,⟨(R (R u45 Z2312 45) u61 61),Z7383,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3495⟩,⟨⟨Z249,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z249,Z249⟩,⟨(R u93 Z1494 93),Z6382,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3800⟩,⟨⟨Z472,(R (R (R Z5445 u38 38) u91 91) u102 102),Z472,Z472⟩,⟨(R u103 Z1796 103),(R Z6604 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u62 (R u56 Z2745 56) 62),Z4122⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5756 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z2050 56),Z6869,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 (R u92 Z3096 92) 124),(R (R Z4428 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4775 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z6210,Z1197,Z1197⟩,⟨(R u45 Z2330 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨Z300,(R Z5104 u96 96),Z300,Z300⟩,⟨(R u93 Z1534 93),(R Z6446 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z7678,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3875⟩,⟨⟨Z525,(R (R (R Z5533 u38 38) u96 96) u102 102),Z525,Z525⟩,⟨Z1829,Z6666,Z1829,Z1829⟩,(R u56 Z2841 56),Z4187⟩,⟨⟨(R u84 Z968 84),Z5976,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2151,(R (R Z7038 u16 16) u80 80),Z2151,Z2151⟩,Z3246,(R Z4487 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4848 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1239 84),(R (R Z6301 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2398 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3642⟩,⟨⟨Z354,(R (R Z5159 u38 38) u102 102),Z354,Z354⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6490 u64 64),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2574,(R (R Z7781 u64 64) u108 108),Z2574,Z2574⟩,(R Z4002 u91 91)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5601 u90 90) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1856,Z6774,Z1856,Z1856⟩,(R u113 Z2921 113),Z4234⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z6016,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2189,(R Z7187 u64 64),Z2189,Z2189⟩,Z3335,(R Z4532 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4619 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z6090,Z1119,Z1119⟩,⟨Z2249,(R (R Z7298 u16 16) u80 80),Z2249,Z2249⟩,Z3456⟩,⟨⟨(R u84 Z173 84),(R (R Z4955 u76 76) u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1470 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2482 u108 108),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3758⟩,⟨⟨(R Z400 u80 80),(R (R Z5278 u38 38) u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1754,Z6578,Z1754,Z1754⟩,⟨Z2626,(R Z7845 u64 64),Z2626,Z2626⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z747 u16 16),(R Z5712 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z2019 103),(R Z6847 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3028 124),Z4382⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4741 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z6154,Z1160,Z1160⟩,⟨(R u109 Z2316 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3503⟩,⟨⟨(R Z270 u38 38),(R (R Z5011 u76 76) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1499 93),(R Z6398 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z7646,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3829⟩,⟨⟨Z492,(R (R Z5464 u38 38) u102 102),Z492,Z492⟩,⟨Z1815,Z6616,Z1815,Z1815⟩,(R (R Z2783 u102 102) u120 120),(R Z4138 u90 90)⟩,⟨⟨(R Z907 u20 20),(R (R Z5797 u38 38) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2074,(R (R Z6886 u16 16) u80 80),Z2074,Z2074⟩,(R u109 (R u93 Z3151 93) 109),(R Z4442 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4801 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z6246,Z1203,Z1203⟩,⟨(R u45 Z2336 45),(R (R Z7426 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩,⟨⟨(R Z323 u39 39),(R (R Z5116 u90 90) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1555 29),Z6460,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z7740 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3880⟩,⟨⟨Z551,(R (R Z5542 u38 38) u102 102),Z551,Z551⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,(R u56 Z2847 56),(R Z4202 u90 90)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),Z5990,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2159,(R (R Z7073 u16 16) u80 80),Z2159,Z2159⟩,Z3261,(R Z4510 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4859 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2412 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨Z360,(R Z5211 u96 96),Z360,Z360⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6540,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R Z7798 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5610 u90 90),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1865 u108 108),(R (R Z6781 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2942,Z4314⟩,⟨⟨(R u84 Z1034 84),Z6038,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2199,(R (R Z7192 u16 16) u80 80),Z2199,Z2199⟩,Z3352,(R Z4552 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z6110 u16 16) u80 80),Z1137,Z1137⟩,⟨Z2257,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2257,Z2257⟩,Z3463⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4970 u38 38) u76 76) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1484 93),Z6350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3763⟩,⟨⟨(R u1 Z408 1),Z5298,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1762,Z6588,Z1762,Z1762⟩,(R u124 Z2668 124),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z2026 103),Z6851,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 Z3079 124),(R (R Z4387 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4755 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1172,Z6178,Z1172,Z1172⟩,⟨(R u109 Z2320 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3528⟩,⟨⟨Z287,(R (R (R Z5023 u38 38) u76 76) u102 102),Z287,Z287⟩,⟨(R u29 Z1503 29),Z6416,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),Z7662,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3850⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5480 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1821,(R Z6636 u108 108),Z1821,Z1821⟩,Z2787,(R Z4148 u96 96)⟩,⟨⟨Z936,(R (R Z5810 u38 38) u102 102),Z936,Z936⟩,⟨(R u109 Z2110 109),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 (R Z3183 u61 61) 62),(R Z4467 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4815 u96 96),Z88,Z88⟩,⟨(R u56 Z1211 56),Z6270,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2362 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3617⟩,⟨⟨Z340,(R (R (R Z5139 u38 38) u96 96) u102 102),Z340,Z340⟩,⟨(R u29 Z1565 29),(R Z6468 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R Z7748 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3885⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R (R Z5558 u38 38) u102 102),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1837,Z6723,Z1837,Z1837⟩,(R u56 Z2856 56),(R Z4211 u96 96)⟩,⟨⟨(R u84 Z1021 84),Z5998,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2180,(R (R Z7077 u16 16) u80 80),Z2180,Z2180⟩,Z3317,(R (R (R Z4518 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4870 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1325,(R (R Z6318 u16 16) u80 80),Z1325,Z1325⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7459 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3710⟩,⟨⟨Z369,Z5230,Z369,Z369⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4048⟩,⟨⟨Z671,(R (R (R Z5620 u38 38) u90 90) u102 102),Z671,Z671⟩,⟨(R Z1870 u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2970 u60 60),(R Z4326 u96 96)⟩,⟨⟨Z1065,Z6052,Z1065,Z1065⟩,⟨Z2230,(R (R Z7196 u16 16) u80 80),Z2230,Z2230⟩,Z3373,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z6130,Z1144,Z1144⟩,⟨(R u45 Z2297 45),(R Z7370 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3488⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4982 u38 38) u76 76) u90 90) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1490 93),Z6366,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3793⟩,⟨⟨Z460,Z5426,Z460,Z460⟩,⟨(R Z1787 u39 39),Z6596,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2708 113),(R Z4100 u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,(R u124 (R u92 Z3087 92) 124),Z4402⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4771 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z6194,Z1184,Z1184⟩,⟨(R u109 Z2325 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R Z296 u102 102),(R Z5042 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6426,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2519 113),(R Z7669 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3866⟩,⟨⟨Z518,(R (R (R Z5523 u38 38) u91 91) u102 102),Z518,Z518⟩,⟨Z1825,Z6654,Z1825,Z1825⟩,(R u103 Z2830 103),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R Z958 u20 20),Z5962,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z2128 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3235 u61 61) u64 64),(R Z4475 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4820,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1221 56),(R (R Z6294 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 Z2385 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3633⟩,⟨⟨(R u103 Z345 103),(R (R Z5148 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1569 29),Z6478,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),(R Z7769 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3974 u76 76)⟩,⟨⟨Z567,Z5580,Z567,Z567⟩,⟨Z1848,Z6759,Z1848,Z1848⟩,(R u49 Z2895 49),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R u84 Z1025 84),Z6006,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z2185 u108 108),Z7158,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3321,(R Z4527 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4910 u76 76) u96 96),Z141,Z141⟩,⟨Z1375,(R (R Z6326 u16 16) u80 80),Z1375,Z1375⟩,⟨Z2440,(R (R Z7463 u16 16) u80 80),Z2440,Z2440⟩,Z3722⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5249 u38 38) u91 91) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7818 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z718 u80 80),(R (R Z5657 u91 91) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2999,Z4347⟩,⟨⟨Z1095,Z6068,Z1095,Z1095⟩,⟨(R Z2237 u108 108),(R (R Z7200 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3395,(R (R Z4595 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4602 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,Z6082,Z1111,Z1111⟩,⟨Z2243,Z7278,Z2243,Z2243⟩,Z3451⟩,⟨⟨(R Z165 u20 20),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1382 u28 28),(R (R Z6336 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3739⟩,⟨⟨Z389,(R Z5262 u96 96),Z389,Z389⟩,⟨Z1736,Z6572,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z7834,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z724,(R Z5693 u91 91),Z724,Z724⟩,⟨(R u103 Z2010 103),(R Z6841 u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z3021 u60 60),(R Z4376 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4737 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z6142 u108 108),Z1154,Z1154⟩,⟨(R u109 Z2313 109),(R Z7387 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩,⟨⟨Z258,(R (R Z5005 u76 76) u96 96),Z258,Z258⟩,⟨(R u93 Z1496 93),Z6386,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z7618,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823⟩,⟨⟨Z475,(R (R (R Z5455 u38 38) u96 96) u102 102),Z475,Z475⟩,⟨Z1800,Z6606,Z1800,Z1800⟩,(R u62 (R u56 Z2749 56) 62),Z4124⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5760 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2061 103),(R Z6873 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 (R Z3099 u108 108) 124),(R Z4431 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,Z6218,Z1198,Z1198⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3591⟩,⟨⟨Z302,(R (R Z5106 u38 38) u102 102),Z302,Z302⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6454,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2525 49),(R Z7681 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3876⟩,⟨⟨Z530,(R Z5535 u96 96),Z530,Z530⟩,⟨Z1830,Z6674,Z1830,Z1830⟩,(R u56 Z2843 56),Z4188⟩,⟨⟨(R u84 Z972 84),Z5978,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2152,(R (R Z7069 u16 16) u80 80),Z2152,Z2152⟩,Z3255,(R Z4490 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z6302 u16 16) u80 80),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u109 Z2409 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨Z356,(R (R Z5160 u38 38) u102 102),Z356,Z356⟩,⟨(R (R Z1628 u28 28) u64 64),Z6534,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2575,Z7782,Z2575,Z2575⟩,(R Z4006 u96 96)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5603 u90 90) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1857,(R Z6778 u64 64),Z1857,Z1857⟩,(R u113 Z2927 113),Z4250⟩,⟨⟨(R u84 Z1031 84),Z6024,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2192,(R (R Z7188 u16 16) u80 80),Z2192,Z2192⟩,Z3337,(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4620 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R Z6098 u64 64),Z1124,Z1124⟩,⟨Z2251,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2251,Z2251⟩,Z3458⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1473 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7474 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3759⟩,⟨⟨Z402,(R (R Z5279 u38 38) u102 102),Z402,Z402⟩,⟨(R Z1759 u102 102),Z6582,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2652 u20 20) u60 60),(R Z4084 u76 76)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z2022 103),Z6848,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3031 124),Z4383⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,Z6156,Z1161,Z1161⟩,⟨(R u109 Z2317 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩,⟨⟨Z281,(R (R (R Z5012 u38 38) u76 76) u102 102),Z281,Z281⟩,⟨Z1500,Z6402,Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R Z7653 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3830⟩,⟨⟨Z503,(R (R Z5474 u38 38) u102 102),Z503,Z503⟩,⟨Z1818,Z6618,Z1818,Z1818⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4142 u91 91)⟩,⟨⟨Z908,(R (R Z5801 u38 38) u102 102),Z908,Z908⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6902 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4802 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1205 56),Z6258,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3614⟩,⟨⟨Z334,(R Z5117 u90 90),Z334,Z334⟩,⟨(R u29 Z1556 29),Z6462,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z7741 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3881⟩,⟨⟨Z556,(R (R Z5552 u38 38) u102 102),Z556,Z556⟩,⟨Z1834,(R Z6698 u64 64),Z1834,Z1834⟩,(R u56 Z2850 56),(R Z4203 u90 90)⟩,⟨⟨(R u84 Z1018 84),Z5992,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2170,(R (R Z7074 u16 16) u80 80),Z2170,Z2170⟩,Z3263,(R Z4512 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z6313 u16 16) u80 80),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3651⟩,⟨⟨Z363,(R (R Z5213 u38 38) u102 102),Z363,Z363⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6542 u108 108),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7799 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4022⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5616 u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1866 u108 108),(R (R Z6783 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2946,Z4316⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z6042 u16 16) u80 80),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2209,(R (R Z7193 u16 16) u80 80),Z2209,Z2209⟩,Z3357,(R (R Z4555 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z6114,Z1140,Z1140⟩,⟨Z2260,Z7338,Z2260,Z2260⟩,Z3464⟩,⟨⟨Z194,(R Z4972 u76 76),Z194,Z194⟩,⟨(R u93 Z1486 93),Z6352,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7481 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3764⟩,⟨⟨(R u65 Z434 65),Z5302,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1763 u102 102),Z6590,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u124 (R u84 Z2669 84) 124),(R Z4094 u76 76)⟩,⟨⟨(R Z774 u80 80),(R Z5732 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2027 103),(R Z6855 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u124 (R u92 Z3082 92) 124),(R (R Z4388 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4759 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z6182,Z1180,Z1180⟩,⟨(R u109 Z2321 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3536⟩,⟨⟨Z290,(R (R (R Z5024 u38 38) u76 76) u102 102),Z290,Z290⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6418,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2515 113),Z7663,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3854⟩,⟨⟨(R Z510 u90 90),Z5494,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1822,(R Z6638 u108 108),Z1822,Z1822⟩,(R u56 Z2796 56),Z4152⟩,⟨⟨Z953,Z5954,Z953,Z953⟩,⟨(R u109 Z2115 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3211,(R (R Z4470 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1215,Z6278,Z1215,Z1215⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7431 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3618⟩,⟨⟨(R u103 Z341 103),(R Z5141 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1566 29),Z6470,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R Z7749 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3886⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z5566,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1838,(R (R Z6733 u16 16) u80 80),Z1838,Z1838⟩,(R u56 Z2859 56),(R Z4212 u96 96)⟩,⟨⟨(R u84 Z1022 84),Z6000,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2182,(R (R Z7078 u16 16) u80 80),Z2182,Z2182⟩,Z3318,(R (R (R Z4519 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4871 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1327,Z1327⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3715⟩,⟨⟨Z372,(R (R Z5236 u90 90) u96 96),Z372,Z372⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6552,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z7803,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4050 u76 76)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5624 u38 38) u90 90) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1871,(R (R Z6787 u16 16) u80 80),Z1871,Z1871⟩,(R u124 Z2975 124),Z4330⟩,⟨⟨(R u93 Z1070 93),Z6054,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2231,(R (R Z7197 u16 16) u80 80),Z2231,Z2231⟩,Z3375,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4706,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1145,Z6132,Z1145,Z1145⟩,⟨(R u45 Z2301 45),(R Z7376 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3489⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4993 u38 38) u76 76) u91 91) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1491 93),Z6368,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2497 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3794⟩,⟨⟨Z465,(R (R Z5432 u90 90) u96 96),Z465,Z465⟩,⟨(R Z1788 u39 39),(R Z6598 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2719 113),(R Z4102 u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u56 Z2047 56),(R Z6863 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3089 124),Z4418⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4772 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z6198,Z1193,Z1193⟩,⟨(R u109 Z2326 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨(R Z297 u102 102),(R Z5060 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1508 29),Z6430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z7673,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3868⟩,⟨⟨Z519,(R Z5525 u91 91),Z519,Z519⟩,⟨Z1826,Z6656,Z1826,Z1826⟩,Z2831,Z4162⟩,⟨⟨(R Z959 u20 20),(R (R Z5970 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2133,(R Z7009 u108 108),Z2133,Z2133⟩,(R Z3237 u61 61),(R (R (R Z4478 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4829 u38 38) u90 90) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1228 84),(R (R Z6296 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2386 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3635⟩,⟨⟨(R u103 Z346 103),Z5150,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1593 93),Z6480,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z7770,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3978⟩,⟨⟨Z569,(R (R (R Z5587 u90 90) u91 91) u96 96),Z569,Z569⟩,⟨Z1850,(R Z6763 u64 64),Z1850,Z1850⟩,(R u49 Z2902 49),Z4226⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z6010,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R Z2186 u108 108),(R (R Z7173 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3323,(R Z4528 u96 96)⟩⟩,⟨⟨⟨Z148,(R Z4911 u76 76),Z148,Z148⟩,⟨Z1376,(R (R Z6328 u16 16) u80 80),Z1376,Z1376⟩,⟨(R Z2457 u16 16),(R (R Z7466 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3729⟩,⟨⟨Z380,(R Z5252 u91 91),Z380,Z380⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7819 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4063 u76 76)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5663 u38 38) u91 91) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z2004 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3011,Z4350⟩,⟨⟨Z1101,Z6070,Z1101,Z1101⟩,⟨(R Z2238 u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3397,(R (R Z4596 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20646 ok20646)

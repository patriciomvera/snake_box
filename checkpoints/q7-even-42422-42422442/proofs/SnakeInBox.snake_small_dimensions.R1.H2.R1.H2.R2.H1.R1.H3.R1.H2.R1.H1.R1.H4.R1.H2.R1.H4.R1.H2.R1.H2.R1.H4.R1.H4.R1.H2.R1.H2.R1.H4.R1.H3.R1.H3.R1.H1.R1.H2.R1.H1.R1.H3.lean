import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 94568469331996) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 9298239993616737894484) (lf 4362592311) (lf 4362592311)) (node (lf 1089999768121016482) (lf 8707601867903835865096) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 139648580960286) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 1130522263121756172) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 8707908114877520871436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 810742501865848876) (lf 10671480967) (lf 10671480967)) (node (lf 3020234769) (lf 8265060173910305767468) (lf 3020234769) (lf 3020234769)) (node (lf 9003002018649834406036) (lf 90168208523300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 1044917583901933590) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870386419851398) (lf 1144052852273938499) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669463) (lf 1144014369366474806) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 1062968269717995608) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 127550328799302) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 729663413244969092) (lf 3359035) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019320927797406) (lf 139654083887216) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876133) (lf 9002839845076273135624) (lf 1876133) (lf 1876133))) (node (node (lf 42333143932939) (lf 3244417) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315234829) (lf 6715425583125804515368) (lf 7315234829) (lf 7315234829)) (node (lf 16040681615) (lf 1044920335231418382) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590605) (lf 9076861011850404134926) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956877) (lf 100066497396790) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 7896026214343152943150) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1130531060959739942) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329169461) (lf 9076861016248450646038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056277933621256) (lf 8264898028930557345808) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362543159) (lf 1135017065582231616) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 1130538762238869612) (lf 14832804045) (lf 14832804045)) (node (lf 8523620417) (lf 1099008059235991632) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1220741) (lf 3293521) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 774706001621647390) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561924391044) (lf 1130504670667014152) (lf 116561924391044) (lf 116561924391044)) (node (lf 16577781927) (lf 9003056017858387312648) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 1143993478645571600) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468879) (lf 8855401018067335692328) (lf 3154468879) (lf 3154468879)) (node (lf 12396716473473078755400) (lf 137998642053140) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 8707691946493453205524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3557007381) (lf 13423108168) (lf 3557007381) (lf 3557007381)) (node (lf 134702322573461) (lf 123156980039726) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 1062950675384467512) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 1071946878650286116) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 100065222246416) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 1135024762163740736) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 8781280757807751200776) (lf 1827031) (lf 1827031)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 1080950779504230430) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 1107970729612066824) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 7969669056758351577100) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81604190059559036492267526) (lf 1134992876326379548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 98967589650476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711230546) (lf 137998776270870) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584211049) (lf 6789140491931134230550) (lf 7584211049) (lf 7584211049))) (node (node (lf 5838659603) (lf 1144031961552699459) (lf 5838659603) (lf 5838659603)) (node (lf 65424767508531) (lf 7822320306140008218676) (lf 65424767508531) (lf 65424767508531)) (node (lf 778315) (lf 138004682096710) (lf 778315) (lf 778315)) (node (lf 1144050110474928310) (lf 101160439038008) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15033680028) (lf 123154966773776) (lf 15033680028) (lf 15033680028)) (node (lf 1548349) (lf 9371954905720602493000) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 8707529810309797806088) (lf 827459) (lf 827459)) (lf 3490077)))) (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 7896017197248293535772) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228309039) (lf 8855446079352376918102) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 747672309632122888) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294115631238) (lf 3342709) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1044936279962452104) (lf 7379472340983537303592) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388921869) (lf 1071941932861472780) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623227781164) (lf 6789068429939049660430) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1187857) (lf 1080958479508570156) (lf 1187857) (lf 1187857)) (node (lf 7583670289) (lf 9371900847131911159852) (lf 7583670289) (lf 7583670289)) (node (lf 65426915254295) (lf 1071946881670430756) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175169768) (lf 972859988790345750) (lf 16175169768) (lf 16175169768))) (node (node (lf 5972877333) (lf 6198817656675055681552) (lf 5972877333) (lf 5972877333)) (node (lf 105015642742935) (lf 8265105215404137693238) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 1062977065811017832) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 135247849717830) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 8265096193911231774748) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 698136016694919176) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1044909887320539144) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 783715955024183312) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 819747495453573160) (lf 130303739125901) (lf 130303739125901)) (node (lf 15973564558) (lf 1130534357884059662) (lf 15973564558) (lf 15973564558)) (node (lf 9298240007368016167084) (lf 675621313334919188) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 112155286855744) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 1008901980485582894) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568621101266) (lf 1130534359494672422) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 112434676543674628493180980) (lf 8560036937906308562980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1302683) (lf 774698305040252944) (lf 1302683) (lf 1302683)) (node (lf 4362543145) (lf 1080976068271767616) (lf 4362543145) (lf 4362543145)) (node (lf 14832738461) (lf 1130538762775740532) (lf 14832738461) (lf 14832738461)) (node (lf 7584096321) (lf 9076861061328427384936) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1543577607) (lf 1543577607)) (node (lf 22542605918217) (lf 810734798640676894) (lf 22542605918217) (lf 22542605918217)) (node (lf 47833655336967) (lf 85221278613512) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282160193960349040712) (lf 9003083039456151584776) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049477) (lf 810737553593761820) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243471) (lf 131952670539816) (lf 4228243471) (lf 4228243471)) (node (lf 12396716473473078722576) (lf 1062934734143586324) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718443) (lf 1044916484390305812) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626131) (lf 13691543628) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 139649654702126) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 1130537659237564472) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798700558169410289718) (lf 828753596270444582) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671546511) (lf 1080943082922835984) (lf 10671546511) (lf 10671546511)) (node (lf 2056381) (lf 1144037459110920256) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 6051171642093026263048) (lf 1826975) (lf 1826975)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 109961766567966) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110232232) (lf 747674509326467084) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96216999387275) (lf 900806791725080606) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 954857684640202796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262711230484) (lf 1071941933532561430) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584194665) (lf 8560027923010472411158) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447049751) (lf 1135030259721961539) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9298077846437966217268) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 118757658394704) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 972878680488017976) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 9372081006510169096264) (lf 4094074925) (lf 4094074925)) (node (lf 876611) (lf 675614715594063880) (lf 876611) (lf 876611)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 900805692213428252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 9372026971011221946454) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 8855211866882985787432) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1107970729880502284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 738668409583337486) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973577) (lf 1080959579020197934) (lf 1140973577) (lf 1140973577)) (node (lf 7583834129) (lf 131952938975276) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151174) (lf 1130504672680280102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1098960780235767830) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825377289) (lf 7379409277394614468624) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 1099005862830047336) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443547838) (lf 1099005860212703302) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774343) (lf 123155772080156) (lf 127004935774343) (lf 127004935774343)) (node (lf 15369609417) (lf 1130485978969063432) (lf 15369609417) (lf 15369609417)) (node (lf 7986798663) (lf 1044909887320621064) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017453136398098442) (lf 954842291477438480) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846771849111306380) (lf 1008898681950699560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 1130493676355878932) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 738671708118220820) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 131948912074816) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 109962840309806) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568621101206) (lf 101165472202808) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139104664461525) (lf 8560118002699601379364) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020865789331144716) (lf 94567664025616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416630964) (lf 963886874261880896) (lf 12416630964) (lf 12416630964)) (node (lf 6510338079) (lf 6051162634893771505672) (lf 6510338079) (lf 6510338079)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3473751) (lf 2617368583) (lf 2617368583)) (node (lf 7046766631) (lf 7527091324072197799966) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1044920334828765192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 5534689831825006821388) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 6346382602072256233604) (lf 900805692213452828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 139649252048936) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1130538756333289492) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 1062930883168305172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 14228414548) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687700) (lf 118753161953307) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310323415) (lf 972868784883367974) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 105014031999119) (lf 109960827043856) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056383) (lf 16912449600) (lf 2056383) (lf 2056383)) (node (lf 6510288977) (lf 5534689829625983565832) (lf 6510288977) (lf 6510288977)) (lf 3375385))) (node (node (node (lf 79791760605864921497911300) (lf 3260777) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 8265105202209998159902) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143177) (lf 1130494775330652172) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 8560117989505461846028) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 1080950779504255006) (lf 9731956871) (lf 9731956871)) (node (lf 7583686701) (lf 11543248940) (lf 7583686701) (lf 7583686701)) (node (lf 14295916693) (lf 747687708499165220) (lf 14295916693) (lf 14295916693)) (node (lf 925805) (lf 828744799506333718) (lf 925805) (lf 925805))) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 129752774836304) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 1098979471933440056) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 7895918118056491204636) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 123158993305676) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 8707538817509052563464) (lf 1990885) (lf 1990885)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 10469507100) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 131956428636256) (lf 17114325175) (lf 17114325175)) (node (lf 1941733) (lf 7969822176946659196936) (lf 1941733) (lf 1941733))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7379481348182792060968) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 1130504671069667342) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 78070694854670) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 98966985769012) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 810743594733699118) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 137999850012710) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 8707908120375079010326) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261038683465875464) (lf 6346436645261274316816) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653868811560468630) (lf 918844280247222336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1130534364192292972) (lf 15101305045) (lf 15101305045)) (node (lf 8523849825) (lf 1108004263508508752) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 9372080982320913285148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369576581) (lf 747682759421771784) (lf 15369576581) (lf 15369576581)) (node (lf 16577798375) (lf 1107960283043332104) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 1080943082922860560) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 109962437656616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 1130504671472320532) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 828743699994705940) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 139648916504640) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 8265105211006091182126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 138001057972280) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 1062939679261245476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312397) (lf 8855220860888101011472) (lf 10537312397) (lf 10537312397)) (node (lf 516157) (lf 1135023662652096576) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 630578719991365640) (lf 15101321431) (lf 15101321431)) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 3825541157) (lf 918821190502973470) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 1071941932593037320) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 8559955859918876213260) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7527046286980775231620) (lf 1008892084880957468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 810742495222071340) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 1130504671606538262) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 8707908119275567382548) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 1080981569252753494) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 963869282075672628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 138004279394374) (lf 778333) (lf 778333)) (node (lf 1144050111280365782) (lf 1107976775717748774) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15100797073) (lf 116557896908816) (lf 15100797073) (lf 15100797073)) (node (lf 1400987) (lf 116561655005256) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 666607516339306504) (lf 123709958095064) (lf 123709958095064)) (lf 3375389))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 131951999451166) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557845983368) (lf 137998105100300) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234301610) (lf 1062926485121712140) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 1144001175226966046) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 7822320301741961707564) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771093) (lf 90170355925028) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161873) (lf 8781478923887937257494) (lf 7584161873) (lf 7584161873))) (node (node (lf 819742003734659206) (lf 16912769148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 138005084799056) (lf 1728715) (lf 1728715)) (node (lf 139104664527069) (lf 9076770962947600744504) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274378863047984037892) (lf 92369446043676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 8855401042256591503444) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 95667980976156) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 9372026969911710318676) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3195253) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1044936279962468516) (lf 9372080983420424912926) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925323) (lf 1044920335097200652) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 9003056020057410568204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 94568939257900) (lf 11745222791) (lf 11745222791)) (node (lf 7583670313) (lf 8855355984270085161004) (lf 7583670313) (lf 7583670313)) (node (lf 1761367) (lf 137999715794980) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 1062931982679851030) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7896026205551422750854) (lf 6641530507245635469328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 1130533263338471512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 129749620490310) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 9298077833243826683932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575929) (lf 9372081028500401651824) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 9076626821371245559816) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674763) (lf 3342721) (lf 42334217674763) (lf 42334217674763)) (node (lf 59926403915789) (lf 810740296198815784) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845455) (lf 1130531059349127182) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590573) (lf 6051207677487115059220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956873) (lf 100060054945846) (lf 9731956873) (lf 9731956873)) (node (lf 16308936883) (lf 100067235512366) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1062940781927301158) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936101522781798484) (lf 6789149506826970382372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 237595) (lf 8855193839290336739344) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 1144024264971190336) (lf 3825655849) (lf 3825655849)) (node (lf 16980353237) (lf 1130537662861443182) (lf 16980353237) (lf 16980353237)) (node (lf 8389533793) (lf 1108015258624950352) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 94568603549726) (lf 1384489) (lf 1384489)) (node (lf 125358017413252) (lf 85221278531592) (lf 125358017413252) (lf 125358017413252)) (node (lf 1108016365787996326) (lf 9076842994153359736840) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 95118293082253) (lf 711654507528044572) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632368042000) (lf 972858891627593748) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114734831) (lf 8781478922788425629716) (lf 17114734831) (lf 17114734831))) (node (node (lf 5704491029) (lf 13422362691) (lf 5704491029) (lf 5704491029)) (node (lf 103916265447589) (lf 131953073193006) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 1130533261190987832) (lf 5973385289) (lf 5973385289)) (node (lf 69826975260759) (lf 1098968476817162276) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960965571011592206) (lf 900799095143661584) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 1144031961552699456) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 9002641686692668473352) (lf 17114587351) (lf 17114587351)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 10603724830) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 1130538755527983112) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 8559964867118130970636) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448974183116652550) (lf 1144000075715338268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 8264961094718503436332) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544200349672429731860) (lf 1044920335768289302) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7584211025) (lf 738672806958759958) (lf 7584211025) (lf 7584211025))) (node (node (lf 3691241495) (lf 1080987063388209219) (lf 3691241495) (lf 3691241495)) (node (lf 31339772698647) (lf 8265042163909842763828) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 134150821412934) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 972878680487936056) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15033680016) (lf 131951059927056) (lf 15033680016) (lf 15033680016)) (node (lf 4362575925) (lf 131954818023496) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 6051207670890045292552) (lf 876647) (lf 876647)) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 123159664394326) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 747672310303211528) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294115631236) (lf 3252619) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3154485291) (lf 7527046293573482151976) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1130534357749841932) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 666610815545278478) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362412049) (lf 8855401020266358947884) (lf 4362412049) (lf 4362412049)) (node (lf 47834326425623) (lf 1098968479434702884) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 1044917583902015510) (lf 1990771) (lf 1990771))) (node (node (lf 3825393673) (lf 6420178585559972954128) (lf 3825393673) (lf 3825393673)) (node (lf 135802505322663) (lf 8855401025763917086774) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 1044953867785797702) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 8855392004271011168284) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 1130481580922486792) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1062924286098456584) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 89619861864464) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 7379517376979811090472) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528078) (lf 1130538755930636302) (lf 130856783528078) (lf 130856783528078)) (node (lf 8855504637150434525356) (lf 7969669061156398088212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 116553870237760) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1080959575597252654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917878962176150) (lf 1130537658029604902) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104664576213) (lf 9076545771971115532324) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 7527046280379342618640) (lf 1269907) (lf 1269907)) (node (lf 11511056563710617616424) (lf 13690830912) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980353181) (lf 5239505895649074839560) (lf 16980353181) (lf 16980353181)) (node (lf 1729451534465237056) (lf 9076870068527682142312) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 98966650126366) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 74775045734408) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960349040680) (lf 5460875833932270125068) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112710479093893) (lf 810733699330375708) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 9298239969427482083368) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1130533258775068692) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 1062930883168223252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 13690830915) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 819754092523339828) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 1130538758749208632) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421719) (lf 8560118003799113007142) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095703) (lf 9664200720) (lf 12819095703) (lf 12819095703)) (node (lf 1564851) (lf 16107044928) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 6124958618387998687240) (lf 17114587295) (lf 17114587295)) (lf 3162383))) (node (node (node (lf 2751602697) (lf 3178857) (lf 2751602697) (lf 2751602697)) (node (lf 57728185999369) (lf 7896125284738862252062) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101460473106039095304) (lf 698140415009931276) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1080992018976014504) (lf 828739301948194828) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956875) (lf 954849988058832926) (lf 9731956875) (lf 9731956875)) (node (lf 3154485289) (lf 963864884029161516) (lf 3154485289) (lf 3154485289)) (node (lf 14564368595) (lf 1130534358420930582) (lf 14564368595) (lf 14564368595)) (node (lf 62129722695761) (lf 6789149499130388987926) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488019) (lf 1144037459110920259) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 7896161325630509187124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 138003205521488) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1044936275599687736) (lf 2089211) (lf 2089211))) (node (node (lf 417827) (lf 139647641436176) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 8265096220299510841420) (lf 4094074909) (lf 4094074909)) (node (lf 942147) (lf 675614716265152520) (lf 942147) (lf 942147)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 918820090991345692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 138552827412566) (lf 8523341855) (lf 8523341855)) (node (lf 1908965) (lf 9002758780282980319240) (lf 1908965) (lf 1908965))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 94569274638376) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 1130538755796418572) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 828740402130911246) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 11678277678) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124825265393434640) (lf 9298239971626505338924) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 103366625961301253300994070) (lf 91269867552806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1107967979624726550) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972860937) (lf 7895918111459421437968) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1130537662458789992) (lf 6241820701) (lf 6241820701)) (node (lf 1148555359906676926) (lf 1108015258624950342) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 131951865233436) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963845) (lf 738675560167014408) (lf 13758963845) (lf 13758963845)) (node (lf 7986798631) (lf 1062924286098538504) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 1008895936393117712) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 1080956277062369320) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843418185) (lf 1130494775867523092) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573166) (lf 8707601874500905631764) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12013723795) (lf 1335360) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 8265096203806836424750) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 138001057890360) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664461493) (lf 8707691955289546227748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 783705504295010320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717040857256) (lf 1008922871206674496) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 6124949611188743929864) (lf 8523604055) (lf 8523604055)) (lf 3195139))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 8264961087021922041886) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 1130531058946473992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960214593576) (lf 6789068428839538032652) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7526974222789667537028) (lf 918820090991370268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 783720897457799212) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 738675561106538518) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 1071938082557263892) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 14227767363) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 900818886352961588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374647496) (lf 118757658394694) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323383) (lf 1044926379995037734) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8191210140077751713934) (lf 9371846788543219826704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 17046683712) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 6051198663690790535176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408153))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 8855401012569777553438) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270217) (lf 828747552983023628) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 9076626823570268815372) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362461225) (lf 1135001672419377196) (lf 4362461225) (lf 4362461225)) (node (lf 134705007239381) (lf 1130494776941264932) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194641) (lf 828744800177422358) (lf 7584194641) (lf 7584194641))) (node (node (lf 118208171532423) (lf 1135039055815114819) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 138004547862608) (lf 1827019) (lf 1827019)) (node (lf 8389566573) (lf 1107986671322398776) (lf 8389566573) (lf 8389566573))) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 131955086458956) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9002686722688942260232) (lf 1876131) (lf 1876131)) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 1144000075715313692) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 138553498501216) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 8560117987306438590472) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 3020251173) (lf 8264925063722461151272) (lf 3020251173) (lf 3020251173)) (node (lf 14832738445) (lf 85221681184782) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091597) (lf 1062927584633421838) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435957261) (lf 954862087988478004) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 8264952088618760306734) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 972868789379727398) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 8781695096670051434518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056275651919880) (lf 6420223621556246741008) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1515577) (lf 1008916274136809536) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1099008061853302892) (lf 15101305037) (lf 15101305037)) (node (lf 8523849793) (lf 1062977062656868432) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 6420223629252828135454) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369674957) (lf 747672313188892680) (lf 15369674957) (lf 15369674957)) (node (lf 15638257831) (lf 8560262102494514708488) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 10939924496) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 9298077839840896450600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418129) (lf 85222083837972) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 828743700665794580) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1946329107) (lf 139646432993344) (lf 1946329107) (lf 1946329107)) (node (lf 101716973740197) (lf 8855401021365870575662) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 1130522266074546232) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513849524) (lf 972867685371740196) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12684861589) (lf 95667175669776) (lf 12684861589) (lf 12684861589)) (node (lf 516147) (lf 1144030862041055296) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 7969624018563054534664) (lf 1843423) (lf 1843423)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 2751766537) (lf 954849988058808350) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388489) (lf 8707529812508821061644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046286980976582788) (lf 1080949679992627228) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639890) (lf 85222218055702) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584211053) (lf 9003074038853966594068) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087519248516) (lf 1080981565829988419) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857884217955877012) (lf 1008905279020466228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 129752774836294) (lf 761939) (lf 761939)) (node (lf 1144050111280365750) (lf 8707836071577133973542) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15100780689) (lf 8855401004873196158992) (lf 15100780689) (lf 15100780689)) (node (lf 2056363) (lf 117661166649416) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 666607517010395144) (lf 843877) (lf 843877)) (lf 3391773))) (node (node (node (lf 110510650499205) (lf 3244399) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160357) (lf 9298239963929923944478) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 85221547048972) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1098955282677547020) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 774711505823563816) (lf 10671480971) (lf 10671480971)) (node (lf 7583834159) (lf 7896107278036934131756) (lf 7583834159) (lf 7583834159)) (node (lf 16443482325) (lf 137999715713060) (lf 16443482325) (lf 16443482325)) (node (lf 925777) (lf 9002839852772854530070) (lf 925777) (lf 925777))) (node (node (lf 963857191810515078) (lf 16912449603) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091735) (lf 963870381587300406) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 138005219033168) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 9003074058645175894072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 6641602571436743295004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 117661971955796) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 738665110377365512) (lf 1990891) (lf 1990891)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 810733699129049116) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 138552693194836) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 9076536749378697986056) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3228021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 6420241649148895789096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 1130531059214909452) (lf 1663115) (lf 1663115)) (node (lf 110016824881924623630630988) (lf 9076842996352382992396) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745353871) (lf 900814494413422636) (lf 11745353871) (lf 11745353871)) (node (lf 4362444817) (lf 112161729380396) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254343) (lf 1044925283906158628) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175186156) (lf 1071939182068809750) (lf 16175186156) (lf 16175186156))) (node (node (lf 1543675913) (lf 7822122127965194256400) (lf 1543675913) (lf 1543675913)) (node (lf 135801968418983) (lf 7896125297933001785398) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1130534362850115672) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 130849266335814) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9371864809538799108124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 532541) (lf 139654889193596) (lf 532541) (lf 532541)) (node (lf 7449944167) (lf 74772159971336) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 702640711203520528) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 7822230227550390878248) (lf 95119232770189) (lf 95119232770189)) (node (lf 15973728458) (lf 1062934733740933134) (lf 15973728458) (lf 15973728458)) (node (lf 139104127393965) (lf 6789077440436839301140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731940489) (lf 12215148598) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 954858784151830574) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 1130533259983028262) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936101522781798452) (lf 747687702794911780) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 253979) (lf 92368640737296) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 954875276826345536) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 1108016360619688046) (lf 14832803997) (lf 14832803997)) (node (lf 8389533761) (lf 1108016358136594512) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 783713200876404766) (lf 2751782949) (lf 2751782949)) (node (lf 125358554284164) (lf 137997836664840) (lf 125358554284164) (lf 125358554284164)) (node (lf 1908841) (lf 9003074032256896827400) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 774708756574732316) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154436111) (lf 8855446054063609479208) (lf 3154436111) (lf 3154436111)) (node (lf 12396716465226405969936) (lf 1044920335634071572) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203907735727) (lf 9002839851673342902292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704687637) (lf 1135017065582231619) (lf 5704687637) (lf 5704687637)) (node (lf 103916265447573) (lf 9298239972726016966702) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 1130534360702631992) (lf 6510288969) (lf 6510288969)) (node (lf 69826975031351) (lf 1107975676206120996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399830) (lf 963849490866372624) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 1080987063388209216) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 5460875831733246869512) (lf 14967038111) (lf 14967038111)) (lf 3293449))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 3825541129) (lf 1134993975837982750) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852041) (lf 698136016963354636) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461608) (lf 738667309400621068) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961448981879765196806) (lf 819741998096760862) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071961176664260750) (lf 100067101294636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1130531059885998102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 925807) (lf 738672807629848598) (lf 925807) (lf 925807))) (node (node (lf 5838725143) (lf 15033720928) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508519) (lf 109963242962996) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 138005084799046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 1062950674377523256) (lf 1024123) (lf 1024123))) (node (node (lf 15033663632) (lf 9298239956233342550032) (lf 15033663632) (lf 15033663632)) (node (lf 4362575917) (lf 138551887888456) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 6124994647185017716744) (lf 843843) (lf 843843)) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 7896026204447548293148) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 131955757547606) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3277175) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7895981175048344272936) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285802504266) (lf 1098963530625744908) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 6789077437138304417806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140973581) (lf 11543273516) (lf 1140973581) (lf 1140973581)) (node (lf 7583834153) (lf 117659287601196) (lf 7583834153) (lf 7583834153)) (node (lf 52232641372183) (lf 1130537657895387172) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913395) (lf 1062931982679932950) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877321) (lf 6715326490739862650896) (lf 5972877321) (lf 5972877321)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 1071984265065775208) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443678942) (lf 1062968266563715142) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 698139315229851656) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1098953083654291464) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000833945388945089052676) (lf 79169334018064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 100066832859176) (lf 130304812884133) (lf 130304812884133)) (node (lf 15973728398) (lf 1130485979774369812) (lf 15973728398) (lf 15973728398)) (node (lf 9298226494919463764140) (lf 8707538824106122330132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 123151745310784) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 11677466670) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1107976778201088038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 828752496758816804) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 7895981161854204739600) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 1135019264605519936) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 5460866824533992112136) (lf 6510338135) (lf 6510338135)) (node (lf 1729451533659799616) (lf 9076870070726705397868) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 3825541159) (lf 819741997895434270) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 137997836746760) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807456308923179341512744) (lf 6789041407241773760524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 819740898585133084) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468943) (lf 9372026945722454507560) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1130534358286712852) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 972858889278717972) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 1144026463994478659) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 7896026217641687826484) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622493385) (lf 10402529350) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421687) (lf 91264834388006) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579351) (lf 7896107262643771342864) (lf 14966579351) (lf 14966579351)) (node (lf 1564843) (lf 1135039055815114816) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 6789041405042750504968) (lf 1843297) (lf 1843297)) (lf 3211535))) (node (node (node (lf 4899086345) (lf 3211625) (lf 4899086345) (lf 4899086345)) (node (lf 101716168335525) (lf 112160789856286) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 738675560435449868) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 828739302619283468) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 1008893184392585246) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461229) (lf 1008900880973955116) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771155) (lf 1130537656955863062) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 747680006213517334) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532435) (lf 16107044899) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 127553751547984) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1062950674377605176) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 6641539521041959993372) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 116561923440716) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 7969669054559328321544) (lf 1892581) (lf 1892581)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 954848888547180572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 139652339056726) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 828737102924939272) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 9297933724652820332584) (lf 15772016811) (lf 15772016811)) (node (lf 15906480331) (lf 698140415144149006) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091621) (lf 7969822180245194080270) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957263) (lf 11677491246) (lf 5435957263) (lf 5435957263)) (node (lf 11216124835161132302352) (lf 138550008840236) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 103367511432038939215151126) (lf 137999849930790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 8707836062781040951318) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155861) (lf 8264852992934283558928) (lf 5973155861) (lf 5973155861)) (node (lf 9076626847213796245654) (lf 138550679928886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1108013062084804712) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 1044953867785797712) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 138548935098396) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674953) (lf 1130493675550572552) (lf 15369674953) (lf 15369674953)) (node (lf 6912794663) (lf 1071931485487497224) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 1008885487811190800) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 11274813480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 828747553519894548) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541540398) (lf 6789149498030877360148) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14161207443) (lf 548928) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 8855392014166615818286) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 101165472284728) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 90165322760228) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606868) (lf 7895990169053459496976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416630952) (lf 1080980466318344256) (lf 12416630952) (lf 12416630952)) (node (lf 6376054815) (lf 6789032397843495747592) (lf 6376054815) (lf 6376054815)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999399) (lf 8855256897381701435422) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1062934733338279944) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 666609715362562060) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 954852741669879836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 8264925065921484406828) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 1098959680724140052) (lf 17114718383) (lf 17114718383))) (node (node (lf 954848892909928580) (lf 1135023662652096579) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 918833285130879028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 138003205521478) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 1062940778772955174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10671595665) (lf 112159850332176) (lf 10671595665) (lf 10671595665)) (node (lf 1466523) (lf 1144052852273938496) (lf 1466523) (lf 1466523)) (node (lf 15101321433) (lf 6124985639985762959368) (lf 15101321433) (lf 15101321433)) (lf 3424537))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160359) (lf 117658348077086) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012041) (lf 1130504670935449612) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 76971183226892) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 10603749406) (lf 10671497359) (lf 10671497359)) (node (lf 3154452497) (lf 1144008871808335916) (lf 3154452497) (lf 3154452497)) (node (lf 16443449557) (lf 828752501791981604) (lf 16443449557) (lf 16443449557)) (node (lf 7584161873) (lf 7969822184643240591382) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782210711) (lf 1144046257687216240) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 9298239976024551850036) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 138004682096720) (lf 2056415) (lf 2056415)) (node (lf 8389566557) (lf 8707836081472738623544) (lf 8389566557) (lf 8389566557))) (node (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 138552156323916) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 9076473698983914684424) (lf 1925351) (lf 1925351)) (lf 3260709)))) (node (node (node (node (lf 1335435) (lf 3211577) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 7822320292945868685340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 2007269) (lf 8707691939896383438856) (lf 2007269) (lf 2007269))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 8855220874082240544808) (lf 3020201997) (lf 3020201997)) (node (lf 15906480269) (lf 137998239318030) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 1098956382189256718) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957257) (lf 12080930868) (lf 5435957257) (lf 5435957257)) (node (lf 92487031301390908245950482) (lf 98967723868206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1130522264866586662) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 9003056025554968707094) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933637652) (lf 756683906530738192) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35737953558581) (lf 1080973869248479296) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1130537662727225452) (lf 16980386013) (lf 16980386013)) (node (lf 8523751521) (lf 1099005860212703312) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1155205) (lf 3178833) (lf 1155205) (lf 1155205)) (node (lf 8486285992611741450374) (lf 756691603112132638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295867525) (lf 1130494775062216712) (lf 14295867525) (lf 14295867525)) (node (lf 16577847527) (lf 8707836055084459556872) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 9664225296) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 8855392010868080934952) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 137998641971220) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 7969822183543728963604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3556941843) (lf 954873077803057219) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740181) (lf 117659421818926) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 1044936279022436408) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 1044925280483409956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8117414155484147122316) (lf 7822230214356251344912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1007679) (lf 1080981565829988416) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 8559919828922833928200) (lf 17114603743) (lf 17114603743)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 7046766629) (lf 963857187447767070) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 1098963530357309448) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 6789077436038792790028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 7822230229749414133804) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 137998776188950) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 9076861015148939018260) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 12080119860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 138004547862598) (lf 761931) (lf 761931)) (node (lf 1144050111280234678) (lf 8707908129171172032550) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10604478608) (lf 117657408552976) (lf 10604478608) (lf 10604478608)) (node (lf 2056347) (lf 123158724870216) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 7969660047360073564168) (lf 876645) (lf 876645)) (lf 3440925))) (node (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 9372026940224896368670) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 972862741059141644) (lf 1679563) (lf 1679563)) (node (lf 68727060930637) (lf 1062926485121794060) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 7583686673) (lf 109962706092076) (lf 7583686673) (lf 7583686673)) (node (lf 14832803989) (lf 90165322481691) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107241) (lf 9076626829067826954262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851410) (lf 17046986878) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107859607) (lf 1008906378532094006) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1044953871208480856) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 9076861034940148318264) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044026257412) (lf 7379472334386467536924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 123159530176596) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 738665111048454152) (lf 1925283) (lf 1925283)) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 7379508363183486566428) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 6789149491433807593480) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812293645844612) (lf 3277173) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044936279962468488) (lf 774711499179786280) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 1062934733606715404) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 9076861010750892507148) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 918828892922937388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583834157) (lf 116559775957036) (lf 7583834157) (lf 7583834157)) (node (lf 48934106488855) (lf 1062939682415673380) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175186152) (lf 1098960780235685910) (lf 16175186152) (lf 16175186152))) (node (node (lf 3825393685) (lf 85771570872336) (lf 3825393685) (lf 3825393685)) (node (lf 135801968418967) (lf 116560447045686) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 1130538760896692312) (lf 6510321749) (lf 6510321749)) (node (lf 8523800687) (lf 134148203872326) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 7896161312436369653788) (lf 100617059377319) (lf 100617059377319)) (node (lf 532537) (lf 698134917183275016) (lf 532537) (lf 532537)) (node (lf 7986815079) (lf 972852292208869384) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 774708755769425936) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 98967321215016) (lf 130303739125925) (lf 130303739125925)) (node (lf 14899822734) (lf 1071941932995690510) (lf 14899822734) (lf 14899822734)) (node (lf 9298240007368016167116) (lf 675621312663830548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724123619464) (lf 12214362166) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 963865983540789294) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068439) (lf 1071947981182058534) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724904574675183108148) (lf 747687703466000420) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286299) (lf 6420241635954756255760) (lf 1286299) (lf 1286299)) (node (lf 3825639465) (lf 963882476215304256) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 1130538762373087342) (lf 16980353229) (lf 16980353229)) (node (lf 8389402689) (lf 9076861052532334362712) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174565) (lf 95668115193886) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358554316932) (lf 74772159619080) (lf 125358554316932) (lf 125358554316932)) (node (lf 62129453998121) (lf 9076861008551869251592) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552868493) (lf 774704902311346204) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078755344) (lf 1130531059751780372) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194287) (lf 81369229738004) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 1144024264971190339) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859493557) (lf 138550143057966) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622509781) (lf 1098979474550980664) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390102) (lf 9076861023945032040484) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10551960982613777399822) (lf 1008885487811166224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 15033172032) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 5534662808028219293704) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 747680011046158471) (lf 3473761) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7046897705) (lf 1144001175226941470) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874249) (lf 698139315498287116) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 738667310071709708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 86865915412510) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 918828887084367916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486623764) (lf 1062934734277804054) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7584211025) (lf 7969732112650693017622) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508503) (lf 7822338320538517733428) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 138005219033158) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1107986671322316856) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 9372026932528314974224) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 139651399532616) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 6789077433839769534472) (lf 942187) (lf 942187)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 100066027552796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 9298239994716249522262) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8264916056523206393896) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458444) (lf 1130537656284774412) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057873069) (lf 6125057700878335901710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898509) (lf 95662008434734) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583637521) (lf 123156845821996) (lf 7583637521) (lf 7583637521)) (node (lf 65426780905495) (lf 1107975678689460260) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1071939182068891670) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155863) (lf 711647910256951312) (lf 5973155863) (lf 5973155863)) (node (lf 7010591510958326464662) (lf 9298122883533751631926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1130534363923857512) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678910) (lf 1062977062656868422) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 117658213859356) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295867593) (lf 698140414741495816) (lf 14295867593) (lf 14295867593)) (node (lf 7449927719) (lf 972852292208951304) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 900809545336029200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 954855485616947240) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528078) (lf 738675560972320788) (lf 130856783528078) (lf 130856783528078)) (node (lf 1957999) (lf 738671707447132180) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 131952334995520) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 1144009971319963694) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 1130538757541249062) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 134706483601589) (lf 7969822192339821985828) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286173) (lf 8855211853688846254096) (lf 1286173) (lf 1286173)) (node (lf 101717040857256) (lf 1144026463994478656) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523620447) (lf 5534653800828964536328) (lf 8523620447) (lf 8523620447)) (node (lf 1729450434148171840) (lf 9076897092324469669996) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 2751782921) (lf 7379517371482252951582) (lf 2751782921) (lf 2751782921)) (node (lf 12027736542807803314182) (lf 972862740790706184) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 639588118269378572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552966797) (lf 85766403784732) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 138549740404776) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 1130537656821645332) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 1044916484390387732) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670533) (lf 1080980466318344259) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 8855256909476329340980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905638600) (lf 16844980294) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805995245751) (lf 1044926379994955814) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12819095695) (lf 8265042144118633463824) (lf 12819095695) (lf 12819095695)) (node (lf 1564827) (lf 1144046255204073536) (lf 1564827) (lf 1564827)) (node (lf 6510338129) (lf 639585919246123016) (lf 6510338129) (lf 6510338129)) (lf 3244303))) (node (node (node (lf 4899282953) (lf 3228009) (lf 4899282953) (lf 4899282953)) (node (lf 92919941079177) (lf 116558836432926) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098593320968) (lf 747682759690207244) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040960235) (lf 7969822179145682452492) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 1080953531370700830) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154485265) (lf 1080958476085624876) (lf 3154485265) (lf 3154485265)) (node (lf 16443416787) (lf 1130538756467507222) (lf 16443416787) (lf 16443416787)) (node (lf 7584194641) (lf 747680006884605974) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145171) (lf 16107462768) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 138004279394384) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 1071957873766563896) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 711654507326717980) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 117661435084876) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 8559964864919107715080) (lf 1925349) (lf 1925349)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1080949679992602652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 9372081014206750490710) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 828737103596027912) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 783718698434543656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 1130494775464869902) (lf 13758980237) (lf 13758980237)) (node (lf 132507057823949) (lf 9076626824669780443150) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957193) (lf 819754099167117364) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835160998084624) (lf 139649520484396) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 103367511405016791359471638) (lf 91269867634726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 8781623039076013375510) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155849) (lf 86871082516496) (lf 5973155849) (lf 5973155849)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 1130538761970434152) (lf 8389369885) (lf 8389369885)) (node (lf 8523849841) (lf 1062968266563715152) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1122437) (lf 3457353) (lf 1122437) (lf 1122437)) (node (lf 127005338427527) (lf 139648446742556) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295834757) (lf 747672307484549128) (lf 14295834757) (lf 14295834757)) (node (lf 16040927463) (lf 1098953083654373384) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 1080953530431176720) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 8855337967672552390696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192781) (lf 828743703551475732) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 747678907372978196) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 138546787147840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 116559910174766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 101163324801080) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980628) (lf 1044925280483328036) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164998020038606860) (lf 8264925050528321617936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416614568) (lf 14227767360) (lf 12416614568) (lf 12416614568)) (node (lf 8523603999) (lf 630578719320277000) (lf 8523603999) (lf 8523603999)) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 100066161770526) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 1130533257969762312) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404841) (lf 666609716033650700) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046286980976582794) (lf 954848888547205148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 8855220876281263800364) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1107966880113098772) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519248530) (lf 1144030862041055299) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 954862082686713908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866671304) (lf 127553751547974) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805189939383) (lf 1098969576328790054) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15100797085) (lf 7896161305839299887120) (lf 15100797085) (lf 15100797085)) (node (lf 2056371) (lf 112163608428616) (lf 2056371) (lf 2056371)) (node (lf 15101305049) (lf 6789068426640514777096) (lf 15101305049) (lf 15101305049)) (lf 3522841))) (node (node (node (lf 110512261111943) (lf 3195245) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 85221546967052) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1044912086343794700) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 1134993975838007326) (lf 11745239183) (lf 11745239183)) (node (lf 7583686697) (lf 7527172396562072010796) (lf 7583686697) (lf 7583686697)) (node (lf 14564368533) (lf 1130504672546062372) (lf 14564368533) (lf 14564368533)) (node (lf 925801) (lf 8707691947592964833302) (lf 925801) (lf 925801))) (node (node (lf 118209782145159) (lf 1144046255204073539) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 138550545711156) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 134150821412944) (lf 1826971) (lf 1826971)) (node (lf 8389566525) (lf 8781623057767711047736) (lf 8389566525) (lf 8389566525))) (node (node (lf 88253503491431971867082756) (lf 7822176177757792567324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 139651667968076) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3277113) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 109961632350236) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325151) (lf 138554572243056) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 8781478916191355863048) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 95668786282536) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464460) (lf 85221681266702) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 8707908115977032499214) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 12080144436) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 819750793988456494) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 1044926383417786406) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329415221) (lf 9076843001849941131286) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1261056277933637640) (lf 7895963147455695224848) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 3825655861) (lf 13422362688) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 1108015261108060268) (lf 15101304989) (lf 15101304989)) (node (lf 8523751489) (lf 1108013059601662032) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 92369580261406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125358554317000) (lf 828747552714588168) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040911015) (lf 8707908112678497615880) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 1134986279256612880) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 85222083919892) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 8560117993903508357140) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946329093) (lf 1080973869248479299) (lf 1946329093) (lf 1946329093)) (node (lf 134702322573477) (lf 8855446057362144362542) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1130531062167699512) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 1062939679261327396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302559) (lf 98965710602256) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 14362001472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 8707493781512778776584) (lf 15101321375) (lf 15101321375)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 1008893184392560670) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 1130537656016338952) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 675616915288408076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (node (lf 855780147877691534) (lf 8264952087519248678956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 85222218137622) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 6125057705276382412822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 14362001475) (lf 2080563219) (lf 2080563219)) (node (lf 1499191) (lf 1144013269854847028) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 130852286480454) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 9076861025044543668262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 123155906789520) (lf 8855446040869469945872) (lf 123155906789520) (lf 123155906789520)) (node (lf 9224227824150015983770) (lf 9298167929425630068808) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 8559955857719852957704) (lf 942181) (lf 942181)) (lf 3473693))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160329) (lf 138549069316126) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 972854493581082636) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1098955282677628940) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 783720904101576748) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 7822338316140471222316) (lf 4362444841) (lf 4362444841)) (node (lf 16443416725) (lf 90170356006948) (lf 16443416725) (lf 16443416725)) (node (lf 132507124990184) (lf 82468741365782) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870385950048390) (lf 17046683715) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 12214337590) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 1130531064315183192) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 118753162035270) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517413531813) (lf 7527046286976412385308) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 8560027915313891016712) (lf 1990819) (lf 1990819)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p33723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4222884d1091e4e013488880710f8a217c40591171dca44541bf818b1e59446644b88630ba5445631d81ef047e090413a82bd222a3cb288bc63b03de40c41c68f2d04820af488ac6f12227109c18a5109809a44448848070a223008c0138eb109ee184c887c471088944360139088a21707247485105858a088287fcf3b1e7e43fc8808f351e76441479384f107020ed41c0910b0c6a0134034910d1282064c758812d1ff606fc0e48e91024e432401c808d0041443631a804d2212149c03844f19e6a18d40f48f3b009a3d1486f88311056217c44988010f7e088c038835f06d2064c01190dd1dca3ac40dc812d1ff61e4c0bf81cd09e214a2885c9d1134a198437889e2a2131f1c883c82710664212882cf3b0c7643fc881d0312203063477250ff9e76065c79650fd837200e43c950df885218c428284508547090c79381e905460b14376822121be200a87dc00d0c3a13d422250f98372003400b90f789ee055287ac00d002e13e41a68158a1e7217c40045218a4214742c150f18012193a877c64f21b3420c004d05510d5000e0328f271e6a18d40308e91000600040038009058a432411081bf1006209c41984510a0614140be83811e89149e0138eb1025a11c479d80030486149c0cb8f2d04ea0e047938179037e07248648e908a4f009c758812d21ba008c6818cff021206e40aa84f109fa10bc06980950b06149c86c50ed858e0882875c7c70a63209c4199082889b10a4226452f8a5e15c429850e98e1e439e30e8600a1cb187427a905ca1c700e40dc9094a1c30da485f50df904e21d432550dd8052009473350db8c62143c22850d9839a429a438c6270e8a1e5c3cd865110e20eaa86bc85f0f890e5e02e8086872b0e541e58396a1ab00c408f8760a1a7184433350d1809e023c005504d83ce4132867c73706461cea85fc1e9217d43360bf817d002203d404150cb83d20d9412a822320d61942864c1e9058a088407090c78ffa431644587cea18700440068178a18300340bd50bf8c560154111435d84fe11dc045435986ba0f0c1ac50bd8b8214a285dc5c70d861e327f5c41d1fd506062b6856708321e420bec181002e05f285cc3a916b942de23e84a68e7f04b40a9473b8e7e17c439d50b5895a129404c8106a16718a432750b18c42085a857c381050542b62788582a157024406850a9882a0e3a853c12d02f542964138874a147224c4159082854718a43158f4c83f3079c01682a303f142860968158a13f19bc356509d8122041a3b0c09101a91d763ae85f70ec1426e0f790998c82090284bc5990b36111a44ec36d113a20664488818a12b02440695093835a069c069509189a21c6a847d08d10591c8e391886d211b2254441508b83e20a3c0105089809a4192843c3650445421631a90838852113a443c42900b21142394c60d03fa1ca43fac7f510fa221a840c04102a941fe0f7863f0c0141f67e087bea0f704d428e84daa0f316ec253507784e618fc02f823ca0eb01c43f8c7f1112a1f02839c86f20e3222c404506f8c9a41b6110906b9f8221aa420c85f108141a64498804a0cf415441e50658852113c831c0711056224c3df506188ce1164622505f9a920cbc66748479122211a82ec473006e111282dc4710cc5416631b8664a0af10a42255055912620aa829c1e703f1414602e8082a09f1db43888582a09b0cbc304802f03f5412e39a877e8f2704b40aa40db8b96107c3c940d781ae003c06d50498ed6170c3aa8790a08f0694205816303894116398872b0c01410e28a90418f761fa23c0c5a70f0140fe241876f0b8e1b243c983cd0cf140f63b4877f0f021c3c30b860082af055c008815aa07707b401a861f069609e410a408b8116003404450398082110281bc00b0f6b1ed43d947d591221f5281ac41d0f2940ce309843ea06307bc1be8275047d40be37086250ca140b630481f8a05710647ef44fb89f21542277c4ef09f6160a814c1e30b3e0772813c32707bd40962d0849ea0470c7c1c8501b8392406c08350218082056280fc041203b13fc0ac501b803605ea80cc89310d5405e7db8a210152280280ac12d02fd1e563b5879490e321c440fc87d103d404e0f680430041404630c8499088d403e2d08582994f32a46538582a01b401c436500b8c42010c2215009839205e400d8106a00f22543f84ff3825e0f7a04ec1ad01391f967f987e4a00b1dac3c950038ed6090431f86410f294006320823e9fff07bc1204ffd826605e27fdc12d02f13fe623e84aa9fef1b547fac10505c93fce44d88609fe3053c0a580209fdf04147f6c28d05c93fae3b585c70daa1e4a43cc88b10f13fa638787369fcf16747f2c3f71fc71da43c0484b9136212a427c7db10c51eee3dd884e9fc3204c44887dc9fbf1dac3c74fdd8cde1aa27edc28d05c13f6631c86628cd717b43ad46698cd217b43354fd78c7a1d6a527c413149d3f560f881f307bd3f4e14682b68fb7225c3ed4fd183fe3f3e1f982b09023225c40848af915e00827e6c4cd0a293f2e18f8fc9851a0fcc1ef4fc78346165c0da4fc58c3a11127e1c7ef1f83224c3fc4fbf825a00827dec4cf0a013eee44d87e48fd721a43f54899913622627dcc3f305651ef63de87e09f6f3edc58280a713613ede05280ab13a93ed60d285b1080a07127d9c67907b2160a7d8c4830949) (ReplayFast.packedGroup 6 0x37f428f80030f8944b61f9835a800701847488045049e044488287f911261efc038911100063cea882c1e9049e44123e2cee51bfa1f140c68f3b030a3ac408b90f91ccd448e0b384508f8b37f4772818d1e7644445558f351e4e011412780710c6a10a43e387c5104e217c419880108a2059c88d5115a052078c87bc5bb0bb143d63878758955737f40328ee5225a0194772851f04ea3cd40228019030a3ac487a8aab076a3d0c214835f06fe3d1431890db0e1a44da879c1b91ccd2aae13a863b0a06143c7a2837f0eba3fac11d451f9e6a43cc796805d1dca45dc02f8f2700b63a4402e8ee5008a340c67f84771556090c87b91431e8a043428f8e6695573c9c7968ee506c62aac04550f780e62742879cf2d1e6a37f48918f2d008a003488e806500c23c9c74881911d6243cc08590f71ccd43ce31a825303d2444403891150f8a3d1442f8523100213dc88d87930aa20d7c0eb817c8483183c33786fd0d5504a61b1911a811304a408482411bfa3cf479a808904fe02048bc911721e63c9a8bcc2411bfa3cf4094808904fe042404080331d620d7479d910383123b92044cf3502123cb48818089010211dc019917aa2073cb48bc8ee50852042412182771e4e07a402c863521e6020c23b917f22061144418885f1002446c110835f058a442c7fd51038a063c9c02c812d220605fa8bfcf2d22f745ec79d50f38c6a01640f48109001e00440188e67021a3a440e4810702f2421415e835f21e620c28bcc10922fe45e4044517f80ae10a4084824304ee3c9c31a83632236200c413883308a2141c79d8477010600cc0c38eb0a2fb00cc040515380b2454a8bdc1951d61441e02c9107210d45e623b9177831e3cea094c2411bfa3cf4094847522e91f363e6882ea2eb09fc8b7c037010d45a6281817c8f9b222c3e780e08f730a8479f45278c6a01640f48429011e0b1486887b90f6e1ecc413885f112a20cc40087cd08a208940b480e082533cd4796852722d211dc79d818f032a3b9475891650066399c04081231d2204a4047805303de18ec11f823d071a0af47a2916d21bd45a60458087006600c47588e67030e3b940918e9122ba04a6793824d0251149e796824304ee3c9c02c863522d211dc03e807f1e76063c0ca8ee51d6204b445d802122de399c0948e91039242147fd8527106145be0468f270372024474890c9037e07728b4c2431e5a27448b78ee5024a45a473351738c6a01642148803104e20cc228850322e313dc2a9516f8c6a016421483632236200c0928123104e399c7488833011e43240b28450a2db038c862882ea1e743cc112516b8af215cc29451698252048c74841298c6a01640f48429058a023c11090c90ff6200c0df8895104e1ecc41984510a06429c0bd8eb1025200ac0054aab9e4e3cb40918e91049a0b145558a99215210541e982dea2cf199430082950d760b928b2c031024a02028b1c221062a41a683487f8a2c318d402c8530a2bf00c40928082a2bb18ec13b82d188ea44ca120cf3d05a209028adc363044545662bc8528a20300f48805137906244dc3a451578a460e040be515587020ed219ec345067a0f7a8a9d0df21ba421e0f49086a2a306e4069514f8c2619928a6c5030eb90b4603582d0a297045c733514583720772168c2d11e6940c634f870485a30b448188f26a28710a41b490db223643768798830a06343748188f44a2070d7c883911aa06307a4318804d0212044474891431062217c400911b04420d7c1b482bd20123b92168c111022e3a44733863b220618ec0f78d0319fe4514796903104ea3b9411e823f030a105416883731d620f7c01c81b909ee0d140ad51438c62420a86ed0dd1e69440624e8442a1bb437479391432201437631c81ef21ba0444748912303163b941c685232291126e24d84970b0545260e4817ca2033cec0848111022e3a448808e66a28f17042c1452790be0d7c2935145831606447728eb121ef04b401c81b921ed440631a804b03d2440415e8221220f441c4015101a13a07248805143822e399c6818cff0a3f184c238803d0886111424d849709d6160c28f91418baa155288ed11d1e5944fe31690828a6314c4401511580960d9411187f911261efc88a8070a27b013486f513b8e260f7a895c5db2111090679e912b048144e60c28ee4a26f217c447513583de08fa881cf3b032e440a899c6130ccd44c602090a0a2570994796912b049e3c9a897c4ff069a1cf2895c63b20623b94895912d831a3cea895c1851d6244a627b8613221d421e3199086a1ff19bc35550dd9e5a09d4278c37f047d090687f8f3d048213c479345279002446a278cf350c6a013430791291e5a449c01190dd22223cec278849d088644ac0c68ee50a4e0ed2895c381220144a679a9127222b4444891478f8a060d7c0bf42419e7a18ec0f790ff0c1e340c1208f2d04ea08fc332837f06f21bf47a2878f1e821e1c5684241a2463cf431d81ef21fe3cd4026860f222201c43e2885f101644541af8241057a416c892c6d92225445679a9111222a44942388b82a24f18d48445125871a4472881d1031e59448e0cb8f3aa2431f6c3f3511f852a0f7a884c1e90c660da411150ff9e7e3cf479a90ff22123cf288ec18b1dc9443e020910ea23707a431a8222a22f18ec8185109a222442488acf450c62)) (q (ReplayFast.packedGroup 6 0x3cd431484291a06099c859919b10d621bc2e68893111620ac45084270dee11443d787ad10e20ccc8ce519f9a06000c303919da1ca3d0a8cdc0031e6a18a42148d03216621ac449882b08a2140c2398554904f017c13984f09007209c401513784aa44da3c7c1e908521fe441582230f1e11428ccc62904ce3cf28cbcd0300be000c22e86290852114486f85031e8a0e340bf519580063c9c79682551a06191437682830c96462c4358ee511261fe489b514b80061bb4681914b0625464e11f837307bd4646314842904ce228a555caab1a0541b612881e9205e0b1c836518f84a23cf28c6c47d093d21d6401882710ea1bdc325506f83d20b1c370906ea31700dc2398396a30f19bc7d845318c5214c2885c7f91056088c110845106be0b14281910aa2070df48815185847e18fc7a087478dba1e1c32485df0e8d460e15e8d0302fa05fc0df8011010204240798e91227e20bc86280e4a0d741ac327500183de0e34800517f801219328bdc5790a6545d61bf83b4a2e707bc1bf86410475456e23e84a482b70d140dd815a89e307bc278510ba21605f2422c897108942b624186a689fb13f4856514183d2088a89bc1e90c56456a227c42906be113c88d48a3914642ca897c62921d5113e4018827089d44760858070889f20cc227509980ca07bc1c69098a23318a484151118372054a879c0fd004143b60f490eca1b318ac88250a5822e01c26fed1191089340e79a80031bfa118431482691a063cf637b86509a070134001846119ff18a486c48a390d6224c415844e90431c3c30e912e89e31904278481b86be08fa402c6710b051f3e3c38c208f8f1dcc60f47c58f8e429432647b9a14a1f1a3d5c6d520690b463618704859f168428040038f8a011479a84291e7a1ee46fe805d00be016c7728f271d2207a431a80030c6e18e47a08f45059e143c1b4911080071ee46fe80031e7a09fc16840039e6a1f143dc8dfd00be3c9c31a805d1dca01142148f3d1e5a09340948803104e20cc001863922e5000e3e287b91bfa017c793805d1dca3cb479a8635008a10a412681291006209c41991730f8a011479a87b91bfa0174772805f1e4e09340948803104e228c41986351e7a000c308860f1e863cfc3e78785084e1bc43b987aa8f9f17c4214917b0eb1000e3e287b91bfa011479a805d1dca017c793824d02521fe4449881b00b63a4416283630c6a003400b800308aa3cf433186d9084e0eac8b18187065a043475890f302a51ee63e28045001a3cd400184551e7a340c67f845f1e76184c8948443088a3ac42d084eb0f72188c31d86371e4e3d040f4824f058e06141108ee50ffa01844458e910f9e0444071808f1cce125c89b47b99e6a000c22f8f3b0f8a003479e861308aa111427584430b4244a475880451a0633fc333866304861b6441082751e4e18d40c28ee500c23a441628111220a1fe44498805062644dc24b84950f72399a410c0031e6a117c79d87c51042019488e5111a3060892256c47d0b0512a6254857309591f1679a800308aa3cf43e291111e76117c8ba8dfc90f7222c43d51118006115479e9175222144963b98688a22337f479e800322523ac4888863b1e4e093c0c28ee50c4601340f486371e820b1c11087fd11161f3c3098455230a00f47338117224a06fc0e48e9101c3023c0705125800611546fe8f3d0c26444431d8f270c6e3d048948eb1049e061477291850022188c02681e9058e08844018827106645fa888cf3d000637f430984551a0633fc8929111022e399c01e9140a22337f48928f3d00061154309866704ea3c9c31a8243222201348c28011007a399c8c38e91024e441404787fb219222540df81e30f9205ec0ee8547035e40cc8c4c4870159461e0088f270c6a10a40e490c302f60d7c2819183223546166818cff2283110c22285a109d611f489b5139a0d20c4a89bc5212282160a892cf3d225244e475847c59e6a44dc79687c51e4e3cec79e824d0c6a016421491250c723d1428290872307200c413883308a5449679687c51e4e3cec001845f1bfa3cf43098455049a18d402c81e90cc6460c74882c504421fe444988052249460e00184551e76117c8bc8dfca2c707a48b15137a26e3cd243fc033010d1ac63588803104e21fa046c08d01c522264018727104e22228c0c1c902f544de3e288211bfa3c9c796824d0c6a01640f4800308aa460474882c504421ff444587cf22ba038c0479136a3031f144108dfd000611548bc517f885205ec8bdc50308a545e601b91778246020a8b9cf450a1e114a892d12522bb043489b514b854244de8af8e66a21f00dc04148219e4e3cb412680590006115479e8069050219a430986d90cce18dc31c8f411e8a0b1c84387f9112620144108445084e00f48a5831490433cb427b81911d611f1641087c51e7520860018f3d08be45746fe47c59e7a184c79e863b1e5a000c22a866704ee37f40c88eb109ee443a28fc89b10420efa044c4f71d61000e0448f3d1e6a147c001805f1e4e016c74882c5008a0174772863503d209fc21487c51e76141c228883110be200411283691e8a18e416847c580be3c9c02d8e91058a011402e8ee50c6a07a413f847706ba04240928e670f8a3ac48b9822506be0ed2555c60309ee41723e2c12b0056149a001cf3d01123cd45558f270c6a) (ReplayFast.packedGroup 6 0x84192813695572aac79882511e45194e32985db0ca1088e3038222a00318648c64fcb89fe3f127d9cbdb02d22e0a7a2c5cb03a53d0e2de85d899f733e467d85829e830f4c1cc4f3f907e1be42624f3d890e131279dc051058a18ac1104f358c521be4841906709913cb63d58f27a1ba216a772c42722c53ac6162808f0c6a038a680c0531a0133f667e87aa9d2318642214e678ae215e425340078666001a681c6fd0cc534063d58635058a33f2071c0e3218e088267ec83310060882555c267049a3ca2451c63f047922862b38896913716ec85b48978ad6129a293c10d0a4d225602890c89127018486648918c56432a394c1e70e51179e31585e6911f18ac836488d88e245ba445c0612011220e030901a910307bc801487d8ede3eca43bc04721b121c6025910490bf01648a1485d8852436a094c059025121660f3902c90af1da482548298c26416a0dac1a3036907060d281c0838f06940e341fd83ce07f20fbc1e703ed07ee0f381fa836f068c0db41b1834606c20d9c1a3036507160d281c4838706940e1422583d2089210ec1e9043911462148450844307a4110421f83d2087a3c4c7670f11114e21484528fdb20a43f647e390521f8a3ebc8290fad1ede42f87b69063217c418483b910220ea41bc881106d204e4488812901f225c407480d912e203241cc8971071208e44d8822902b226c40a485590fa223241fc88b107d0c7644a831c8f9322543e447b191261ec2005c8930015159642e8564904b21642b2482390aa1592407c8570ac90efe41283be901b208c1df431d901e0c723d8c80d0639002e3d8800a8f6f1edc005486980a644fa42dc059223520ae22f913c903707b4858480983de41da3fcc76d212107e630581f88fc31dac85d47ab80b242123c0c7690f011e46130904c826f06ac09b471b8eda1c6a14bc1f1052d1e363b5878c8f1f1dac3c8423d83de08f211dc1ef047506f60d381bc842f07b410b421583da0852108c1ed0421084e0f68212847307bc11c46798ede19e23bfc7690efd1df63b4877c8ef71da43bd432b83e60caa107c1ed041d074e0d481d28f071da43c1444b8b8e1eaa15dc065222d036e20c9048800b1dac06d40039a063cd400280531d22048c681878f00ba000c12180370101000e3f084551e6a10a400186290576140c225883110be21cc79e42bb9e6a00140298e911a061e3c02e87f90246072415d80808ff31f8479a800500b23c9c0298e911a061e3c02e807f0392406c113817c8fc33cd400280531d22340c3c7805d22f11ed6314842921e2112a3d9c4cf0a510aee008817a844718ac0f4906b04450ad615a83c505751ebe2b584aa8f5b1b1c381478f800a3b9402b8f34847f15941df823f10b51a1e36387068bcf094483742c98cde1a9a151c1bf03c504f60e58178811318a43c79019216500160018f3501123cec22e80050c520a8c0448f3b000a000c128813d1dca3cd422e81e90c5210a488542a3912621ac8c7413d80063cd40448f3b08ba00140c4818f01c2450c7588f2d0c0e3d144108f428113179c0448eb0815f186488040898592115468180031e6a00dc151805d01060424002825121ca3d0c044919f03d218a4214915f0246399c748802b011e0b148648221037e1fec8ab88951e8a1ecc386800b027a02ba151c005000609440f48f350c5210a46818ee502560a8c09181251d22399c162802b044243443da87fa85473b940958005000609446818f35059200dc22a919f043207a431484290116020c02d8e91058a0a8c1108f3f0ff6186488088951cce1ecc01590d08bcf001400182511a063cd4164803708aa467c314842922e213dc28184450c323cfc376864b10d6224c41584528593467c00280031e6a18a42148251114503860f48629085242cc43588930ff220ac8918222816310547e540899e5a467c002821900063cd43148d030c8a0a0c0588455006e46548c58f3f1dca18640c38089088902c6001800504aa467c79a862921dd02be01587c911061c9c26e814323121102002c0e108aa340c793805f00063cd401b808704e63cb4314845d1e76001475890e51e860ccc1ac8007884e2d72002cd03006e020c08480870486467c0018d0119fa04e427b8445088218642438f3f0dda192c436886f112a222c092812310ee1f2440788091cce3a448a5808f05420b2416080b1062e02bc34486870b2e0f9c1d283a1000e00142f381b5063a177e3f083bf047f21a441240e19e4e038475887af047e20c442f8873111e1eb4681827300063cd44138f451e76141431485de8e8f048c25445df9a06017c0f780030dee1d1c3248f410bbe18fc40d87488f5b08fc418885f10e6000c79a862915561eb23e5c27300be07bc83b863f05a60b648c947af9d623cd479687af1e76063c772812d232e20c442f88732332000a3d7ceb115563cb400191911e6903866818f2700be07bc0018f350c52038413988271e8a08fc418885f10e6223c3d78f3b0a0a440c8c247af8006467c3d6c6490dee000a11fcd03104e3d14139805f03de000c79a86290852114486d85031dca0df411f82390c7e460c7a040e19a06017c79a80031e5a061c0ca8ee51e76467c3d6909920020e3429182bd048605f485981bf039221ac2398e911126457c8ae87cb01c2399a3d6cf2d1e8a065479d919f0006))) (q (q (ReplayFast.packedGroup 6 0x3eba000c88d1f522a641378f470c121e440008edc8f232a641378f47111a3ea413386090f22401c4368fa30df2192c3148f9295f7187c10a4a9980be45ba446c05f001209dc44649c5903e21fe21383aa80033e4c02f8f4704b221fc13b8fa9235e18a4859886d10d6401c82a800090ff21fc44ac47300111f3683986528f9700d404340859e761f32004c0851e8e00247d38f9315f63ea422e89c50f96090c13788951ebd271609280088f9727140428f47006a2a6410a83f30f952a6604286211e8d1f2e4e28fd31f4e3e4c57d8fa908ba1f2c0428f47006a002479a8f5f15321f3279ac05f010d2a6612882c515312bee7c98fa715f6115c7d14afb80121f340428f4704fa18543e58f93001204240928e87011e45b47d686370ccd27163e58f93010a3d1c01a800902123e9c0918ea11f46014c22b89c51f5209f4546c6150425271631486f9210620bc41f8f3d20151f2e3e58f92912b34043e6c1231d411f2e004807f08aa02147a38035021236846cf862108ea08541098fa91f460fcc37c86290f9a3a840299083106221cc09286531d0e099c128808f1efa3d7c8b687cb1f591f3609180088f6b401c436864c810b00240918fa30f9a3c840428ea11f4e22547c984571a023d7c4e284750f692716042805d006e021c13b87b58a7a3ea430487b4912b22540298f92912b00240848895151a27147d44a8d801204247d384630df242ea4e6c8730ca5271601b80090c2641b422285a108fa049424f4993899e451a3e6c009024a1f3244ac45508ea3e4c79a8fa88f9b07d474382b5053a1f347d1815d1f4e3e4c297850708ae2bea3e6ce87053a07d415a815d00123e9c23a807f1f2614bc7d4850704ba2a32072c5a12319023613f8086801300dc7d380091f26039404687cd1f51202602c863521d91f3602e8475010502367a3808d0c52117430480370f9a3df4327886d10d6401c82a87911dba04b4000832d0662056427f8fae800307ec00090828f9b182422e8629011a44f41398f5f1f460aae37c815fa1b61932072cf9300123e9c0728fa9006a44f40af826f1ebd057e22e808d22063e8a072c035001209f489e408d848602147a380352279021612e824504b23ea47af82bb1ef900260048f92809f0aac10740099e42057c750804f00123a1c0188fa70a0e14bc04680e51ebe017c80c80851f52090c137862908ba3d1c228860921a10396027863501ca20cc40190770486022a072c8951f45023679085071d42013c22a808d1f5218a42288833100603947af825120ed03967d1808d1f523c842838ea10df204544ed87030d8e20248d6408d88aa3c842838ea1009e3e8c08a844d105e20cc25490c5100618dc0728f5f04ee017c254823d22fa0af404640e5809e0b1431a80e482bf0024743803100b602047908fa70486057c7a3899308aa1f347af82771f5218247c980570a0e18a486884508f9b11547c9815f1e8e090c31a91ad21b209fc4358fa90c121f324c9c0091d0e016c4c8c03101052256283845708a1057e13c91ac80133c847d3815f1d42002402d91b680133e4c7d38f2102be3a8444a899108aa015c283852f133e11d47d4862913260024228499380b6099c128825d1efa3d7c7a388a320763eb47d786e1222d264608d8fa2912b3e9c12184551e4227147af818f1efa09e413f8f471f5200b414e86090c562164803886d0f9b19340dfc6f91f45057e7908fa7011e04344c8845502be06fc4c987cd22fa090c44a8f5f138b09cc8d64895912a26d631a8f928f9b013c02f8f931ebe141c31a82c50f9a11424c9d1b51e41149e31d8615226a08f410a80b10425057e4c88455021a3c847d38f930a5e141c0c789931efa06240af8edd136a149c7af805f04e645f24dac033005a3d1c13c8349135b188410a4991821a037404f8fa7135a14bc79089910a7e27724c8c9cd02ca26424d6cfa70a5e27448bf83c1079a106c15b853f135a271417689b4a36f020c01991b583123b728d9c3cd056d44de3108212a21f443c89b805d1e4146c62e08ff8a35f11647d151ad831e3df28d5c035010146a602d8082a34f047c04051a58c56095c11051a38c6a01641638cfca3431a7c38150498c5211648249082a33f0b6c8cec63f1ffd228e16d88a2a3370cb40ab5179837e0782801c6fb09890236029844d105e399c862808d20050aa6154867322f1466624386a6a2db014c43482cd22d9465e18f8352a32b190411e5193864e1fe28c8c2950c01463e1be817ca193432484151898aee1604253518589fe111a8c1c5f50d4d45fe2e481d2a2f3024c14b5171837e45762e681e0a29718dc30786fd0cc9450e2cd85d8a27f10641ef40e581ca058c112513d80ba0202891c59d0ef5446e45090f6a22f181c324510b80aa44da882d0290bb2078a881c6f921b6194a880c1b902ad43c684186df22fd436e43590d9a0aa1eaa868d05510d642ca866c66f21d142ee85d84c8a1971b1c38250c9a0ce1312863c6070c9d42ee41f886f0ca5130e2e884c2a163450486e8450a09320bc82a883f10d613143268487209142462e49085882e074a83bc2c5044141be1e08398a0db00dc835c6130885416e36384a8a09b0c7c1aa40e3858a038a825c6390ccd41263018442a05b0d8c796501b812a034a80cc27700be0212804c63921e9400e0f7863f226a) (ReplayFast.packedGroup 6 0x391c23086291d42011c08890eb221d002675080090bde0c52864c0011c8e011c8e58f470c521184886848721923e8a886c0011c8e224c27b910d1db9443e12180011c8e01c40148197239e3d1a7d6c6090f21224e3108043088d17be3228708862b090c36c80011c8e04440238fa90cc209c413a8f471efa00a421391b50f821f0c80390710d6a0c5c7d7829d1d0e0004723803d1f96443a004c6d91d42194431f80091f523e8c8f083151efa0aec79080011c8e0444023800d1f2617bc12d880b91263d1a2f7c0011c8e116c8dc80710f7e1f0c82a883f089a132428185070b9a3e9c2388554862b00047238111008e109c2f780011c8e0994328863f1b42367c11e82bd062a202c86b91b5004600a48d640098ca218fc0048fad23c31b1c11e49cda1ae27327d6c0011c8e17be0328fac8013000472382690db20444328863f008e36846cf8f7d0bde08ec89a82d905a63e4c00b800d23963d1c00483df06760cac2f882148bdf3df40008e4704d21b6408886510d8e17ba004c0011c8e011c8e58f470012478474351cb8c5211848e545ef86e60de4328863f0002391c023823d002a00347c984610c5217bc7a391cb805218243e245ef9b42367c2f791e11d0e00248e551e18c5200047238461004a42222f7c20f04260d0c2f7829707bd477e33b8296a3b306347d3515183163df288ec5c70f693eb60c58f208f6b10643c746df8bf617bc39e46258c12189437087b50f211ace0128047223919463598fa91f5a1b7c8a890d710e647647d686b31f52189404286508dbf1b7c7d151518002391c8a891dd809a3e4a8a8d1d90002391c8a88e87004a021485251db808611123e2c7c500e147663598fa923af00048ea8e46a2a31acc7d480011c8e45448eac4671f45474e04280011c8e470c03851d182263e8a868c0011c8e061486851cf84da3df28a8d1511f2547360cb8f7ca3970a941ef51c9837204b48e3c34902a545467d686b31f52189404280011c8e01348a881092106422441780230052009c41f8f471dba18847d186df21e213148248607090e11e47d784f9088d454601e91510951471627b9038a2a302440008e47009a3eb43598fa90c4a47140138edd22a2121c7d186df023a43228e2cfa30002391c7d686b31f521894042811d211143c631290f08d67000472386b3238704747d151c1a1461fba359c0011c8e3e4c44a8fad1f26021435991a31ebd1ace7d68f930c5a000472386b3010a36846cf806323823d1c0149088a383010c29351bf80823f2a8dec60d0f2146ee0008e4708ca44a47d351ad9e8e149e1388526a1db18bc87646b39f5a3a843599055235a3e4a359c6b31efa46e40008e470222011c04287bf00e226d64da8f92a373000472380230052009c7a38edd236f09ec30a90bb86920852359c0011c8e1acc0138edd225242ea8d6c9b510d11ad619891ac8d673eb404282cd0002391c0888047236a1f0c83886e52225178e35985e30d6946d60008e4700e23e4c0008e4708be440a8d7c1911ef946b630681faa2df18b40128119211145b623f8678a2cb0c7c1c95117a1b21efa887c1911db9440e0c88fa722523b72868c1c91e412716038907d0441021604289c51f520004723824f04ca096c7af8f7d1e8e0aec01f90c5809e3c8285dc1971f4d42ce0c28f20a0e722547c94893848600047238da11b3e185410a8a991e42224c758c0650a4d2a660008e47031606147be83491db9271600082691c8d02160008e47010a096c7a349b58002391c44ac45b1f45207e2e681e4810b0004723881f1efa0214449c24f1ebd207e00082651c8d021612180011c8e09a47d48615057608547908349009f061476e40098686013a000c009103e0214000824308ee3ea41288f5f00be459240fc00104860214092808a80033e4c0428031001200047be881f0c5218d47d48f5f08ee09fc79a481f810a00240008f7d103e3ea4092835c903f2a6440f805f00b63d7c7508f3b1f8221ac449481f810a00c40008f7d112a021c0418273023e3d7c7d18ea108b23402042c81f048600047be82731ebe09fc7d4862b04f23d1c743802d053a2164803886d15320212449cfa310ff1be422c864c903f3e8c7438009103e21fc01b8473010d21fe08d804500be016c7c98f5f1d623a8240fc009006e11cc043805f1ebe09141288f471f52185433486670c6e1c12042cfa30df2193422c8f92800300047af89b5010a207a3c8c02d053a414a042c0090c0602147a3860d0f2102160428fa900023d7c1268009006a09f485d82151e420cb41b18f3d138a1ffa40fc0851f5200047af824d11263c841b18f3d0ff61ffc803881f20e63d1c01a827d0c2a0854196887ea0e702147d480011ebe093400490e522523ebc76e833320e5224e0008f5f049a3e4c02c88931d4241dc3fd9007216542ee23b803504fa0e5a859c0851f5200047af824d00124394894918b1f5e3b7413e83331e8e41ce01781fa912702147d480091f2611dc0008f5f049a048c02c805d0106008c01a80311e8e3a1c14e90530fde3f0482a885b06be224c80cc50308a53cf602a8363228102160428f92953300243038790810b46bc00490e51f5e181c23980011ebe0164315824d0c9e21ac7e08085221d0006004847300012236423882480032a641378f47000200241988791a1ca)) (q (ReplayFast.packedGroup 6 0x1546f4404f8092012c0268eec801301847df400190ee0b7400486510002391c6d08d9f0946128402780230052009c7a38edd0c2a13f4222404f809e3e4c0008e471f46116c33b80851129013e43b8f930002391c7d1845b0cee0b7402780850f821efc80390550f56420c7af85db04e209d47a38f7d0f2200a435a81fb1d0e3ebc1978edd00723f2a43bc67705ba013c04280090002391c22a84711f263e9c43b87c10f7e401c82a87ab210611347af85db0a0e07bc031827104ea3c847a38f7d0f2200a40fd8e87065e024401e8fbf1db921de7d184550cee02140008e4710ee225608e807090ef0b742388fa70002391c8dc91cc901701843e4c12d20251ace3c8811720e919de00091dd1c8d0b760008e4723ba0b747c944ff825e0caa16ecfa90c52000472384610cee008c0138edd004a3a1c84180011c8e3ea42308629106221cc16e8f470c423ea404290c709fd19de0008e471f52118431490eb23a5113e031919e85bb00047238fa91f2611843148029010a470c84442238052045c83a8fac83a318ac30480e18df21932027c0011c8e470c7c9804f1e8e194400480ad1ebe18d44da80011c8e00a4025808520c902262de878e809f000472390731f261acc0048da11b3e02247d4861504460b740278f2101c20cec1a180430426422c1ef81d106f605e2070c3b70445013e0008e4701c2013a16ec2230002391c0708edd004e02247d486150ca218dc00480ad1ebe18d435981ed010a36846cf8011042a0cec1a583432166006c09a871b0c0219dc1ef82dd03a2113c08342238002391c07091af1db9060e0e4818281c302247d486510d6600240568f5f007e46dc3e4812d0c6a0004723804b010a00240e491811ff6140c1af90b081131acc0008e470ca200240568f5f009602140448f7d0f92064476e90c903923fec7d7835f044502263288009015a3d7c31a80011c8e012c042808915320d247908edd004e038442d822106be0af4445844f82124222070c651001202b48b08f5e811300240708f2101123b748688f210ca200240568f5f0c6a0004723804b010a188410a844f2185022635980011c8e194400480ad1ebe012c042803f025a0854301808881c300047238651001202b47af804b010a061476e803f01c11ace0008e470ca200240568f5f0096021400680611f263c843598fa908c22a64070c2150c0603823e4c651001202b47af8f21010a40b47be46b380120184790800d0c2a2a6410a40ad80c6228a004c89500123d7c0008e471d42011c02086b3015a3e9c8948fa90f923d1c014910c8f9300247af889500821acc0568fa722523ea427b80011c8e3a843108893088a121c7c984551f461eac0898f3f105d1ace44a80091ebe0004723824904a6095c7a38f7d236e3ea2056c8951d42000472386b31f523e8c08991bb01591ace0008e471d4211a48e880ad8d6602b47438895008200047238ea1008e01c40c6819700523c847be91c91e8d13fe7d7835109fe085c22380cf02ad1ace0048f5f0002391c75087bf1f821acc43b8fa88d671efc82a889500123d7c7d191bb0f563e4a056c895008200247af8ea10002391c4058fa904ae18ac8878fcb1f5e181c0568fa708d21acc3dc864e815b202c7d488950082443c7e58faf0c0e00247af80011c8e095c750810b011e009402384f7088a110431084871e8e02b43e0901e815b000472380250f92401c05681fb035e466a887c45500123d7c0008e471d42202c7d4862b04ae1acc3df8fc110e1202e75080011c8e042c0128895008200247af91291f4e3e4c31a845f2112092440548958002391c76e91af1dba22548878fa8a2a318848ed510f80123d7c0008e4704ae009c7508047221b044479d880121ae407e8ea8070912b0004723802700123d7c7508047203e3d1c1248f930c6a044483b880121ae2254038501f84f6185432886370002391c01380091ebe3a84023824f02223e4c31a88710cce4076400845521ae01c2004c0011c8e00247d4901d1efa0aec790901f009d440e3f881faa03f00247d4901d1efa0aec80f50c5807e46da80fcf210002391c89491d8a03b000472380091f52065c88147138076049a1a7c2710429083e389832a837f171c3c74009837e000472386510c7e002476e820f02b646ba107c0011c8e0024862415b80ca0df489a4009a3ae06fc0008e4704d23a8408886510c7e011c6d08d9f00120194096823d226a0b64169837d07060f7c7be815b1e8e00a430480710f82401c35a81fb1f5e0cb480f415b807e0d3c10783f90e7d00268eb81bf0002391c7508111008e3c840ad901d0012008c01489ad1e8d00260008e471d42011c0888009037e475c790815b203a09a403887c1200e44347a380411f5a216474382990002391c13481b902ae054c00d8fa301b21be42178ab6a21b475c0008e471d42011c08881bf1e42056c80e803f135940767d786070002391c134832d221e1f04803910d03f64072886c001221a391a887c0011c8e01c4886c029203b2a647a3415b9e420004723815b069a45420adc04102b64072864c03f0c3e0d4410a415b9e4206fc0008e470ca218fc6d08d9f0022005c097823d226a0b64169839307be056c27c91d88bdf1be432941bf837e3e4a18ac03d088106fe0008e4704d23a8408883151f4e06fc86443158002) (q (ReplayFast.packedGroup 6 0x341c62a8cc904b6045c21c85db0046356c026807108b635c22edc25b0f82401c82981f70c0618341968d9b0bb6064c6c045db878e13d421f87810e7510e601b8c55022e010c683825b004610e421b85db0f821efc803905520a607dc7d6860d065a36246cd84711ab63604415873d0e1e367a2edc45500e201346ad41f9834e07e457f400b918a00dc00541f9828627fa005c1f9118a002c2ed8c4f05420f1c1ec82b70b0215dc2b7849f1892122c2ec85d1160107e61e383d9056e23148ff800b0bb60a8401185810ade00dc24f8c490de6122c910860b008230b40fc8af70f8a310c3f9845910f23144344903309ea1dcc62e41f98c1611c46288c4304ba18a443f900d03f11f1630581f5054207e40fe82432412097419a863f18a2434c62e45db806e309a108c6110cc5002e0058c77001647fc46280230bb6319408887c5190618dc10889ab08b631ea4d5c0230222013403887c1200e4834636860b1605084664188c500260f1c1ec82b7079e090c127825b04ca31bc6368211047a18548b345db804626ac3e28c8318f6116c2ed8243049e02b463745db809a01c484487c10bb618d48038c6f015a09c4581d1fb20a631b24d5c11d18f51f1602686ed0c0a09a423086290f89002e4d59213135616042b7849f001623141e383d9056e35341508b0308ce355a581c041034e27fc57b843715fe27ee0a18cba935716042b7849f0016045c15088c5078e0f6415b89ab13f61bcc56dc709160527ee02681ab035a35b437682692396404c00149ab809a045c2458d6d00861bb413491cb0005002e15088c500460f1c1ec82b70b02069c2b783d5135607d40f3860b04b61e443f78d69093e4494214804d0d66116c6bb804106b632fc19a89fb15b6028409d800aa24b35a412d860b0f221fcc43c82a11a9a358c379848b2249484e2458d4c9ad335a415083c707b20adc2c0856f093e2c126b4c25b0c16008c24580411ad21154359804d1a9935a62458487206613d465f81931ad126ae0d581ad1356404c15083c707b20adc2c0856f2426127c00186f31606198457b845b19f126ae4d582a100d20f1c1ec82b70b0215bc9069209093e000c2458a8a9357045c150806923fe0f1c1ec82b71356099490b80ad024e266290bc9ab118a09c490b49ab935609c413a8cf4935747fc08b82a1241a26aa8b3c5fb22cd26ae0568069078e0f6415b85810ade127c0938003091626aa108c3d50afa31b46418c730c2a18ec278860104221c6a403d007100d488602180371865487e08e811718f5487665d81911a61486e0d581a90322061467a8cd306fa05e290cd071084e0c5a90bc191242b010465752138916000a908c19718f9483e166810d0625482e31d823ca40718ec3815069858e18bc025831320d20882358c6b10441231646291ff8b0215dc25251fba3f647fc64351fb853a0a8468348c5918a4622851c1ab035a482a462c8c5078e0f6415b92030b0215bc24f90a3048647ec637824504a231b45468c82a3f706ac0d682a1120e122c8098d17048a000a851c1ab035a47ec15089070916404c68b8d4d0042000c31a80590be607e422187ef08aa428a8fdc1ab035a06a463d86f3241a31b414f80210bfe17cc2fc85fd11f6242422186c723f601fc083520d835606b4809520b83da0082483c1ab035a241c0105209a412091412d8c38a41333c41278c32a40f481c12e825119e1481e68282451a3d23161e383d9056e480c0d581ad1a4600840f68d07048a356c31a8c8703da341c14e88fb034e231401685f3240e241c22180a708aa229c844807f18a9481e2c0856f093d481603f8284a40706ac0d681ef004148063149088a3ff0a7c63641c382ca070a42bc5a307ee215a108c34b042147f605581b6a3f7198414281ed0042082430051f98d1a1a5c30051f7820a416a8fac76f23e719d42c141738b1a26d20b6c16d02e600828f8c52f0a66133c2ab51ef845e0a128f6c29305c947ae34a868b0c0147a639687330c01479e2d685af178547962fb85ed0e79478e30e91bf088a032c0de517b8b8245ec25751e187da02940db51dd8b5e16c453351db844e0b8a8ecc3fd0efd475e266853909c9443e2d5910ea19f433c1a951d58c3e085a173c56309c50b8e17383cd05c5474e07b86c705c9474636291cca39f16f48e6c41d20094726320823aa387135c09b51bb80c608e28dcc485013946de30d8212a36b1c5426d51af85360cda27fc71709fd46b630d8210902f203440b836aa337089c17051618c3e186c3c1510f87fa3f8a87fc61721fd443624280eb013943ae3a6875321a31a643478600a16716741fd85bd08323f8c3c790050d263e8a7d4c3fb1f5141ce05f9072a1630a3407b86d5083a0b9283ac1ff06a541ce0598020a0cb07fc140502d863e0d5a80fc573093d3f2e30c84449f7f16743bf4faf90321fa27d4c59d1d413e9e31f823a9f4718f481e4f93864a134c09b4f7d8fc621227afc2b11e8f186c10a4f3f83fe0d52790c4cf0a553b763cc8bdc9d431a747f14e878d3e031c15b4e478c7a1d626d0d04f0e792a663a28c0c936b05040da48a386b622561e982b290ef13b42c146b58636147a328c651091d19de07982e48ca320ec3ef44a38c3e0842197c7db0fa50b7615882910d4d021611382de809f013c042805900ae3792042c04f1c12) (ReplayFast.packedGroup 6 0x7e4022800d0aee0f3c1ea857d1512276c14e8211186609ec61f838f06c62b6c37e8829189e14ac2838b8a95b730e462c82c71dc92a262c085770486452c25249db8556074421c8c2900c230bc0318c39188607e402285770afa26bc62c86fd1052313c295850701e2276a414c2ab1356115441449af858e44e487649ab8c1e18dc68148298556074421c8c2900c230bc0318c391886217c8d18c6118b218e437e88288557074421c8c291886018c61c863500c230bc61381f90032314412889ab058e3164624845910be318431e89af0cde43a462e8607055526be6288c490df2309c2c083d9078e15bc15b8c55093e0a842458ada935730a40318c3918a20944621863500c2011400c82210ffa3f04838886b115e315448080ef135635a462482510c6a21fc8d1860718b23174337863d21d126ae6178c39188615dc1e783d50afa31841cc85330a1e0da45904901834e23ee0d481dc915f0a84376831284230a6414e91b7186507e60fc8211243e309a301c1ab034e009c41591c718cd08460fc811b022e31220fcc1d100b607e4632811b193d07e6086811518f5038e02880e283a307e40e881ef044507460fc83d9079e06b40d4918903a20b8458041d1a31207441e383d9241a0ac430181ad03522a240838c77115e1b1c08d89af04221be46ab48af8b0215dc2b7857d18ee0a7467d4223835606b411141d18b0215dc25383c707b24834158860303f2002c0e891ff0422481c08d81ab035a00dc0108901115e26ac14e88fb00fe229a4d5c11b035a06a468286f90246041c36388b6915f06ac0d68123115d24061e383d508aa116422b8fcb1a0a35f427a84f7053a3644662835b066a2402108c00b03f2183c4d586fd08ea198a0e8c5810aee31bc63681d1190611d410884a483a3091422c90db03a11ace36382e08c07353468b8c7b0b0215dc0d681a900b218d43598109021a327c08384a50da61b1c15e920d0006091411087fb1002401c4188fad0f221eac6b6860308aa198a359c6b3151307e44fdc5810aee241609184a691f706ac0d688fb00411ace0d581ad202631ec0fc83d903560f1c0d682b100060a744538223806e00820fcc1f9189235340268905243e31ec111912b0b0215dc25284a7151227f468b80ad13f6090c35980029513088c895800b07b206ac1e381ad08aa084480982b093fb093c8934905835606b4809882a83f307e424382232256002c2c083d903560f1c2bb81ad20260ac469841f9835606b40fc8905202630ca4fdc2710159241e07b8126920b07e42c08577094a0f1c1ec81f50562309c14e800b044644ac30781ab035a1bf431b82410cc610cc4fe80208423183c10841f98016088c895860f07b206ac1e381ad03f2115422d9013056224146af82118cde1bf431b82110d5124162c085770d5e12920fcd21f044644ac0d581ad03f231dc482825b120d24160d581ad120a241e8098c6c920b0134005860f07b20f1c0fa8029056201c43df87c320aa20fc6788c890dfa090485187ab18dd07e66698cf904b60f1c1ec81f505622a2490f8905120e2bdc020843703f2342465d4905878e0f640fa82b1044644ac0d581ad13f60084482866113fb1bec48449fb878e0f640fa82b1243e069c0208433087a27f457c89fb1a13096c012804d0d652a260d581ad11f62a2c6bb8a8899f3088c895800b0b020f640d583c70aee15bc2be81ad241a0ac467d8cf9241207bc90d9215004133e60268025243e183c8b780711a121efc37e824120aa467a66dc63b0cc9334e111912b053a336c3df905519f248346694cf18dce1312669c5810aee15bc2be8cfb19ea01346788275057613c4669885d1a1d33e666d87bf20aa0a7414c800b044644ac307826519f245bc9068d090dfa09048cfd0a319e31eac67850a38c6e06ac0d681ef004210cc3314d318482129267cc29d035606b48098cf899b70a74111912b1a62013402580491a2633e466d90a3057600fc90e4d31853a009490f8223225601c41278265233e344c67c8d310576431466d81851975467e1818265049e0a7490f82232256002c0d581ad098a20f482a90830c5a404c6788d09233e33d2895cc8318a235b46ab921f009a116c01281ab035a404c682825b0d6744ac359519f84ea452a889d0712225459e9088c7299bf061466f512580e241f4876506384ca34f24dcc9b91b3e26a417889c89b3f0bb417d89ae9373269c4dc8307136508461e3856f042120ae014802518d9176e02690631055088e11185db1ad3312422c8c428bb7176c1114625a00e21b432545db88ce11846a642239ad209a490f822318f61be46cf4223a41a35a490f85db04d219142c085770ade15f467d82230c4a012c02380491abe344c64d8cdb015a467c1be8288a1a717ec3564d9f835606b48098d9e8bb700942ed4d9f98da31dc6cdc04d2395179e02c85e69ad3309c0d581ad1ad135de21980209ad3404c619825d1f5a401c43681ad0356404c619825d1ad134b66bb863f0c7a34b26bbcda50c82349a6b4c6530df23122581c66f20fd2c0609181068c4f189c3274aff821207724ffc1ab034e0552108c2110efd26ae2c085770c6e1292462c5f50d591fce5bb879b16f11f16400883108a51a262388666887303748c4400b801610e446245db84d2480221ccc870046010c01b804123f6))))) (q (q (q (ReplayFast.packedGroup 6 0x8440ad81a90f86427415e8c49105230e46218457098920a63e18c8323fd1f0e22681f9024208420fcc9fb18ca002c0fc882b03a107e63e18c650986056c00585770afa017c03b805b00ba14ac41481f9105712748494829879e0f6416f81a9133626244cf816519aa0b1464a47c398ca316404144c38f861134261800b015e08423e1c4c30b0215dc62a915f03a1130e23984c2898b016443444c388aa130c226815b0016084462184c5007a127461c90931a02048461444c598a2310c31481ef08aa056c00581ab034e06b430c803d093a008422380d9008a13dc14c82af185a30cc0178828898711c4639444d80161314226845518dd113642f815b089a07440fc8d4d0986011400c800b098a183c63b802500e21efc7e0918900c6344c8768d5f0cde1bf431b8a890d4d130e24384c303a201140fc844d098a056c0058c771356009403887c3107e20aa261c48703a201140fc844d098a056c2388c771aa6009403887c3107e130a415ccf11abd1136262844d004a009c42f882b18ce44a4862916690bf002c42f85810aee12746359092889b47fc226800b098a183c33786fd18f612743534c83835a06a416d8063020d31ee42f844d001631ec2c0857718d531ee0d381ad01a61a940684a89951219bc662444d83a2131463d918900c2018c026815b03f201c43df9055009a27f42268cd50a0e11c468d4c7b898a31ce0058c6f935647fa544c5810aee2a2436b4c6b8242129a544c103094d260e2bb83cf200921a631a8cfc90bf003401e81d0904305140a18982898b002c262882108aa02ba42cc1ed00760082410c821098a056c00581ab034e06b430c803d093a02bc22380d921260a6415781091a0a00a442c8d1f03de00846ab804500c601940388ca119c61f043df900720aa414c434885d0c1a36346ca8d2d193d2166014810900d2012c03887c1200e414c3068d9109ea11e2410c4c500d2002c8ff8821004600a4013849d034e06b406c82af195e1864057844709ee11e2410c00b034e06b401e882102121274069482190b220846a64859807a056c08e88590f8201c4022804d008e217c0908c9a90b3401c08e806902b6002c2c081a70aee15bc2be81ad0c321274057844701b211e427a8299055e216467d8d0b009a18a430380710f7221fa42fc1ad0352013402580471a26326c16d81069053470442c482182b64802262c15b03a2462403184c5105220846378d131a4e45bc68b482182b607448c48063098a20a463d806110be00940138c7718d62a246448c670bce062c3038c731042323242fc1d1008a07e40ad80710f7e3f048d282c703a201140ad862b03f201c43df8fc122820d7c82a83cf00c215dc6af8ce910be11446d28503200a1d7263dc1d1008a07e46418d1f1b1a009489244c583a2462403181f9105213146ab8c831a3e180e01289fc898b056c8c486031052002c33781d100c2018c022801903f20f1c2b78c910c5242248418025105e186463d8a89107e1be431e903d23321312648c15b03a201140fc8d4d0df23322544cc8318d631bc648846110bd180e0e8918900c20034544802518d6062c3018c729513056c0fc81d1008a462403186d91992329454489fd1a3d33266ab8c771a9a009423389cd939a01c2662c3c70ade40f465dc577079e1e3a652c62908c207e40ad908890e318d44384c9fa19a3642414c82908c22a2622d8d6c9053355c2338d4c82b7002c1218a89193e329463681d11052018c0ad4ca584d2096c682415b993e16042bb815b095d327e5448c61048608446288c6d04ba30ca0adca89048620a431f8c9f02b609a412d8ce31a0a186c63681d1001a08541a481851989327e134906298db00ec6364c878a122e32636c61b055e084a630cc6118cb003401881d098c331641218081024a074262cc5810aee315602d84a68017002c6b84c27806605521aec1090115002e613800b190e0d741ec83c70566049421c4c2798aa309c1ae8d070052096c62c8ca50226011c03887c3107e06b40058c87007a069c1ec83c705660364243900298bb0acc21c4c5986ba002c64383d9078e0acc0908439834e06b401e80d086bb06ac0d6901306ba3164673435d8b0215dc253805b18aa10e46918d5b06ba002c643811d049e445c0228071004e063466490f91b0131666ad835d0872348c030805d194a31541278d0086bb317490684550016321c01d83c707aa356c22c84571b12360413e8615151a41b489490fb042a031c1ae8356887316042bb920d00c6129a005c09f087232946308c65001631541278c5898cb348c03181d098c3002c62ecc2718a931660058c550096009408c8c5900e1002e21c8ca5013e002a62cc7bf20aa1eac6ad4c2788b6356a590c5b7038d002e02d800a9603181412b864c95f3278457bc9eb0f42272a56dcfb7130d276e2c08577094e074407889009053093c1348d1e900f201c18946a981e2049a155c45b22dd08461e383d904220adc6138c55054216042b78c49093e122c582421184220aac3728c5885570aac354824322951aa633782ab0c6e084436c860f03a210e46148061185e018c61c8c4300320f641e3856f1052452c13d82b10d52198c22a885f207a3182414c061185e018c61c8c43187e0d8c79684551355084615581d1087230a46218063187218d40308c2f184e) (ReplayFast.packedGroup 6 0x1e043488fa2a503172c8ad527f88fa1b0c255527d983a1e6c5e3527ba2fa48a40de5279899e14042a480aea4ef135c2c152758fd249ce3ea819ca4e30d4c30f8356a4df171c936c6c322b5499e24186aca1cf11f425586b921cd342618f8d0895ab2b549338b28a46316d429c9230a4d70a0c144805f1ffd49a65a0907724cf0be41778aeca4cb01840bc52638c763ffa930c05b010142ae8c6803d2155497e2e281d2a4bb49545e3525b8fba1f540cd5259a0ee2c3a92bc6410eb5494e7038df704c23832873c4ab0d7e439a89cc6b72271177e14585dea4a304646e65077a0ee46442d581a70ed20fcc08492530d2649440f1841f1faa3e8a928cbc724a249568b38c1ca4a741dc88791908f2b18dc3ca5251a0ee445c8c84c6b8b6a31aa91dc6c924750cbe19781a0a497164c9255095a13a003484a524f82e205ac845524d8b260f9c925c143036949268dc86d3004208dc174522780b6017c16f433f87a60cfc1594fa3989e3e8c0025181a3022f1a6b8cd71244d491e1f98351055e06f2922c69d0e09490e0a191d6a4830fcc10591caa4270fcc1059212a47f18fc36b523d8b8e40143c786c91a2d48ee36791e8a4730fcc39986a30ef948de05b809ca46b0994134824f1e9548b691687e89f8f0fc47e35233a1a23cec3005231899a31aa917c5c3239948b63ea819ea0ef41dc5e3522b8c221c22914c0310101489e59482f5156148967da917ea44731041338c528f2b18e43ca52218b8212926d2c5c11b49487e02d8081243b003c083521b8ebe17c43325217902a1f6290ac05d02fd484e01882b0a4231d043c44895841a2252903c8450fa544f602e913d002205fa900c05f2269467602f919ca3ff04e41ad5077a0ee349a8fec8150fa147ee0ae89aaa3c704240f151d9a18644f27fac28d08363fd28e5c0c905613f3629c8fcca38f058c1b651c18d861c1a83bd077183546de2a18bfc9a3f169468f50778f3641da8cccfa7233146962db9046a2f701948bd519f9cce14aa83bc10920ed46668dd84a8a32304240f24d279a4e306a3fac7f50e4d22062e5841f110146161e9835aa3030ea45634ff58d8e3fd28b7c3f721e1459e3cf8c18a2bf1a7461951398d1a45b289bc7410d5e1e22895c1ff0569449e3689034a24b1a7c15a4da59b4a14aa88bc69d221d367e2258d9f0c820b827d6c41d0da20b843208d22910322047d68d22a1f31d043f050f38b8e3fe2878c69b0f012a261f38a88a1c7172436381051ff143360f98ee4a153159c80f50a38ede0a441ef4eb1819e3ac284dc4192127171c8024fb582023ed27e4c40f038d0c8608190f281ff06ac1908fc881f303fc07c50779a263072836c41920c7171c3619004a087019411e50158a722ff2801c149029a00827e1c73706b13ede1d08b909f6b03ec0104881a132220403189aa9f5b113c440806503a52e261e983c507b2366a07cc0f90041294e5c4816514a53d16191871a9e7f0d541ab803f04253cee24186789dcb0c840104eb18b5206f26e5c6c50e0d345e3a98d169b9308a407f82e2951f0c2c1828a8e9b4b15e42524d9f85c2364417244398ade160421c849e9b373f548c883de95ab0be41828ad49b2b00ec5464d9180c644d26c6c41d1fd9362619183de9b0317c42f6875e9a0334041ad4d7d807a111a6bbc01b02fd35c618582f9153535a67e181fa9abf1c543004d5b8b8e1e326abc05f0471354e06781e49a63025c14b4d2d84160ad219dc33b07bd349e3d28c189a47172c20f87949a3f05440de4d1b8da2180268bc74d0c01344e61c81e29a1f0fe406782b69a171b2c8b64d09882e0f7a683c1691a0b16d40e24d03840e0a22380cce90e0134061e982b899fb1ae435f860099f707fc1444cf9851a0aca674c6bb0d821802632c5bb18c92c063158b008abb157417345db88be176a673c45921e121fe314887e99c709c47584c818c3a3202313c6070c4d0846306821099ab0be46cf41c38b6a070a344c6130d1126d61f589b499a70fcc79f4cc984c6366a3d8c06123010146028907683d707ac3d8431d83d60c7264ac3ed192933162dd914297330fc45cc4caf8b3646321a7c615069d31f61288f3a90bb015c42e499f8b9231f2278c61b09e10d061a0899e90d318744344ca5808644da650c5ab23b1327e23a906c9037010c40d4c9b883a1b441158fda992b16548fe4c91a01602bc1584c8d829e06f2644c59102860fc40da4c83844e42a23dac5bd0f69320621f85a923c52a262ca8a8898fb106c08281d298f7058c7da4c778d8a0012639cc8118fa160a637c175212131ae82181c498cf0f341e082b298cb12ac2b585d898b316d40b281c4949f10345274085882a0212627c5cb083e1e3a61cc6c3000930ce1e983c303fe0aca44ac3f3112a0d525ccc597036d284650880a7173130be0b181c0985b018c84d44fd808213f47e54c298d4a1e0254fc5cd03c52a2605381b693f710743628fde9357107c7a244f180760abc10b4499892a12642c143bb84da13c21b8c12121c50dbe1b883bb06dd267e097820e90d301048c2485f8b4211f44c9482b80ba4052414cdcb048a37223e1c16502ce295a261ca9f05f22ad2226c1ab035a2162108c33503f507e68c4844d03f2084462184c3189e018461785070aee15f4295856f189217642e88c0a8423130c22681f9189e)) (q (ReplayFast.packedGroup 6 0x4d762e0852aa6b7047408d8daaa6b300f42214bad893a2eb27a9c26304923d4a51eca3d088148ce300829124654d5e1fb8782a6ab0bbc57a53539f4e08f420b817122fd4d460258890a69f006c00880d4a69b04c40aa534b848a096c705534183da4d029a4c5ab0f054d1e2ba857f09492bce1f88af29a3f0fd468f472f86461cba684c1a91a11488e911826504d234fa9a2c03d08894d0e1f381b6a68307c4159533f807a127a99ec67b03f14cee14f829d1cf94ce6805843f207218741ac53378c2218541aa53358c261112999c58b0b0e2ee2998c745177d4cbe42790cea65b0f9c1f28a009763150429e8bb0947b010c51e532b9b6a046c70b433f87e60cfa29bcc150a6e301a994c3f723d21e0a4c5c567131548d691a932904a2099c7035329a46a38341268e1aa64f055493850d38be2434a992c6950d36111a866c3f5219a0d5c1aa81ed20054c8e84c8528a64333240014f9583da3e5298fd00b06b1494e47f88a905da229a47fc30505f223fa060c0c1004123162f688c4a2b300dc221472f8e5e1fe289fc53d0a8a2f6a43bc00f001a041a279c4f310ed433e5d58af1192a28627cac1ef05013ca67bf8f9508c238ba451c3f311453b968ac84a49afb186421f4bad8c3235f2542c3f3219d0d0e1e583c106b50cee3f281c484d70d0c19d42558ed60c7c89f425384a60954542824b04c6494a12ac25304d609549294a859bf2095c791425384a62a14123825f24a52a167a582491c35094e7988f2904a637fa51ec3f3007a010468049a787a60f141ad49999332269a51dc58b0b122eb24d4c3f5034e3f5477283de934f28ec4d489a7150d28ee5698a97060226ca4ccca851331263e2fb85ed0e6d262e2b584a49313262451e82f9061628ea4c4c98b131e0bcc4c44a3d948a0bd451e531d8a822eda4d3c2eb05de26724cdc53d0a822fea4ccc999134e0bfc4cd4a85860a0be41858a848a2316b4288531b8a7a2efa98cc03b051135de00a8d7693330bb4179899893530bd417589a8a507107c941503f8b46171c81f877b1fc641141e086cf20094b160d18147258a4ac2988cfeb2622306298bc40f18b143fe65090ff221d4c562d190450efd4c4e11a86d305c54c465a082f1161d4c3e0b2927518b14c260b2922c94e34c248f14a5394e2294a986c5ab2079471e20591c68c3f187c39c52dfa5be180290ec05b243a020a985c61b042d49969829264a613464492e92851a4d472e10091caa50b107c0d3876b07fa4a121c3c381076104ce1c381328657085400b85f106554c1e2e19004a60b006c00b81069abf357c2c151ad87821dfa251c4a3235a1dea941c1a90ed63f54941413382661c5c195530386363ebe2058fae9d630fe47584c8d8b4a0fe40648c8c9ffb01947fe5301837a432415852ff849638c2946c40d251928a60a08a28a2fb45f4019801702b13f8618d8fe086730f8c19c52fd807e0ac297dc4f105111d8601e8760a5d71f9c09c92eaa5f313542c152f784564b0a97ac5a513250afe15f836aa5e7089c94b52f19096144a977c14523ad471e3f48819238d4bb634f8d0ea38f0c6c1cf91c6a5d7204419c52e9819206f2973c3fb07bd4b9609a8582a5c7187439e52e18c361a9a7f0c3eb1fc24ac296fc01d0032041a7d1c41f0ed606a47ea8fa31fc50db61cf836c9f471a4c7d152af87d6050495789b4a5bb0f0c15b47af8ace1eba96dc227082a3f6a96cc4d90e352276206928d0e8a059c44e5269a4d22e4296bc76d06520f7a946c5b3251928a60a28a28a5ab1a7c3844c2987f630a2969c1ed03de0a0a7f0c1471fc14b4610080cd05694b3e34d877aa59b1f6c0d852cb8cc21c22961c28325860a1a964c70f0eb54b1e2d3869b231942ae2d3869b2155320e04283d3190549ce36391da85ab49cc3ee409785aa025a962c7d90fba147c40991aea58700d48ea52c18cf61c2295fc29b077d4af615892b58c364ad295dc38305bd4ae619283dea56f185410a52b5806a0852959d1211641364631d8d90a5630fac2c981470369341e2058d06a513106c94449ad808626b2957c7dd10260cda7d7c1690b6a0db47d781c4a55b204c3f44fe19fc20ce2955c011002e0202954c2b705664a9e01d8afaa543007400980d2a5333074934c745181549668908c94a1ab39b470b810b1d253fde20d8ff69a371b2c68d50778cc20a220a6d07724d24a648c8810903c649640a681a707ee1da420d8fd51942443c3968733020a172436692a1254e1aaa0a6cca10e661cb41fb910f021243c40d383f70ed2106c7ea85ab23d633a41158657029a0b8c0de90d50ec2081414252a78ce212ba952c00d02a94a8e0208352a54317247fc529f8b6e104c0e2529d87ee1cd42d187829643104c59051b7a36e2f727dbcfb7178d4a6e30a861106b1467e2e0919ea53349a47f5927ca52f041494b4a7182ce058c53852978d8e0b8a94ac5fb0bea1d7a92cd25906022b1a949c301156147b68e68fdf0b8619043af414da52605340a480f923da0b8c11b8020a52707c40f782e0a523120c4c9527186a649c4109528f84560b8a946c7450f11447e3b7911e8d9b1b343698600a51705c40b58020a51304144cf928700ca0b7a6c4c76d1b114a1e17282df23bf18fc89a4d279a4e2f1a04bc09723bd49f693e8c1aa50b3f542d5910f1f4619bc00252838b4e) (q (ReplayFast.packedGroup 6 0x189c6b2880b8696187a3a4c061009642940388c79004e02443e48cbc8c5f1bb458045e386be45221b4c749000e09ec0948c531a42012c121876d0ed635bc08e88550bc6363c6ac8f2d13fa0d7c01280271fae32146638d9701220da44058ce48bc718bc16390ed0dce458c3fe883f10f613243d085e290ab15fc9b24749800e09ec094836598a60d946ac418380c204b40c1471f8c7a4d1a1b2c45b1add001e0038129050d001e38f87492736195c31c86590c6e001c1b1c7690ed62f945f3879717c5001e1eb83d10722454400383651acd001e1eb83d107220f2422f8855225213d41ab887506c632cc0038d2a90eb33440038da890ab361c1b18d1c8fff3c9c443471f8e3e1d240948c53273630f41ed83d107ae18e431b839118c60b8458f8c5a8f9f00940138c688e934e6c3b5871f1a7e195c31c86371a96351437287ce8e3f04a43228286898b4d848a8436789ea1cda1b2c3db07a20b8468a8b1f1ac10d8e1b287690ed609f65bf8279972a087e3cd8b968253090c1378279098a09f410f836302520f5c1e8838f0aea1dac2bd852b0eb904a622a939b22a213dc0948d330e923372094c4f721ca1164482863d273a21d40948d111a8a4e7c87641298252335c0c38cb28253016409490ed19d50d8e10f827d098a115413c826f04860d8c2ba857b0a6600d41e483d70c42454422190e509ba13dc1ab82171d620d9c6a58cef030e33421b3c3c907ae0d5c1e8838f06ce344466c8d3319720da42878b4d028228321b3d39d0e3e335c68a8cb31a560d9c287833316991c7e1b2871f19da32b466e860706661c34444885a8e3f442c3ff88550e3e143c3a4c18719791c7e1b28769030e2e3c5a687490e3e333a1b1c5750af614cc1eb83d1071e325c6aa8d331a2a33746b38363190d2d3e1d08bca96472c445a182ed17952c7e1b282c71645087e13e84c504f209bc1218b1f08aa00d410f915120a2148c27b8b4e843f115401a83d107ae087c1c8882b163e41445a7d39d08aa00d41ed83c907ae18848a8844321ca13741ab82171d0e2d3c22c8d7b120a34e49cc8d19198235e41b2870d22820ccc4444b4f87920f5c1ab83d1072234cc68a8d67197a35946a7836506661be45a7421f843e2c7e58f8c9788ba11646b54b1f9aaa118c6a7421fa73a115401a876b20a2042458f8d331a2a4e6c31e8d610dc20b1c3ae835f043e444c3fe4b1f88aa1db43b584590eb200d4828810907920f5c2f6863d0aa64e6468c8d750dc2439427b89af06ae0a6410b49058c0e35e213ec4c504fa115401a805d0afe15d4482808284fb09f413c8d3f084e09f41378d2104f234fc672836307a20f6c01a84c508aa0f5c1c787ab05be328c1628b1e8f57016c8bb44c584fa1eac6ac87ab04fa131413790d91a411eae26290551f8209e41218c971932329c3d58cdc994f18ac79e87ab1a6532661378c97098a415466b939d1a2a015c8414c9784de4e7412184c51f82325c82b8c7d0442450415e8c9920aa090c7e090ed22820d7c11082bd18fa15fc3b685750ada1dac2bd90870ec618f48838ca6a10f140c2289107193932661af8279210e441c64c5087848613147e09087220e32aa82bcc9704de131482a90831a29325e9d0826f098a3f0464b805927464e949d382c720ae35829d3c243043e0d7c88353a587b60f449d24c9784de4e84262905507b60f4464b93a585c2415e31e939a992f34540298c970246415c44153a184de09e426290551f824e849d18d1500a6325a9d1cc7d00b232729d0d39f04864e8415e93a300b2087c1b28d66a7470f5c1e883911a2a07240be90578a06415a9d0c3d707a20e44883539f9a66016468853999a3201646a751078246222a262c86b04f209bc13e8243273234fc6908d59220e09f4137824304f221ac9cc8d211ab2131413e8d971ab209bc69082430eda1dac1638d8f1e5a0d7c7eb539b8ede1db40f686210c014e669cd9398a73b18a43158d14a7371dbc3b681ed0c421804311863d2736194c37c8d18a7374e6c9ce86530df235ec8a98d4ea73b194c37c8d38a7374e6c02c939d1a76352c87286271a914e76863939d1ad6361c37c8890a73b43946d488910df235e29cdcd55218e43946b25399a05e17bc6ba5053853e414a9cbc61d1f794e5631b863f0509193e315864ea727015c2878452a5770f4c95d539182860b54925538f82c6411c1cf9274a01f11f480752a786964a9a9c6c6e7135d4e2e1af8fc110b54296012824f21494e26025824f00e1221e31a8886a70f062c78452a580063dc419a8eba848f091c70545718ae2176254ac01725491a063408a94a70b213c2e94dfd8b0e16b46fe91d6a707167c0de4fbd8b32151c7de4d0187e607fc68053819f8e44840e2537f936a448462c537d883a3f7a9bdc6cf0b8e12928b6c69122d94de635087310f05482e031920aa2cf1e848b34af387ce2bca685c2951a150846017821082e70fac0b952d986524b629bbc3d903f219ec1e382b6a6eb00a400153738b82129a9b8c40d163d4b5e0d592d6912b184444a4ee58b823b929b7d36f01b146fe1aa91bf06a54dbe00d8154a6db0fb40db536b84ce099412c8dfea6d30f041c94af387da2bca9b3c015001a03629a2c61326894d962ba84a6a6c71874223536189ea0d5a7e4c40518b1037e06f8fc8a6bf044408681151b71) (ReplayFast.packedGroup 6 0x356465e8c6d0c6e18ec0138c791ac2271468a40e18a62001c31082ab06ca26b41a5815f01764e6c3118ca50532060c3b7876d1aba359465e8c6d0c0e009c63c811d04d21be431580e11a2a21bc83f90711ac20c4c9078185057a327466e837d237514c60af8c448557057c622815f000e329414c939b0c42060c3b7876d023a0aac31d907f244635646998d610df21f348174369835e0782155c11d02be001c652829927360aac6ac8d331a2a18dc132804b271a3582155c15f01764e6c3118183000e35746368c791a66345401286f91112012c44882c71ace18f46b0415f8ede1db431088092736057c15585310dce314c31b8c5a8557057c05d8183000e047437c86e705563664694836918da180c31342aba736060c00386371b16348463686031909057e0c1939b02be1bac08e80bb0c46001c15586370c7a362c6908c6d049e181484442ab823a01349cd862303061d246908d29055609948418d11105e431441f8cb319e2064c2438d1d08e2402a3a4c0bb0c42001c65281830ede1db40f6824f234636646c7885d20161a7c55b46eb90ea314a0afc18302be1bac61e8c5b04a2468a375c6452736190c05d800703061dac026826905561bac08e8071004a189c63687ca8dd71efc9c587488c4f468c64542ab8176001c6928d2918da0aac638415f8c8a02ec9cd8007030618f40af804d04d2189c6928c6d023a18144e64627809a4e6c31e80bb0dd601340c1811d0c4e4e22375c6450c42060c00380270c0a31b40008ccb11220d946a14627830644ba302c6210306001c01287cf06ca268a0afd39b0c7a001c4d68183187a318c1288059112231041a58c5f21b6189a05dd39b0c46060c2bf8575017627944828c530dd6181462284a50c7e30f4128815e920b001c652867b07b60f2415b8007008615fc2ba8905094d279643a939a93bf15342ec42cf89722fca05dc67b059e02ea4d1cc8518e2324c9a88c74859f4e6c43a82ce86d3093c69442cf8c421db40f68cfd0e0502ee05d80690cf64e6c3798875059d0d8e2828ac0859f11e43108183000e15fc2b6857b2016454455b849f24464a9c1b282ce83bf0d9428040bb823a02ec375800704d20d8c652867b07b60f2415b88550242268a05dc00706c64e6c9a3863d0c7e077c23880bb03061dac6ac8d211b2e1bcc1278acd15821d14796436383be11c496041df8cf64e6c0c193470c6e1c241b140bb8cf64e6c0038ca5008615fc2ba856d03da277c24f80c70176033c4f2915109ee13d47de83690c7a077a1b4c9df000e32942bf856d0cf6127c05d89e522a213d427b8fbd019e031c9cd89e70c721c0c1b449e7808615d40f681df83be47c24f2c007194a277c2bf856d0cf6127c05d80c72736010c2ba857b03da27944f3934686d31da43b5811d0de60da24f3c63d0a6605b403086d3020d27964ef854b08e2001c652857f0ada19ec24f80cf0176031c9cd80430aea15ec0f689e513ce18f429981df82da077a4f3c57507a2190c29181d303bd27969cd8621000e1dbc1ed876d0aea0f442bd907f0c820b942998065202605bc11c49dfa01618be2a488928c57095c315811d0df218ba4e2c2c71111241602d91a69017001c2bf85750ada15ec405488d84ce34ea444c24f022e012c4e2411f823e48a2443c76f0ed24b8243dc05322311f3690c886e862f1e6c3e6831690eb18dc9a3485d95921954300480b9b0631b46394809a0fe4d1a3e5d1a31b31187e266888d23ad17be2828d2e8bc70044006837d02fd0da64f389e50f32277a1b2c03f2175060e22a900b0306185422a80070cd2199c31b836518da1c121b2c007194a15fc2b6869f093d060e1b4818306c90da60c1906110ea31320c1c18300b621520c1c4550f96001e003876f0afe1db42ba862120fe1292094c4f726c1001e0c18d15008604a40c18c3d000e0da413d8243009a178c23c8d190df2047482445e39a32187c695860708c201349cd804319ce21fc08e8d2910d621cc31e905521ae34bc42e807119ae009c659834909ee42820c1c3690252060c00382430c5617bc4358fc118fa30ac40590551012318c8708c31188a016480c85e29017216c622480990120d7c1c090bf186120263b6876b1fae31144048c5a8bdf060c094800706d218ac12185310c96181c30f8c5e8a631be4626418386d2060c2f78461009614c22f7c1831f8221ac1b4862b000e090c3b687691016038448284670bdd03866a7846701c1060e1b4818308ce21d62308d4e8f731f8c0d9461f8eda1da4405418380960da4315800704f6090c87681831aea1be408e861f06960d246d18ccd0c0e009c317c64d0f724e2230fc04b21da31f4654862b22820d7c3b5862f1b4e35843a490a5191613c46cc8b0110d64154443816719d6018430f47498f7e41548a688868c5f4e6c3a086428c3f012c27880911b32404c580812d10e6333486b802700e1060e1b48c7d2736090c315804b2282001c3b687690c7a1d2489790a5030621d4317862710f62224278861f191d22263b687690c3e367243dc6210ede1da41a581ff1b3a323c24e86ac90eb0da41218007009633fc3a44183809642941af8cab1af6324c37c811d00e2009c668834909e20004580886b20aa221c2818167030633ba3a4d39b0c7a31f43b68769193a359c6a790e1023a33743a490d710e6)))) (q (q (ReplayFast.packedGroup 6 0x164440742e78b2a050c4fe87df0fba20ec42382e7091d321e3f387db24990a5614a916c990b18447f44c798ea21d2c30040df8b62037a4f2c28d13c931d61468fed13cb0b7c7e989e5056131ce14680b701fa46e2638c5c30f1931a62028c63a4ea071262fc3f70efd13962de859d0f1e2e3c80241478b26051c2724c5b82ca48c262ac6cf0d92180261ec37d1aad0ab615382ad07bd30c631c87170c0122ce53888b29857093c8764bf988b213048339118971f18f47f1866f20791ece2dc87b2867716c419d85d28957171c24186c909552d3601e8bad088e2cd630e8782963f00fc2934b0189ee44c2566c4f720412b0609181c924392af601b8440956f04b4888433380022adc67b8d0d066632c255bd05f06620cd465c46e380020f6c1e482b1015e1b8a555c24504b630f2552c5ed0eb127f60a181b293ef1b0c94049f587a60f141a940c1816a03024f3caa7074a2ad20afc18302bd279630d8b0293af004486049cd97ee1e845d549c59f763f224d1c0f308363fb233bc41b0ced241620c90049123030c158488f87da492a446c88d1e660994700488d84b2096c70e484f8826316237acaab04b209741228f4a8dc70f6c42746dd8dc61bd436e8fa48dc73e7c3718faa91134d2c001488784b6091412e8e0c90ff0f241ed8001056121d6791824f1bf1219e61c81dc8abb13340a1855d104521760b2880a90ab04840e8484f80020aca417c00107b60f24159482b83223aaa3a4c58d0e91202e1f3939090130c7c9384807a496050c19747e58ba620ec43347cf8a7a1c9c7e447cd87f63f8a3e5c1651dfd1e4633080828f0f05149c747498ba6213c0b947278fca174a38fc40f26fd1be60a0819c8dd71a6c88746e187f61a743be46b187f63a82327c3c120c513969588f7d09c918ae7e4816524e9189e0628d1e8c471a7467c460b8b5203140de460587fa06f2301c273226917be2ce90f68bcf16549bf457f8b3a3d0a2bac5b90a5515b630590528a63167426fc5b90bb10d8e3168362898b18c49c943d18b86160a1b3c3f502a90d8e02c82c70d610c5e1f981ff230a3f42189c31f07e641d2172c0a70ca10aae3ee884709c5099e337867305c9077e2f685f50d55060e0a2814113ed057e552814313e90386306829d100e1e42043c60904ba21fa003cfe3221e16740f040018af615d43b6876f000e060c6528621273600040438d6b01c234e40af84dd112627946b7826703be41fc3208d4f1aea46846bd85290dc20d8a0efcd1904ce353c9cc9153111e35ec31e8d7482bf00040708d39010e35ac9cd857507a20f5c2bd815f1ade18e431d85290722063c0ca8ce1032e33044158c4c82bf00040708d39010e35ac003815f21920654660415f8002038469c939b0c46060c6bc815f04ce431a0afc00103064e6c00389ad065a021c6b58d790c0e057c6ba886d211a1c9c3868d7b0c82353c2f38d1881c3021c0008d6b000e26b4196939b0c4232940c1856d0af60d2c1b28d790a02330444984df13ca35bc303815f234203820afc63f0c7a353c9cc83131af503865ff8abf0dc209446ba863f1a3102ee37487c6810f021c00080bb1add021e0438007135a0f241eb84712252131205dc00101c235e430380ba81c318843b6876906cd02ee322808700024e6c3118007135a18840c183c907ae1c741ab84f71a9e41746269223009a43ba043c001000e26b41a58d79010e4e6c05d86411af6181c386876f0eda188483f8d750c76188c1968ca503061dac36e87870c9221b4846872709ba224c82e91a1189a09a45664087a73602ec31d8086817700049cd8007194a02ec6b7863708e2402c81886688177000400389ad069635e468c81830c0e0944327886b21b2353a043cd6f0003001c021857f0aea03840008473010d00069cd871f000e15d42bd8001017614a456140bba68e077c0af80bb273500060ef815f2736000405d85ef0a6102ee31f860280030c5c1558007017618840c1876d03da2ae42f7842f0a62000467e8886862f001c0af81df0176329414c81830ed21dac405888d0df2046c5688317159d077e15580e10c42001c2b6857b2076077a2f7c6af268d00066ae850500010aae310876f0eda202415545319ac2369c2828d8485574d1c449862101c241740af80bb000e32941558d831a3a1a7c37c825115910aae2ba862101c241742bd939b0c7a14a4449815f0176001c65283d10ed60f5c15585ef0a620d941c886f90c062b245618aad15a21a7c3a28000855715d431080e120ba15ec9cd863d0a52057c003876d03da33f415545ef8aea1884070905d0af614a4449815f0176001c652876d0ed2137c39b85ee8c0709441338d108a6332f46658cd10a6232ca2f7cd651b3a36a469585318d3e1be4282825115810c4e38690df211e1c9a155c6f9157a2fe412885ef1a29057e07080bb2736001c3108ca50aea15b42bd815f08ea11cc6c58d591afe31b4642811b055640ec1b28d930a02331c44984df0d3e0c4c298863d10aa365c29485050246275a298cd2107b60f441708d8f0dce0b1c59a43138ede1db440442ab81c2057c23a84731afe35649cd862103061dbc3b68d3f0556202469042ab849a454c8d18d970c7a363a0afc0e1000e010c2bf8575010f315404340e181761884003815f05560d9429880e12736188c0c180071aba) (ReplayFast.packedGroup 6 0x1cf200cc1db0031246e499891b12c9343e4bc844699df33bc4994903920624ca4efc59913bd34360eb801899ff1b0c8794cf387e60952678c4cf0a8e14b2676c41b1121339e1018cf899c7166487b4ce18b4e1e0a66ecfa723921e3266cc7070cde1c22665c287006a0a0a663c325238532e6268900e995b2284445852a994740a487b4c758b7e077261ac3fd269130c6308860f0ef52bee1a58afa82ff0044006817e985700d479a437386fa0dcc09b4b99935a0ad25c4cacf156a1e945644b1f882a0a3416f82330ed20fec58f907303564ae258fc3fb0ed210541469377204e31d255bcebd030a3862156c001055927f62c989fc947b000458f49c587964aea488c0ad122125f60008ce28a4f000429349798b32339a4bac04b185507ce0f98c308f67151c3d9496f80722ada43dc45910f525762d3937891df0f344774959800233ca1a2c001186906ee1a281bb02ad24e61f692c4925f17e4924491d87f24c0248bc41d23d9244e6be8a3c922318fc9a948ff99fa48ca44ac60f112909ae000826a91f70fec7d148f3883248f2477c3db17110a562e19035052a31e246ac5c318f21e3a464c3270e3522ee267854926b922de86482b48897112c36a82951a2d22ce14692ec8c470fec31148a9818e4492453c8a905f20bec45b48918ed24b9a43ac41d07bd1ce61fc8890848b21d4122825b1c0d0ce61ce831b0671188e34e934081a70fec31140d1914e23541fd80d3021207c40f687390d3a0ae488780d0914f23541fd8cb10212034c0f147398e720424459473992ea24e43ce892e81a7034c7d488d481a724cc0698cc70e72107439b473992660c4417c89108d670d341d840d39266034c7d4873907820424359473981a63ea4084876911f63f5408481dd083623fa069c10900250076275907a8027004c00e8739114e3364069473983e207b445383fb05611cde4be879f12dd092e704824b1c511c7e1f385950369054e4778c5912b1007e1f9835280331c7c00c8153003e22ec481401f8be6004c00f85ff03da05547e1415380321c7c0a9891701b6240a0a9c5f30026007c2ff873902a63ef466e88c880331c7c48180db07621c7c48180db0026007c39b8ccf02aa271400c83b48e6f17cc2ff8ccf0e6d1c7e46e890312f21c7c61c8cee8e3f33bc65e859703e207b44ae88f312263f2438f87e7123a1f6c5cc809f05da3f3c48548c991923b124e2c1f303da44b24a8c4cd028d25064e287d8924b0eb465146b38d66494a481ccb912f922ee2cc85471e85001e45d801903b6259400c8007195a17cc2ff873912060ec4663841919e224ca003c0071265246633091c0800f22ec00c81db000e25021a3c5b1208d001e48581ef03da22ec4818cad068e00641a685ab037a0494142812103aa182c2fe85f3221e1aac0038918803322ec65689030026006400f801d19da24cc48588dd19960eb41a683470e6a24944a88143060e0bb44b7891321e2338406c894911e605e405581631ca1332e499839b076233fc46e891d028224cc0f888f303c21014686895d060e0bb49bf862b12de244c2ca8535129202140908cca99db24cc48589790f4e33b44b24cb1835232c2686c5f30bfe333c39e48bb91aa22ea656ccad1266235448588bb19ff338448c4cf78b4e4b3a656c93311aa240c48588bb195a33b44bc859d03de07c40f6877b0efe0f041fb83b1060e0bb44b78913010a0b8409186fd0509333e2a38cce99db33b43cd897d197a2462656c96503c2328465647d3a59a1f4a670c1ef03e2106c67049758f521e844ba4cf18f4225f2677c97919db1e944b74cc187ea4e0a658c76b083e3f524a0ccad12c9246e3d4896e91ab250449948c99192235448d4941860a242a490ccb112c9242620e86b383de07c435949039266240c7ca890900fe2502484cf9525a6004c00c808311761984484490392163e54009801908aa020c09181ef03e2240c499892103960b7c48c49219f2a004c00c84550106048c0f8801f02f2021448cc2ed1225240e7ca8013003211540418123024a246448189328c0b16ac302400783de07c417182df0dfa0f04003490383de0e540f881ed124a0e8417689031226058c16f841b11e524667ca8013003211540418123024a17e496985f30cc607bc0f98919071e33043aa83c1082e24cc4be879b12f2001c37e84a8923317e42ff875b135624cc0f688f3124a0e840b189039dc20a7472e48a7920624244538307116d240e455892f0612240a48bc919122e0e944904ceb89d6126a673c54d21ed33764bc8cdd123933961288dfe99c303cc16f4cdd8e42254266cc6a507f64d0246ac14111a9242618283111211335e3a28fae99a31d141b64ccf8b32137a464c143028a2322666c543100d0346009801d01a230a49504ccb8b3a450c34d901e92330e7c1d08918998f069c3b483fd1fa933062fc81ef0bfe07cc1c7839508321d6265ec5bd23a132e63cd897899670f041c74cb1926632b63d3897886db0c6c1b64679873a4c0a2b9c68b195a40142b385731fc60f1433c4cad87820f347f1856b0cf132ae68b902a99531d446384ca7873a3f82651c227204532769af935b1b9e045c7274c99993237ac77981911d51326664c8ddb03163aea64cc187030a385a64bc14d139d324e00a800d01a5323e2e090b699171a9468745918eca)) (q (ReplayFast.packedGroup 6 0x4e0a247c5bd0d86262c2ec42e5835e338c172446b8a7e257a172c56511a2121c2c2842d0856075c0ec88b11a56163c6c382e5096a11ac41a8839108a123c27084e301521c740a288c71226232a468c565035e161446881d703b2150c4a38c750b3a1e6c4a248d18aca22c62c2893d03ae076446b82e5116115964ab8767080e23c446888eb0b6e159447488b08acb0694216842b03b6235c2ca88230aca1f640c4871e91d3161449e81af05ca004c46b48d192aa161447485b712c2150c46848e98a8623a24b0c3e70346163c3b3842d0856208c3ec924a92b71b1c63248f192ae35fc478879b12f5255e4ab895511c635ec2c28543128d25562cf8915835e43da478c58511730ff46408ca0835f14d44aa8915035e258445c8d6711f122e60d789551abe24544aa81af12c216144a3853505ca23046b381d911f106be48a853512be359c0d78c3911e906be25d8535122a256c2c2893f035e236c17288b903b2359c47842e5896a0b92235c42900da11aa0d7c1af122a14d44af8d671aa924564aa897f1b2616e48e88d8f117a0be448a4d979942443c30b868b18f21f826c9c4bb12e1363e2a389531b1e076c46f4d8f8a6a35ea6bfcd7f11bd362e6c588da9af310fc6be861d0ef534ae6bc88a492ab25546954d8b9af6253a6c3cd7b11a134ae2c288f51286076445e84b505ca34aa4aac7670a6a16dc3cd895512a6151c6b3895e92ab069429a84bb085a10ac2c788230fb2210c270871d12e225ec7d48ca1121a325446f44bb8f3e1e944bd897f09760ff46c282fb122912ee25d88df12aa14d46b3895f0a8e35fa6b3c5b51a8a41047e444bb897623d40eb81d90622229225dc8f50976076445e49558f4a1e7c4aa897e8ca302ac3288c9492ab16142de857f128a17642cc89550a86359a6c2c41d09c9359e4708d7b12a9357e0eb88e28b0b359c6af85851b0a17bc47b4d858b7e359c6c18d5f12f5360e2ce85d8897712ec1724c7598ea17626b3c9350a6a15346b38d7f92a635ee2168d749af310b44588d758b26050c155924c9acf16146aa4d5f8b0a23d449a8d5f0f4a25c46b0cc3912fd357e3cd89349aab23d4695c1d711bd32b6695884d0a251e2e41d84928b233df492542e588562a242ca82e48b0b16142ce8d5e8b0b16144bd897912be254c2da81a5085a10ac29c85911ac116166aa897b0eca16e42ec85690b0a4d740ae878b082616dc2b2478b9aaa1e2c6678d6712ad1e2e2dc85d9114215a485e856b244232b4364878b0246235430984789acf35542dc85d9114203742b4935d02ba167c4bd88df19121f647dd81c1081e24547f5897e8acb0694216842b0aca1fb40e24d61909a3512656d0f71fd6036c2b48cac9abf355487b4d57885a10a40b4851310a61fb46834d558a9614d42168d55108a257c2da8d4510a61fb47e48d571abe35844bf8d67119e164c6b5c14309c5359e2da8d4510a61fb41fe84e51acb0ffc62c4d618b6a351442987ed109d357e2a5854d12be14d42da8d4510a61fb47e4892a9aaf152c2a68d5512be14d42da8d4510a61fb47e4892b034a10b42158591126d35562a58d550b6a257a6aac84d0a6a35144af4d4b883213926a2c42d0852059428944e980d60e9c0d044e789ce156c2744d4383724bf40ac4d2fa4fa34bc69dc7a70f423092697d27d1a5e2f42152c2a504d503e607c81d29a5f1e645e94859851a0f0c19282b310b23f4a1b6c9b5242e0db2695c42b085a203a694c39f07422d723c1c59d0f0534963619244992f093c12d8f2a872f05fc1cb45098a1214147784b63992e2d8a5f4cd2517c21e8c5f44d258f3a1e5c5ef4d21883a3f6a68ec0c721512d862dd915a943b3bc477e85051de9281e5038141028a2872503ca0702862d823fac3350fea07ea615c26f1855346e30b867103e1345e12e81fa963f182412e864a800f001c58f48d5800e235214ac0070529112e003844a9957001c6554c55800e315263cc00718f12e3e0038b8e89cb001c27240c1800e0302004c007001123fe00388fe9a1b001c9944cfd800e357a677c007262933a600390029963001c9864c61800e40fa4a4c00725151b3600386cc9267001c68d4921800e48ea48dc00721cd242e0038cfc9213001c91248f3800e23ca190c0070641240e0038fb481f3001c07c48fd800e345a46ec00721d522ae00390d0914f001c6744701800e1c02111c007044505b6003816c9053001c8f54737800e47e2311c00723d118060038ff08bff001c83945fd800e42ca2fcc00721d117ce003904484b3001c81e41f1800e1802010c007004107be156821280ab015488441eda2761dfa00cc04315f5001e49982590032001c12185f90be607bc0f881ed0cca1bd41db83b50e6e0fdc12a8c612411096600c86231216001c17f893282a720a4127825b1d1d034612682591bed004e2cf90f6800f23f400380190ed2034431183fb12364d0433d81f91faa17f420e801303b6229c455401391fa001c00c83fb0c4617f465881ed03e20ac404f93410cf630a44a481ef002604940908153050917f639b893282a717e42f986630ed207e47ea83ff123616f42bf854b094e11ec49988dd0b2a4d0c3ec87df1f7620ec0a986fb09210066490890319de24cc48485fd0bf217cc2ff8d0d00324b7c68cc6c30951345633092049a23036c1da496587ee) (q (ReplayFast.packedGroup 6 0x1cb4414891f9216237e32a870691972efc3db88df11963ea44ee83051619246e31c870691bf237c60648e7971e0ba246fcbbf11ce1e7c46f49158f3e3052473c8e713b9244e82792e29197232c605490f890617ca475c47d209e246a465c8eb03ca1edc4ee8bbf0f42237c2d586b111952436064802091f33fac59348f7828a067247ac715026a136a478c6a30d2607c2476d28503c523ae4ee8a7111d622b645687a90f423042475c1e303ca4a143db48e9882a466a473c8e7164e0c4459d48e785f20bf45de48e58b061c6426d40cb8ed6172c65c80ca91c7107483147b78f6e304a470c08b04a5237e7f58c1491b70e945b748d38eda409a3dbc7b7177e3fac46b47b791a62efa052c0a50f6d2366052903691af1e6c60a48d3967a0be44ee48d18f4a1e6c60848cf8f4a3032465c8cb161923367e58cae91970bbc59e48c38282050c5b548c18d8e2d82173c0a7096a150c17348bf8816058c45ec143270122d620b917f1292493c2429236915b2f0c3ce8bbc914b44840b9488582c60cea43cc163171921664558858857f1f9c3f4880d10320afa432c3fb09c921368e390469087106c7f748258dc21a7491c872d121623fc32a86fe90470a3464547ed971e14a23f2c5c307820f1c80291f511a91f4e2e184cf0b461da43bd8fe30e620f041e388d523e64012328c3fb185210fc6be861d0ef9123e30e843e88971d040df442d8cb61c22052c935014a123c22587a120c625fa215c5a30be61dea052c48f08961b641e089350f4e1e844bd897f085a107c20c894b11ea249c2d880a50ba2355c2b9895e814b123c3d0897f0f4e25ec052858d08563494328890c8ae71b0c3f08ca90ae6262c12c478b81561c963c587de8d0b20a43824649a35a418a308c4d51e8917ae3b5900513060f0412c85830bd319c47f143e18d6e15ca065c43b087a31541f08ff8814b029406589668bcb11f491045e1839212a22c5c5a9034e11f42e08c8f0866160c07580f109ae00822c2c5c5034e11f464785830866135c481451187f2030c0de448d8b8a05b40e940cb8196237a1dec6390a221992065c3bd091a162a05cc0b901960082288c6110c1e30d2246c3bd091a161429e897b12fe14444af458b8a82254a1dec3bd091e16163d0893482a3054494e80af1a3d153e0ae85328a271d5c2f943bd877a123a25dc6050b5649e461a43bd91be12ec1de897b12fe24d43d48d9712e11446225910f19421a2c2f984df8d7a32a20a8c5ab099e1cd40a885490a010ef61de895e8977123c246c7a71269039e07680e70041112e49a87a912e110a630581e2877b237c247842907790f861f0900e885b43c44b843bd891e0ef40b280a503c6042447387a7085a23da1dec48d091e237c05283bd0212078c214c9350f4e1ea43d08429250a25fa214c973187226021dec3bd11be10a4216c5110f4223d40ea9285118110a621487a70a2110a647b81d5117d0f862698902877b10a421685ad0a26214c3f681a51ace071468383bd07c216242c588cf12560714207929f12fe24dc491890f12520ff44ae844a891f02944b3448d814a12ec26f848d11b223b42478969014a1e6c496448f89ba123c270c3fd0b562d34302804110d2111c30c8c348343068490384e2891f02940ea88b50dd629c2246c4df091a123c26e8503085216146a8448f8b0e16cc3b384dd0a0617ac21685e50bc217a4214848f07c2210c27184e1028a06143cc879d0e4a2214846887910da1a142a784550c921f4c71384711c511f4e23984751f15153e05284290a9e3e3471380371f95161605285508a231f4c473448d8b0e137c2d9842b0b0a14443f2848c8a2312e426f85b3097610b4214882310961444289874502ba209442681d50f42239a426c7a11159209646188a5119a172407a90849047161c216884309c21c743d08799119e328449b458589be19ec3d08799119e443c49b44df8976137c47180a511b2161c2d684bb118610b42148c4f0e82144442687bb108a219427185d3028a232c41188e107ee4a0c46984b70b09208e05288d90f46161661c88da89bf029426f897b0b0a25ac3d3893a8b0b161405288ed0f4e239a2c2c5850f461e9c61c89308fa707544564585814a30e44b187a51259086e10d836e89bf10b426f85ad0b0e161447c87d309c21c7465047d3908a218c2e987d3129a1bac4bb87a912751f4e25c81d5118116162c385ad085a10a4650910f250a1c7430b84e11086212c289816711e6239226fc0a512d64a1447644bb814a10b421581a51ace16d40b28d4510a61eec3f681c5077a20942c3892c891f10b421587670b66208a052c0a5126911ae23f81f087c310b42148cac835f16e467840a5835e14d40528585128607640ed88f507c2333c6bf41af814a06bc4a5859b0b0a250c0ec88f509be0f864af846b1acd02960d7894b091e12ec29a8585128622f4468897b0d363ea4878910f121a0f841fb88df014a247c1d2814100da1f4c0d048d191a2123c3cd8d6091a3123c25d858511a2151c463897b16c21b0c3cd897e91a312ec29a895f1ace23d2463c59b0d364b1c3bd88b1807a3f1225dc1af194616fc8a1894a891f22f4188897085cb16ec08290b6835f06bc172848f0b3e3d0a247c48f0b322452247c4bb091e161449f894f0a86362a247c2e5035e123a2b2d039062a) (ReplayFast.packedGroup 6 0xcec2a28be5110b1b0c3f08fb118f2196c8e047e58f521e843f28a810f521e844e68c21110a28ee2d1893f8d622e02442c5890f4216c42018c07127e0cec2e9815d10c2218c7dd87db038e493406e8a370b560ff47a547e59476100c44284cf0b461f4c42b8ca907c21a543f28d450bee33ba654c5b101b6170c5f98b9316e616240b1884d06761d0429a8528910b173451d80db0806367435a8b93110a2ffa51dc5cd0d6a29e23f6c7ed14760db42e68a631a5e2f3c20780db1a56069c5bf81630676151498e8b9f0b4a1b0c3f08e0d19521d2c21a81f08fdb0db469b8f3d17a6103c4e68d0d0b8245742d583fd1942443c3458f7d0a6a151498e8b9f099e17cc3f688de9efb0ff42d585890b620cec2e9815d10c23eec59080dd1e9717042548e67171e14ca7a1cc9515e93cf65d58d37081e16247a181a70b56328488786171e7a162406d840f0b622dfc5ae8163109a368419d87410a6a45aa79ec0db02a24c7479e4f4381b616c47a1931d16fe286442b9047114a2d727a1c58901b6103c79ec33b02c62dfa69bc36d14c534ae1b6915c912f173435ac6c307c231c49838ca9078232c40f0436d8b9a0db46978c39179d144e07a8d1886db144c1b686b50f422d2235ac51306da173435a87a101ea225c5c0c2ed162d225e3d087a9112e30821b6c51318720db459bc7a916850db679e80f51356057463781d51872144c20187a919da313c5198b930e821634591836d24722dca289cb2d0a263cf42e686b59a562be2289c51301ea07546378b37139a162450c81a31e86215c4b083b11e6a34dc3ec8b8108222dfc57886b516b92e060d18b8115ea2d7c20486b585160fb435a4f43939a162498e8bd30b5e4cbc2e94b3781ea07546768c4f000a2eac2c48f43166e18646304b3798de0ec44b089ab189e148c98e8b371d293d0e1fb88a1171d144e67880f50a26343444bc8a10d61144e67880f50b8a225c47d44bb8b56133c3008e0d0a66144c25d4f3da50a207a79acc95136a2b6259bc74101ba26ac0ae8523166e15047b445df87d60c6c2ef4f3387ee1ccc3be4f2d82862d5a695ccf11a563cae5788f2385de2cb2770c5cd1a5d34ae69587a105f22d22755c7a90f423082476c5cd179e23b40f24ad39d562cac1848ad29d570bf41778aee99ab4d545974ad7862233541828ad69d4333a43024217842e00fc01d8604929700c44a54da18b82264c6d04209841200dc1424e9391b221b2193c28d064d0cae19592869d1f4c8c9ae4e51806a00cc4fa9212847308e42e0917306fa14ca727c037088d38363b792909923402c64882b286cb3ac406783649b9f1da488785ab1b9d382611d8fa72405381e34f92ca9b17487c25444538c5a114c86e89748a5f362c2974dcf83da23c26d4c65d03e1369e33786370dfa1b5a6d1c61706b518be23c862f0509054e08a8152966f28b45c38b6d166e10241b6432784660c9c90683de90b306546ed4327864e08d442c49938ed2168c4c943d18ed60f426cec5890b0e2fb26ccc3d3026e422a086ce93021a39b26cbc4790c2641626c9c4d509311e562e084790f2a453a335c5f10cd5363e74981111c2d362e26a875a919313544644cc7921a06e4593c16f198d23263a788c892ef0a1c593828084bf0a149ca8ffe849b25dc132824c848f000c1238e1704923d22123c25f048d361e31b92209aff018c02d82869af717b48c14c9383563fca16ec2dd05692646649899099cb01ac6724239a3763e9c11c91c922f51c9e2d8872701bd33964438ce51bed09361268e0a9acf06e464c4d619d9a38bc0c28f0886cb0ac46ab83649abf4c1443b81589aaf0adc30d82b09aab0084486809c9aa31e9c4f44d4587c231e40f886bd18e133c66a28cf10d3a443c40f4d458b9a34bc695ccf118722a7a694c545067522162a088848397072c8cf4cf199e2272c692c7a913c52f3e5e78c238f521e9c60f47998f321ea43d087a71845347e3678ca899e333c46868feb17ab2f2c17e8b2c979f2f2c3d18bd08f332f3c3cc879d17992f3e5e787a317a934365e9879d179525ae4b58ca1221e32a4349862299e32a7c3d387a10f5217340f28c1f250a3082676c005189e1d2c62a4ce3806e11e2656c5c323a1328e485915a85230a4489c4c8b8c7211e2640cc7918e12a7618882f906162a7263ac16d2385319635b8c7896d7169c6864b5192660a522f4c5e904b12d368a882b4964f185433149dd851a33b24decbab014e2862066c0cd25a22e624c2c0371d21254e4a989d8930306ac93b497f88fa12948008c54904320844c28141137925ee23c8613088d21d63b5828d10e925de70b824f1e9116162d4858492e71b0c4c549718d261b7c61a496b8b560fe449086cf186a23c45c7861092c325846948b7e926f24dc53742cf897e0b3a4b4c31112cf0be45a149619a5225824b1c17702de00824b0c3a516a1257e1d08b9492bb02b44a7495796ba2f443908bb692ab12fc25c8ba892a727a439089be929f0c7c1cc44fd89fa127a4a6c41126e103e620d80f8928f0a344a3494b8066181215cc2910571251e1fc91ca921b02dc48649458d461cf24a1c69d1fa524fe2a08c06927b0c94448493b851a0ac249bc721149524d653f87a314f124c64f5879913d124b64ea84b713c524ae00b800d02b124a635f8706924f266c60549238e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c8ae87b907ea1b0c254898b01d603c42ef47b982a2051c47b906d0b5a2d745bf87b914c523de52e8b590b6241b45bd87b9a1f2213235ac16702ca293230fc1670e8a3f322aec847034615722d7d1fd11ed051e0a381511dc2187c35a91e70d964c6c887867b194216ac0d385890b9a16bc0ea8af9097202a42e98863060220e4568849108f61724827882919aa08ac94b45af8d962efc98d910f0cf632842d581a70ed216242e685af03aa2be425c80a90ba6218443188151072124423d85c90b06413c3dc885709b6006c00b934f1d411ee65ae840d16fe34dc79146b597a60544770861f19421c741fe85ab0b1230f45df81650826213c4aa87e7173e21142448923144d1226887868b0d2a1224650461f97a645740a881471dc216243b385af177e14f48678a190b921f643ee87db034620543ea884710c6174c25884b9173e272c07a861f10ae15745db461f96ba05042068b7f082e074c0ae819d03360e6c5c08069156a198409392fb0e111226395891f0be5051e0a88bbf1dc21ac42d1899b0dc21c7434e910f0912286c5dd84cd0286051c35a8b5f096220945d144898b5a16243b38a19176e068c0a1861f0d6a475c24487b91091227e3f5889f25190dbe1d0836e92370ff42d586c30c923f8c3f0870f123620a24dcc93f1371367694a937c9aef0c245784d239aee26aa513cb5d14134bbc5db40c9801e00340648ea0931b059c0b2898c9187230c5048145144d257607a89aa841b1b841f08c4f000a18f4311420b83fe1dac1f98d09051e106418f81a92146083410588fd1292348c4ae89aa9ad713346b54d5581860eb40ff8fd113ea0a3c6748073045a41926a2c3d3078a0d5a4fcc9f90f2a280a0dec5a501860fe40de4d3795e20c049798ab49a57324c0ac48b5991a22d40e4810101f6240c3008f928a934cc45bf41bd991a06f40a585490c02422c886454981e201d4093436d86da2eaa0a8c1510a9234a67f58c689a4f1aec21548f7873e23da2a4c54923ee054268bc07f024d2c9e01f82848a93152454f46c18d824a3a365cb170f422bc22a4c1510b9a457459385c3083a32b4917878f124a1b2c368854891bf1b0446f4b27964e31a211bc23705c53436146873899a30e8452b4cb9844e3d040424cb18b56443c0ef87ec864f00041934ca98186225a63dcc95162131a62e68d0d22ce1ea46104c3d95021e845314b099e86286a57acc9515ea49345844ba981ee49ca4f3c9e717030e9c85c47878b621e1a003c0070242225a593c15115ef03dc82d4ad7992a12c49c24ad392161c1251dc079050925ae1f688068f0f15043c34955896234a24a6c0a9014e28024a1c0971f6234c2491cfe312461dfa1c4c63f2085071e0ba8b271211038e31a80e282a305441c481c70c5d114e026845286cb0fe41b2492da1163552167c2cf125907be30d81ee82a3121c0a8493f95a6042456b40cb8352032a497c6091a2d173e3b68cb8881b10342e74925979e349a1c1c3831ff9225e1fd8942823f016c08f4885851a02123e7c27318791e5620a89248d6b14f46fe45d1864224ba2e7c16719a1153e2da87ce8a930ff465844bb8ed206a497a84850b8205d463781010975100e0618604838f05442e68403038e2732201c15107120db63d48bf282a30db425b84b1071217343d087a702a22f9c5f28be3038f30e435a41518f2a0e241b685d10b9e12dc25c85c10b9a15240a888851a5d05461b68389097212dc2e785d10f2a152420187a10b9a1ad45408b491476170460381c7146e0ff40a88ca1221e2de436f91e510520e940a28cb10e22153c63441c7a49a1f647dd81c701ba225a2a4c7a10b822f3c6928a791842036c5c983a102c631ec63487e70fb624fc26785490b46318485e86190ea21d2c62a85ea927f04e45ff924d028a28cc5b98ca1221e18144b5872d03be346c09093728f2b0e241b684b7097217343ca84210f421e5461c8af7169203d444bc8a1127d1e563d08d250f2a3082201c403080a291a04dc09b052d1e566768c4f083e170407a84a713561214291816d19c601ec32f87948fcb0f841fb87ed0c4615a43be8695105231e47a2462f8f4e2fd21c4cbab06da0e242588b9e87130e242e68d2f0b820e244428bce8bbf33a409081bc8a8b2f3c2e68421987234ba208c14127010e262a289cd06da12c45cf836d0ba225342a285df0fca2554887868b0b561ac465081a70d2a05446d08485052e15e42e091dd165a298c20888970fa20e2445d85490be642f435f87571916441c25443898b561ac45788b5d165a443c34a8ca107fa069c3b48bb70e7a051438781ed0a6610841c4815d05d6066c55a80690cc218ba4aac54517a505460a884e0929b177c8ae48978b823eec44c81c7038a03740ae84a91cce1abc90885328bbf15144e6836d0a8a12e457b80f518de07542a287e50b8a06a445084a91cce1ac48fa86bf0fda2f4c3b3894d165a2dfc50c8b5d15e2433c0d185de8fdb0fdc311877e8fcb34342a2c7e5112e0db42a28bca8fcb30e41b6841f0b8625546278545175227242588b9d01ea45fc67688a1094e148c618848519c612322a2c4b717550db62a287e50f4e2d1c3f287a10a8a2d243f287a90a8a0db42e686b516851f96596854586da17343f687e51a5e1f943d38a7f01b6170c20187a7179e2fd45ca858902c6) (ReplayFast.packedGroup 6 0xbfc49e8767066e2fc4563869b0d822baa49ec81118ee3072408c2ed168120361d28157145232dc5c88401063628c449c8bfc8d0b0ce40f0455787d220448d7880c86732c3c19c8af5178d0ce65b8890f0fca0ec40ea85570672328488787310e561a2c0f8865725ed0ce63428ca10e3a30745e38a7717fa2e440a291a5255a0ce2342c3fd0d09155e2ab8b5b05da2c6a2abc90f0fca0ec42ab8ca1221e1cc4395868b03e2195c49e92c3233a1c1a2abc90f042e1f947db83b11942443c8f2926b0cc21bf48db85571e5e3ddc14e8e6f0372048475e8e95028a0b3459947e5978e2c3c3f28af489570f841a084aa95eb0bfc563481388263eec44c8b21253e03740ae91db226e204a575cd270e091f963f28ba9121d18460608610953703d48bf47e58fca2f1a52ec88f192a2faa2c5c58b0c15294600b800d264d1f462d5895c8ab71f442ad92f0949b0fdc5c78fe31606408a308c49f087a12040104295852a1a443508b5118f21cb430842958b4e4d5c6858b6b0e661b4414a49218b86169c3b4847d149a260407880c1231a40043488921190129362e190b6944f32ec1e8495d8efe3f8c30b88f28b17170406281a708fa162c27e433783460f940a0833692ab14e49c8448d890a123249ec3b1042e0a2247ecb8f0f1d204e20a8cb8842f0ff42d59161042d1f965a082ed161d1d4e5c88ca717f91a1665091e507c227ec8e8856704b1137e98986c70d0912ae1f0842b0be61a5447e88288913137c3f2418187c212ac0c0875309110cde2ca80ab26da1f7440987bd073a0c6c95f83368013010400449218d92248462a8c790c21248e18682fb153521f6241887c921f4c4492e48fd91fa464a47cc0af09ea1dea1aac3ad06a923de1fb84e4915b1664280489f913e341a442c6990e111ed647e87b490c71cb441448619afa40cc38448398636335a171c3f70efe3f8c399872d114e20a4383863b05c520962ce87ec8feb1d1433c479d863e0d6a277c769121e13ba37cc33f255118be146822905b24b5c2ff45df87f61a8c67343d3851a105449e42dd85ba0f4c6d145d3834e0fe443a4589910a251c19045638a9e051c48d8515815214522a7c0a906da457461c81468a2b18bc5d54297989e0a5c3af44b9915a26d225bc60d0fe912c60b3816514a112ae1f087ed068317b41a044898e9a23f44148f32880705040a18b6686831af465542eba242223a167c0a902a22e9a0dec3410fb1051e4e680a98b9a051c0548eab037a0b3c9428924859f06f40a8814701523aac3d48c0d0a7a1ea42c485cd124a29e48878ca10a9e185c1678d2911e62d0c5c983a10c560bb409c8403162106f60a380a91d561ea42c4915d037a1224175449182ce3f32244c53d0b5a313c3a087a90b9a2494519885717fe133492687d90fb6212c43185150ba605744ae82ce85d714f42d68a3316e605cc3a487dd059e1f5407a91fb05d106f60a8814701521ea460640a9837a02a448d82eb015306f4255910f0cf616ac3588489028e1e840a885cd182a1b2c29e80a9092212e425844918b5a1e842c485d310c620e41768491169211ec2e486c7020a12ba054c0a90963075457c44ab891206f40a387a10b1205442e68a37182a16b429e84ab09622f9c25b86cb015632543ee87d50ac62de442b8c070aa2050c19d8cc318fe00e49b7456385d20bb40ae899f169112de35886e1104a168c38e8b7912a2301a255c5d30e92218c5bc87db10ae49346034489837a12dc650871d07fa16ac0a387a10b12054460a8a8109563f2425887e717ce21142448c0725de248c5bc44b782a206f40a384b709621e842c48a37182a2a045f384051f924dfc3f38b790fb6215c4128af4896f05440a387a10b1212ae60a854f150106f625b8c3902a2051c3d384b70956158c0de87a7162a3fac1768b46837b1e9c6098a7f097212c420287a717ca35443f081bd0e82316c60245638b12304c2a78a7e896f34ec0a344ab828e34ec175cc3922b90ba61d286f8828f051c17482eb12aa4a1463442eb828e05444aa856305d61e7425b84ab143212dc2c488f90b5a14f42e988630fb6211479a8c951ad6215c57444ab8b12177c8f3938516110bae2b1895505d2051c2c48151142e2ef457785ad0a7a32543ec87db1096218c2e984b9139203d46348005189e3fac25589ab0e824264595815d1f9a2ed463082410d560bac6c0861b215e2aca2b1c95505d2051c0a88a27096e28642c48c6911f6168c5d88bbf0b5a174c43188451ad62eda2aec79306b50d064258fcc86771f642ae87dc85d3298c0a388f722ba25548878ca10c2e19ec1fe85ab034e1dac2c481510b62293435586730ce219bc52e84b7177e14f40b285d30676218443183ff081e3eec42588391fbe0f7c0e1874101ba14542b18491013e18141a0838505d22cb252ec76b177a14f40b285c721261e342c183ff0e82132c6354a4d91ee45744aa858902a2289c25b910f0d26328430b83fd034e4c6c5df816506760ffc207840b165a2dfc1468cab0da2373a513c147179525560a38bce91f32bac17888f8923f215c58348f7828e31a2456c14105a9177e29e88ac841b001435e86b7189e1a74370820d08561c3c915873c828f051c61c85de8f7307fc8ff4297800a1adc63b8c4f083e06a43b5870f0e2e1b841ef82971a62348a2efc5cd03c6)) (q (ReplayFast.packedGroup 6 0x4e463182a9179a2e4c5da8aef0eca0fbc62d828b06c20efa154d3330f46107c5dc425598d203d42e681e107ee12fc24480f5034e16ac2e78ca1221e1ccc39683510832095415486730c0a32ac1a68a4c86a3140c42b8ca1153e0fdc0be840f06a202a6054836c86a3182c062813906a2140c2e68551133616b40b28c631cc23b9c213829d15e1173e53c87a914c5172e34b8708897f12fc05485cb097e2fba2e5c4bf02a1162e36187e11a3e1c143a588aa897f162c25f85cb0f4e45bc60945cb977e162e25f916f0b9a34bc2e1926c812302440104587a2de155a2aec3cd07823a1c678455794c61e9c53f45458b9a15122a0c5b10a820e840b18c6302723ac41768b128a83150460045458922078225fc48901ea12fc606851f8f522efa25fc4bf02a21734492892118d112fe25f8cf11622147c1778d248a3f33c458882ef139112fe2e6892510ae31a43d48a63097e24840a844bf976e161c4e584bf263a1c9a26fc0eb094d12262448b1c8923189c0f1448989122cdc59644898ac645bc235cb2d0f4e2d1a07ac31901ea2d7222ecc29028d0cae1418ccb26150c66195845d03aa17342a78c39063224920dec1bd249511761958c3911d9107e26684e286731d144e0432b86563b82170c38f22b503d619c80f50f4e0b840548b6881eb107c19c80f50f522dcc166cc4f0b4e33dc494869b0e1e1cf4618870881eb107c19c82cd0f521e9c5ba85cb01ea49fa20fc3390f422de21c7c5cf0876242a19cc38f0671106e17d82f315910e3e1c783f725060b821f4c7a514650e3e61c8c22867f0bb417d8b12867334ec195cc6907ee43c417043238f4e2dda18cc3f725050b862a79285028d0b362a2881f250a0b06634828f8dd6051a118c7a7146908360d28163057e070416282c1102d074e4d688a8830316dc3b3840f05160fa464a87d91f76226428f929f16420c640ae83930e820b343c4417198ee34ba0b5c8ef05c1055618d8767234a155c3f341498832418c49240f98b52162a079d025087611aa076c0071a5d039e03184a881930f0c83740b39c623ca422e8e2480f70104221407580f601d40104067825a4202003c18107f61da400380c90352019c146867701e6106c4ee8d8913ca0b7c07f80bf0bfe18fc114806511e203e437c856726ad019e0a481810192075400383fb0ed2460442b816b0d3a083437086b1067e15a42b3832301da0ed4704815502e2074c1e682b7016605b409b85ff01ce049403341d3835222440e9828f02d905c60b88b9083a704dc07381d282ab43243c982b3056a0f3411840ed86463424147815501d90c8e05f8d2c81db0a3c20b85670ad225246cc80ed03a5055620b90c9056a02fc4a4815482d705240b541718eba4a642a882e31ef1055618f834d02aa45940b8838e8293060400381ff019206a41fd923902921a74370915f2256319c39690a3065607c20a4c0070302032492e8857247207fc0ea83fb0292107c47d8005153623cc676877918aa05fc191855c8657195c09293950e0d08c609081d28193060400380c9051a078406185ab19423f4448e40c983c203240c085ab0d6205aa0a4d23903fe0fec7f1877d1866319c2b3856f0e5a428c802878f01a718f40f840c98302001c06981e103fe030c30280c9221e32840a487390d261acc311908b00e608c48324171802e46520b5c17112462cfc1798ac481a7034c0b581e082e32ca45e282f7156105ae003818124ba1a7406186051aaa22dc65040d38672078201dc56f0aee23f44c14007830205ac0b88ca903c2225c069803b000e0a341fd81a90cee03cc20d89dd0d760b7c195862f0bbe41fa0b8c16b24ba42c40c0416b978e2dc40b5818102e2445c37086b10e3a168c3a98a3082e305c492a818103c223ec07a88a085c74054493417183aa29dc0c0816b02e249548878ca10d2617cc68f85c70d9e0b8c3c685b50e8221345c8433b8d461cc461a42e396720bec6044171a21e06040b581d5018618144958ffb12e216ac1d883a507f6495465091e504b206040ea82e314a6154450e817085c71a8c63c85c10a6615e426a8c55244105c65298551124e3bd20b5c2e30676060434e83fb14ee105c07a8a9b02e205ac2ff82b5056e049c01a908a86770b8c8bc911703010b8e1718bc6867306041fd87d085c7306417d8b40852f031c35285a723190606487833907ee43c40c08b0e833316cc30f4181978e0b8c19c890f07ca215c0c082971f6e2ff40ea8a3114ba0bfc0a187d90fba0bb4563884b0faa2d04079841b0676497c0ae9391033246dc0348661024e2eb4384433b972249a460585b309210a5e0c082e306720fdc487876903aa34245f88a31192a0a5c63780f31a62025c3458704852f0ce442b8bfd0b2a1d9c60585b30a720cea0c0c33905c6243c0c08c1d07ee001424486bd052d060619c890f03023072171cbc70672137c171893d1722215c342493d85da2d047f58c1c85c70bb42d58339121e2d0407b82e289bf07841768339121e32843968b4101ee137a494c69b07c243c421583c10d7a3f7c31c86fe9023168c3bd87050e621cac453480d878632ca3f2c5c113020302360d121253d1a165188a5d0fb23eec8d28a768b5f195c4944339961e2dc45e3868506721f94360890e881b10340b385390b5d1b061d8880d1722100440880f31462) (ReplayFast.packedGroup 6 0xc8e19c89ea859f00ec4f042b3807629c214dc07705090a562f99192851f11f48a341d387f2069c0e94151851a105446988a702a1074e63986c702a30a3420a88d31fb608d419388ab0565051e36a841d1b3d00ee0a8803b18d1037e31d8394807705442e681470076037c87181e281bf037c0a8845d02a23b8206fc15101be2d243d08b2c81bf05442e68d2f051e054436581d3052a16348f087d91f76037c0a385cd1a5e00ec8788cf70b4e0a6c1e387a114c61724160d0ab11d50a6e2e68d2f21e20f1c2d38cf7007642ac47585c915010a5650c87a1146d0a462408a2e83a705440a381d30076173437581e48463242c8d841d382a200ec49841738fba1f54274415182e617344928151250a00ec0f241739872054601d8a9e81f31d9c3b28c2481eb19742e540a98942160a01dc03b0b9a02a42ff8d2f01f21e8460a80f501f21e84054803b02a2305207cc0a90b9a17fc697803b177e168c07ac5a70ed24b1c23e84bf0fc902a601d85cd03a6249407a87a9181a02a40b980f916e505ce07a81d30f52173449280a918522c441f2803b181a036c5c984010b860cb418d839d046228cc0d1858d0762153c0b992af083a1ef414f829b0f1e0efc1488d408463074c07a87a90076303406d8b93073a0c6c2e68925015230a458883e503aa0ff465085cf0c161c742d892eb208d03e614a840881eb03e401d80f516b903e601d81d30462036c07c82c10b9e16c45bf8a19114a411a160c5cd03a6249405485a7065a00ec1188c4f0ea20a443e9877b0dbe17e2148c6a10d2231e207cc0a90b9a074c492803b04621dac07c40a983a602a2118c51f1779074e01d82310f4e074c148851501ea2dba148c3230a6e304a0e9c1d30a5e158a0e9c231065a1e9c01d8c13195a11ac1608685052215740e988a904062352160c2310f4e00ec0a88c12846300ec118853d0a2a0b02118c03b046214bc167423180762efc06d8b7f0aae08c40b987d91f760d1c27d45578b4600ec5df80db16fe1dac0d381d50aae1e1c42f8bb68b4700ec167453d86462efc29bccad081103e61fe80f885832d6407acfeb081100ee2e6803b0bfe3fac16085370f52286407a85ad0a7a2d7437d87488a6f14dc01d854f815230a4591453b87864da229bc03b179d0b3676f82511dd100ee01d86730a6e0b3434d86a519ed0b3629b8673059a153c16087a1146e168c4e686b30e561ac436585ad0d3a14ec35e8be68d671ac436587a10d651a762d186b10d961e8434e8be70d661cac35ec6bd10520bb446f8b488d7b1cc4395890b0b463f8c37f83c50caa3cec2f946b38efe0f041e291d305da2d2229bc54f05820b343d08a3716f219cc2818c070a6e1af22a7c673059a0b042d6853d14321b3c2a786b3085e2e7a367cb5d058228643398bb70a7a1af64a8871d19ee153a35dc2bf1e591ace2d186b10d961a744e6869b0ef61a96395873115a51a762c68ad68c47188c5e94673859a3b8215fc141028a28520b4cd0702d206941f1839d06360afa191c32316b9184639b8704859b0b341609170859b0b0427d85cd0a9e0b340f044fb9872155a160c6730b9a17fc16080f50ce6184465083fd0b56140c2e6928512ba173c054817d12c20ec429e81650c1613ec77a46738c221bac0a3891b0c21197e35e87068c232f3c2e68d2f0582158c0ea846b0cbe03d430886730f4e1a161768b148ce7155c2078c590fce21142178b5d12ae4ccc504465f83aa155c16085030b9a03d42aa913f02ca05240be896107623bd2160cfeb0b9a0b046974481890228da308ce0703a50876014821c8b431684308417182e22492317c5a311f108c61188a188c47140c2a4461f8b26490a166d16f05990b8e4cd82e2838f105c0e345ff98d24972214c5a1085114ae202852a897f03c464743418bea0d021e9c1ab07a503d619680f488130cb425f42bf88120afa2f5cd4302ad17a62e085328bbf15ac2f445878b8e25fa2b9c5eb0f1907b63b681ec896f00bc25b4545a676000a2a0c25d04b638c2297c6c3095914ae209840f165d145683183c10ae512b634d87048923395c19a8e7e8913405c56d44818e8a283a214c1ab09a6095218cc67b03f21262149c0f70daa1eba11bc4eb093103be8b5863f244103a627a8428807700ec19680f501d2158c05440e98b9a30a469788e3124900ee01d8563007645bc19680f50b9a238c697403b81d21454074832d01ea0fdc0a380ef063e107401d911f1962153a077c0e9028e054419680f50a9e32c487f8d9c81d31734492832d01ea0fdc3c085a70d221fb414980e9063203146348ea10da203bc11b431986324572149c5cd0632078a074c29301d2120405a809c843b012c1248d69043910a665284f706b1107e22d8f8a87df0c14548436da66e3cfa01ac0350e25020602f808086c3196432f81f086a314bc29540eb81e203ac21e8020855320ac6f642558ed6171c25640f584aa12fc24480f506a217340f082a90ac645bc29e85cd06c204e431587a70b9a34bc0a4895e86a30d442a2856286a30aa4207856322de2edc62d874106a10d861fa842886a317343f08d2e8553161c2b14255979e095461480a884ab12fc24480f504aa45743cc8935081e0fd42e685150922052415487a90f4e15045c942a98a2a17340f181650a7a103c62c87e7108a1fac0d285ad0c16))) (q (q (ReplayFast.packedGroup 6 0x36942a580050f0212a40e481330b8a12942bc85e9041e2d842f081d71f6200146d2854b08061d5c3a781f10c021c1c3078704880719ac20183f30d5a1c1425f440382ae0ec44b084030f01178610785c50a8e178479047ff96e6050446a45df914a2e7a1c2c43f1afa2cd2099c5e10266083c5b085c5153645fc0eb8005094a36942bc85e9070a18e42ef8ccf0a96140c3c085a505cf1ffc35283390f3627ac1738bf68fff27344f48bf505ce28d23c0cb9f0ca32f943cd8be6870b1c1c2e2820f1b4a152c667899f1286001432884be86ef1e7c4f541c7850a0a241bf8c2c82674d1c09941738cae36a2099c13303520f7c2e284a9094a00140e485790bd21c5c0b98377038d05ce0d483df041e1e0425481c90b8a12942bc85e90e2e00142a3854b0a6a075c0ec813302e634240e3c75b0c721c1c25f4173800a083c5b081730cd610fa0b9c1570e2e00142e28fb1041e2d84281835f038e1d5c1c281f1097e05cc4df87ff0fe62d4a3ffc1570ffe279c32e87068fff1cec2018f710fe6255a0b9c15711c224940b9806d080600dc70b417382ae281c75c8eb50ffe287c0b98be4880712d40368403006e375a492c73b02ae20844a98ec491c30e945cf85a5975616944e54781895207246d245a594320b9c5db41338b4a04ca300c4b5097a2fca2d4c24311c116961078b610b3a17142ec88571fc6152c6be458593960e844e04133841e16740d483df0b8a04cc252877f1fc607b468d44cf8efe3f8c0f689448267171410781330b3a47943bf41338a8e1ecc0998f2089770fe4974420f8b0a06a42d48993090a249425d83fd0ed2169470684cf0a2604243c085c5056632843588cef0d7e12a408081051286073c30083df0c0a4d3c10745a98a26108415945858a262824267892509c234ba267c925035216a426789f70b0a1dac3b48d2e899f11f4267899304aa34ba4fbc9250a2628a44fb82b2945322e469746d19dba1b42512d2b70e11288e34b8ca2924b4644289c2cf142a24942898d2e942b001c16747818f021e2600387a08f03249461c80ed0f411bfe3cc87810f120bcc37f4a0998720aca16ec3f3056a0b741584313875a0c4a4f2c6d9115127862c681db1431277658c93171491273e0ab83b71d7d27366098ccf180927263cf8ad0938f1e7c54149b78f4a2fd24d0cab50f4a2b3a131c3a91795095e7798e17031a3da2124c2571e9e092479b425784c6095c792499b8cea127a4cac46308b238ea4bfc90519b925c60018f5325fe382a231c0b3083e118c22b8e28883f119c232841e88d31dac25f40b381663ca4234845f1f0125763cf8a36929322945f1492392462ad23cec3f30f3924f61ad831f076924e63cf8a38926f13dc0334935876a33cc1db45098a123d9a498c3a907462dfa34ec69d201524a6258816314d5249e19a8b7292470ea41d08aac9243286401d8bbe881f2c942078a5a923b482c23c491b864e29ea30ec61d0f05243e8a892a3121d1a4e53c87a514fd0ae61fd869305710a5614a81f0921f3f2c2208fc519c123f66438fc891f30424477c9e31152278c476c1db1465237e7e487e7108a133429c858f09c523565b9814514550e761ce831b127122f626784d702b122de2ce8c5e9153001c49245498a92188c5e146e183b21b8239ec7a517c91b8600386e10f4a1cf2452c79f17cd22866be8b4c90bf14e442f4173828205cc7e348998b6e104c44bd22d0389217e1d281450c5521364268ead1dee06446f8484d909a3b040c28e1c909b062c0c38de0855321341548197032a3742426cde71dea064c752484b82ca059c52a482b99be32fa40fc1d1241a0f661ec83c703f219ec62e435387ae00041a947a1829a0b3a214c42901d633fa0a4c58d0f420e941a3814d059e001c0a480ec902f198414347e5800e144c49247d38c261f4630c87088f7b0f3483147af80da0fb4666403b8b6a059445e40078076001a3d4c03b16c51e9e01d8bf88f4700ec52947a180763eda3ccc03b1ae11e2601d89b68f0f00ec60d47818076271a264c03b09911df601d8b7c8ef300ec5c8476f80762eca3a9c03b18151d4601d8a5e8e9300ec4ca473d80762e6a39cc03b15bd1cce01d8b5a8e6300ec571472780762c3a389c03b14611bfe01d89a0898f00ec26344c18076130237cc03b18311b8601d8bde8dbf00ec5e446d180762f82367c03b139d0d461a886bf1b491b2e49291cf097d03de07b81dc8d7b1a7423c440388062894509879b14451ace51a86a58f3628da34ec54d11251a467f584be87d30fa451a41518cf61a640fc81508d0b0f341c946738ea2449a04ec09d00e90b2630782c88c17110418a80371b7117fe532879714c117e65e087971779173e3b6876f03e117360b289548b973bac1278de68b930bdc17989c88b63107404445ad878246ca076c03b01d9169e0638cae88d711ac6bb8bca8b4700ec547458d80762f1a2b1c03b15a9157601d8aed2526271a2abc03b17b9153e6c78115023a3732073c0e71ffd14f61fc908b121a0ac229bc03b158d14be49b8a7e8a3f00ec5a04515807629da27dc5ab081300ec20444e98d8e040c25444bf897e13a43d2879b184113a65e5879717a512fe60f8c250f3e2f42235c311060a2c4222ec5bb0b0510263588a70868f00ec5b8414d8076053219cc79b180d0c9e3d2879b14f9) (ReplayFast.packedGroup 6 0x182c3c193630e6a13bc03f8125173113be00385bb07f60a5c305878326c6153439a80b30c2e03c442a812109de0ad432c89ac8c2f02cc25491890c6e13ba305ce910c3a110a301c00d002207640bd4601880616743d042d3a21e0b4a2f4cc2b06b1178615988a9059d169637b85a48bbf186482e45a38282050c56e45718fa6111a2b4c539176d158e39d815f06ee3b1228cc6970a321cda2aece151de2061475c43e38eba0f8c2a4855786160c1454945198b9e4be228bc5171cca0a7c73c4517853a0a8479c44fb9bf60a746db44799b261cda197c9b502820cba234ce7302363dca20fc9e913d61e6c4e5440d823a045c73643e39ee6047471141139262248a087c113021e36d2086c10d07b7045408d8e4c80df01bc0b440b388f202cc0b443a389323a421cbc7d3088905c60ec800702e10c6e28c855f0a2d083618d8405074a0f8c10642d39fca055a160c6d516c108661f383a2839b3ea434d843919ee16742dd82c082d305a45f382d3173d05a65cf81cd13a205a42ab839717ca167447d8218872f0e5c3d28be2872f30e40b441cd872e05a65cf83db17ca05a457e85570f4a10320b4c557039a287c20f8be3197a2cc45cf83db17ca1d9453484050d8641b483187e105a2162c3838b831b020f2c1e0868f17b63ecc31c866702d207c42da938116ca1c3c3dc41cd8aae076c0e68b9e883f2e7c39e83db8aae16741ed8afd0d6221945f1841d05f62cc21edc55707b610365f18cbd05da2cc21edc2f11fd62cc21cbc1d90aad0b4e1cb82d316610e5e2ab8785129219447d482ed15f90b4e2ab8785129219447d48afd05a629a40ec830513a10b4e2ab8785129219447d48afd07b61f640e6839717ae32541694397872e1bac34d8b65143e20449588bd887b73eec2db83db208e2e0a1edc5570f0a25242db86511f522bf440982ff157107360e689d0874f14e40a1925b24950e8e0b383a112a90e5e8b7878086d715a42b842e5874e0e8c5a542d383b6287a133d10f224615720e6c1cd04ce3fac5f342678f0a25242ab87811f5208661828afc839b0be45984179a2a246fa07fc39b19a5006e07f82bb08f203fc15d80b3003503be22193970881006e077837d00ca3ffc07f801b0aae05e40eb81cd05ca076408289c3193a035c7fa85df173907361be80651ffe04144ad801b129105e60ae821906fa006c07782bb17ce155c1cd8a4f170605e4534929f0fd220641b5831b16c905e65cf87811292336441240ef839a190407740ff86fa019413991df039a209c772401b839a0df403285c301fe19cc301801a81ff170c03288811d1e04d40bc401b857611e415d81cd01660df41cb80650b8619cc89a801b04ce03fc0e4826d065a1ea41ed82d300090f6e0eb85c31f7217642cd89d101ae3272133c1d90fc903fe0e6801b039206a41cb837d00ca170c339913504da10743b580ff067a0b4c25440ff883a099c07f8617134e3fda07fcc79189d006e1cb837d00ca07342e1841d21863fec0bc81350036113c802401b8ed6107407f81ab0036170c1ed81e113520b4c80243db8ed60f6c09381db05ce03621edc1dd19820b9c06a439786fa0ec20e6c2bb072e073423c83db0db2103420f8be90566001c367441fa31e0f6c1cb82bb039a11e4370840d083e274c1888ba2883f16fc3cf87971b062e82206c37d02fa3fac44043db8576073423c839717c60f6c15d8dcb07b60df4440817c87b70aec0e68479072e0df41ed82bb039a11e41cb837d02fa16fc2ec859d0f010f6e368814c839b0aec1be806504e6485490087cf02fa4aac8ef81ab026a268c0ec89e5000e1be433b870307b623140e68498872f0aec1be8455016609cc1cb4147851a051a151c3391809085e5b98c1f0e422ffa0a6c2a30f0e001c0a6874903ca001c9428af8829b1e1c00382a30df2079427d814d039f0c14393414d829a328488787510ac61a2c234800708c6085c2d181cf06360e7c94286df000e103444e876f0d5e17cc6e483b10456107a2d1c733060a1ce22aec00703c911a63be83050e61118e2d1855c883f0a04141894b0f210a8e23482a282d71074499816a816702cc231841f132a389a2e2cc2115322e4a1bbc377159d16963728f1a896324a42588b84895f17c4552448d8b9e366a234c0070f0d11764ac824f0689100e2ce800686ef2afc3908aa685cf166c23e845c841f083c173868115750b9e33f867d1515083e5f98a910d062b2a0e7c20f119505b63b4846881f703ec254413393c60ddc4e540fb839e083c5b0813307860b9c24680fb1206100c0b684d726ba152c8e2448d85ce171424684ae880703ec63a890285cf083c0eb81d90bc204cc1e283c316c206a428184a903923694002854b05ce100c2d2860107ee22440ab80d70912395c503806d0c1516962f485a50f0117a61e283c307ee22440ab80d70bd2395c15fc6bb057e28122f4c94d0cd62842201c9cb078a0f0c30083f71122055c41080d70912395a173c4a9039204cc0d4820f1b4a152c002810503ae07642f08b610a06100c2f489d105ce272a300c2e70f0117a61e283c3112227442d289b105da26ea201c4a9039204cc0d4820f1b4a152c08281d703b217841e283c316c2100c44885e9096a1802335cae716aa2e9450988e10f5d18062d28305160917a659882f9173d100e10784a90392)) (q (ReplayFast.packedGroup 6 0x4cd21cfd2d5206218dc33383b511290b961728aa9073e2a8a3f6c2f520b61f963f28ac906162f2a3f2c311061e2ad239ac73515691c0e3818dea89870ed4089854e85eb130c18582f516591f8e43185428fbf1ed435b89048f9f2bc47d48bca8f8b04241848cbd13310dde1bb830b12ad1ee62dd90b7203641e23c4c7170eb10fbe4b48bd485fb042454e82fc867b085c188895686130c24185830f06022bba184c33d06120c44543433d87de2aca09ecaad0e8a2b42049cf2708a100e6096803912de0084049833d0f1204f23d0c7a10ca519fe31a867e8f5f18e4387900921361d7a3d4c36b0ae91e8683384c88f2306e454a478986f60cf23c1cf0b0dde3c622fcce411f3a116c7c84509943a141c7b1850f1ef1141e2838508841b1e0c2fc879f04191e0e60b88d117851e06139827501651df66dd91c51b591dbe2db88be8ecb05f44eb90a710111d5e0c38dae8ea3152c88d41ed811612d46dc409ba09e026c0f647498a9614c22d3c69f0b4d1cf627a80b28e733c9c329422184422004418865281a71c3c069415582aa2eda39bca3317962dcc60681410c551cd6568879b159d16b66068647158516961e692bd0b590e161c28a3e89bf23c415a44558b76137a15bc3f3056d0e163238a7885fb115417e899d070a26ca17ec5a505fa2a5a22acab30b4a278a038c45500e1193622a864c89931154264445188aa1142329c4552105130622a865288db1154260416988da05a2237c46f02d1191e3238168896b12d40b444bd897a05a2232c46502d114fe29f816888c311840b4445f88be05a222dc45b02d1116622c816888af115c0b44449889205a2233c46702d11c8632b87208e670fdc48742258c6a08920e6c6eb03991cc62e08a2288c7042423146f9862a2282358c07f102d17268e6897e870b0bd42e4418f831e0e12164c6fd0591180630087ec8ac3149447a435387920d4a2a1c8b70f1110060ec89e4834723dc3c441818346060219bc401066d13ce2db88128927173c67e422580b21f1411243e597ee1e6c5fa42d596921e6c5a3425787520e941d08aa084371ac4606420d91a2303a03dc61300f5070616a825682ab150c0b4406d8e622c8c37c8bcb00da307c0aa873116860f945198765041a2dcc24984f30fb21f6c40a821b03821d0404444939686106c5e5421b879a307c17c89e30b2e1d941068b730fce411c2b0841b03fe13cc6338fd10fbe19ec04f80c71076124c5f941c1983e1d941068b730742058c205821b06de2b2427987d91f760b140e044f383fe307c2cb86f90b7a1dac92693431f8e2ffc04f813926ee0b7418b847d09e63312398cfeb02a90f965e5815503321be417c81db13c5083610681999fd62d0a0aac4bf00db2f2c0aa873118420f94588820113c646943f487bb07ee215c5ff8199181a01b439943e5a34a1f9c3ed86f9060a0f944f1885717fe492c476473182aa0fdc5e586f91b0a1cc439a4155979605546108feb12d21cd6591820113c505565b98bcb07421be420581a50e6a278c10081db162228cc0a081548e6b2dcc5e583a11072303437c85b90b3a11ac1fd806d0bb11cce2f786f88e631cc437c406d87421be40b185350a9605a4036889918421cc66c289668e5b3f8c4b2877a8e4b02cc2a58547087d1c8664d84be8e3f01b40b4440389b21b32154c2a908051c0e08a8dc6881b103499546e1823636b2154c18f055110ae31b859d186217542a686630dfa1dec21584ed23e9043e86a810f24a2393236fc9cb0dbb0e944df46d19abe327234bc6fb0ce5169618585a48d03000c12d8e168c2f185c270467f80b21f1230bc4f5194117f674481891d19169618782f5165513be030908a88070aa41c2cab7031206346eb42d58c2e065c9c342979ac20a5c0c481931bd50ae670f8ef9030a3b0a003c1d9000d0a5e7668ea9031a376a100c40309de02fc2fe85a500f2049c00385bb0402176429a871d0da20fec15883cd10ca24ec15c829703b2076c7d483850a9611c40e38a3b051248fc1cd82d50dba1a5c33f86df09ce1a0442487e324991b7e0a1814514160eb4148469793c22edc0a186968da3001c2dd84030bfa13d42ec45fd87f6100c3bf45a58b4a0e6c27780bf07f6010c02082b113ea279a2d2c4ef006e0fec201877f000e16ec2ec82970b4a13d41c245a58b4a100c00385bb0bb207647d489790a9614d42fe86bb88e218722fec8f9181a2ffc53c885d1795169627780bf024e001c2dd84030bb214d41fd877f052e076400681d100221da41db83b510ae1cb42fe838508e2152c4eb82d509b6160c25085a50d761b3e531879f15011aee0b286b1922a2efa357c7ff057e0c340af44b3896605a234bcbbf14c615a432c468f89b20082335cbf311f22dcc2ca866b09711a0e00385bb080617622f3ca6717862d7c5d7852b0bcd1a065108a2d145e278446f89f28cff1e7c603467d8f3e2de2328cbff028628ca16ac39b052e001c7d48bf303b223e42ca867d09722dcc39a8bff02860b54328467d800e3ea433e8165181919f60038fa914f119de53081651779098e1318ac8831f061c0c7818b1bb919ce5b9866b874a2f2a32cc52b261d19465f988f90e3e2f2a30ec6fb0dee3daa305c6fb193113be003829707f6182c27786a31a1d06ce2ca87250365185e717818f1bd513be1fd8007052e) (q (ReplayFast.packedGroup 6 0xd1c19d9383121a01844e2433b80b6076c17983d3034e0a3420a83f911a6075c1c48c8d06760854146914506dd0e2602d83f90b3e069c267434780b60bcc20a83f9051a167c0d383470976053c267436f8ba2137a1a3c05b05e63ea40ed83b7072a0ef4146841507f2167c1a3926111cd0d1e02d83f90b3e069c7df873d099d0bce20a82f30d210c9e19383e285fb191c20589d485e71b1c7ed42cf851a3d7c7e942b38c26198a02dc05b0bc10916306910281a3091413280d083c30f0c29d83890721072e37a92b52469030e32e888480b7163402d82b305fa162c061416b8cae197a061c05b05661f8421085150ea63f243f4881902ca147c179853705fa0acc36187410ea60acc21087050e0e2374330877902fa14fc2aa836f058e3c5a02dc42103c20acc4fd805b059e1b1438386390e0a183c3a0922f0ea647342b3898308421454061851102d6189c0e583470cf21de2288cd211b1a34342888063147905ae02d8a150e4e434c17f816b0ebe089c29b45c18fa64562289c47d0b821462210c05b0a250ace02d8a151a5d078e90584a8829b3d1c512405b8212078c15986d900b605343b884208b870a24084854f081a35fc15787ad213916ae0348117023a359c72f4111822204747454551928e08a4010440b8966191c4f140df8cce412c06f44098c263f62171c79f13c50b6e2058c2e84b30f8412c41e5854236c20e7d041063506e602c873881db152c87b405b837203b40f2858d039e016c28f88b505b5016e07682cf00b64bcc159405b81da016a0e7c5e105c6073c16780070f0d073e08481ce86d314e42c98143099a213c3f3884509c50b36209803a839f16340f282cd059e34bc2d58409039e0b3a171c7711a5e0b3668980c38fc2418c37f877101861b0c2e385c308324a546c082d122b61ab20a4c8870599030e2e18c3903721e8c2a882e302fa052477a83b1076a0da438980c30f7a3f421b4cc3906d11bfe36c81b90299170e2e1858d23a2162c17e42e58a9a13dc27a931e83ab075c0ea805b80b60b3a12bc25705c9012e127804b203a25d2365c02904b601c2323c4bd096a2fca2ffc9d720a117f65ca8b7f0f4a2e4a2f2cbb70b6330143d28bfe87df0fbc4e589bb05f6278a19ec33d12a5168e03f90768ac7233c6074557808e01c2283c93d076d130e7678ed501763b42234cddf08b23762231c06f0c8e38c222ec06d01b62e4a21cc1650b6a0fb40de888f0e821f640448fbb1ac9100e037819e87cb38f422d8f8c864f0c9c4e3891a87c717fc53343dba4961f7442383770c3d0e7e48f8ae086ef1c742a1421d8c1a08721b8c4af20950d962fb85ed03be1cb21aec3ad06b10d467b98e2308b63d9a1a0c3a115c90c262d18a00860b12d420f430187ca2eaa17ec51f05b70bb439341cb868240ac3a686108373106483185e0828f06ac972413d9556117208ad33d087103de08280f6820316f43b5859b035211f42c18005189e146c31e87150ebe23cc21880cb0aa502c61468415016234aa07dc54b19890336116829a80bb155c55a830115e1016e02e830b0602016c578405d956a0c14549805b8fca3fd417a403382ae158a018c1090062016c3e280330986051c17e86c318720ed4089903124ca103402e8d672129016e08486ff028e118a019c0310f8a051c018810905fa1b0c61c8d8a8063033408483b5022600cc3cc82fd061200c48ec921f0372232c3ae813d1d2e04547b9403182120c240198799019a03ec02d810105b6075c01887b88203152c0e540fb8612042401989990f3203340809261023e46ac16d82b50a96338c6d380fa861300cc17e879902260ed406681090986017444581b911961d7409e8f7285b7044c1da810911961d7409e8468837316ec2a5835080b745fc3a8913c806700cc8fb9289051a0c22019c39f02260ed4066810903ba40a402d830920b61b1c0818979006606e493d83fd07ea1cec1bb8f708373044c1da8109081a0f8c2f2876080b704241cf902903ba044c1da80cd07f206e408a805d0066476493d854d1176016c74a88cb0eba141c74641b9821207741fc828d2052044c1da80cd0fda040c93d840d1c2e0d941b88ebb1932064c0be854b1ed100ce08983b50066017209ec13d0616188a02ec4c302120d74066897900b9021e0dc82a880bb0174089840c80bb017416d808707b50c8619082e708062d821edccc500b9021e02e80cd05b611c45d68709010e0bf216dc1091aa6118a043c4c3019a04242a588c10612033c1468c2903ba2e2436584bf05b63eb42d8921b246900ce0668473022a021c08f80331d29021e08d80331cdd017608980cd010e14d401984c3081a0dc415481c9218625ea019c1150236042402e83db24c200cc72981891cba07248ec405d823e48a402e87910bf9021e08a811b019a021c2398e95023e39ba043c11d019a130c2068e1906e2375c2388893175a386c70a8df91c3a00bc12e8087201a15b21aec6ff020a478a066c35d019a1c7c08983b5081a385c25e84b517e616fe3e99358819b042406686ff073f118c146928923c50336066830905fa0a34089835d06ca4a2457f436586ca033c20640cd86ba044c06683b5015e1032066c109019a432c4cc40cd82260d741cf83af081a033c34f80cd105e2bfc2df871f1c2e385461f845708b2386470d880199d6) (ReplayFast.packedGroup 6 0xcf6033833d214d16e637390688b5708cc0ed83148977301c3cd84ba858b08cc097425198fa0b1412887fd20e222ba2d3c6370565167e3498a628b3b059c0b189f08b371f4c2214599981e29ec3158bd08aff08cc097820102da08cc0a5873d09d61dfc3bd83c70c3215fa2c6c1df1af10b4e0ef82d28b17134c2a945899b324b7409b457f900a1aaa2bcc2c701c115d619a87288acf325c4438e048acb0ed418b83b08aab262c0974551824613a22a6c63707a5152e13384be8707113c1c1452984e20dac294443988720acc2bc8d86887309c42048528822f10e473f81171c6d10e608e811b1b85016e21c805a8a8f3f9c02d40ed81da016a172c2e500b514ee3d4805a8a6f1f3c02d45338fbe016a298c8c100b514b63a4805a8a3f1d4402d43218642016a22ac45500b503ee07d805a8a2b17bc02d41018202016a288c5a700b50b06160805a885710ac02d41cd839a016a284c8ad00b513fe7df805a89f31ed402d44e9a236016a272c60300b50dae1b5805a81df03bc02d44df8a62016a267d07900b50b9e173805a8977273402d448d8d3a016a216cd8300b5108635e805a883b233402d4415918e016a205cd4b00b50f7e2b2805a87a72d8402d43af9136016a1c4c9df00b50e0e8e7805a86df333c02d434792f2016a19ec7b300b50cee272805a865315fc02d4325a706016a179d14300b50b66662805a85af32bc02d42cf9f52016a158d09700b509c62dc805a84df151c02d42578a9a016a11bc54b00b508d62dd805a8467166402d422b8b7a016a0ebc1d700b508a62ec805a842b175c02d42038b3e016a0efc59d00b5076e2cd805a83b3077c1008d7a835f016c482866f0f69054694a878c829f044c1da861c8297175402d40b780b618fc2cd8b03133607c2058c16d011308dc7e54087984a1d145ca408383b2016a040c1db00b5017e02d8089083d004e02d859f034e075c14681db07f2004c041808100be49ec05893831d6212ec05b890d010e10544698235064a0f4c24685d307be15ec1b989e7188234e40a5845b1a65052e25f81510859021e02d9135075e05f42f6808708861534223412fa1ee016a058c05b0106076c0eb83f9051a4514158803f059d017e02d81db00be020c009823304ae0ebc032801701020fe40eb81a7159a232c1a382f30a11017e0098065010608cc1d7805f1d62326412b855d001a02c422c845b20d6386a058c05b0026017c0ed8eb100ca020c11983af07f2075c9c181af0a9a138419e408180b6020c00981db07f2075c2cf80b127063ac425d8081025e08cc03283af035e152c077412f80b6331c89a85ed0c761c92058c05b002602c40068065125622f42a38574816302c4486808307f20a34167814f0bd502c6041801307f2069c008801709ae04bc0a5812d0162016c2dc86410a6502c61469135082a234c058848d02da1a64417408380b6004c1fc828d034e089c0418cbd0406495c3b6871707be0b6416b84a88407016c10180130452089c4a381d70456085402d83f92706243426b90bc842b016c2dc8ffb042908ae02d820301063ea40098229128e0fe42a383830e764b6448681592705080e02d81db010632f4009822707f2075c101822b127609c4136826f02fa232c4b085c3067508ae02d80130106080c0eb822703b605f411483f9121a0dbc11583b1035d08ae113817d045609bc67c88ab09b20ca48a2813686df016c7d4836f070708ac4558cf904e2339c380436f89b20ca438d813709f21cea101c05b197a089c3ae41afa28a0aa2041c05b002608ac1148227128e076c1fc828d03ae069c4b083b11fd606bc04185790af60f7c16b892d09ae04d426c87630405020e02d81d71fd6004c113822b0452251c1fc859f01064b243bf84be8107016c0ed83b112c20fe4041817d1ff616e49c18eb10a52016c2a3854b0629020e02d859f034e080c2dc852d0a96020c0b682b30b060a2423e869c835f016c7f58013044e0ec44b0822b04520fe414681d707960f5c1c181af192631cc2a841af80b6076c1fc81d727063ac448683290eb6080c0d7842084070e24465401380b6080c00942f389fe21d210ac8bd0a59080e02d820308160bcc0ed83f9051a075c10a8eb119220cf602d83b112c2152c2a688cb02fa0a0c3e182df8b56379a10ac05b03b60bcc1d889610406102c0eb82150a9615344658283228a1032141c73b02fa254c4c68efa842b0bcc1d8820308160fe414682831166033c1588d57007e0854143872112ed0a0e1468c908407016c1de83f90b3e080c0ed808b0a9a45f4205854b119649ec23b82f303ae47641d7828d244e0cf420e86f50e69080e02d83bd08160bcc0ed83f9051a075c4a382df0a96153423b89610762232c0be873b05060004101833d099e0564649841d0eba0cec96c864311fe0dba267c05b0002102c39d81d705e6076c0be88cb076225841fc828d067a0564649841d0eba0cec96c88a706dd0cf602d81db076225841fc9383055e1c2439d833d1df63dc47bd86f310950b7e02d894703b60a348d4808305be102c20e84e9097d10865d6889319f1102e41183e38c2e0ef6009805a87130cec1b7c75d02fa0dbc77e86b50622212a1b7c549062217121a3c8cb02fa1d74284433b8646263477e42f385e60cec1e985888677016c17983d3082a069c146889107f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1202bc2570296015c07584f509ee10f405280b10cd21a2431b87052062079a058c0b100ae029421e84f709ea03ac0a582570e124b540f3c9db194a02241e485068163015c05283b710ae0ed421d843d01d6052c12b81e70cf607e405841e7a04a11fc27c84be81d7015c090814b216d037e07581ab0b75015e12b80df0b82015a0ccc1650b8d015e06f814b04ae08cc27a84eb09ee402c02b85bf0fa60edc1da8507024e215c3ce83c70792160c25092670e0904a688e873481bf095c13781290a6a037c5e586690de202fc4c286690afe118c4d040df8332098c334808303ce3dac1db83b510ae12fc2cf911d22aa037c78541e784c616b41c281651f9219ac3f488570faa100c5c44199861a0c1c5c48201152504a612b812903ce066425989b6833304a40f384bf083606620f3c257179612cc5d5412990ae0edc02b40df82ca158a02bc257201613dc27a8535263e279c02b86690c3a23e45f98b730b2a0504952832f08ce3afa02bc25709ee13d498f89e7010609bc2cd89d7006e015c64c40a5829613dc27a80a503ce279c0748d45018e1a7c15b40a5814a095c0b6843d09d602c424d80df13ce079a052c4f709ea095c1ea83c703f204a44d689e7014a33d465a89271a8d079e27a8233029602840f3861d11f20aec16983c703f2351c3bf80ba85a7095c05081e70106052c30e808104de23e415d838502da10f427585350162126c39b80df89ee13d406f42bb887a13dc27584f504ae3afc69f8d3d0162126c0a08b7301bf03a46a282b6814310ec12b854d0ccd015e27b84f504de095c8058083010216fc3e9859b0046275c01b855d08b2116c70d8de71bae38846fc8db501be075402b850f0c1a0cd42ce80a10961079e0a587090e0e19ec0fc838e83ab184c8258350832b077c618414d87a640ca05fc6f71f35029636c8669014902f60058552814b0edc4f386ed0de63daa005c00b046e14d4052808301021bc4339873714f100a6014856d0fe21b2a052c4710e11021639d89e703aa379c71081650a5d002e12b800b0102055a005c473046e020c00580bf0299002e23980bd029608540418127010a002c11b80a502fa1ec40afc135097e1dac0548904814b11cc0408257010a1cec05240bd84ae021439d8473017a0534040815f014b21341cd8195014a1ffc0c286fb1e19057e05e8083029a021411b817d02be106425f415f846e02f4041817d02960854040814d010a11cc005825702be12fc482878f0e9a15841c691f503ce279c3578ec083cf0d84143415f817a05340428387037e12fa0a6c08508e6095c04092cb029a0edc4f3888d006502f62398237017a020c05fc9d7109a4b2c1db40bd817e02f412b80850e76079c052ced11db61bec10b408582be08040ef823704ae14d41698fe304ce4b2c1e2871d014a0ec440d808483fb27cc0a18a6e810b020404281e7857e1ffc1838308810b3b4475986fb16e62ffc47c895116162ef414e82ed1cb62cec0908084814b057c965826704ae0b4c041820108e608dc084884d13ae475414480a51d821a5c768415f8402077c2398257076e279c04082d309463b04446815e832b00ac11b8e330df6095c5ff88f9010614d40a188071bc20fc41698598814b00ac23880a4831309d48ba40a583ce029471e8e3300561bec0c481951be2387415d8e0f0c6a01643d041e7814a00ac2388193030a0644026802700563dd478a808305763d6c31a824f00e21efc7e0905510b611441af9168814b38ac05281931f190296238802b8c4e00ac8199335007a0b5a015c02b0e3e07f411980a50056116c22f8f9704de13d431391291da213ac6b9800b04ce052c0f38583030a3c3430982d7090641ac0bf84f9083d07f6052862700563e0c23283e522523b2c6ae86130016052c0f38f831cf2046437d89e30e0a18dc33381fd04f6180a0fec2b50a2e26c2052c2330056189c00585d5225213d4275826f014a357476582670106052c2c181911eca01bc0c28f0313ae05f48ab906b223a464c23f84bf02e61cd2052c6270baa09bc27584f5225208cc015800b08b635cc7d080830296079c0938e7d014a000c8c6848c814b3b4412d8185237a3c340c887ef0f6205f47b68fc106be0dcc42d8f54805738ac719845707ca052c05286271c5638cc22b83e52252378462b800b03ce36fc0418081005607f4805906b2066380415a84f504de0a7472289d7160a280430683351be2015c05041fd8016189c62b8e2b1c66115c1f281e7042a46320f3c03d100241aa052ce33014a189c715845707ca315c00581e7007a4cd4275814b0935079e16b80a58c4e38ac719845707ca44a46f0900b20d640cc7008023007a13d41378dbf11963914224860d066a099c08d82fd13aa02844c383250c9e107a050c1e7027602ac05080a50fee07f2313c6271c5638cc22c8e3e8c4f189c233845b1f1d189e7cd84611f05180e0c88f64860b0c1418045ef88e62af22f5c3b713ce273c75d84591d7111a62348dda8ba711cc2e945e1858a40ca2ecc46108b2376a2ebcbd3109e298a2cec59d1419170e1db894f076916f62de80370f560ebc2de8235006e170c22045d58b7a327c09183ae8ba700dc55e8125083917460418a628b8f2efc2e2c8d71825134e0d584d30935170e11982288b7b02cc30982d9058a10fa2ddc4d305cd) (ReplayFast.packedGroup 6 0x95c1198c9f20d616fc275800d03a202a40934171874a1fca0afc41116b904de3f981410d65027631b81df040209040af800704ce3f8c1e183c1078a0f1c0b881e7026e20442f9842b07c219d42ea836b21ea19840f0817d10d2027209bc1e7040209040ef815f0c6e0b9405e812e813b0aa409b809c83cf077c076836f206505c6100824103be057c7f183c70c6e0b941db86610b7a10ac819415f8402090431b82b30a2a151c005411d8bce286a079cc7b17e503c63678a60818f08d42c140c581e2133a04ec1250246027205acf13016a11cc6fa40b584d2119c260886f107e119c08e84c8815f2eb412b80ae80cb05f400080b500ae052c1d6828700ca08bc1c6817b0e5e123426980f2816b05f405a8127029608543d887090a8e06ac0af40b58aa6275c21080b5018e084a05ac1e7046e002c0b8803d088e0ac406280b5092e1e4c041817d075a0a1c144835300ca404c2268135048d05c62f682071a060a141d6806502fa05c47ff4259846e002c4eb82ad2615013e03e8b2680672314869875880630b7c018906d076100c648c86c3045640141e089051ab60b7c4f3803318720e243838655072209644658031050500ce16f82d104560e2404091c10caa198437e83b713ce356c80285c907820964027869f194a11d40688032809f08ac1c482df0102470432d8661076e195416886fd1ab640141e0825902ae30e4027856b042a48841e0822b0a6605f41e482a9024a1692027c22b2382198416886fd0b920b7c4f383b70cb614cc1c4808102ae042461c86d901da08a40be8477057232642ae804f0c5a1e8212cc1df04b10b7e61c82de87b3286402d8a62879308ac29990d3118a427c3af8d5a86db126422342df87b208dc47186c320c61f8483683cb078205f41d9891902260ed48e48ef305be04248e0830908ee0db414c83c885bf1f84471906d123247241da81130d860f6411b83b302fa362c0ee82df0b9626921ecc22b12e608a21e4ceeb1df2379c2e585b887671f0c43c8a74872340a4076434186822bc208cc1191d150e1e4c38a1905f2280a1c2c3a514150326064832486e73f2460b41199b8a0464725424b8bf617cc3fc83c319dd0926124824a86e34cd41b0c5f906c2118422c8e3686c338b42338f8686af08d417043518f362a02199c1fb201a1932197c4af20da3602186cc9d083d0c263f086c30f5d09de1b8900904ee203427f42e58fc6151a169c4d10e1e142215bc2b708b6119c6ac42b798a61164622424b849637ea050c45b0491017e02f80a0855746a41d74261899a050c4fe85930555091e0a5858283db212c5c5816314e505be0b7820c82ff05fc0be81d70f25075624181f082ef3c7422c8f1080bf017c78084671dfd02fe37d80be82eb1e0c3748f0c817f1bc405f416f82ca0c9a087c5810ade4cd499f90328173385c42c8e2e8163076433240a58e121c1c66c87d30c7e173c24c86ac80df015c8a8918b03da02c408780e90a3a05dc0b7806f02ea069c10188b903aa029420f84b5060202e412341d580ae05d445c810f0e6905d607480b102ea07b40ee406f80de07b40ea40a59c62000c4b8826106fa02920bcc46902f23b2422d8ece841708d4252417988d217642338ec6821f02c406d80e88163015c15b80b102fe082a058c14b042a0adc0f6918b00ae147429180b102f20b4c45c893711721da40ee83b5022606a40e4810f0932151c41085ea82f3148c02b8c4f037e07741da83cb07820c940bc8b0085a7015c8c581ed042a148c05882b705a6430c20e42d38392107c1da8113021d02c68a88441087e35e400690c30bda44d462783b501610aee24a8d7c856f015c01e84450be241ec18a84970b5603a42918a2700ae45440f685ab11620c5424b90fd015e099c07482b707b2148215bc3d707920d6c1d983330fe60ecc08989571a9107b602b81ed056e079e0f38314856f020c861820b883a11020f6c05703da14742918177041600f410a81d1223a091c2c68861097d091e14782d70eda1cc40b6420b92c6110405a841c83db1394220841d03cf04841d740eb8ed21cd2074c0570aa5032e718811b1b7902866f58def08b237a202fc45b08c23c2a02bc4eb09ea095c02b808b0466017c050876910ae18bc1338cf70efe0edc4f38495078e160c206822b0265028602f84f709ea032c7588ca501420edc1fa85068143017c27b80cb1d6232940d3843b014213ac27a825700ae08cc1ac89e704aa03aa065c05f0876028402b825701d226b41db89e701d6032c0ee40eb81161cd425f80eb0b5103a602f84f709d613d40f383b501d20d4c1f9835707aa0b9a0f3c05f0142015c27b84eb09ea0c7c0f3835b194a07b425f92d5194907b610581dc83cf0f1c1e482e680bf015c27b84eb09ea095c119900b048e0edc1da850710ae0d0c3ce83c707920fd406b81e700be07b418083b50456241415b911c83db25340f6405f876a107c02f822b120a0ade8aa858303ba12844d5424784ae015c04582e513ce028405281e780de075638f89a481d702940378735045647442998cdc814b385c70a84591c3502861378057119613dc27a8257011608cc33486130cce412c2fa86370c76356c050900b20d600f405282e513ce0754058877f07860f042068391064502c61808735083e12d412340a5876e0ed442b879d0d5a)) (q (ReplayFast.packedGroup 6 0x16543c540f781ee0ad44d840e1816603a42a984eb09ea08cc07082b708b2116c62882e7046a160c24180e5a0160a1414487070fa6166c83f86c7001a097c1bf919281c302cc2a984f702f213ac07480e11c6235bc6b682e720160614144828500be178c2cd40e18166154c27584610c52313462480e105ce402a070c0b30aa613d41b0860709ee05e407482430db2000c3128210818b16f407780a3029603840728345023a116462480c5000504761a28c51018a37fa072c0e1014603bc0f085bd09ee05e439e836100ae090c26e81f505120a140728459023a0dfc721870d096d04762de87070e12113c057812681cb028c07781e10b7a13dc0bc805704861cf41b08211200e21b407086d91c6218a458f40e1814603bc0f085bd09ee05e402b814b08b611846b78d6d018a0a24142818500be020c8c740c58b7a402c02180890e11028e072844903c216f40a584eb00ae184c32b85cf018a0c6407780af1d22008c04189d720161bf427b84f50486042436c80a31932000c13a80e107c2039c876906906c61fec14e9007092217740fd40e79dde061475b40e18db238d471b8e0b0af236e2051c0e503c216f402b80c50466052c27586130cae173c33d81f90b0619c40b9870b063203bc0578af708f63a44011800d0106275c80580810dfa13dc27a84dd0a6a042422d80a324c609d4836835d01ce03843b882cf023a109c6da8e211bae04ae14e8574823b04745aa89dd140a496456c411d823a0594531411d9bce0cc46f940e181c22f4408e85d10b66104c0b2815f1431038621381371bad028e12184dd0db20a04051835f0762159442b86ac8147116c22480e110b61fec3fe9007107e131c051877d1b6208446e140a3a00e07a40a48dd31c06378c09589af014623620a4c29d237a26bc72440e19b6630ec61b8e111bca37547098df702c2143428583350422038414e87ef05960b0c39481eb0eee1dd411f40e583c216f402b80c50466052c27586130cae173c33d81f90b0619c40b9831901de02bc748808313ae402c37e84f7048614d407282cf0ae6092c3ae835f02920dfc0c381e5044a116c1058df6844b000c105c29d1619079633f885a830f061c22d83e108a639a20c3cdb31b820b1c11241499932116c58680e7053a1df43ab8db481cf374c6fc81871bc503960f085bd00ae0314119814b09d6184c32b85cf0cf607e42c18671063203bc0578af720161bf427b84f50d5a0c5c2e3890501ce0ec414040c583c203140548704818b07842de80570c26195c2e7814b01ca33ac24b80c50181039607281e081ef00ac2a2845b053e0792077c1230b7a052c85b85c081b302b401881e1085202b405e86c301b200c4074816b03c208ac6ad8905200a4a543af83c1079a33bc64890d281b300c40f0870501521c22056ca8106a202b453f40bd8b7a00c45318a810f3629fc04089f3015b020c3b382cf015a290c537885714961a0c02b828314da0cdc1768a571752291a056c1df025e020c92687dd108e050c29a80ad1496150c38e84e6815b0b3c52184070ece0e7417682ff14ae291c5d48a3e803f0ea400bd0cf17a61b04531401581ee03441f2825d0c76090c37e80ad0d8e1b0c8cc823d122213a400b800d00ae00540408617003e279c2a7841e803f09740a48446802b003400a8a9503ba1aa406c80bd063e007a05ec0bd001603ba07bc0d107ca0974121870503c61554254820b1b2203dc30781d30c2e499a124c68f0931072e71c8e2f0a0a38920d4cbff11f2202c5e5415b8a82000a0a4c31f25360d9c99b413d87e22f32098c0e90b79047e7428e630a1e39da050c243076e072a037c47d03b601bc0d481ad034e06ac0ad867b231a00f401080c503b901be12182d900ae0f941e9813100de452c2ef915112e209240508459110e37fa037c2d90486015c0988553075e0f9423e823503b6463401e8121023e4d148a888b100de094c4b883b7056e0b9c4c0851b1206170c8a2834282630b641218403026211c421883b5076e1c244798547097d04c616c8403048604c465282a718521a7c49a84be82630f9416c824307a6452c239813d05ce10cc2188235230e076c07683af08fa121c44482490df611b441e905502621afc485849309b2159c3d884c5029104c61f2888711121bec265824305b2015c29a847d07ea020c0408455018a23e45ff81310042050c6ba81350cee3a8a201c3d3075e090c02b83e50806452c2ef923488070f940ed8243231a047c238923487eb33944f143e584860f92060c1ab03a2030440f425da6d609746fc82691e610f961d780ad07a5097612d825d1c350f8676981851e1d0f4611b853a87871bec37b8e30816b02d478f42df86020b7c01883e107ca0f0c2ea82d10cf60b2430781f918e2320428d8671042a0f421f2c30104560f8416f83c3006207840548613200a24146ad870507820f3494a8c910d590f8616f830118720c0416f83c31a3200c447183cb90ee41aa1e1c2df23820c021c8c36f01b6430c220433b8df61bdc78542df97e626dc5d542c5845612fa15cc3c307960cea156cb970f3e2dfa154c9c915690a1e20485a71ab50a0e878869b078e1c142158708848f0204465413182624202120d34d05cd084e26a84d10aa5081e53f835114c5079e26b858a83c3154c2de40a98c6e0b1430985cf0296) (q (ReplayFast.packedGroup 6 0x25c2e381490766188c0e785d6812f0e6c02d8961003e001c1b7809723821f8421482d106124a540f98cd30791025e6c087e080b741b400f8007073601fc2de853506de008c04080830b8e109c07c835f04862f445e98a631432175c2cb85b3034a059420983f10fd21fac9c0937f0f7604e409d8b5d07560c6c189881d0e821d0c578831d0f2a0efc1458052802f298c0b28016803f0e6c003807f0b7a1b64040808306de1374167885702462584141801f012e13fc133805b078a0f1c195842b11d1025e03f85bd0506215c167814b04661cac27692c302e60274345887c80b70e6c27f83c100b5007e1cd807f0b7a0a0c1b7812310ae0b3c36c8081010613741178227003e1c1c38281950d160a541c5805b80b60e941cf82ed1639016e5e9853714c62eac50c8b2d03022d7200fc5bd0152336427a85c101c9001e1cd801f00b6078404b807f0736078405d8707000e0b3c08989e7063e020417283f70c7a18fc52887650729025e02d801f03c200c41cd85c700fe1cd41d48bb717a200c45e980830102298c1668a1880ff01fc33080b30d62168c965861b0e0e2c0c33d81f900021234219849d1c0e345c04b814b1afe4434124405b803e016c25f85e5010203d409f8083026e167a09fcbbf119e304a09bc8fd02ca16d45e8892107e20ffc22581bc81eb0fa450c405b803e080407a813707ee150c38e8081010604fc205834100b62edc0b58bbe80b733441d08b8d141e016c5c3413f87360424062821b02c204fc211812511de30841b48bfe824b1e7c4ae8125180d04de00f8673026e2edc5df816b17a61004062836913c105ae1008af10102020c1ec41378ce6080446d83a50f3e2db45708b790102020c1c2805b149503d6100811313ce098c1fb840b05520ea41818af0803f0e6c09b801f01ea077c076816b13ce098c154806f267105ae1cd8081026e007c07a8201010603140b08427027f2f4c50c8bb715e204fc1f6924b01ba4aca0b0c34102aa0e840b18bd314322edc175929e82ab0ab45c9413f97a628645db8bcb15e2223c3ec8fbb253e0574641813e81eb007c09b84be803f04dc138839b02aa007c11b8861072e45440ed800d008200f40e8841501ea05c41ac8353131e11e48c6415f815606ca07ac1db010609c40408bd314322edc5318bd1082616dc0a18c8927021f640ae8fbb1642037407a88c90e9e1cec8b283cf11d503d67dd8b2101ba01bc39a80f50461007e13882f309be16f40aa8083026e02041cd87d31126111c72785a30082279c39a9197031e0fcc00f41558106258408981550b5e0b920aac137010205245e98a1916fe2edc531876f17a105264af83a1043d04de06d8113029200c40b588610fc21f4c09b41498736036c4b081550bfa05242008b4e82ab077c15c80ed0e65052604080db0bfa17942cf83a114322f442c98143191222fc3ec87dd0abe3eec42382db09c6037428f8154827f0bc459641378e9631e435b86108257313c6328004824b164430f412380620ca42a988570956258205dc6610caa0b944f3408fa0664d14289918c80a70b54596403781d2090c0b6855309ee13d4275814b017600dc09581f901c600ac7cd80bf1da23e0c7d08123024a181c47c86291d3639f44b6813b027e192c029808f1d25038e11985830c321264338898501c504ae0a58553046605b427a84eb119607740d38ca10b06167c0b2812b0c321264856412b805617fc78640378176052c0b6855309ea00dc46581dd05fa069c650843d0112167c01581650bfe3c6422c8f02806f02ec0a58553046605b427581f90b0600dc0158619063219c4071c57f0d4d00de05d81f902960424074824302da154c27b84f509d600dc09181250746099c05f859f11f204ac74f8e811db23e3c047814116e6038c09b8f5c825711647658bcb00da05042138b9316e60eb47b240bb8296154c119816d09ee13d427580e90cf6099c2cf84bf025602ec3748361006e057c22c8d630b0605840398125029239ea0b0c8cb0bfe0594783415f8aa613d433d8267025602ec1b080370f561ba42cf84f701d2130c74e8f8702be232c2ff816502ed057e084812511f239fc0a0825116e604dc7ab412b8aa613d433d826702563e743b980bf183d04ae2a984f5029605b427b84eb01d21bbc0b0803702be04aa0b0c55309ea19ec13387c706c1057e37788f9046600dc0398123024a088c2c186ef0cf6099c25f81491d0639643b9814117a22dcc25486d51a020cfc5a241498cf6122c1508bf30876168423f84f902fa1624588413784e617a2095c2ab05f903de3cf8b5d02822862062c6cf14f1008e01185c10046031411a80e1a16e00dc8d44023818a038401181db046a456c23e86fd093e4d14480838e80f7077461c841e8047038406290330c2641ac006807b01d2195c2e7881f09d6008a03dc5e101c1008e07090330466031446582350b0611ec07090330c264d64074824309ea14d4835802300221374805807b0c8a120c0b9870b01ee045c38f8c9d09421ec4382813724ce1dc40958149096e1b820a4c11b1b6104ae0018db90256376a09bc71f05320b3c16f84b508de000c6f58ddb188e312c41a83350e5214342858775101d03de07090330c264d64805906b018a03dc08e8c8d10ce0b3c062841e823b19ec4ea847b1362499c30b8987192a) (ReplayFast.packedGroup 6 0x10c4be8f6a808f09947794029800e007403480011de600a4040804704ae10dc0598f690cc2064c75d873f0002095c119822910ae0b12023cef30002011c7b484710c3a01fc0d44029803a3bcc00080490096011c7b4847100523daa025c001009200c400e8ef304ae10dc7b481931d76020439f88570e690126034801f0002012412b842f086a02cc6cb80b119b63dbc7b68f490cda1b6c1b14049803a3bcc0008ac9008e1aec7b4404783263aec040806680530004034801f02121b646648003194a1444210401d80d200040ae801d0316070464c8d351a72095c040814b005211c40208f6b0c3a4d341348ac90fa60db4384402982ba01a400e81c1005200042388039891a0a22014c00102ba01a400e81c104ae32640c580811a7234d42198240804b407442d401d804a096c0018043000200a412b802504b6000c1278269048605740c28081076a00d4034882b01ce3b3c293834f151a018c00e8379054900a6012825b000605740348046804b0574034802926ea00940138039008f02cc86282968073000412b8081006a395c5d684710016151c384834b098500d61a481568053000400f804d021201c43df9055009201a40c6803500523e6405981891ea100a6000801f009a042403887bf006a061482a80490f82401c03482570052049c04080470072055a023ceb7008e3b5a024c50f0c621142023c063000208dc8ba83bb06fe09d40e383830eb900d682a8fc10c6a03da014c185003e0134000810900e21efc7e0804702423a2c4388eb70052000c136803515f60ed41db91750a8604a2014c00104ae007c026810900522eb476840478002095c026810900e21f04803910100730004196834d0692000c49781fb0c1a11c47ce401f800204240398e25003e048474c804700923b1c01c8eff031606347b08f7f04ae4404196834d06923e1c001937504b60914365403980923b1c0398e25003e048474c80470102353c6a68001021225bc87e8257085e02cc7bf81971ec2006c01c83491e9a4d9c00193751112012c10080291f0a0b247c14049803e048474c808300e638940008109032606440c280271efe3d8477f823722ae05f41be8f891e9a18cc127805120fa155a00fc073024e007c0038f610002095c7128e75004a020408484711f0209a402f8049030a01c476387c102ae401c1968349125e000a02fc01f000211c47c086f7000e052c12b82370a6a020c6a78d4d1dfe06a43d889d70fa61c2402dc13506d900de0ab81bb069a0eb427f81611711007e040808300e638947bf8197031a064c7b08eff1d8e01847fd83810679007603981268003007c00e80010b7a02ec0b6805b0a95007e03980010b7a02ec00f886119b2039402b401d803e4704000900b003e16f401b805701d2007455e8d1104b9016e000801f014616f433d8d7d03f213ac07140378b7a007c02d826f010600da02dc5bd0002007c2a9843f062a110455e85f10bda049c006820901b6113c48b8ffe803b16f400080bb00ae35f437c8abd0056099c10740018146000400f85bd01060204039805b006e09bc8a8801d063202fc16b803d093622c41b883d5078e27fc133835b042d00762de826f003e01cc109801d03ce017c8408179030a0f0c328405b8b7a000400f80a30e0e1f4c384805b0631000600f80a30af61dac3b483dd00021b8c03784bf01d601cc05282848147052c2de408d81820b9a00fc0ef011a184c2de80570cae173c121826f014613d4275814b046644a4054867b0dfa02bc18c81f900e6020c040906b2016160c4eb847b0906037c13a801f0d5a150c32483b106be04c40568165161a04f40c284fa827b395414e8eae815b02b452489ef148229640a0815e826337a47838f051d4e3bb47718335058e087200fc00700e6049c06e853502120a641008565120a05c42e38165003e3c1477f85b91dd9037e03980070ab902a604680ef0b7a1c1405486130296015c32b85cf01be42da046d34520660b5c2de80ef0aa61bf404640ef8b4e05342de84f509d6052c159816d01de0a1c2a540ef86320762073c0e71c1502361b785bd02960854382867b0c1e07e481984950d361a3428c8c810cae05da039c07302d603ba03cc19902e101ce2a880730486015c09e407382d601cc2d3874680e701cc041807880e701cc2a88535000e01a4040808d040204c45ff413d8ba61542046c53514662ffc0468806826304c49968807146504c650b896b15dd02361f3813c80e705ac0988073017e154404185df00f305ac2a8836f006d01ce0398079000e02342d386fb0dca3dba098c16b026219a4564814f01b60aa20bbc06f0e6902b605689f282e7182419941718106081a0b5c4730aa105860188734829314e4151856882771acc50c41238c6a18c47ac40f781ee450207cc0b30c26010c15885bd04f643144d68ca50696140468e897a81ef059c22840f5969e2e4a05dc4f5091d027602d8582812f0f4c17385a700b7084c485401fa612070a003c00704660dbc041801f00b608ac1148257050e00da02dc01f000e020c1b780c5097e1da442b82010ce6086c1a3805b074a19f202dc53f02ca02040418bd31432175c00b8b5d01ee0fac3f387e90fb61f540d8819b013e01a406f8126803f001c119801f00ae04ba00fc00701060dbc1cd807f004616f429a801f00b6)))) (q (q (ReplayFast.packedGroup 6 0x7c001801902ca007411a802700e6006c68287e70fb6492c5d28595192a4dfc0da81b715d22d5c09c809f04020b7448381ff164a0bdc557401f80360fc41f68bd104022bc200ec009046a009c003801b0032020c5da81430cee2ef42da89550a720ee4631400980e6000411b80090a75006e00d87a50002007411b801b003e0ca407682fb05262d1a00ec01d003f006c3cf84bf04020c1c58b401d80360064040822b0016009c01b85b0801708ac00180830002077c100832904ae0d94005817d003a151c300866f02a10076039808102ae0ec4305400b80020ca411584190346002c30c81ae80370064202800317e6165400e801b16e64dfc606401d8032117400080ed03be12fa00dc007003a0f9c00c801b182205944aa8c0310ae12fa00dc0830456009c00f832907ee14d4205801a804f0e24000401d8f0a00640018001097e077c10080ed043625040794019803a174400c8083000202f411b80d8803b0074041859e803b00740418a790ba2006404180010a5a036200ec083003a1b64078859f040229041788feb1489007636c80830d2608041838a428033020404189f2800700640418a63005a009c00c800317a200a4012801d0f0a1e5c10682cd17690076014802d004e00640018bd107e2020c003802f003a00b400180270032020409b8bbe805f00645db4029803200040188bd3005a00640018bd10102104c4908029176d000e00080fb0052009c00c808300062edc5df8a6306d22f4a001c02f0df6000a016c0fb0001009e0408a190033009c000808100321a6c018802d0d65009e016802711f100b6013802d00321a6c014800101f6020c53c8bff249a1f647dd8fc9181900be00c869b00521a84041800104560ca429a8237035e006a016c02d03b60004076800707ce171c03c8955085e0a8a016c1db000203b4013822b00620bcc12b801e804f076c040808300021b64013802d005e00d42cf80ed006f04dc09f4035805a1b6404083e8805f00b4040802f005a009c00086d903b6020c92687d91f761e943cf832701da0dca017c7a5127100b60ed8201005a00040768307161900b61008027000e0c1c29c80810106280442e8a42804f009c1008029060e2c1a013c027005310bc00040278db216c2012c3470001007e1f3808314f22ffc92587d91f763f242b1401d978605bc4aa4019846a006485b401b81ea07b40d4401983b604848c640098166184c041800913ae0062004c5290166184c041801d09d2006c00481df04660ac444990c307020e343aa80d105021cd2004c01d09d2006c292827100c202cc30980011916173c04188550b060264004801f12f6430c3a781d4803f184c0008c8b05a638340f8401b80c202cc30980011916173c04189d702f6429c158897b026a0b4c28081f1201208ac241801a803b0ebc05986130002322c2e7842f0ac20184046401b93ae05ec158814680330ac40974003804a01cc00e80031b7204842744003804a01cc014801d0036007c00190c5052e01cc01480250032012200fc02d00e6027c0938025003a00a40408083003e07d414e802f057a00d4013824303ea000470582810c6a01640dc865306be20b41d89007065a07da01ac2bd003a01cc012801f0002247470588890c6a06e41af83b5003500be0398127004a007400f8001006a00dc48e8e0b111200ba01bc02500e600a40408083003a007c0008243005e382c013c78100c6498c0e08027017100d60398906805f18d402c822080530004012816b0165009e1c6833c803701cc0134019803e0074012801b1c16016431a800106be0e0400c81cb0125009600e802500e637ac00380291c2e000412b82370a6a020c040802f075a01046ed8035006e0d34444854322ea0de40df80788083020c040804117f6050c517404182ca07f2017c1571bb6230c15f8165084a29bc0a2880713d900a66f58001046e020c1d9402580020074012816b004f001c70b4025800211c400e801f004a000c0008257046e020c040817d22ae275c039837d02461e4c7188ddb02b60f0c142802f030605ca012c001046e0074012808302fa275c039837b06ea096431083ad03de0192012c001035a06ac03a8c4880330dec00d8613048622244d68043218a006465280250afa04d4023826b09de049a012c50900de111a00ec029003a01a400f802701660dac309808300820d7c025801b06f60e041ba90bd13ae0ac4114804d26ea2224012404d8aee02cc13d81ef01f1009608480251ea2176c7ac404b86be01a40848f09052e4314001937504b6176c0128f1306fe3bba020c069004e02cc3098029003a007c08480491e1214ec14b90c50082000c9ba82b104b6176c1148f1304561d72024c083000205f4861836f01f625ea013c00108e2009a012c04d000204240124047854a3652013c02907360074013808300d2000412b82370a6a052c0d4833b0de202fc4eb817d03f218645d681af024e12fc3d8876900b5009e0008237003a007c08486d90e121f4c041802713ae010c9908f0a804f01a40008257175a049c06e80830cf607e401886d9046e14d4014839b003a007c0268109264a111c2e3817100de070c39a87e90faa0674013807121ae21cc02384c11e15011e000823702fa0dd41be837b075a096468a4029803a01a4014824d008e099469a868104d2) (ReplayFast.packedGroup 6 0x272c4c3826f10ae1b7401188cb137e12e417485590ab500d601b8001046a00d40eb91050aa6140c01d802d00bb12ec5db403b846a000402e84dd20664cd401d803d0082173c1798115012d017626e805d046a00040708abc80bb1c1c11a84dd00be1c24430805d05e5017e26e82bb0e11017611a8553042a45440098fcb1afa003406093950a3100de11a80370859016e19083ae80b314e4130405780421a1a02ac1db051d01462fb824a809b076c12a404ba596004a024ce070025011e0098ac8808b077c3e6404384664042020c65d002500f632b801280771a7c9688012805b00c4016803520c60f0493783de806b000401d83bd04de008c1238535006a075c01e87e120da1d0402082df238219141d9831b10a2214c41b87d702d2067c25a8584808300ec1f1403d80760ef430b800100760ef41378023048e00d40eb803d0bfe0c14712403d80020c143e58206807708d40d382e0806b0dbc11a8203045200d401bc6eb0c2d00d6000871f03ae069c1ab8035001e003420f88e3020e346201ac0010e3e107c3f0832f088500be0008488805b0004433402595e21e6c58a40218cc2004a00bc9090042240c1e691b88013000400b8025090e002440f81f91886314402286ef0f4d0026004802d002e00bc21883d3046a076c01b80350bf61ae48c3872d097d00de000801700120f4c36986bf005a00bc25f8133185224fa01ac001001200b400b802f086210cc1e9847d046a129c012806f090e173c19086d70db20734236884110e600d424e841f0982032a01ac0170e1100be00080b30062232c7f58101005e0b5c0ee80cf137100be0008feb08fa08d4253803102024c141e986c9086231549bd876b0a6a01bc0ed867b093a07e4173904f09261c643c781dd07820ffc65083251fba04e4566859f261e03fc5c440178012005c016c55305b10026012800901f600b40fc8c430cf611640878c50805b03ec1e981db05ce0adc31b808f0b4d0026012800905b2009e23e8235094e040c006857d0af608dc87d808906e2000401582670ee62f444f482f9168d002600084d709aa009c11b857b03b611f42be83d3046a129c004849f2002161c20e84fd0e62025c366817910ee075c09984bd0ca1009e1e9847d046a129c0ed80b30c6e184c0048026804b009416c402783e2461c24f4025989a3124173802508fa076c290813508fa08d43d884a6804b00046f58025004e38e4712850f1195009e6268c4905ce009400091b50e2a11f411a84a707a60b647238feb02024c12012cc4d18920b9c012851b05b1009671c8c4d18920b9c26a823508fa076c4c08deb00de48842538e25098a20cc40180551c16018c0049001016d007e0128c04803b004c72785711126003412f40158406069c25784928027005429880150d8e12a40008015004e3fd407e8103005a077400a828d059e007c02b86c70406074c00983b5112a33a492090cd0e0a491c00e402d8d0e0052013c0150d8e12a4000801f002a041401388e300ba107a013c0010c2e077200fc0150d8e155200ac0151872000417a801f059e107a012c339176d0076542873a803700044e589871016276200ac235003e005423e869f094a1c2435f9133002f11c416c401580361b0c00e87350002009c00c801b0d86009400e8017005a410c9058035002a18543338237005d00d6000920b1cce08e4017c7b7083e0004035870302ca2622016c00100361b0c0138da70032015c00f801d002e00b400a82b518ce22241db9145083e0c144518237190a170c4418152805b123400c40278002007c0ee83f900361b0c00e8017004e1cd438492350142107c6728c6d06920c92013c001003e07741fc801900ae14d400d86c3004a007400b823b208608f4006848d26c60f7c11b87b70e6a00b41cd850702721964537802714da13342c7806b034100b6000841f00d64134042401b800208d4882801b0e0d009e00089968037000401384a9000e007c1fc8235216a01840f1801d046e1edc29a8031004a00a439a806b1312059400d40298002107a013c01f004a1c1c33386990e09009635f8027004a1c1a013c0010d7e17b400b84a90caa21dc22380570165009600083cb0951007e0008998803b0004167899880370004465852b0b6a006c00088cb0b6a07143f487d50336067c09c89e7022640b487a839480370e6c44b40178002005c239808a8033000488a40178002487c274400b80022402004c03d0121001e00081dc800701f403b80208003009400c8017080a000400580310102006c0018a2d146a08042968a01145e316c42f82ff05da1d0424089f91415000e00b801b003200040058031000e000c602836900121712001c019000e16dc00b8001040214b400187d91f763f248238b0d171a0bfc1768ac309e62cf2001c017000649345838c9517d9001e00b83e70036001c000800b006200646128c070a5a173460a401b8032005c2028001001600c404087710d4a0ce401d80090b8d005e004801b17a22efc1008001001600c400180810106005a00dc00713c2000400580310ee20fc42e3807912aa0d1c5db400b8036020450c801b010200744ae801d0036020400f800b07d1007e00d8081000208dc19483e8803b23e400dc01b00122efc11a8027000e006c00c808302ca007c00e89550826103c7f58bba803b)) (q (ReplayFast.packedGroup 6 0x232a017ca89001900b600093048053000440f4027846a413a012c30b0019008e0018c2080430004083401f80062ffa00ec0031795006e0018b72802f000c5194015861e0032009c311001900460018bf2801f000c00083ee801b00044e58003000200344f58feb07dd0036001800105c50016000855308fa076c026937309aa0b042c3921d004e4272001c0510002000c002800d040603b444183af001a08d400181d7000a080c07689d7071215c2006c00d001e004411a8001013e1edc00181dd0392057400283890062107c09d80a700820c040a1804900262bcc1d3806902160462008c001046a003400787b7000607740e4815d000a0e24018801121fa107c09d81490082050c4fe87dd0faa04440cd4013846a000c002838900cd004611a800f000600141c48021002600440bf812d0f26309c0ab803f075a0a22008c00d0002000c0ee81c9000a00c409d801102860052008c235000a00c41c4801e801f000400181dd0392147c002400d846a00040218003000a14b444182cf01ae0e24008802f001a1e4c0078015002e109c7364017846a000416780d7085a00141c4801304861b6400b84c110d641542f7801d10f6006a00ece4d032236aa00dcdb7032239aa00bc0050042109c7384015800a008400982430db2392c72c8e57098221ac82a887b1ca9003e0008f2b139500360008005000614b4008888300860b3c06b823500020014009807d001a003c00183890042327414487c9040a208436f8e5280230014025823500020e6c00180050a5a010c216853511060b3c06b815d0712004c008807d193a006a008c235000a0e249924003846a00940028389000600442b84003846a0094002802119b21c1c025802d00460e240188013003a00a400b804f000600d400a8033006e01f401e40378002005401a804f000a00c41864015846a001401087070712012c66c802500a200a400b8013003a008c016804f00060eb435f80350cf607e410a860519420ff4414803b06f2026a001c6bf002a000c04a84ce8007000400280210026000c98c80d4802b19ec0fc8215000a00840098015000600e200ac235000a00c424291b9006e0054342404f846a000400b81d700a20094002838910ee15c201ec013075a09cc0ac80c8802f000400280250052035c009803d00ee01f400b81dc807b000400e803d2122077201ec23500020094014801d00a20014025867b03f200843838cd9005a085401183890026128421087d323de071c35682e510521dc4489870b119600f411a8001000a0e244ea89b1130e02ac02c89d8807b000400280210026035c12186d9022e122408f8607070e130402c8722805308d4000801d004a0014025867b03f20084383802d042a008c1c4803100260b3c3db802903ba424420b84a1006e00d443f858309b646d4388839307320eb413982df083e04ec08b80a700b20a8c4ab4035800a012c057802c80530074002804b0042004c014890d055e0332014c23507f2004c061801d000a008466c87070096008c1c48031064a00a401e803b01a618f43c481ff06a900a600083f9064a04e40eb8023059e1edc009801d00a200b429a8005006208b4014839b006900a611a800107f20c940eb82cf00a200b400283890062014c6af804f021a00a2029c0050042004c67d8e5103fe14f2027c001000a11cc36886de807b0fe4002802100260e541d6803b064a13c414d890c807700140108013009e056200ec23500a20014011838900620074167805303ae00f401d8290807b000401187b7000a00c43ae803d02ce09f2029c023000a00c43ae8053076600f601e802c80a70004002803100461edc191854905f2014a00ec025000a012c0108707003a186484f401d846a0144012800500421c1c02583890d2a0072012c051000a012c34d80490049014602b8004808700040e64041800a00c400f403d800a008436c80b48077000446580050062021c2a48339043209e201bc23507ae239201ac659040d009600080050062107c02982ef004a2c5a016c2350452001402580050042338c021402387a20016002870900461a6c66c805f0026163405d898501c9008e000805f006a0774005803b006e00f42a98357000200ec01a81dd006e00f4011802d05be1c7c25a91591c4900f6281836f0256017201bc0050fa100b6000803500f5001602f800b008200f42e78097000a00b4031836f004600d416f80370e3e12d47124037800201ea002c001005a018c1b7802300be00d400582cf0856019406b870500d600140ae8036805b0144031805f001600b421584a8805b0004031836f004600d4005802d06ae01ec09d830513220b7c0538e7480a300f402085cf00be002c04b805080cb10ac2564051846a000401a81dd039200f402085cf00be085400580050e0a128404e40058002018c1b78023006a077437e800500a204ec20f82df060a029c38f8e7513223892028c235000200d40ee86fd000a018c1b78023007a01042e7805f042a002c00982cf1052035c26880510b06019413f811d00d71c7c712811b1b6d0196000806306de1d7401a82cf01ae00f4172802300be09dc03286df09121c7c6db406589ee1572031c0010076010401a81dd00be154c095850300ba0734430405f846a08a411982f310c100de11a8001085a14d401a803b13b2) (q (ReplayFast.packedGroup 4 0x328427081df08fa10cc013802c800300140008003000e28645db800900620162004c0090019001e0068007001330a401a4007800e004c0084007800e004c00b4007801a077c0978007000a000429a8003005e0f9c3ee87d5001e3fac4cf815d05d200243cf812506ee2de2004c003003e0f6c00d4005802a000c00280190bbe08dc01c80088033001400a8237000635f2006c0331fd6003a002c015046e000c00c81a703ae443c010804901b6010c002803d072200340b181750075006600c83af002a08dc01c800d000617bc81c90330056376c71886e90095006600780191fd6267c00e4021a21e00ca00cc015046e14740308029004600640068039004a018410a81c9018e1214010402595823132011c1051fd60076019910f000d006601b8054802b005429d851f0392006200ac03f05b2000c55e80b280070dbc000800f1fd600cc42b803507f6011427f86a30e561b344218041002a0074011801b004a1fd40018046802b00d400986e5002a2f4c44f8ab500074b6c001402d88621da41738e6709b6016c016400380060552025c0030ca10126001859e8087000c14340418006031201fc003087100360018647001900f600185fc8077000c03640398e3e003201bc00302d900d6006800308d500ce00184be806326f400640018002) (ReplayFast.packedGroup 0 0x6001400681df025e154c005800103ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33723 : (runProg 6 (evenMask 217) (s33723,get4 s33723 0) p33723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h98 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R (R Z5099 u60 60) u124 124),Z921,Z921⟩,⟨(R u29 Z1554 29),Z5848,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6801,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1036 u88 88),(R (R Z5311 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1906 109),Z6076,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z7022,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),Z4318,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1213 24),Z5476,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2185,(R Z6371 u104 104),Z2185,Z2185⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7364 u99 99),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4731,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1396,(R Z5662 u96 96),Z1396,Z1396⟩,⟨(R u109 Z2326 109),Z6634,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),(R (R Z7770 u99 99) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3589,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z959,(R (R Z5162 u60 60) u124 124),Z959,Z959⟩,⟨(R Z1604 u96 96),(R (R Z5870 u60 60) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6836,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z256,Z3889,Z256,Z256⟩,⟨(R u24 Z1111 24),Z5340,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2019 103),Z6146,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2777,Z7165,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z381 80),(R Z4470 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1286 93),Z5526,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z6428,Z2222,Z2222⟩,⟨Z2965,Z7390,Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4794,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1419 12),(R Z5715 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2360 109),Z6684,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3274 64),(R Z7809 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3694,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z988,(R Z5211 u96 96),Z988,Z988⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5988,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2616 113),Z6871,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z286,Z4047,Z286,Z286⟩,⟨(R u24 Z1151 24),Z5404,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2051 u39 39),(R Z6204 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2820,Z7243,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4578 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1343,(R (R Z5578 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u12 Z2255 12),Z6515,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,(R Z7542 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4846 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5741 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6727,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R Z5264 u96 96),Z1004,Z1004⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨Z2673,Z6925,Z2673,Z2673⟩⟩,⟨⟨Z321,Z4183,Z321,Z321⟩,⟨(R Z1196 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2157 u34 34),(R Z6264 u104 104),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u24 Z2847 24),Z7309,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z516 12),Z4691,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1364,Z5610,Z1364,Z1364⟩,⟨(R u45 Z2303 45),(R Z6588 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3050 u124 124),(R (R Z7697 u99 99) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4895 u60 60) u124 124),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1500,Z5782,Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6759,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z5121,Z925,Z925⟩,⟨(R u29 Z1564 29),Z5853,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z6809 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3849,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1041 u88 88),Z5317,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1928,Z6086,Z1928,Z1928⟩,⟨Z2760,Z7042,Z2760,Z2760⟩⟩,⟨⟨Z353,Z4354,Z353,Z353⟩,⟨(R u24 Z1217 24),Z5493,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2199,Z6386,Z2199,Z2199⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7370 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4768,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1403,Z5693,Z1403,Z1403⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R Z7774 u99 99) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,Z5173,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5958,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6850 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3994,Z263,Z263⟩,⟨Z1131,(R Z5352 u96 96),Z1131,Z1131⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6156,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2782,(R Z7180 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z406,(R Z4519 u96 96),Z406,Z406⟩,⟨(R u93 Z1299 93),(R Z5537 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2236 u99 99),Z6436,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2971,Z7495,Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4802 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1430 12),(R Z5721 u96 96),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2364 109),Z6704,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3284 64),Z7835,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z992,(R Z5236 u96 96),Z992,Z992⟩,⟨Z1774,(R Z5998 u104 104),Z1774,Z1774⟩,⟨(R Z2649 u60 60),Z6878,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,⟨(R u24 Z1156 24),(R (R Z5412 u60 60) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2055 u39 39),Z6214,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2827 103),(R Z7259 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z491,(R (R Z4610 u60 60) u124 124),Z491,Z491⟩,⟨Z1347,(R (R Z5585 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2270,Z6524,Z2270,Z2270⟩,⟨(R Z3023 u60 60),(R Z7580 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4855 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1488 93),(R Z5746 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6734,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u24 Z1008 24),(R (R Z5274 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1838,Z6036,Z1838,Z1838⟩,⟨(R Z2679 u124 124),(R Z6963 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z329,Z4215,Z329,Z329⟩,⟨Z1200,(R Z5457 u96 96),Z1200,Z1200⟩,⟨(R Z2162 u34 34),Z6278,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u64 Z2851 64),Z7314,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z531,Z4703,Z531,Z531⟩,⟨Z1380,Z5623,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6602 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7705 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4901 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5788,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2500 49),(R Z6770 u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R Z5138 u96 96),Z931,Z931⟩,⟨(R u29 Z1568 29),Z5859,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z6814,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5323,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6094,Z1948,Z1948⟩,⟨Z2768,(R Z7087 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z359 24),Z4406,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1221 24),(R (R Z5503 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2210,Z6408,Z2210,Z2210⟩,⟨(R u113 Z2927 113),(R Z7374 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4774,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1408,(R (R Z5699 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z6662,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3260 u128 128),(R Z7784 u99 99),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R (R Z5184 u60 60) u124 124),Z972,Z972⟩,⟨(R u98 Z1750 98),Z5968,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2589 49),(R Z6857 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z271,Z4023,Z271,Z271⟩,⟨(R Z1142 u88 88),(R Z5368 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,Z6180,Z2041,Z2041⟩,⟨(R Z2810 u39 39),(R Z7207 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4539 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,(R (R Z5548 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2240 u99 99),(R Z6498 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2989,Z7516,Z2989,Z2989⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4810 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5732 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2386 45),Z6717,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z996 24),Z5249,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1789,Z6006,Z1789,Z1789⟩,⟨(R Z2653 u60 60),Z6901,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z294,Z4151,Z294,Z294⟩,⟨Z1186,(R (R Z5416 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6228,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,(R Z7267 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z504,(R (R Z4662 u60 60) u124 124),Z504,Z504⟩,⟨Z1353,(R (R Z5595 u60 60) u124 124),Z1353,Z1353⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6573 u99 99),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3042,(R Z7605 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z767,(R (R Z4865 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1492 93),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u64 Z2452 64),Z6748,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3432⟩⟩,⟨⟨⟨Z164,Z3797,Z164,Z164⟩,⟨Z1019,Z5298,Z1019,Z1019⟩,⟨(R u98 Z1858 98),Z6052,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2713 113),Z6986,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4239,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1205 24),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u98 Z2171 98),Z6350,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z7344 u99 99),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z555,(R (R Z4711 u60 60) u124 124),Z555,Z555⟩,⟨Z1385,(R (R Z5644 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2318 109),(R Z6610 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R Z7709 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5067,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),Z6774,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R (R Z5145 u60 60) u96 96) u124 124),Z936,Z936⟩,⟨(R u93 Z1592 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6832,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5330,Z1095,Z1095⟩,⟨(R u98 Z1967 98),Z6128,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2773,(R (R Z7137 u99 99) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z366,(R Z4426 u96 96),Z366,Z366⟩,⟨Z1254,(R Z5510 u96 96),Z1254,Z1254⟩,⟨Z2214,(R Z6420 u104 104),Z2214,Z2214⟩,⟨(R u113 Z2939 113),Z7383,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4784,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1412,(R Z5708 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3267 64),(R Z7801 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,Z5192,Z983,Z983⟩,⟨(R u98 Z1754 98),Z5978,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2603 113),(R Z6861 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z4035,Z282,Z282⟩,⟨Z1146,(R (R Z5379 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2045,Z6192,Z2045,Z2045⟩,⟨(R u103 Z2816 103),(R Z7239 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z459,(R Z4550 u96 96),Z459,Z459⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨(R u12 Z2246 12),(R Z6504 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u124 124),(R Z7534 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4822,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),(R Z5736 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R Z6723 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1000 24),(R Z5259 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z6014,Z1824,Z1824⟩,⟨Z2664,Z6911,Z2664,Z2664⟩⟩,⟨⟨Z298,Z4171,Z298,Z298⟩,⟨Z1192,(R Z5432 u96 96),Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z6252,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z7278,Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),Z4678,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1357,(R Z5602 u96 96),Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z6580 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3046 u124 124),(R Z7610 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4886 u60 60) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1496 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6755 u99 99),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3451⟩⟩,⟨⟨⟨Z179,Z3813,Z179,Z179⟩,⟨Z1029,(R (R Z5307 u60 60) u124 124),Z1029,Z1029⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6068 u99 99),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2731,(R Z7004 u99 99),Z2731,Z2731⟩⟩,⟨⟨Z340,Z4251,Z340,Z340⟩,⟨(R u24 Z1209 24),Z5466,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2178,(R Z6366 u99 99),Z2178,Z2178⟩,⟨(R u24 Z2859 24),Z7349,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4722 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1391,(R (R Z5651 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z6620 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3201,Z7716,Z3201,Z3201⟩⟩,⟨⟨Z906,(R (R Z5085 u60 60) u124 124),Z906,Z906⟩,⟨(R u93 Z1534 93),Z5839,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R Z5112 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1555 29),Z5849,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6802,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u76 76),Z3843,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1037 u88 88),Z5312,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6078,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z7024,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),(R Z4326 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1214 24),Z5477,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2189,(R Z6372 u104 104),Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7365 u99 99),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z564,Z4755,Z564,Z564⟩,⟨Z1400,(R (R Z5669 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z6636,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (R Z7771 u99 99) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z960,Z5163,Z960,Z960⟩,⟨(R u64 Z1619 64),Z5871,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2575,Z6837,Z2575,Z2575⟩⟩,⟨⟨Z257,Z3892,Z257,Z257⟩,⟨Z1114,(R Z5341 u96 96),Z1114,Z1114⟩,⟨(R u103 Z2023 103),Z6148,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2778,Z7174,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z384 80),(R Z4471 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1287 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6430,Z2225,Z2225⟩,⟨(R Z2967 u60 60),Z7490,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4795,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1421 12),(R Z5716 u96 96),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2361 109),Z6692,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3278 64),(R Z7810 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3707,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,(R (R Z5219 u60 60) u124 124),Z989,Z989⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5994 u99 99),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2626 u99 99),Z6872,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z287,Z4123,Z287,Z287⟩,⟨(R u24 Z1152 24),(R (R Z5405 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2052 u39 39),Z6207,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2821 103),Z7244,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4579 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1344,(R (R Z5581 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u12 Z2257 12),Z6516,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3011,(R Z7543 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R Z746 u16 16),(R Z4849 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5742 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z6728,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1005,Z1005⟩,⟨Z1835,Z6024,Z1835,Z1835⟩,⟨(R Z2675 u124 124),Z6926,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4187,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),Z5449,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2158 u34 34),Z6270,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u64 Z2848 64),(R Z7311 u99 99),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4695,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1368,Z5612,Z1368,Z1368⟩,⟨(R u45 Z2306 45),(R Z6590 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,(R Z7698 u99 99),Z3051,Z3051⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R Z4898 u60 60) u124 124),(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u29 Z1501 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z6765,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R Z5124 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1565 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z6810 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3854,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u29 Z1044 29),Z5318,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6088,Z1940,Z1940⟩,⟨Z2762,(R Z7045 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z354,(R (R Z4358 u60 60) u124 124),Z354,Z354⟩,⟨(R u24 Z1218 24),Z5495,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2204,Z6390,Z2204,Z2204⟩,⟨Z2893,(R Z7371 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z573 12),Z4770,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1404,Z5694,Z1404,Z1404⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,(R Z7776 u99 99),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5174,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5960,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6851 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,(R Z4006 u96 96),Z267,Z267⟩,⟨Z1138,Z5353,Z1138,Z1138⟩,⟨(R (R u103 Z2027 103) u104 104),Z6164,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2783,Z7181,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),(R Z4527 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R Z5538 u96 96),Z1304,Z1304⟩,⟨(R Z2237 u99 99),Z6440,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2978,Z7499,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4804,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1435 u60 60),(R (R (R Z5722 u60 60) u96 96) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2365 109),Z6713,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7838,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,(R (R Z5244 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1786 u39 39),(R Z5999 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2650 u60 60),Z6884,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z291,Z4139,Z291,Z291⟩,⟨(R u24 Z1157 24),Z5413,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2083,Z6216,Z2083,Z2083⟩,⟨Z2828,(R Z7260 u99 99),Z2828,Z2828⟩⟩,⟨⟨Z492,(R (R Z4611 u60 60) u124 124),Z492,Z492⟩,⟨Z1348,(R Z5587 u96 96),Z1348,Z1348⟩,⟨Z2273,Z6528,Z2273,Z2273⟩,⟨Z3037,Z7582,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4856 u60 60) u96 96) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z6735,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3793,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1009,Z5279,Z1009,Z1009⟩,⟨(R Z1840 u34 34),Z6038,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2680 u124 124),(R Z6983 u99 99),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4227,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1202 24),(R Z5458 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u98 Z2164 98),Z6280,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2852,Z7321,Z2852,Z2852⟩⟩,⟨⟨Z550,Z4707,Z550,Z550⟩,⟨Z1381,Z5632,Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R Z6604 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7706 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4902 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5797,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2502 49),(R Z6771 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5139 u96 96),Z932,Z932⟩,⟨(R u29 Z1569 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6815,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1949 u34 34),Z6096,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2769,(R Z7120 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z360,(R (R Z4410 u60 60) u124 124),Z360,Z360⟩,⟨(R u24 Z1224 24),Z5504,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2211,(R Z6414 u99 99),Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R Z7375 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4778,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1409,(R (R Z5702 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z6664,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3261 u128 128),(R Z7789 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,(R (R Z5187 u60 60) u124 124),Z979,Z979⟩,⟨(R u98 Z1751 98),Z5974,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2590 49),(R Z6858 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,Z4030,Z276,Z276⟩,⟨(R Z1143 u88 88),(R Z5369 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2042,Z6184,Z2042,Z2042⟩,⟨(R Z2811 u39 39),Z7210,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5567,Z1323,Z1323⟩,⟨(R Z2241 u99 99),(R Z6500 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2990,Z7517,Z2990,Z2990⟩⟩,⟨⟨(R Z693 u16 16),(R Z4815 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5733 u96 96),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),Z6718,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,Z5253,Z997,Z997⟩,⟨(R Z1791 u39 39),Z6008,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2654 u60 60),Z6906,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z295,Z4155,Z295,Z295⟩,⟨Z1187,(R Z5420 u96 96),Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z6238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),(R Z7268 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4663 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1354,(R Z5598 u96 96),Z1354,Z1354⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6574 u99 99),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3043,(R Z7606 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z776,Z4867,Z776,Z776⟩,⟨(R u93 Z1493 93),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z6750,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3433⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨(R u98 Z1859 98),Z6058,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2714 113),Z6990,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R (R Z4242 u60 60) u124 124),Z334,Z334⟩,⟨(R u24 Z1206 24),(R Z5462 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2174,Z6352,Z2174,Z2174⟩,⟨(R u24 Z2856 24),(R Z7345 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z556,Z4715,Z556,Z556⟩,⟨Z1388,(R (R Z5647 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2319 109),(R Z6612 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3169 64),(R Z7710 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5070 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6776,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5147 u96 96),Z941,Z941⟩,⟨(R u93 Z1593 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z6833,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1096 24),Z5335,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1968 98),(R Z6134 u99 99),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2774,(R Z7147 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u24 Z369 24),Z4442,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1255 29),Z5516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z6422,Z2218,Z2218⟩,⟨Z2942,Z7384,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4785,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1413,(R Z5712 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3268 64),(R Z7803 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z984,Z5194,Z984,Z984⟩,⟨(R u98 Z1755 98),Z5979,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2605 113),Z6863,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,(R (R Z4038 u60 60) u124 124),Z283,Z283⟩,⟨(R Z1147 u88 88),Z5388,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2046,(R Z6198 u99 99),Z2046,Z2046⟩,⟨Z2817,(R Z7240 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z460 12),(R Z4551 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1335,Z5573,Z1335,Z1335⟩,⟨Z2247,Z6508,Z2247,Z2247⟩,⟨(R Z2995 u124 124),(R Z7539 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4823 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1473 29),(R Z5737 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6724,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1001 24),(R Z5261 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨Z2666,Z6912,Z2666,Z2666⟩⟩,⟨⟨Z299,Z4175,Z299,Z299⟩,⟨Z1193,Z5434,Z1193,Z1193⟩,⟨(R Z2133 u97 97),(R Z6258 u99 99),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2844 24),Z7284,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z511 u76 76),Z4679,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1358,(R Z5603 u96 96),Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R Z6582 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3047 u124 124),Z7613,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z818 80),Z4890,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1497 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z6756 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩⟩,⟨⟨⟨Z180,Z3821,Z180,Z180⟩,⟨Z1030,Z5308,Z1030,Z1030⟩,⟨Z1871,(R Z6070 u104 104),Z1871,Z1871⟩,⟨Z2734,(R Z7006 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z4254,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1210 24),Z5467,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u98 Z2179 98),(R Z6368 u99 99),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u64 (R u24 Z2860 24) 64),Z7350,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4723 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1392,(R Z5657 u96 96),Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R Z6624 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),Z7724,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z907,Z5089,Z907,Z907⟩,⟨(R u93 Z1535 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6797 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z923,(R Z5116 u96 96),Z923,Z923⟩,⟨(R u29 Z1556 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6804,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3845,Z190,Z190⟩,⟨(R Z1038 u88 88),Z5313,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6080,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2755,Z7025,Z2755,Z2755⟩⟩,⟨⟨(R u103 Z346 103),Z4330,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1215 24),(R (R Z5478 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2197,Z6378,Z2197,Z2197⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7366 u99 99),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4761,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1401,Z5674,Z1401,Z1401⟩,⟨Z2329,Z6640,Z2329,Z2329⟩,⟨Z3211,(R (R Z7772 u99 99) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,Z5164,Z962,Z962⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5872 u60 60) u124 124),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u49 Z2576 49),(R (R Z6848 u99 99) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z3979,Z261,Z261⟩,⟨Z1127,Z5345,Z1127,Z1127⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6150,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2780,Z7177,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4502 u60 60) u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1292 93),(R Z5535 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2231,Z6432,Z2231,Z2231⟩,⟨(R Z2968 u60 60),(R Z7492 u99 99),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4796 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1425 12),(R Z5718 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2362 109),Z6694,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3279 64),(R Z7813 u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u24 Z990 24),(R Z5224 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5996 u99 99),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2628,Z6875,Z2628,Z2628⟩⟩,⟨⟨Z288,Z4130,Z288,Z288⟩,⟨(R u24 Z1154 24),Z5408,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2053 u39 39),Z6210,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2822,Z7245,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z475 12),Z4583,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1345,Z5582,Z1345,Z1345⟩,⟨(R u12 Z2260 12),Z6520,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3018,(R Z7544 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z747 u16 16),(R Z4853 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5743 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z6731,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1006 24),(R Z5266 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1836,Z6030,Z1836,Z1836⟩,⟨(R Z2676 u124 124),(R Z6950 u99 99),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4207,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1198 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨(R u64 (R u24 Z2849 24) 64),(R Z7312 u104 104),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4698 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1369,(R (R Z5614 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R Z6592 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7700 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z4899,(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u29 Z1502 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6766,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z5132,Z927,Z927⟩,⟨(R u29 Z1566 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z6812,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3855,Z194,Z194⟩,⟨(R u93 Z1070 93),Z5321,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u34 34),Z6090,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2763,Z7057,Z2763,Z2763⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4359 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1219 24),(R (R Z5496 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2207,Z6392,Z2207,Z2207⟩,⟨(R u49 Z2895 49),(R Z7372 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4772,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1406,(R (R Z5695 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3258 u128 128),(R Z7777 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R (R Z5175 u60 60) u124 124),Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5962,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6853 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z269,(R Z4007 u96 96),Z269,Z269⟩,⟨Z1139,(R (R Z5360 u60 60) u124 124),Z1139,Z1139⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6172,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2785,Z7183,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),(R Z4535 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1307,Z1307⟩,⟨Z2238,Z6442,Z2238,Z2238⟩,⟨Z2979,(R Z7514 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4807,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,(R Z5723 u96 96),Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6714,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z7844,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z994 24),(R Z5247 u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1787 u39 39),(R Z6000 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩⟩,⟨⟨Z292,Z4143,Z292,Z292⟩,⟨(R u24 Z1158 24),Z5414,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2084 45),Z6220,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R Z7265 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z502,Z4619,Z502,Z502⟩,⟨Z1349,Z5592,Z1349,Z1349⟩,⟨Z2279,(R (R Z6570 u99 99) u104 104),Z2279,Z2279⟩,⟨Z3038,(R (R Z7597 u99 99) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z757 80),Z4862,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1490 93),(R Z5748 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6737,Z2435,Z2435⟩,Z3384⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3794,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1017,(R (R Z5282 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1843,Z6046,Z1843,Z1843⟩,⟨(R u49 Z2682 49),(R Z6984 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z4235,Z331,Z331⟩,⟨(R u24 Z1203 24),(R Z5459 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2165,Z6284,Z2165,Z2165⟩,⟨(R u24 Z2853 24),(R Z7323 u99 99),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z551,(R (R Z4709 u60 60) u124 124),Z551,Z551⟩,⟨Z1383,(R (R Z5635 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R Z6606 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7707 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5060,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5799 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z6772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z5141 u96 96),Z933,Z933⟩,⟨(R u93 Z1590 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R Z6830 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5325,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1956 98),Z6106,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2771,Z7121,Z2771,Z2771⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4411 u60 60) u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1226 24),(R (R Z5506 u60 60) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2212,(R Z6416 u99 99),Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z7378,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4779,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1410,(R (R Z5705 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z6666,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,(R Z7797 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R (R Z5190 u60 60) u124 124),Z980,Z980⟩,⟨(R u98 Z1752 98),Z5976,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2591 49),(R Z6859 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,Z4031,Z277,Z277⟩,⟨(R Z1144 u88 88),(R (R (R Z5370 u60 60) u96 96) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2043,Z6190,Z2043,Z2043⟩,⟨(R Z2812 u39 39),Z7216,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5568,Z1327,Z1327⟩,⟨Z2242,(R Z6502 u104 104),Z2242,Z2242⟩,⟨Z2991,(R (R Z7531 u99 99) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z694 u16 16),Z4820,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5734 u96 96),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2395 45),Z6720,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z998,Z5254,Z998,Z998⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨Z2660,(R Z6908 u99 99),Z2660,Z2660⟩⟩,⟨⟨Z296,Z4162,Z296,Z296⟩,⟨Z1190,Z5426,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),(R Z7269 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z507 u76 76),Z4667,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1355,(R Z5599 u96 96),Z1355,Z1355⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6576 u99 99),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3044,(R Z7607 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4873 u60 60) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1494 93),(R Z5752 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2468 80),Z6751,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3434⟩⟩,⟨⟨⟨Z174,Z3800,Z174,Z174⟩,⟨Z1024,(R (R Z5300 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u98 Z1860 98),Z6060,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2719 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4243 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1207 24),(R Z5463 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u98 Z2176 98),Z6358,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u64 Z2857 64),Z7346,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z557,Z4718,Z557,Z557⟩,⟨Z1389,Z5648,Z1389,Z1389⟩,⟨(R u109 Z2320 109),(R Z6616 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3170 64),Z7713,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z883,Z5075,Z883,Z883⟩,⟨(R u93 Z1532 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6777,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,Z5150,Z957,Z957⟩,⟨(R u93 Z1594 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6834,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨(R u24 Z1107 24),Z5336,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1969 98),(R Z6136 u99 99),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2775,(R Z7149 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4458 u60 60) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1278,(R (R Z5518 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2219,Z6424,Z2219,Z2219⟩,⟨Z2946,Z7385,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4788 u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1414,(R Z5713 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6680,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3272 64),(R Z7805 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3689,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z985,(R Z5197 u96 96),Z985,Z985⟩,⟨(R u98 Z1756 98),Z5980,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2612 113),Z6864,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,(R (R Z4039 u60 60) u124 124),Z284,Z284⟩,⟨Z1148,Z5399,Z1148,Z1148⟩,⟨Z2049,(R Z6200 u99 99),Z2049,Z2049⟩,⟨Z2818,Z7241,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z462 12),Z4563,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1336,(R (R Z5574 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u12 Z2249 12),Z6510,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),(R Z7540 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z722,Z4831,Z722,Z722⟩,⟨(R u29 Z1476 29),(R Z5739 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),Z6725,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1002 24),(R Z5262 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1826,Z6018,Z1826,Z1826⟩,⟨Z2667,Z6921,Z2667,Z2667⟩⟩,⟨⟨Z300,(R (R Z4178 u60 60) u124 124),Z300,Z300⟩,⟨Z1194,Z5436,Z1194,Z1194⟩,⟨Z2136,(R Z6260 u99 99),Z2136,Z2136⟩,⟨(R u64 Z2845 64),Z7285,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R (R Z4682 u60 60) u124 124),Z512,Z512⟩,⟨Z1359,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R Z6584 u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u124 124),Z7618,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R Z4891 u60 60) u124 124),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1498 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z6757,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3454⟩⟩,⟨⟨⟨Z183,Z3823,Z183,Z183⟩,⟨Z1031,Z5309,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6074,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2748,(R Z7011 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4302 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1211 24),(R (R Z5470 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u98 Z2180 98),(R Z6369 u104 104),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2867,Z7351,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4726 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1394,(R Z5658 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),Z7725,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z908,Z5092,Z908,Z908⟩,⟨(R u93 Z1536 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2517 113),(R Z6798 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5117,Z924,Z924⟩,⟨(R u29 Z1557 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6807,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3847,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1040 u88 88),(R Z5316 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2757,Z7029,Z2757,Z2757⟩⟩,⟨⟨Z347,Z4334,Z347,Z347⟩,⟨(R u24 Z1216 24),(R (R Z5491 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2198,Z6382,Z2198,Z2198⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7367 u99 99),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4765 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1402,(R (R Z5690 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u45 Z2330 45),Z6648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3216 64),(R (R Z7773 u99 99) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,Z5172,Z967,Z967⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5954,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2577 49),(R Z6849 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,Z3990,Z262,Z262⟩,⟨Z1128,(R (R Z5349 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6154,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2781,(R Z7179 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4503 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1293 93),(R Z5536 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2234,Z6434,Z2234,Z2234⟩,⟨(R Z2970 u60 60),(R Z7493 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4799,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1427 12),(R Z5719 u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2363 109),Z6696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3280 64),Z7825,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z991,(R (R Z5232 u60 60) u124 124),Z991,Z991⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5997 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2647,Z6876,Z2647,Z2647⟩⟩,⟨⟨Z289,Z4131,Z289,Z289⟩,⟨(R u24 Z1155 24),(R (R Z5409 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2054 u39 39),Z6212,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z7257 u99 99) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z478,Z4587,Z478,Z478⟩,⟨Z1346,(R (R Z5584 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2269,Z6522,Z2269,Z2269⟩,⟨(R Z3020 u60 60),Z7559,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4854 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6732,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3761,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1007 24),(R Z5267 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1837,Z6034,Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R Z6951 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,(R Z4211 u96 96),Z328,Z328⟩,⟨(R Z1199 u88 88),(R Z5455 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2160 u34 34),Z6274,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u24 Z2850 24),Z7313,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4699 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1370,Z5618,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z6596 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7703 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4900,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2499 49),Z6768,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,(R (R Z5135 u60 60) u124 124),Z930,Z930⟩,⟨(R u29 Z1567 29),Z5858,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z6813,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5322,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u34 34),Z6092,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2764,Z7082,Z2764,Z2764⟩⟩,⟨⟨Z357,(R Z4379 u96 96),Z357,Z357⟩,⟨(R u24 Z1220 24),(R (R Z5500 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2209,Z6394,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7373 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4773 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1407,Z5696,Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z6660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3259 u128 128),(R Z7782 u99 99),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5180 u60 60) u124 124),Z971,Z971⟩,⟨(R u98 Z1749 98),Z5966,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2588 49),(R Z6856 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z4010,Z270,Z270⟩,⟨Z1140,(R Z5366 u96 96),Z1140,Z1140⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6178,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2787,(R Z7206 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4538 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R Z5541 u96 96),Z1321,Z1321⟩,⟨(R Z2239 u99 99),Z6444,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2982,Z7515,Z2982,Z2982⟩⟩,⟨⟨Z671,Z4809,Z671,Z671⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5724 u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2385 45),Z6715,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7846,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z995 24),Z5248,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1788 u39 39),Z6002,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u60 60),(R Z6893 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z293,(R Z4147 u96 96),Z293,Z293⟩,⟨Z1167,(R (R Z5415 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z6224,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2830 103),(R Z7266 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z503,Z4659,Z503,Z503⟩,⟨Z1350,Z5594,Z1350,Z1350⟩,⟨(R Z2290 u76 76),(R (R Z6572 u99 99) u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3041,(R Z7599 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z758 80),Z4863,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1491 93),(R Z5749 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2443 64),(R Z6740 u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3795,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1018,(R (R Z5295 u60 60) u124 124),Z1018,Z1018⟩,⟨(R Z1844 u34 34),Z6050,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2708 113),Z6985,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4238,Z332,Z332⟩,⟨(R u24 Z1204 24),(R Z5460 u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u98 Z2170 98),Z6288,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u64 Z2854 64),(R Z7324 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z554,(R (R Z4710 u60 60) u124 124),Z554,Z554⟩,⟨Z1384,(R (R Z5640 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2317 109),(R Z6608 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7708 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5062 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z6773,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5144 u96 96),Z934,Z934⟩,⟨(R u93 Z1591 93),Z5862,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R Z6831 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R Z5329 u96 96),Z1091,Z1091⟩,⟨(R u98 Z1957 98),Z6120,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2772,Z7126,Z2772,Z2772⟩⟩,⟨⟨(R u24 Z365 24),Z4422,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1227 24),(R (R Z5507 u60 60) u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2213,(R Z6418 u104 104),Z2213,Z2213⟩,⟨(R u113 Z2934 113),Z7379,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4781 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1411,(R (R Z5706 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z6668,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3266 64),(R Z7798 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3656,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z981,(R (R Z5191 u60 60) u124 124),Z981,Z981⟩,⟨(R u98 Z1753 98),Z5977,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2602 113),(R Z6860 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z4034,Z281,Z281⟩,⟨(R Z1145 u88 88),Z5378,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,Z6191,Z2044,Z2044⟩,⟨Z2815,(R Z7219 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z455,(R Z4547 u96 96),Z455,Z455⟩,⟨Z1328,(R (R Z5569 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2243,(R Z6503 u104 104),Z2243,Z2243⟩,⟨(R Z2993 u124 124),(R Z7533 u99 99),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4821,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z5735 u60 60) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2398 45),(R Z6722 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,(R (R Z5255 u60 60) u124 124),Z999,Z999⟩,⟨Z1823,Z6012,Z1823,Z1823⟩,⟨Z2661,(R Z6909 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z297,Z4163,Z297,Z297⟩,⟨Z1191,Z5427,Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,(R Z7270 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R Z508 u76 76),Z4671,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1356,(R Z5601 u96 96),Z1356,Z1356⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6578 u99 99),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3045,(R Z7609 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z807 80),Z4883,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1495 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2474 80),Z6753,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3439⟩⟩,⟨⟨⟨Z177,Z3811,Z177,Z177⟩,⟨Z1025,(R (R Z5304 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1864,(R Z6066 u99 99),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z7003 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4247,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1208 24),Z5464,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u98 Z2177 98),Z6360,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u64 (R u24 Z2858 24) 64),Z7348,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z558,Z4719,Z558,Z558⟩,⟨Z1390,(R (R Z5650 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2321 109),(R Z6618 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3171 64),Z7714,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z904,Z5081,Z904,Z904⟩,⟨(R u93 Z1533 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3585,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5154 u60 60) u124 124),Z958,Z958⟩,⟨(R u93 Z1595 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),Z6835,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u24 Z1108 24),(R (R Z5337 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1974 u104 104),(R Z6138 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2776,Z7158,Z2776,Z2776⟩⟩,⟨⟨Z380,(R (R Z4459 u60 60) u124 124),Z380,Z380⟩,⟨(R u93 Z1281 93),(R Z5521 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2221,Z6426,Z2221,Z2221⟩,⟨Z2953,Z7386,Z2953,Z2953⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4793,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1416 12),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2359 109),Z6682,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3273 64),(R Z7806 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R (R Z5205 u60 60) u124 124),Z986,Z986⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5986,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2614 113),Z6869,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,⟨(R u24 Z1149 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2050,(R Z6202 u104 104),Z2050,Z2050⟩,⟨(R u103 Z2819 103),Z7242,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z470 12),Z4575,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1342,Z5577,Z1342,Z1342⟩,⟨(R u12 Z2251 12),Z6512,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2998 u124 124),(R Z7541 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z724,(R (R Z4835 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1483 29),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),Z6726,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R Z5263 u96 96),Z1003,Z1003⟩,⟨Z1827,Z6020,Z1827,Z1827⟩,⟨Z2670,(R Z6924 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z308,(R (R Z4179 u60 60) u124 124),Z308,Z308⟩,⟨(R Z1195 u88 88),Z5438,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R Z6262 u104 104),Z2152,Z2152⟩,⟨Z2846,Z7307,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4683 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1360,(R Z5607 u96 96),Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R Z6586 u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),Z7625,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4894,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1499 93),Z5781,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),Z6758,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3455⟩⟩,⟨⟨⟨Z186,Z3825,Z186,Z186⟩,⟨Z1035,(R (R Z5310 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u109 Z1905 109),Z6075,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,(R Z7013 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z343,Z4314,Z343,Z343⟩,⟨(R u24 Z1212 24),Z5474,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u98 Z2182 98),(R Z6370 u104 104),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7362 u99 99) u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4727 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1395,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2325 109),Z6632,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),(R (R Z7769 u99 99) u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z920,Z5093,Z920,Z920⟩,⟨Z1553,(R (R Z5847 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6800,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33723 ok33723)

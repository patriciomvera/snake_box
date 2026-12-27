import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s33868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1108015258624950376) (lf 90117)) (node (lf 8486285992611741450374) (lf 7527055302971760164908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 90166933094427) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 972855590743834638) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 117659958689846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 1130522267014070342) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 8781388851895389683734) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670547) (lf 11677491246) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 9298167936022699835476) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 6051198663690790535176) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 972867685371740196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 7527046288075924013086) (lf 14832345229) (lf 14832345229)) (node (lf 516147) (lf 1130493675953225742) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 9003074032256896827400) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 135247849914416) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 8855337969871575646252) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933703852103) (lf 972868789379727398) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 7969669061156398088212) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3539307) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 117661166649416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 129750627352656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773452463) (lf 9002839852772854530070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 14228414548) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508519) (lf 85221278351368) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 8707538817509052563464) (lf 5973401685) (lf 5973401685)) (node (lf 65428660084791) (lf 828753594659766310) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1843359) (lf 123155906297886) (lf 1843359) (lf 1843359)) (node (lf 1400987) (lf 1107970730014720014) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 9076536751577721241612) (lf 14832803997) (lf 14832803997)) (node (lf 8523849841) (lf 8781623057767711047736) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 101166412513416) (lf 116559910174766) (lf 101166412513416) (lf 101166412513416)) (node (lf 118760746303624) (lf 10402529328) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726091) (lf 1062930883168043028) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593097067773902854) (lf 3506557) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695688745) (lf 16912449614) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564368595) (lf 1130538760896692312) (lf 14564368595) (lf 14564368595)) (node (lf 62129722695761) (lf 8781713111068560949270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675913) (lf 116553870327875) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669463) (lf 1098963530357309448) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 7969741112153366380552) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913385) (lf 972868785957175334) (lf 7986913385) (lf 7986913385))) (node (node (lf 95119098552453) (lf 783718699374067752) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091053) (lf 1130538756333289492) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 972854492306014220) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 1107994367903793222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 101165472284728) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1107966880113098772) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 139654889193596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1108016360619688046) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 1062939679261065252) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 109961632350236) (lf 237595) (lf 237595)) (node (lf 3825655861) (lf 1130512367516958732) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 7969885227341442498568) (lf 1827037) (lf 1827037)) (node (lf 860217) (lf 1062958370958917680) (lf 860217) (lf 860217))) (node (node (lf 88858040197222780681601030) (lf 7896107275837910876200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 1071941933532561430) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 738668411193950222) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 130849266532432) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 100067101294636) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 1062939682415673380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 8781623034677966864398) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1130533262130511942) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 8781397859094644441110) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 9298239994716249522262) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 666607517010395144) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 1098968476817162276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 34636696838159) (lf 100066161770526) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 1130504671069667342) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 5534689831825006821388) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 891813886658396216) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 8855392013067104190508) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933166964745) (lf 1062940781927301158) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 738671705970737172) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472325) (lf 3309935) (lf 13758472325) (lf 13758472325)) (node (lf 131403384971407) (lf 139651399532616) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 138005084799056) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788341934) (lf 891795196571336726) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 891797947497889800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288983) (lf 6789140484234552836104) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 91266444820518) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 7896125284738862252062) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 85222083657748) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 972854491231944716) (lf 1826911) (lf 1826911)) (node (lf 1024097) (lf 1071957873766760504) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 10402725936) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 7969822183543728963604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 1369155862660481064) (lf 131955623329876) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 134705007239381) (lf 138004682096744) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722499121) (lf 6789149506826970382372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972877321) (lf 963886874261880899) (lf 5972877321) (lf 5972877321)) (node (lf 105015642742935) (lf 698136016963354636) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 74772159791112) (lf 123159866687700) (lf 123159866687700)) (node (lf 974937) (lf 9076861025044543668262) (lf 974937) (lf 974937))) (node (node (lf 125905424130181) (lf 98967321215016) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228309039) (lf 85222217875478) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 9076861010750892507148) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 1071965570348154950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 117659824472116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097464460) (lf 101165472481336) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 1062930883168501780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8855401035659521736776) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 5460866824533992112136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 7305739405685070168100) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 3825639465) (lf 85221547245580) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 9076689871766028861448) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 118753162035248) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 1080956277062484008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369609417) (lf 1107970730551590934) (lf 15369609417) (lf 15369609417)) (node (lf 1990887) (lf 747675606690611214) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1099008059235991632) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 116559775957036) (lf 31339370061863) (lf 31339370061863)) (node (lf 118210990497927) (lf 91269867372582) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1107963581578412046) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3195235) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189316623) (lf 1008906378532208694) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 1130537660177088582) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 972859988790083606) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248530) (lf 100060793167926) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 6936804533563976614036) (lf 698134917183275016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 8781316786604770230280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513849524) (lf 8781623046772594769956) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960982613777399822) (lf 8855256897381701435422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 137998239399950) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 7969669056758351577100) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 972878680488017976) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1122437) (lf 3391803) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 7379517380278345973806) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 1098969578946330662) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 738671709728833556) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780147877691534) (lf 123158993305676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 138003205652568) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 1062931982679932950) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 972862740790706184) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 738665112659066888) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 9002839861568947552294) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 9371909846634584522782) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 85222083919892) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 891789697402585100) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 9076861034940148318264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 4764917767) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 963865983540903982) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132727140365) (lf 130852286480432) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930637) (lf 9002839851673342902292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206178758790) (lf 810737553593761820) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691405331) (lf 131955757547606) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 138005219033192) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 747687705076613156) (lf 7583965233) (lf 7583965233))) (node (node (lf 5973155861) (lf 92369446043676) (lf 5973155861) (lf 5973155861)) (node (lf 7010591510958326464662) (lf 738675560435449868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 7305739390291907379208) (lf 778333) (lf 778333)) (node (lf 7986683961) (lf 101162049536048) (lf 7986683961) (lf 7986683961))) (node (node (lf 6641602578041397330052) (lf 112161460944936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 891797948437413910) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 6051207674188580175886) (lf 15101321433) (lf 15101321433)) (node (lf 3244301) (lf 9076861042636729712710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 1130534360702631992) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 9076861015148939018260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190509587) (lf 783720904101576748) (lf 46731190509587) (lf 46731190509587)) (node (lf 93089501971846011145191444) (lf 8265105227498765598796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215052822) (lf 6789032397843495747592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 8707691955289546227748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 139648446742556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107974313) (lf 1130534357749841932) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 1098953083654373384) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 134148203872304) (lf 2089211) (lf 2089211))) (node (node (lf 100616656707719) (lf 8855392010868080934952) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295867525) (lf 90170355744804) (lf 14295867525) (lf 14295867525)) (node (lf 1990819) (lf 972855590743572494) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1071975465952804952) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3506479) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 138550008840236) (lf 57728185999399) (lf 57728185999399)) (node (lf 126457260597382) (lf 891803996086911014) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449927751) (lf 6124994653782087483412) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 25841409253391) (lf 9371954895824997842998) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078755400) (lf 138003205521488) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735783) (lf 828744800177422358) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 738675560167014408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 7305586267904576503816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896951) (lf 1098968476817358884) (lf 7986896951) (lf 7986896951))) (node (node (lf 14966579351) (lf 112160789856286) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 1062934733740933134) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 7305649320498383061004) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443547838) (lf 1098979471933440056) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 9371765740242601426990) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270279) (lf 101165472088112) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 9002758786880050085908) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 14227767374) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200349672429731860) (lf 1130534362850115672) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856913457) (lf 9002983967960930648086) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386419851410) (lf 17046683715) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091735) (lf 1062934733338279944) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 747672308155727880) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 972868784883367974) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88253503491431971867082756) (lf 7895981175048344272936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058221) (lf 1062934734143586324) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 9002902897670079692812) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 108858631127110) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 8265105211006091182126) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 135250333057072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 972858889278717972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155209) (lf 900805692213190684) (lf 1155209) (lf 1155209)) (node (lf 16308936883) (lf 138553498501216) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 1108015261108060268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175186156) (lf 891802890870849572) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261056277933637652) (lf 783712102304301084) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9076653869361651826838) (lf 137998104920076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 8707691939896383438856) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 1107986671322202160) (lf 7852597337) (lf 7852597337))) (node (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 1130522263792844822) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 6789140487533087719438) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 1071975465952673872) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884133) (lf 109963377180726) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 1130538758749208632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 7305649325995941199894) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687637) (lf 900814494413422636) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740197) (lf 1080981565829988430) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 6051171642093026263048) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 891802893152731172) (lf 8389566549) (lf 8389566549))) (node (node (lf 85837127663780156267462668) (lf 92369580261406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416614568) (lf 1130538755796418572) (lf 12416614568) (lf 12416614568)) (node (lf 2056395) (lf 8781623031379431981064) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 1108004263508508720) (lf 8389566573) (lf 8389566573))) (node (node (lf 127005875364007) (lf 9298239969427482083368) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358017413252) (lf 1130512369127571492) (lf 125358017413252) (lf 125358017413252)) (node (lf 7852597349) (lf 9002839848374808018958) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 9076861052532334362712) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 1108019656671527016) (lf 90119)) (node (lf 8486322021408760414342) (lf 783720898397323308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 43435608825863) (lf 90170356203556) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443613413) (lf 78072305549326) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 123157516910646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434573) (lf 108862053875782) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 9076536757075279380502) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136283283) (lf 95668451000366) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 9371954912317672259668) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 666607514862911496) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706483601589) (lf 90166933454884) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572181645) (lf 95668115193886) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007679) (lf 747682759824424974) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 9076861008551869251592) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 1099008059235991600) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 918828887218683948) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 1130522264866586662) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8707538824106122330132) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3195245) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 123158724870216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 138004547862608) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 9076626829067826954262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 137997836484616) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 9076473698983914684424) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 891803990382477350) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843357) (lf 131951999451166) (lf 1843357) (lf 1843357)) (node (lf 2056363) (lf 1130538755930636302) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 828739301008605196) (lf 16980353229) (lf 16980353229)) (node (lf 1040497) (lf 9002983986652628320312) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 101166412497032) (lf 117659421818926) (lf 101166412497032) (lf 101166412497032)) (node (lf 1663051) (lf 16844980272) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1098959680723877908) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695672361) (lf 17046683726) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771155) (lf 129752774836328) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 9076861016248450646038) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825393685) (lf 117653516173379) (lf 3825393685) (lf 3825393685)) (node (lf 100617327796375) (lf 1130537656016338952) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 747672311913824264) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986913369) (lf 8781623047872106397734) (lf 7986913369) (lf 7986913369))) (node (node (lf 125905692598437) (lf 7895990182247599030312) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091037) (lf 738675561106538518) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 8707836057283482812428) (lf 15101321375) (lf 15101321375)) (node (lf 3383707) (lf 972886378143219782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 112162266251316) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 101163324801080) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639757) (lf 8707836061681529323540) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 963880277192065096) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1130538762373087342) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 1071946878650023972) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 112160655638556) (lf 253979) (lf 253979)) (node (lf 3825655849) (lf 85221547048972) (lf 3825655849) (lf 3825655849)) (node (lf 1810643) (lf 891787499989942280) (lf 1810643) (lf 1810643)) (node (lf 729145) (lf 1071965570347876400) (lf 729145) (lf 729145))) (node (node (lf 88859811120685952419553314) (lf 8855337967672552390696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 1130534358420930582) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 8781388847497343172622) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 134148204068944) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 109962706092076) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 1071946881670430756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 9002983963562884136974) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 7896125297933001785398) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395977) (lf 1071965573368102982) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 828744798566744086) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 963869282075697204) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 85221278965768) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 7969660047360073564168) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 1107975676206120996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551816850382935736334) (lf 7527091324072197799966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 891797947900542990) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 666609716033650700) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 7969885253729721565240) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 9298239971626505338924) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 1130533259983028262) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 7305649324896429572116) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611119757) (lf 3457393) (lf 11611119757) (lf 11611119757)) (node (lf 105015105872015) (lf 13690847308) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 135250333057104) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 9076689879462610255894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 1130512367248523272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 7305649318299359805448) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 828753596270444582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 963857187447881758) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 137998641790996) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 76972793659404) (lf 6510338135) (lf 6510338135)) (node (lf 925793) (lf 1098979471933636664) (lf 925793) (lf 925793)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 139649654702126) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 16845176880) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 828743702276407316) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 3441023) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 134150821412968) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161873) (lf 7305658340891777351716) (lf 7584161873) (lf 7584161873))) (node (node (lf 5973155863) (lf 1144030862041055299) (lf 5973155863) (lf 5973155863)) (node (lf 135802505322663) (lf 698139315498287116) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647496) (lf 972852292208689160) (lf 119311374647496) (lf 119311374647496)) (node (lf 974905) (lf 891813885987192880) (lf 974905) (lf 974905))) (node (node (lf 99517413499013) (lf 7822230227550390878248) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 137998776008726) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 6051198666989325418510) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1098987168515031110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 123157382692916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139655) (lf 138001058168888) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823949) (lf 1098959680724336660) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9298239987019668127816) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 5534653800828964536328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 828752496758816804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 137998105378828) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 972852292208951304) (lf 1827027) (lf 1827027)) (node (lf 1007731) (lf 6979977264) (lf 1007731) (lf 1007731))) (node (node (lf 100617059377319) (lf 1134999473396236328) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758963845) (lf 1130538756467507222) (lf 13758963845) (lf 13758963845)) (node (lf 1892515) (lf 7969741115451901263886) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1108015258624950352) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 117659287601196) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007083520135) (lf 137999849750566) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 9003074035555431710734) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888517) (lf 3309923) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060967) (lf 8265105215404137693238) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632502292552) (lf 1107994370387132486) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 110620845065368920025317422) (lf 82470351798294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087049461892) (lf 954863182198366262) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 698136016694919176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 6124994647185017716744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 9002983975657512042532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86441664369572064459407374) (lf 9297978755151535980574) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 972862741193359374) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 6125057699778824273932) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388927) (lf 101162049732664) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 819750794927980590) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 1130537658029604902) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161833) (lf 8781388850795878055956) (lf 7584161833) (lf 7584161833))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 131955086458956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 1062968269717995608) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856946225) (lf 1071939182068891670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957911) (lf 1130522262853320712) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 8707601867903835865096) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 891803991053746214) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1466531) (lf 9371954882630858309662) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 972858891627593748) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 7969885229540465754124) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 9003083065844430651448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 1008901980485697582) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 138004682096688) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 891794095449096212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722761) (lf 819740898585133084) (lf 9597722761) (lf 9597722761)) (node (lf 7717969971) (lf 138552827412566) (lf 7717969971) (lf 7717969971)) (node (lf 16443482325) (lf 1130534364192292972) (lf 16443482325) (lf 16443482325)) (node (lf 111225344864161882050265136) (lf 8707610890496253411364) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5973155849) (lf 7822176177757792567324) (lf 5973155849) (lf 5973155849)) (node (lf 9076653869361651925158) (lf 747682759690207244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 828737103596027912) (lf 761939) (lf 761939)) (node (lf 958569) (lf 1062950674377408560) (lf 958569) (lf 958569))) (node (node (lf 8412490009117514285188) (lf 116559507521576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 1130512368188047382) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 6789077437138304417806) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 9076897071433748742214) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11342520455) (lf 3473751) (lf 11342520455) (lf 11342520455)) (node (lf 130303739125925) (lf 7822338320538517733428) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 1098979474550980664) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057627309) (lf 6125057705276382412822) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946329093) (lf 810742501865848876) (lf 1946329093) (lf 1946329093)) (node (lf 93091568025198314593337380) (lf 963886874261880910) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 7969624018563054534664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 9076626836764408348708) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 8265096193911231774748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416630964) (lf 1098963530625744908) (lf 12416630964) (lf 12416630964)) (node (lf 1728715) (lf 1107960283043332104) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 118754235842608) (lf 2056435) (lf 2056435))) (node (node (lf 127005875314855) (lf 8855401018067335692328) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369609349) (lf 137999715532836) (lf 15369609349) (lf 15369609349)) (node (lf 1089999768121016482) (lf 78072305287182) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3440927) (lf 1098997064119681112) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 729663413244969092) (lf 3522863) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57727112241161) (lf 139649520484396) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789254) (lf 1130512369261789222) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927719) (lf 675621311187435540) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537246859) (lf 3309929) (lf 10537246859) (lf 10537246859)) (node (lf 34637770711055) (lf 112163608428616) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 10402725968) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 7969822184643240591382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563219) (lf 13690830915) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424645268) (lf 1130493675550572552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 675614716265152520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 1107975676206317604) (lf 8523800663) (lf 8523800663))) (node (node (lf 8191210140077751713934) (lf 10603839518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 1071941932995690510) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 738667310071709708) (lf 15101304989) (lf 15101304989)) (node (lf 1148555359906676926) (lf 1107986671322398776) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1220741) (lf 3244349) (lf 1220741) (lf 1220741)) (node (lf 101166412513444) (lf 109962840309806) (lf 101166412513444) (lf 101166412513444)) (node (lf 13490512009) (lf 138001057775664) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 828743699055116308) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3391869) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 14362001486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1130537661385048152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211025) (lf 1062931982680129558) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870385950048390) (lf 109962102161480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505339063) (lf 1130533257969762312) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 6789149491433807593480) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 91266445082662) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88255274378863047984037892) (lf 8855211866882985787432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058205) (lf 1130533258775068692) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 972854491232206860) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 1062958370958999622) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 8855401021365870575662) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 138005219033136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 81370840432660) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9530605704) (lf 85767142006812) (lf 9530605704) (lf 9530605704)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1108015258960576620) (lf 1761367) (lf 1761367)) (node (lf 16175186156) (lf 90165322580004) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261056277933637640) (lf 98966515908636) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653868811560468630) (lf 828747552983023628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 8781478916191355863048) (lf 1007711) (lf 1007711)) (node (lf 7852597305) (lf 108857020432432) (lf 7852597305) (lf 7852597305))) (node (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 85222218334230) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 7305649321597894688782) (lf 843843) (lf 843843)) (node (lf 3408153) (lf 1098997064119550032) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490266249) (lf 3440987) (lf 13490266249) (lf 13490266249)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 108862053679174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 738672807629848598) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509573) (lf 918828892922937388) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 1135039055815114830) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 6124958618387998687240) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 8707755005684329529380) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312397) (lf 7379454321087469649950) (lf 10537312397) (lf 10537312397)) (node (lf 516157) (lf 698140415144149006) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1062924286098735112) (lf 1663131) (lf 1663131)) (node (lf 8389566525) (lf 129749620686896) (lf 8389566525) (lf 8389566525))) (node (node (lf 127005338427527) (lf 9372026945722454507560) (lf 127005338427527) (lf 127005338427527)) (node (lf 125358554284164) (lf 90170356006948) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047258149) (lf 891790796914212878) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 9076897081329353392216) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 9076870070726705397868) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 90168208719908) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 1098956382189256718) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 131953610063926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 138001997692998) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 7305658333195195957270) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 9298239993616737894484) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 6789068426640514777096) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 1062939679261327396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 783713201815928862) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 1130494775464869902) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 7969633027961332547596) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1108015258624950320) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 8265060173910305767468) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 91269867831334) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 8781325800401094754324) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246853) (lf 3244397) (lf 10537246853) (lf 10537246853)) (node (lf 96218744414351) (lf 131954818023496) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 130852286480464) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 891795194960723990) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447049751) (lf 14362632278) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 828747552714588168) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 6125057697579801018376) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 91264834207782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033680028) (lf 138549069316126) (lf 15033680028) (lf 15033680028)) (node (lf 2056347) (lf 738675560972320788) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 891789696731316236) (lf 14832738461) (lf 14832738461)) (node (lf 1040481) (lf 9076770962947600744504) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 118757658394672) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 7305739396888977145876) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593105864873598982) (lf 3359103) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124826914795126824) (lf 117661971955796) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416787) (lf 138004547862632) (lf 16443416787) (lf 16443416787)) (node (lf 7584194641) (lf 9076897045045469675542) (lf 7584194641) (lf 7584194641))) (node (node (lf 5972877333) (lf 131948912164899) (lf 5972877333) (lf 5972877333)) (node (lf 135801968418983) (lf 1107970729612066824) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 8707610875103090622472) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913337) (lf 1062940778773151782) (lf 7986913337) (lf 7986913337))) (node (node (lf 99517145063557) (lf 8264925063722461151272) (lf 99517145063557) (lf 99517145063557)) (node (lf 1135011022027194524) (lf 747682760361295894) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 17114587351) (lf 1062926485121990668) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 8781623065464292442182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 12080234548) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 138001057972280) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 8781623037976501747732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 10603749406) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 8265096218100487585864) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 1108019659154571380) (lf 65427317907527) (lf 65427317907527)) (node (lf 111830139851395719213236274) (lf 1098968476816900132) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286299) (lf 10469621788) (lf 1286299) (lf 1286299)) (node (lf 3825655849) (lf 137998105182220) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 8707754990291166740488) (lf 1810635) (lf 1810635)) (node (lf 7047159865) (lf 1098987168514752560) (lf 7047159865) (lf 7047159865))) (node (node (lf 88859811084653856798556166) (lf 8855355982071061905448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 1098963531296833558) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 9002749776382260445198) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 135247849914448) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 1098968479434702884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876133) (lf 1062927584633618446) (lf 1876133) (lf 1876133))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 8265060179407863906358) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418185) (lf 1130534361642156102) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 891795194289455126) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810733704834072708) (lf 12215148598) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702859460773) (lf 10402881584) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 666607518621007880) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980628) (lf 972867686445547556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551960965571011592206) (lf 819741998834958366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 1130512367651176462) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 7969660049559096819724) (lf 6241820701) (lf 6241820701)) (node (lf 8523800687) (lf 891813888269008952) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 98967723868206) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333810761) (lf 1071947981182058534) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 738671708118220820) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758603405) (lf 3482023) (lf 13758603405) (lf 13758603405)) (node (lf 131404458746023) (lf 116561923440716) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 138005219033168) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 972859988790345750) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 85221278613512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 738665111048454152) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 7969822193439333613606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 8265105202209998159902) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 828747553519894548) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 7969822179145682452492) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 1107986671322595384) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 900815588220796974) (lf 11745452171) (lf 11745452171)) (node (lf 128656552321162) (lf 129752774836272) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792478797) (lf 8707691946493453205524) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 16443449557) (lf 138005084799080) (lf 16443449557) (lf 16443449557)) (node (lf 7584161841) (lf 747687703466000420) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825377289) (lf 86871887822876) (lf 3825377289) (lf 3825377289)) (node (lf 135802505322647) (lf 1130484879725854732) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866687688) (lf 74773770403848) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986815065) (lf 101160438923312) (lf 7986815065) (lf 7986815065))) (node (node (lf 125906229502117) (lf 100066832859176) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 828747553654112278) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 666610815545278478) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 1107994367903989830) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020807) (lf 3359063) (lf 4899020807) (lf 4899020807)) (node (lf 90673421238057828838834188) (lf 131953475846196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806791) (lf 1062950677531951160) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823917) (lf 1107966880113295380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 9372026963314640552008) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 6051162634893771505672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 7969822192339821985828) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 466997) (lf 1062934733606715404) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 74773770665992) (lf 1827019) (lf 1827019)) (node (lf 1007723) (lf 129749620490288) (lf 1007723) (lf 1007723))) (node (node (lf 96218610196615) (lf 1144006672785195048) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369674953) (lf 747687708499165220) (lf 15369674953) (lf 15369674953)) (node (lf 1990891) (lf 747675610448707598) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 1108019656671526992) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 123156845821996) (lf 57727649128487) (lf 57727649128487)) (node (lf 126458200129735) (lf 828753601303609382) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274567) (lf 9076861011850404134926) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994319) (lf 8855401025763917086774) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226540220488) (lf 1130538759688732742) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203907735787) (lf 1107967979624464406) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957683957892) (lf 13422362659) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 698139315229851656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 675614714117668872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041811574325428) (lf 1062939679261524004) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546511) (lf 9371765731446508404766) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 85221681463310) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 738667307924226060) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 1062950674377605176) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 7896026214343152943150) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532535098593321030) (lf 1107976778201088038) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 747678907372978196) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 138552156323916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 1130533263338471512) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211049) (lf 1107967979624726550) (lf 7584211049) (lf 7584211049))) (node (node (lf 819742003734659206) (lf 16912449603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669491) (lf 85221278810120) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 8781388844198808289288) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 7969885243834116915238) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351717) (lf 6420241649148895789096) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 85222084116500) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 891789699013197836) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 9076897063737167347768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 1080959575597367342) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802504266) (lf 134150821412912) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722466349) (lf 7969885233938512265236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171597) (lf 10940022812) (lf 1171597) (lf 1171597)) (node (lf 12282405043) (lf 139652339056726) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 1130537662727225452) (lf 14832803989) (lf 14832803989)) (node (lf 16175186156) (lf 9076545771971115532324) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261038683465875464) (lf 94568469331996) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653869361651925142) (lf 1130494775330652172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 7969822176946659196936) (lf 761931) (lf 761931)) (node (lf 958553) (lf 1071957873766367280) (lf 958553) (lf 958553))) (node (node (lf 8412526037914533249156) (lf 117659019165736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 85222218137622) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 6125057700878335901710) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211535) (lf 118754235842640) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490004103) (lf 3539287) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125901) (lf 8265096207105371308084) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 1130537659237564472) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 738672805482364950) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3557007381) (lf 11544059948) (lf 3557007381) (lf 3557007381)) (node (lf 93091568025198314593337364) (lf 1080980466318344270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 630578721601978376) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679253) (lf 891802891542118436) (lf 7852679253) (lf 7852679253))) (node (node (lf 10478164998020038606868) (lf 8855392004271011168284) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717040857256) (lf 1130537656284774412) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056403) (lf 972852293282758664) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1062968266563715120) (lf 2056427) (lf 2056427))) (node (node (lf 127004935774343) (lf 8855446054063609479208) (lf 127004935774343) (lf 127004935774343)) (node (lf 125358554317000) (lf 828752501791981604) (lf 125358554317000) (lf 125358554317000)) (node (lf 1876069) (lf 1071934784022118414) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1108004263508639832) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 7527172396562072010796) (lf 31339370061861) (lf 31339370061861)) (node (lf 126458200121478) (lf 91269867634726) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798663) (lf 6789077440436839301140) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988683) (lf 3342697) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 13422411848) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 16845176912) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 828744801788035094) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691241495) (lf 1335374) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 747682759421771784) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7969669054559328321544) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 9076861023945032040484) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302685) (lf 116558836432926) (lf 1302685) (lf 1302685)) (node (lf 1466523) (lf 1130534357884059662) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 7969732107153134878732) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 972878681561825336) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 92919873962120) (lf 112161863598126) (lf 92919873962120) (lf 92919873962120)) (node (lf 119310502125705) (lf 108862053597232) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261412394) (lf 81369229557780) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365801) (lf 15033172046) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308436063486623764) (lf 1108004263508508699) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856716849) (lf 1098960780235964438) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870386419851398) (lf 963880277192015907) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 1071941932593037320) (lf 101717107859607) (lf 101717107859607)) (node (lf 794713) (lf 7305658325498614562824) (lf 794713) (lf 794713)) (node (lf 9372058511608756486326) (lf 1098969576328790054) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414891845003001860) (lf 6715398561528040243240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091061) (lf 1130534358286712852) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1062926485121794060) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 1071965570347958342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 100067638165556) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480331) (lf 1130512370469748792) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 1062930883168305172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 954852741669879836) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 138554572243056) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130538762238869612) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974510) (lf 972867685371478052) (lf 1974510) (lf 1974510))) (node (node (lf 1261056277933621256) (lf 8264952078723155656732) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1515577) (lf 1130504670935449612) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 9002839845076273135624) (lf 680011) (lf 680011)) (node (lf 7852466233) (lf 972886377069330480) (lf 7852466233) (lf 7852466233))) (node (node (lf 30239724199943) (lf 139649252048936) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 137998776467478) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 738668409583337486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 1108004263508508752) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812293645844612) (lf 3473755) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 846771849111306380) (lf 12214452278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644899552838074382) (lf 138001997496390) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 7969732112650693017622) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801187861) (lf 1080958479508570156) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 1144046255204073550) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653084887) (lf 639585920856735752) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852433461) (lf 9002902910864219226148) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861589) (lf 8855193846986918133790) (lf 12684861589) (lf 12684861589)) (node (lf 499763) (lf 1130485979371716622) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 1098953083654569992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 130849266532400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6715398561535624495238) (lf 9372080988917983051816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125358554316932) (lf 137999715794980) (lf 125358554316932) (lf 125358554316932)) (node (lf 7852630117) (lf 7969885230639977381902) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 1071986461069115496) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 9076897092324469669996) (lf 1106053)) (node (lf 1384489) (lf 7822230229749414133804) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 137999715991588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 972855591817641998) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763625100) (lf 138550679928886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434569) (lf 1062958374113345606) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 747680008495218710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 8855446079352376918102) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 7305577260705321746440) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 1071946878650286116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 85221681004558) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 639588119879991308) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 1108016358136594480) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 8855355984270085161004) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 137999850209318) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 6125057704176870785044) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988677) (lf 3162479) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971431) (lf 138551887888456) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 138004682096720) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374702) (lf 7969885235038023893014) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 1130504670667014152) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 738665108900970504) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 972868784883105830) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 139648580960286) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 1130494775867523092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 76971183046668) (lf 16980353181) (lf 16980353181)) (node (lf 1024113) (lf 1062950674377801784) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 138003205521456) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 828743700665794580) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 1369155862660497448) (lf 123159530176596) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295916693) (lf 130852286480488) (lf 14295916693) (lf 14295916693)) (node (lf 7584194609) (lf 747687701318516772) (lf 7584194609) (lf 7584194609))) (node (node (lf 3825393673) (lf 139646433083459) (lf 3825393673) (lf 3825393673)) (node (lf 135801968418967) (lf 1130538755527983112) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622493385) (lf 828737101985349640) (lf 123709622493385) (lf 123709622493385)) (node (lf 974953) (lf 1107976775717945382) (lf 974953) (lf 974953))) (node (node (lf 125906229469349) (lf 8855220874082240544808) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1098955282677825548) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 1062958370959196230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480269) (lf 1130522266074546232) (lf 15906480269) (lf 15906480269)) (node (lf 130307900154029) (lf 9002983966861419020308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 774711505823563816) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 8265105225299742343240) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 1130538762775740532) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1107975676205858852) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 116558702215196) (lf 1302683) (lf 1302683)) (node (lf 466999) (lf 972862741059141644) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 9002902895471056437256) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 1107994367903711280) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 9371864816135868874792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295867593) (lf 1130537656955863062) (lf 14295867593) (lf 14295867593)) (node (lf 1925351) (lf 9076536752677232869390) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 1071986461069115472) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 11543363628) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 1107975678689460260) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1071934784022577166) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637904994343) (lf 963870381587415094) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1098987171132375110) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 82468741185558) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954848892909928580) (lf 12214362166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702322458773) (lf 129752774959212) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8707529810309797806088) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 8707836070477622345764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777399830) (lf 8264961087021922041886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 85221681266702) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 6789077436038792790028) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 9076689898154307928120) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 100067235512366) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 1130534359494672422) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720617126) (lf 7969732111551181389844) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758734477) (lf 3506547) (lf 13758734477) (lf 13758734477)) (node (lf 131403384938639) (lf 117661435084876) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639890) (lf 118757658525784) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946281) (lf 82470352060438) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532423) (lf 16107462768) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 137997836746760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729175) (lf 7969732104954111623176) (lf 729175) (lf 729175)) (node (lf 140204310192311) (lf 828753597881057318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 8855401012569777553438) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 1130512368053829652) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 8707691942095406694412) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 8781713129760258621496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 918829986730311726) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 138004547862576) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 8781478922788425629716) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745353871) (lf 3506559) (lf 11745353871) (lf 11745353871)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (node (lf 14564368533) (lf 135250333057128) (lf 14564368533) (lf 14564368533)) (node (lf 62129454063665) (lf 7969741127546529169444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972860937) (lf 6641584557038233780252) (lf 5972860937) (lf 5972860937)) (node (lf 135801968320663) (lf 698140415009931276) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 1062924286098276360) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986815033) (lf 972878680487821360) (lf 7986815033) (lf 7986815033))) (node (node (lf 125905692565637) (lf 109962437656616) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 1130504671606538262) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 9002677718788222386190) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 9003074066341757288518) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4899282953) (lf 3408215) (lf 4899282953) (lf 4899282953)) (node (lf 90673421238059478307602444) (lf 138550545711156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 1130533261190987832) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091597) (lf 9003074038853966594068) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1946329107) (lf 92369916117032) (lf 1946329107) (lf 1946329107)) (node (lf 64324987297813) (lf 1135019264605536332) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 630578717843881992) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 828752498369429540) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 466985) (lf 1071941932861472780) (lf 466985) (lf 466985)) (node (lf 2056415) (lf 1062924286098538504) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 130849266335792) (lf 2072827) (lf 2072827))) (node (node (lf 127005338443943) (lf 8265096200508301541416) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369674957) (lf 1130494776941264932) (lf 15369674957) (lf 15369674957)) (node (lf 1925283) (lf 828740400520232974) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1062968266563846232) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 131952938975276) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661167575174) (lf 1130504672680280102) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274535) (lf 6051207677487115059220) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61026184060943) (lf 8855446061760190873654) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716473473078771784) (lf 118757658394704) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192090799) (lf 7305739397988488773654) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519248516) (lf 13422362691) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 698140414741495816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 6789077433839769534472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1071946878650482724) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 109961766567966) (lf 12819095703) (lf 12819095703)) (node (lf 1564827) (lf 137998239596558) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 6789140486433576091660) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678910) (lf 1071957873766563896) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 101716168319113) (lf 8264961095818015064110) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460473106039095304) (lf 1130538757541249062) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7047028777) (lf 8781397857995132813332) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 139651667968076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262711230546) (lf 1071975468972752984) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856913489) (lf 972859989864153110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 17046986878) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091751) (lf 137997836943368) (lf 105015777091751) (lf 105015777091751)) (node (lf 729173) (lf 9076536749378697986056) (lf 729173) (lf 729173)) (node (lf 1144050111280234678) (lf 891803992664358950) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29140078370853) (lf 94569274638376) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658900734476825231388) (lf 137998642249748) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6376054815) (lf 8707754992490189996044) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 972886377069412422) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 8855392014166615818286) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493458444) (lf 138005084799024) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68726792429613) (lf 891794097059708948) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171593) (lf 10469531676) (lf 1171593) (lf 1171593)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (node (lf 16443416725) (lf 1108015258624950299) (lf 16443416725) (lf 16443416725)) (node (lf 16175186156) (lf 828752495148138532) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261056275651919880) (lf 95667980976156) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076626847213796245654) (lf 85221546786828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 828737105206640648) (lf 1007709) (lf 1007709)) (node (lf 958521) (lf 1098979471933243440) (lf 958521) (lf 958521))) (node (node (lf 8412526040113556504708) (lf 123156577386536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 137998776270870) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 738668407435853838) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 1062968266563715152) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11342520453) (lf 3359067) (lf 11342520453) (lf 11342520453)) (node (lf 103915460010125) (lf 9298167918430513791028) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1107986673805738040) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 6789140491931134230550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704491029) (lf 11543273516) (lf 5704491029) (lf 5704491029)) (node (lf 93091568025198314593222676) (lf 1008923970718318670) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415315) (lf 8707493781512778776584) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566565) (lf 7969885242734605287460) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038606860) (lf 8855401011470265925660) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416630952) (lf 1107970729880502284) (lf 12416630952) (lf 12416630952)) (node (lf 1728667) (lf 8707836055084459556872) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1071975465952673840) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 9298167911833444024360) (lf 100617059360903) (lf 100617059360903)) (node (lf 116561924391044) (lf 891802896575283236) (lf 116561924391044) (lf 116561924391044)) (node (lf 7315726437) (lf 7969822180245194080270) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 8781713147352444665944) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 7896107278036934131756) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 137999850012710) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 675621313334919188) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758472331) (lf 3391851) (lf 13758472331) (lf 13758472331)) (node (lf 91276186993368266130636814) (lf 116561655005256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7718215763) (lf 129752774836304) (lf 7718215763) (lf 7718215763)) (node (lf 140203773485231) (lf 8707691947592964833302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 639043) (lf 5838725143) (lf 5838725143)) (node (lf 31339772698647) (lf 1130494775062216712) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 675614717875765256) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 9076870031144286797860) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100797085) (lf 117658348077086) (lf 15100797085) (lf 15100797085)) (node (lf 2056371) (lf 1098963530759962638) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 738667311682322444) (lf 16980353237) (lf 16980353237)) (node (lf 1040509) (lf 8707836081472738623544) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 11677581358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270217) (lf 138001997414448) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 972858889278455828) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3441021) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695688749) (lf 16107044942) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262711230484) (lf 1108004265991782488) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584194665) (lf 1107967979624923158) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026205551422750854) (lf 1080973872671359048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 1130534357481406472) (lf 135802102669479) (lf 135802102669479)) (node (lf 729161) (lf 747672310303211528) (lf 729161) (lf 729161)) (node (lf 974965) (lf 1107976775717748774) (lf 974965) (lf 974965))) (node (node (lf 99517413531813) (lf 7379481348182792060968) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 1130537656821645332) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1098955282677628940) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1098987168514834502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 8855256909476329340980) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980237) (lf 101160438923291) (lf 13758980237) (lf 13758980237)) (node (lf 132507057873101) (lf 1098959680724140052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 954848888547205148) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 139654083887216) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1130537662861443182) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974508) (lf 90166933192740) (lf 1974508) (lf 1974508))) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 891797947766325260) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 891787498379329544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 860249) (lf 108858631045168) (lf 860249) (lf 860249))) (node (node (lf 56628540203047) (lf 900812289685913640) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325151) (lf 1062934734277804054) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 7969732108252646506510) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 129749620686928) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 116560447045686) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 972886381565771846) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 738672809240461334) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626131) (lf 11678277678) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 8855401042256591503444) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 5534689829625983565832) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576213) (lf 9076689887159191650340) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861581) (lf 94568603549726) (lf 12684861581) (lf 12684861581)) (node (lf 499755) (lf 738675560569667598) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1107960283043528712) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 134148204068912) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486322024707362447522) (lf 95669054717996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 972867689868099620) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 891790798524825614) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1099008059235991656) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18841f087cd0f9620f444188491012102c090914aa32b02d408751938dce1cca8c8c4752306463e30c8475081146362f686a4a3170c7c8a55189835e40ba8b9c05322e5461e018807ca30b133c2a5518381861f5c42251818bc21a928a7d14f1dd545fe0f290bf858e200e85f8802a2fb0e34158517b863e079a8b5c03722d545e62828341027145de18484d10e2545d61a08376a2e744fc89690db8352436a8b8c4db0e6d132e2e984cb0a9d45be2f5801aa2db0f841939113229644b68968846a2d7119c1fc516988ca117c2be45078a0e15f28b3c047227d459637583a686970d141a583a6a2c706548794891916e22442ee5161835e080a454c8470d26220c454515f89ae0c2438950db8c3e436a8aec63f0d01456e19f8202a2b318fc35251578a1a15f28aac7491e15454e3f287f0a2a3093c1d3514f8ec63c028a6c1a90c3e0c9c0f3514b835218840f35149917a221c2e751478d8e0b1a8a2c29103c9450e423912d03c945060bd8033214544fe1f0861d09ba102a89ec0070c1244ee26683faa27305ec89bc007002244d6267810ea2671d4c784479b97fa0d04282854d02721cdc2e881970f3644c6311912f8ea6417c784512d91062022895c7471e1544a6311873d224f17b435544ff89fe13e42be5125a15a2252891c29303c942de0ca81388a3310ec85b45178a2e15ac28c512180ce413288fc4a30a29447637386090be5446e30484cd217144661939102a22f1d943ac8eeb06123c2288ac023003e366a889c61d09ce102a0ccc19921e5444644187caa21f015c03e43598c52016c20d435786ae0e4c1ac51038352440a886c2890d4d442e0d4829103ca02fc884c8070faf22c43eb51078016001c09a5105800e04da881c617009e079a18dc06108310c5e18d838b062d40be033902ea203140420a413d8ace15841ec8798827304f400881388e2b06b401a81d08e23038408646878e2a178c38846838d0e17843414811915a204287fc6fb0dfa2b2a87ec245054143ee30681d6a1f30d3c1a0823a8677131c2be433586760cd41d350f787ae0f6c10250f587aa0d42879c0e1026d3e567c98f970d5e3e52878c83d113906ee0d3802704ca06ea877c0e1022543b60848314a1d718fc34250e981c2020400d473b8dce1c4a39bc7370bd21cea873cf6d1ede1abc7b550e5835e438e3158204a1c316542cb83fc90730e1c41f8838905b22cc41650df894a1bc286ec1b10492006a861c0472185436e19081e69ff71884204c3e108113ed67da875b0eb23e927dacfb50eca3fea86cc3e100a6102a86bc2d5074d43563a287431f39434e01d810ea1a306bc31385f2a19f1aa43e250cd81d213e425750b3884a42ca865c2350c4e016410050c980e21ff63fe88b70f8d20864588820a18f18e40f286a9112942fe45a881ca16742cc85f8070a18b42b442e50c387c21024860c071108242fe45a87c4a17b1d0465650bb8862108c5954869916621a285cc43f216f00c41fd50b58be61dcc376857ca1670f840d488031082079c38f840aa1630d9c53c50af8ff642b645a8840a157069c0dd50a78ee6429a854c7d10ffd429e374857ca14b1c243c250a381c2043a850c5c907be1e6a84fc7710b8a1cbc3cc509d8f2e0cfc15c509b82c60f2c08e818ea133058c1e780bd0321425e38286ff0be5425631f908ca12716dc0b1811f031a4246276908f8f761fca3c3c5a30f0d42363b787850f0e1b9c30185f2822304440058116a11706b4017860b060e08dc0ea47b380760fda3d8c0050f661ec2844c06521111f7645987dca113143c81e508787ba1e72842c5fb0375420e1ec8796a10313442a444d3898a134c2be507f85ba0e9a83ec59d08d141ee16a8352a0f300ec83bc4d702253e6e83b8f911f261d347cd5077a0ee3f543a88fe4a0ef1d943a78fdca0eb140c20e5073802a04da838c3bd0782075a837c0e102751e763b8879ca0db06b401e801aa0d7128c2be50698c0a118c1fe5067848e09f2453c8b5114d2e6e5ce8b9b0af941968308896a0c7183401e83f8a0c322dc3fe505f8dce1ce282ec0e3074d416e01c830f0225022e0b5808a9f0f18443098f86a0b3189431682b2a087005409f47efa0861fba82bc47920ab1ef43fa50538ee21e6a828c63f0d45413e3b882050c4e18ac3ce504d8c5a1062825c62b040541260d78204a08f039c09a504581c204d2821c8c7110941060838101003540fe12382b6a07b18a420e503b8c5a107281cc1af0c5a08123e8c8b10fa1215e4638856914b22c445250378dce1c3281ac59920670ef4818c76f0f0d40be3168202a05b2214436c8c710d921663f288868f7b1ef442c480f917a203a3ddc7bb10e140ae41288b30fcd1e5e3b88796a053091c15950278bd217b435150258bbe178435150238f7e230239ac6230e6922ae3de88aaa04306c40d983a6a03f091c14142bb81720aea80ec4490af9406e3b783c10cf61e223f2c8bd0fc940660df9017877209f2411c8bd10454056290849d0975404e24e84eca0230b54807c24707720e9a447c1610b2605d23e1c7c310da13b240dc60907f51aa645a88028d4f1a9c2f386a88f831f0440d47af8f5e223c2ee4817915a205a409c8c710254036070801aa017128c26c48bb917a22ea804c8c70fdd1fde44687f6918b231c46247eb877209fa3dfc7bf0fd5) (ReplayFast.packedGroup 6 0x1bc2128c1b104a11e563b887948f331dc43cc4201835e08020ffc1af03fd06160b2818483af06b40eb41d5835a07520e9c1ad03a507f60d781fc8c931dd432447858ede1e123c1c76f0f051e063b7878085c306cc17041d1835a07420cdc16703351e263b787889e0f018c8254f038c5246c2780c3d9213d3bd63b890a09dd7019c81c4ecd8b46406a6eec04d00a63752102c39b072a0d4a05fc0bf1dea08140268ddc9c5b06bc09c80cf03f90a1e2518510817f02fc1438f029bbb46d46ee4287850e38b47804e7b846a366a143c2871e061d943a687591dd63c2c784850f0c520d0482f479b818e006a143c0bf1d9a016473d828700a23bd431684191e063c1c77580bf1cf60a1c0288ef5087a4702143cf07017e3b3402c82050f3618b48d5428185020e341434f07817e3b3402c8f071e02443c8638204a21f02fc7838f011d9a016473d80511dea431e316843d08313c1e76680bf238e455276dc43b08313b3673d8ecd1db644547804edb817e013c1028f031c5b132c895479ba29e02fc1028f032396132c78586131c5a3c1c3cd8ecd1db6413610a90c69c5b10f444ec05b1017189420c479b887a016c82644cb887a14041ac4205817e3c0c77a84cb040a107c2138f0122363c243ad87410f363baa102cf0323923b6c781820522551f2e31f867c840b472c1028eeb09963c0c77a8615017e471c28283411d9a0854863912289973c0c05f8e7b099638b40a287ca89973b6c05f8ef51e06132c21387cb913a3c02265ce7b1dea3c0c3e58ecd042a45b478584cb0bea17e48998f091e02135c37391170e25132e77a8f03042a18541f084cb107a202c8a58121221d45ae302916aa0230f548084203846a01640d790cb0c4e0a9c1568202a39702fc78185f922363c228e4c75f1e01471e02c823509fd471641e880aa28708648a151c3889211a2101c20323330cc41d35133a33202fa44ed11b2265132e7818615113a132a863c1a905261ae4863510f8816211c441889b0d9a18e2420c031087e443a3e5c0bf0f9608d402c84ff108147063b28f00a09706bc1a7904aa24b449431c51b581ae02fa265c4cb0c7105fe0bf80b6a2f70cfc1bb515f835e0cfc31581fe822f0c040be811689ff06bc27f51018c524402891d1231e0d219e45e8866a05f0f84817515b8c560cfc82f433b89aa0cea05fc0bf1db5452635a863883cf06a40f351438352185c8bd51318352463c14e9142a24744c478150e380c606bc1a790e2817f02fc88ac75f1e05366e0d78d9aa0eb16542ea502f89be102a27ec1a9224502fe27e8f01205e3c0405f841f1e06152c26691329a5b44841ab47cb840a3baa05fcd2d1e0202fc3e58e2d029a3bac0a08e7b22ea2102438c4e90abe21c4459887a8f9713f478087cb205f140442047cb9e02081477584fd1a5a1f2c73d806501c204ec1a08841a36a3c2a3e5cf03008644bc76687cb0bd2177c31491771e161d0478447cb9e0608b481780711e06185c3e5888310122fec420502fa22a44e4782c4390831366e19e902e97fb185c8a24bfb80c2107227ec4fd1e0121068a28ddc8fa7452443344fd840a3bac78180bf09fa39ec8ba912a89fb081477584fd1d9a3bd469680471e0610ac116916d1e16050471691330a171b9c304915e89fb02fc1028eeb09fa39ec19e837689fb3c0c77a861507c234b4215804709fa136c2058841116a1f141028eeb035e02fc11681411c5a142c2a1803b00e2445489c817b022e0c2478487411e1613fe315915a89fb08147828eea89971b3478142058ec23c0a0cbc6410af902fe11e84fd1cf6018c05f81838c5a41d205fcf03048613f473d823d00c606bc696822d17fa2fec77a83e10c2a10ac02384cb017e136c2a1840b108222d43e291c11c5a038401d90a3003601c488a8183010a13fa05fc4cb008e3c0c215833d00c606bc5fe8bfb027604e400a800b01c2039c0c38e2d23821f343e28197032a20f445a8ddd10921f4c8c78f070c4e081414482a7017e0e9c03f8d9b06e605fc80780b7034246e61f385488997011c781842b0c2a0f8419e8063035e46f426d840b108222d43e291c11c5a03840238bfd17f6132c27f91b9003a4454042801aa383011c781842b045a46fe0108070a37b15340d081388f371e6c78544fd9e0608f427e912f0a0244aa8ddc89b236f220c3e58070a25f019c81d44fd9a5a0504716804302323c0c121823d045a3bd41f086150856142c267803b1e0a136c2a2840b108222d43e284fd00e244540bd810f01ca06942e3851a89fb06bc781822d17f618ac27e8071222a44e40bd81a501aa43dc0cd4f059e0644ac8978f028a173c0c77a842b0c2a0f8411691b709b6102c4238883113646ec00e9115099e1ecc1fd84670bea142c78251bb9e063bd430a83e10856136c2058841116a1f141168070a3733c0c30a83e1085608b48db84db2182102a8dbcf030a96134489951b58e8e3c0a897c62b067e44ba878c7cd21e218e28d9d0f10f99142e36186388a0f142c28351b180ca143c20d51af8b3a13628d6c05b083146ae20f8418a353019c20c48a3916e228a8d3c8b50fa5469640182c4a347034414482c4a34306a48a581e5063a0a2409a919f802a03428bfc1a922fd4676266854aa337065409b482f918e20bc1c351998bea133c85c51458352084c8a2519780e2)) (q (ReplayFast.packedGroup 6 0x312272c04909be139478c8ed11d8e185436784090a9a21142e5910a9e33300409280c495c73be47658ed91b32185c03f9084916f01fc45642959cf211bc14a48b59dba051471447d593c2047c4bd435985220792002c005116a02fc87d8de106b2446c6f387411bc900160028059116622d40d580bf15c600c403e823521ee3c6423788b7217218143ea86df157d22de88484cf028622da78cc0bf118e036489990f72212050c45b84cf217218141408efb0dbe098450b412387120d6a002d115116a06ac05f8ae3009245140d4914b1e32036489990f703c201fc14883e108de030c3eb8845100e10340f48123000a00948c288b69e33452c05f88b522363c640d58ae30092036489990f700fe421423787531df1452e30b86211df1451676584231da13c6678c84231df944ce6cf84231b3142161489084916b02fc88a88b4a26317d41fc4295852a39ca45ec1e111790a560258e791cfe39d410a8294a25715ac2ea512385b603aa826d04d1dde3b2410a8ed69cef39f473f87651ced037e06f802500fe1ec288bc4d71035445602d8416a22717240cd4eff8b821752713c44901152fe65fb8bf90af92b8e73f84231cf1176e1cd835a835700c40d540c5809a432c42287d70182031403f82911b29078677c8ecb042a3b620d5c05700fa015c20b81ab017e176c06c81e1046a37647778ee91dae0134367861508de102457188450a5e21847768bfd97fa125a0f0c20704760784713846f1bc23bfc6ef854d034245e43a38de69dff378411d85cd15ce068409c83410e9a379a573c52f15cd389e77c8ddb1d963b644638ddd8c2e012c148917e917b3be46ed8ecb1db2231c30b8c050d52225431c85f722d63bea2edc20700ae105c0d580bf116a43ec88490f7046a03642ed846f1df23b2c6cc861700fe22b48ce81871dfa45e43a08efe8f73153477641e1840e07843dc88bd1bba172c2a684e48f733b1c3dc8c011c4e0c748374ddd8a7a22f23dccddd07c2375c7638d9503523fec600807f004a212418e87b901ba04ea2edd0fb21ee07842118ddd1da2176c6cf48bd917a37846ed8dd50d9e38c47fd48bd917a125c42e86a9215a444c77c8ffb1da1444e6028ecb1bba443e30a8408980b012c148861703c922f646386cf1da2188460288bd1801442e43084968837189420d51099dde108c77450fb9bc2108c6ed50f79db2108c76f504f8c2a1b3c2048e31a18a125a602c04b0522079488480c4835706ac05f4c019ff624f6896909891b311bc2edc29100fe188484241e19bb6366403f8ecb1db20a4402585db018603843eb813b100e0c740f041ab80ae01f402b893d180224f47188057082e236449e8c0501b206ac2378de10e9e379a0d5c1ab0ba61532602cc051c6343e48de4c059df21d3c77f493d91b2015c20b8a9d127a11bc6ef87651bc124f677c87651ded236602b8417180a24f446c842308de3782602c8b5180343cc0d0854c927b0d7402b8417116a24f42118e3122360c5c78c82eb14c924f602b841711b322d477c911b0eb63bf2272cddd1bbe3b7476782958c420a44146d04f1ff506ae3b083e102323b7c6f08c01180a3c6c6cf8e31009a187403f80250812211442487d7018603041468295030e04dc06e87b9035624f4272818f0fe21ed41d4816f030a236286fc44f08a63bec86ac60507f138ae01287b08fab1b3c3648f148bb73b646ed8ecb1c5636640d482910096009403f80c30faa1f5c40381e103ca0c742ed813b01ba1ec204dc09b0035389e6ee8e291b96389c859d0cb0c420a4482750a5a04e1cca84ec46f08da378a842c0c32212079245ac8b51dee108c786504f909247140f2504da09a3b7c1088ed0a09b08641158ec69c5b189c1004bfd8b961532463ced90d9e3be245ec187063a04e245bce31084638aa45ac42d08423be2459c62d083522c630f90b2915f018c71648ad8096442a450c3d92139227e30b904c91271864898488d835e413a441c04117f92206022914490ff014c8b6487d87c2444a43dc053231520fe3a090d4834f069c842483d8ede42920bac16102e9062e0b1818a8323058c0c8477d8ece1df20dcc1a7037106f60d381bc82ef05840bb417982c205e20b8c16102e105ce0b081728327058c0c9418f82c6063a0c6c163031907a60d481e883c306a40f0440b87c2102a0f2c1a903c9078e0d481e28f1f1da43c7440787c2101a206c3e108191fe641f87f88fdb20fc3f64837911a20da3f0c88d0fc11ee641e87b88f9b20f43e644a1910612823dbc8830f6d211e441884690a722b4429484f915a213a412c8b3104921e645e8878906b22f441a47b5917a1ed2428c8bd10a120ee463883a9053231c41443b791620eda430c8b110c11f3e45b87ce8f5b22d43d646e5915e1b9231ec8a10c7921e644f863c8bbb224c2ee455f9102157a43bc87b0abd218e43e855e907721dc2af483790fe157a41ac8790abd128643184a0876f20ec1db4387906e0e1a419c833070d20c641a83868f6b20c41c340058f6a00123d6c7ad00091ede3db80048f731ee400250cb8c42014c863c46f081142863128414a13f01348c7509980a6452a838c42922cd417e0d790f6a09706b487d5039835e432a80dc77321bd06ee2ff81ba9ff7014c7fd47878ede1e1a785c5bb21313c260d6907081d705a407546f18ee6) (ReplayFast.packedGroup 6 0xb541aa5133832a3b0a898c071225b433c0f2512588da430a78fcf1f1d85442e46c8d83028e05047d883051ce144263168200a1f710947f550f784263e1284ecf8511b2360c11690009e3f050473848d981b2236403d88d9040e42747d882351e923e1487b8ec3009e400430b82371e3a3724013825b034e1fec35483591c2a01540f28293200a418444b8f1f10163f447f589b98d9e108c31c48d99fd637244dc90fb11b200c421f807c91b33e1401f805b00b201547e88f4911b2385287dcf85137200c421f807d00b23d2410a9000a1ef37244dc8841213a3ec44dc8f85040e08dc11a8f1d20023d242fd825b0c2e413c3ff90611042225c7f586cf0c720b1420f842305263f4480285032141437e8928408a13b1d84800504f804e096c8555039809e0c7c0f3502f8a06445278fc9b90bf2446c8034f1b8c16075278bc5610a293c462ef84189cf700bc03e4e2b8772407a6f3c05900f9377e8008dd99ff21d6480349b9a00226e478e8ff90eb2401c3b2908b1f612ff683088970c7126e606b8feb1f0a26e47618dd91c2a3fe429e805717fa012c0268f491fa218b476d4bfd80ae377c6f3846f08e22ff47e84de7a0023fe47c2842d0d9e413c24b8fd110ba1aa46028f490eca39ec7d84de381b211a24dcc0d91371377e7c2841f08763f448008ddb88de413a4dccff91372376c0a28e709bb700c47fc9117200e1d6480049b99f0a372412d81b5050204647fc843b00f63f4428b900109be08844dc4dd9844240026e5c6cf1fd536868b0820103aa40440e94d9f8c1a07526c9c60d03a52ff640590049703185c10d81e4851b1884029829308da0a3245ac6730db1078630a842303c210223cdc2af09cb189c824427581c21e6c8794203855e38b206ec3d706a90316028902e800b09d40628005083e02fc7158ddb09ca3744028807b116a377c5fe91c71bce21f442288610406378c84e80dd1bad080e5c08b7f040605146e5830106f12ff613a88b51bbe1d8c6ec48b5887e0012272c275018a1394002843f1bbe3c1c6f3874d1bc1037635e80dc8faf1b4424a4275818a001420f80bf1b2611bc0268bfd238e036413a8f1b1b3e187403f8409108a1f5c061828920723c5c14b8ede84eb364c0028bfd018a10fc05f846f009a107c30a8409108a1f5c06c91c704ea368403f90b3018622d414490389b4336743a68da0916b3c7c3a68f1084eb22d476e408384ea190c0414bfd800a10fc6c9804d017e11bc0628059000a107c5fe8f0d1dbe01ec06c8d9f00fe42cc78b86270402458414480c30fae2114203913f09be3c6c1a78e7ea167013484f829723052ff66c98005009a02fc23780c500b2107c30a8409108a1f5c5fe90b30c4e01ec06c82010512030c03f87651b2d42ce05f846f009a001420f86150812211443080dd214b1b3c35b8ee2a07718ac1004f1985ba406a789c24f0be53bf619e8138809301242044ef79dbe1d8476b4693852e1a4a776c4d707f93ba62f3867c9c57031402c903a918f191c041c08304a122d63b2874d1dae471c773487b842221ea062c0c5000a22d421f8dde916b03143af8de0852b188c85240c5800a031414a843f1d9d0a560028d93017e0314763841f1da2013423788c681bb173424b40c5800a107c6c980bf219621143eb804d08de031414881e90186085403f80d91b3d031600280c5087e3b72062c005083e364c05f90cb1092471476f804d07fe031414a91431dae14743a687591dce3b9428588b4818b432c42181a9009a11bc1f0805701b203146ca818700fe43cc09b8e2901ba38aa6c9c00508763be43af8d929cef1d7c76f4e2f830e37962e581a49b2710fc21d8ef697fb3c343b08eec95c7165c2ea4a8f87b20e9a4d5c9ab023a2a3a50fc5990f012786312841c917b013c8a148ad90761f8a272c07b000907a602590b2835705ec08840c18c7e4472002c0c100b200148c382351bc21d846ec40058182016400291868093431424a4005817e06ac00280c103d2012402c88b3046a139423788ad00ee22f42a681a11542047c4cb48bd917a3bbc77688c78c2a1b3c20488450a7a442a45ec14b02863c34717875b222e3c4a456ced7029622b2081c10301d522b676f8ed71dba446c3ad8ee489cb3be43b08ee883d301648c38e7f00b222cc73c8615009a11bc204884510c208d473b8e750d9e2ff2060c005035603046e88dd51bc2375c10a91151bb607a44f087d509be06842a68dde83d303046ea81ab1ba200146f08dd7042a44546ed8617009e01dc0f48ddf0a9a06844cb811d023e079c896840a83d305146e591170eb237920f0c845215a218444a90f68237133c1fd40c1800a06ac05f911509ca0a5406c80c108de3be47658ed91b32078430b807f13c2047c45640c1852a01244ef81e102363b446c98ec70c2a01fc3678409108a1f5c43080c10186125408f82bd089e114c5748a1f00623b4c33683f882370f8402481a92296432c06288431092047408d91c503d20a4405d8edf1b2a1ec400e80251c52445c7728759230a3b72272d115000a06ac05f820709ca11bc77c8ecb117a231c76c8d990c2e301440386a910c2225431c85f900623bf486f911b093214f477b44e5852a0124103807701b22b8c2728407108a42b443088951e323b4476386150d9e43de24a8639089e44c278ccc01023a))) (q (q (ReplayFast.packedGroup 6 0x335e14c88a71fa20784312841d11b2360c0a78ff905d3140c17448a7a00223646c188a71f62053473884d1239d229e0f0804904063d24310829911b2360c022909d0536442c1828ec31ce244cc8d088d91b0600840f0804904063d24022909d101b46dc404429b8c1a00f40ea429991b2360c024805d1d8640040a08e7109a21d4c803420380be080a04bc5ed0e2501260248f4911b2360c70a804119ae336c04b90052002337478e8023114e17ec011861700821f1c3e290610d52069c0de88831702079c16683ab05320a6c417880d04d533760248f4919ba00ec8028f1f1ff240042678e150c1a470408d83fb089e3f4420f8feb219611bc42288610d961252802c0491e92236487b8d829e3f400446c8d8308663c7c04b8dc919ba00ec46c8d831c2a0104038814902a6008c7618fb1230a3c7278fc0491e9223646c18e150f8a1aa480088831f09025e66e803b2002401488b9007012e1d647fc4097a002337401d9005222e401c2fc80491e92185c46c8d830436385403f84cf07f60fdc306844f1e3a025c4028f1e812f23646c1801f0f9e418404b81bd02da0b8c0885005883e401283bc5e9231940160248f4911b2360c70a90010c2e086c89d87c50d523c7e4408f849e0b00d40e94cdd9ce2400466e8f849b4318348d84cdd80923d2446c8d830436008470a8041180a202488888a7914e01c2024c049200133663fe81bc822f183401e8da08093012446c8d8303c2189c08b8e7119b207440a68fb099b323646c181171e3d0ba60a08ec283a3018c19e9160822f3c1402488d91b063e141168e1503c2189c0208cdd19b2045c03180e10402458415682a7067a0d0c1d38fb103a23c7401185fb00e21f1c83082e9037a401c171907883a300e418581d1077e1c4208bcf05009223646c18e151f0a01047618117200a41dc00e80231b3e3c7283bc8d91b0638540208f850dbe01247828ec3022e401411680710f8e418483b8f1d007647240d38dc904a623646c1822d02f6044408680151fd602dc36783e713c541de78288d91b0638540208f8500923b0c08b90050072367a802d0070bf223646c1822d05c640143e3906122fe06f483b517fa00e23646c1802320ef3c74182875b1f61401646c8d8300e2008c8858f1c9e0b078431388d9200a360a08bcec311b2360c08b8309028e3ec208bc03b022e41da268c0390c160c3c0ea41179d86012446c8d8303c2189c66e8cd900160044071820122c20ab41538355074e045c26881491ff101260f0862700923f44033875f1e09431e01b83f6823710e408d404991b2360c7c2822d1c2a431c7fc8dcb0091431e46c8d830856185470a804122fe1f1485690c6809323646c18041231e3c7430a842b239a113c7f5846f0091473e3ad9006a39b23646c191c1099e3fac738846f0042430a8e5c50d083945fe10388d91b0601c4011815322fe3c728e4c5fb209d4706306803d07f946ee01a80daa36b107428187651ff146a641082c4a31f18542158023229317ec87851258c8e0942863d0c71fd5401620f842b23523f42349c5ed0bc21c4a0f0d0050d263b0c8a781e11b92427446c8d831136444489d8e1500ba4494022804723763d22892c8d91b0642740f08dc9229e463a5fec5fb0c221ae45fe904ea00b401484e914f2002449478e85fb0c22452289dc01f008201c2892d00520021ad48da8ff92276444444d914f03c2372480290010c22427446c8d830c7217d42fc8feb007a401c89284cd1fa210e41fd51b5a2761f143549005213a23646c191b51e92011427e8f84a36b400480291b52276444444d914f200a4004308909d0c7217d42fc8765007a401c7d88307046207528dec2311b3544ee3498ec311b2360c89d803f008a01040238f491c2a46ee7e881831ff2065446c8d83029e054c7388fb1067a411289dd14f11b2360c0f08dc9003e42740384693a29e23646c181e11b92007c84e804300e21a4c78e88d91b06010c8a781e11b9240148008611213a3fac892918b1fa217d42fc9007007a46ec7d887651ff210e489d51bb8d263c7480081e11b923fac01e88d91b06401484e914f0086462c2fc90070bea1f14354830703aa08c47c284fd1e9146d635c8f84a36300f41fd518f803e46ea8c5c01f0c221adc878d0f100e11a4e80085fb11b2360c021914f03c2372400f90050c2242743498070a29f400446c88a71b0513ee27d84f50af9078680088d91b060784453c4311fd51a4e888889b2291176646c80711b0507860f0909d11b2360c06a8e15008201c406a8e15200a4004308909d0f8a4444453889b1f0a1ae431c85d9229e1a4a899c8d91b060504899517f84623ec2782cf051ff107868028feb03c211c406a8e1483c3400400e88d91b06008c78e80211ce245fc80385f903c23f448028611213a1adc31c889910c21254227906308723fe40a481531d863ec48c2c17b01c2460e182810ca2ff18348b3c4d7061e0ff405781d683c340148008611213a23646c183ff008e459c20490c3108a0074011802110c23c74738860d1fd61adc86f849503c217e42278441200e13441fe4dd989ae376286fc6110d6e11b486f516d8076445a8b3c46d1fd5455622c885310c513f630d84fca2970c140ea42e985d2452a8a7c4711fd5452e30081bca28b1864892c01f2249450e2238648a27f) (ReplayFast.packedGroup 6 0x2084500816b02ce03445c75237a4660e3c1d082830bde48a405d9225003a2d4458885ff043e42ac3fd86a9246e2d4c02284fca46f1acc5a885ff003a087c8559061112e2da43088639085610cc5af8b670076060c5a58141169d48ce01885ee94030a5c16240bba44a302c05d898180622cf205dcb6f003a087c0dd87ff0fa22dbc2bd856908d23294229857b0ae215a42bb816b02ce28044c08099017603445cd48038526186c02282c510060792912d233244a2db2919c25b04c23022918d231052e0a4461652318af615c42b4857717060a4c5cd48fb82d6059c06845ef871e0e84141857b0ad217bc6268b57245211a45f8826511f6114c620522982d205ac836521d82d205ac90e45efa46205a40b585ef04ba09848368b50a26305ac0b380d1051244c290ec1ad003523ee0b4816b11f6006a2f7c38f07420a0c914816902d641b400d9233246a239c03d88e70bde17ac2f8816902d6487291ad235044208545f6523598060824612523382d605a400d85e50af615a49195231871e0e8414192290af605a42b4816b16da30a400d81ad0bca302412d820911ce48c4919c46907f148c62f785eb0be205a40b5807b243948be20c922d887608f2915c07b047948a60b4816b035e006a913c16902d623c400d522584ba2d42911c11f031920f62cf83bd107948863168067022d487e04a8176a43b08f40d6801b039217ca90dc65f0cd617ca905c4810b0602540bb8dd9241548663ba92178c8a15f290ac5871f61484e094812f003548460f9823ca41f0c3c8fe520d849a0ada905c58323bd4826334865d0be5481e38087070be548162f485df0e2502ce059818484df15cc2b6851484d309bc1bf8268a40707ac15a520187861e128ffc4f70af947862d391e09da734cc78a821b1da547f630581d6a3f7157425c42b98b8a1e6215ac2b9072a0ad28fcc49d107547de34e91f2a3eb17048f9c3dd20a51166046845883ff18ac0ff51f1895603aa8f7c05f03f91f0678188b306a50dae1d581b706d60bda150c0bd05421f0423d40978c06025c340425584aa0bc28f6c08d04d9206615087f7103147ae0ed829ea3d3478c8118178a3cf07ac15951e58c16181c3c4426b848a0afc13551e38cb2163c3be51e1878640c28efc44508b1477624e852109d94576301915ca3b707dc87a51d98f6e17728ebc66d0cc217ca8eac599078217041ec90310f32414c332917ea3430f048d051d1814e47428e9c1bf0621474604e801a847306fc11c51cf85aa0c528e6c56d08d146f612380d0918318141fd4837906e23028dbc57308d146d62cc8784a363111422a51ab879616dc092871f03260cac41687f2a343166482d519f8c4e07fa8cdc69d07ba0acc8c6c05f056d46164488842a2ff188c8465167867e14528b1c20d1e51453e0fb80cd056144ce3f6886aa22f16ec05e8192a21706fc18950fb8946144a864c44508f5427602f801aa0b719c4818504f8ce640360578282a00f0c243435001a0aa11ea7fcc6230e653f4631484149f6303d40ba4f8586320e6c13f4f4990d212da261c4c30af93c7e20084f09e3b04841954ec381fa05e2742c0cf056d1f063e0885a9ce3360c0aa4dd990a61fa26e5c62923593726226857c9b071f943ed4d1383d60ac266ec065082d236646c8cdd00a601446894cdd91b234f40278d1891b3010c02280471d09176601781d285d3017480642998c4207920f0d0c9209d01260f088d91b06400466e8f1d009200fc0218045008e3b0c7a48fd1237a189c8da8fb0809337247e88dcb1ce20784312804900c223646c1841d05d240046e48fd11b9639c466e8f1d03c218940248061235623646c180210bb21f143548299213a3fe43ac8765200e3ec411883071e92185c6ec4dcba002372c3b08fb09b97337478e90010532427411883051e92185c6e588950d5237660f3831d06e5372e800829919ba3c741188f490c2e3e146e48fd11b9640040f08625009201848d588a719ba3c7484e88d91b0618e42fc8439200e3fe426b905b01c205247614dc991b2360c78f801d004239c400f8dc919ba3c74306900122160c1487d84cf1bb1442e66e8f1d0c1a40047d8875b22ce401a87dd1c103ae02d40884f1f91b2360c800842b0c2a17643e286a9215a3c7c20550f7a24a0e9a865c05f0f3541e60ca805d233e04fa802c05d233504561df81149e3f136c66e8f1d0532012446c8d83200a41e47618f1f04623ec40a691631ce13c7e84e80491e92426418e813920de3c7a83cc299213a23646c1814702423ec484c82311e91401684e804900be01747a48ec3024242627f5c5fb00461f1c3e290610d52069c0de8b81075609144184f1fa26639c26efc0232192472266ec8d91b0633747e88047200242747c28dcb231d33760248ddf19b9176684e85d89bbf40040f08625009201848d588d91b06008c0da8299213a3e148e48243047a20043cd9111067a01c40218ec29063185c0228b811062079a14cc2991f0920c616683c90542205c4184299a29e23646c181e10092080c7a48045213a0a6478e802300e21f1c8308ddf1b9247248004e1587be17243cc4ddf81aa012266ec0d51b91335e2e08798914f0184405429983c223646c18299114e107c40590fb1fa1229e14c81e1114e3f44405843919ad336e182811099af335c73884d11bbd)) (q (ReplayFast.packedGroup 6 0x184c05d816902d62da459a8c9b184a007c1098045186a331c8368c0301b648e40f085d7226130d6022821302d205ac35e829309fa201c41082c517fb096c5d0d06d180528760b481650072460a49fc22918d10266854809891fb008c00f8b50914b00e4907479b808e430483846138f36184c20f88a5165a108c8788b28914b184c3cd841f086210ac8788c7a8f3705a40b5906d0c26107c05d88a516222cf458c8b2d0d72096c11091c9084610b43ff8b29166220841628293163a22cc280879a914b05a40b58433045a10c42158c9716c6329405f8c7b0d72096c8e487ff10420b141498c1d035e060c00d8bd5007605045d8479b8e8e2d12309c0bb11fa08b43af879b16ce2d8c36786128f3705ac0b4906d017623f4116875f196e1e6c45291c917fa30d4400918f22221b3c50e8ca4914b02ec47e8cb70f362e84116875f02d205ac5ff80bf0d9e10e449f89e30036229411e50f1914e036a65bc01f045a05ac0b38615008e430c6ef80bf228a32da5d0c0bb11fa08b43af816b02ce1ab48b7801f174248a43cd8615008e456c86180bf08da32de2378c0b16fe44c406882af17d91e6e116857b0ae215a42bb8bf91bbe2ff402280410086322c60c8b8b17a2080c3cd833d04852e8647e80bb0ebe45bc0b4816b174230d48368bfe986b08b46ef8bfd008a010465b8c2121e22e4a5d0c0bb11fa1b740b4816b0c4a41b43a38c351741287600f913b00e201140218a1d178a43c45bd518f845a096c8e48ddf0ffe01040218821058a0a2450e88fb16f545be356822d16ce184e8b7922516a217ec011918f2222226c31c86110c2610e45b78ba10a02106a8c7c0710086463a912c22d22de05a40b581ad003600e45a58141231f28745a7516f82d205ac8368b5116be456e023918e913f014c44f50b388ea42ca61ac5010839288611091c891fb1d7c5988b110176000c1d08169071e05ac836827d1632096c2fd822123922ff48308b3d112e18fc47e86ad0c72184c30a86170ea61d845a28b29163a2d04592850122b523f6302816902d61a0459686cf144223f41f5801a8e2300ec3884ba1845a2ddc6078ddf17fa01140208ce1186a43c45d04bc39786189c3118c34978733843158c2c961b011c205473b8c7e4342131c20f17e102ee05d875f189102ee62482630e7602ec0188b208177089c117821b17e230e460880391752059c5e180ba8e773124131873b00622c842188c40943b05a40b38503026d1cee13180311892098c62a8a1d003a31145908b0d0e7601c262ac5fb007a2fc239dc7c720c21d1c62c916f003a00f401d8bf1175206f417182ef0e7631528b7d061003a00f45f8916f037946460e5827c961b05a40b38047008a010c61e8c111792140c09f834f067a31643a78c38943b1814001426384c63112418c207045e089c61c914b17e11fee0b48165021d098e6248b0d16ae000c0b4815f02d6310400d81ad035e17945f88c11004e17ec30b820f0ff6287431c8897112a226c83086a9222242ac0de826304ae45bc46090b908722c8461e9145227620c28b7c4cf099a2ea41778c54943b179420f843108460fec5908c3d099a132c62a874118b11fee62486cb188117be0b4816b22dd06ee14e9190817705045e440038bde02ec01e803117e22c8400182271891000e2f780bb189a2d5c01e8bf104ca00c4590801d03761ffc40087d1222231246208453086202640018070817717bc05d801d007a00c401d922518122ce45dc821f029e32cc0a08bdf1986069c3fd86a902d2059c0a69107026e31b418e8503067a321c84c8c28817717bc01880bb0bde48dc50e923a944b01fc04c4a1d966209841c783a1050615ec2b8856908d22cb422985d50b9a289205dc38f07420a0c2f780bb246e48ec130857b0ad200c42348b2d08a6036c919923d143a229c5948423166948f62ff8439166a2ca41108615137241940dd523782d205ac836923716c61b2403585ef003a48945a885ff043e48f491290ab16a148de130806b0bde48dc2298c9b007a1b0c11680bf239248f63ff8821058a0a2447d80daa46f48dc2bd856908d201ac05d85ef003a0e3c1d0828302d6059c06d923d193631ec11688a7083e03441578c1d008a185c898523d84c248f291cc41f0862229c64152378af615a423482610bde0e3c1d08283246e48e491ec6c9144f1b7c5135239808e05a40b58c9b0d8608b48c7906d017d48de0238453193600f4361822d231e02fa878c16b02ce0abc068498180d6036a05dc5ef07420e5c05d82b3130243c410f803d114943c64c085ef21e248dc91950f187420e5c05d80d7056d260605d82890bde43c44c09239247700c458852398d660984162881f20c206ec919c03d00622c62878c3a1072e02ec15982890bde00749149225114a17fc85587ff10421b1c1624bc3867a441a452c03b174a05a40b3814d02822fd45e1833d026902ee2f7838f07420a0c914922501761acc91988a5163248e4878880317d943c69149233114a48e458c838f07420a0c2f780bb0d66489400e923b21e2412458c8243067a2f0c0a0803b174943c6307862d17ee300c02385f7085643c291dc16b02ce26d414b80d116fd48e658c822d1805229691988a5043e48de1108b34914b48dc1c783a1050617bc91480bb0c76489435985ff03761ffc452865b08a6) (q (ReplayFast.packedGroup 6 0x31241318c108377081c1d08571072e181c84581d503a60c1413d80bb00aa016415881bb0c7e0a3c33986a702be1e62147c5690aee418c8e0843f09b106ee05d805500b21f3c248805b072e0e8415885690aee059c4da81bb2462261403a811f21aa2304528867309b2150414741bb817600fc5ab8c49187a3044628807f084606ea3e7c8fd170d12462488c40851f23f4918828f0923307410a8c9a851f26d452a8a53092229320afc6230d49000e64f815f000603645b6415f96722d240018b6d006e0a3c6048c4d043e057c5cc8041004601c43e286a90f9e321c3eb8c29180a330a3ebc16902d606bc033801a8f9f0a3c6048023189a087c0af8b99008201c43e4886102d6000c5b6803702ca0e841c7827f016e113c23787d6851f05a40b5906d051e2f7c5018c4c851f256464387cf051e30a408c815f1732277c6264a0392b2321c3e7828f1852017402b8b991672084c0f449df87420e5c05c846f052201a41588075149925660328bdf00c22e6402d8b39007e1f3c1478c2907420e5c4ac8c4d05620a4410989bf08720524659495997322f7c3e7828f1852000c5b68035040e330c0a38c6d189a0a4444186cf100e20244109111058a01c4129802120960c145dc47cf949e48a402d8c870846330a147c28f167201643e7428f851e05a40b58425190e019c836428fa452017c02c806700c62e6459c8bdf051e313459c8cc3045a321c6618615167211bc0018b6d13be430c220802122722ee2147c231051d057e00180d516d9000e046895917322cf45a88a031672000c1098c4c8007330c5018b39003e011403887c5215a1aa40018959173205a40b5861703ce41b4030805d190e2f7c090840a8007280c59c801f12b22c3c0af8c09198610c411385fb000630a4022918b00e2377c7f5400392b22e64046805f00052d46614805f01752cf65018a4f96922ce2501c9591732023459e4959811a2d4459c895908de321c02d800292b32e8461480b90af615a4046846907420e3c0b2839705063134158829112b2293c04a8a0297432d4459c808d00b2000a5a8c0b9011a26025a4c43119852d1606680ba968316f40c84b3d80aa000a47dc06111f52c5e2129238962317dc10d86389617017c0684a358ae20e5c8294a27988211b461e4a25989210ac61e497b93be26fc05e897a943b2e542118b8a936b11c42378c8a90f7019c88448398dba02ec003887b2182036c838807510720de249dc46f138120e63bd8839118123f65ca82151705225e2118dda90f715c42b490a90176017c02e8013000e18fc1c78397073a18141bc877b20e220e41fe867306ee074c1ad89b5063120e6302838f073a151c26683f9063219cc0e9477b82d2059489a46e19e021aaa31ec63d182208b4612463d8426086c62443b7886231ea193c05f01b50b2641082c885db10948a2428f828e31b212fc293234a13f20b7c0bb11fa2c4c0308b2900be2c7431081a907c2017458b8b0b16222c84009815f166a0854193828f05260a2c59e8b2d084621fc5a286231276192c31f8605223a17cc5a086e10bf226e444b88951132418444886a9215a288443d90991ff62c64592832308d6287431e8b151072097c0b782ed0ef60eda49dcb35165a2c843678b110af60e841c7856905062ce4234826108a6289a193cb1300be2c745908b35042a0184594862100ba00fc00981e5100e1aa4410889512062ce4066832712762cb410a862113720a342fc8b3d168218fc4dac623223924ee594842316590c9e58b8b1d165215c41cb839d0aee2d141ad851b09ce0c9c51a490384c21b0c16248fd8172036a479c16902ca008447e9183169523c628a91148307012c84240bb830602ec0d788ee91d328848d487fe81772ff405d48e78876229a3e8c57b0ae215a42bb8b5f04b62fe205dc8e7071e0e84914827d030602ec00188e911e248d4479802704b623e451087ff0fa218140188ba100f60fe42278a25171600c42f78eda91f32e541488c2491e72fb41488b7e91e302ec474839707420ac4473838f245209f40c188f30bd623c412d8edb17ed23ce0c188ef82d205ac018801a91d30e5c1d082b111ce48a40c180bb16be2d4c5a48b5104120a440b4816b006217bc00d841900f623a2473d229136a060c05d83a102d20e5c0b58bfd0562239c5a98b4916a2082423782911382240c03b801a91cf0e845fe838f245209f44da81830176000c479816902d600c400d923511ce01ec47c8c351275239e47388ef186b096c2378b7e91e705a40b5803100360e3c1ce841f084610844608c03195e1334267825b19962ed418c82ef11e52ff606b8182936b060c0b4816b136a06b4017801a936b30745b1818301760e841c7839704fa02fc12d820901ae0ac45c78291136a01dc9134ba182d205ac473801a8f9f00bc90e461381ae0ac20f0c0d101b5060e05d86130306078224ac6bd08da12520f0c16902d62da45fe8b69166a326c641816902d62e8461a8047084a007c0b58167043e451403881e1198e1f1c2eb87cf144a2e5489880d1055e309261ac047084a007c0b4816b02ce41b4601821f04b601c40f087c90bae2084861846f0906468c5ca41838c2630d459a816b02d206bc00d803b176a05045ed8183029e32ba860c5690ae242a62ea907182ca059c0d24cb780e2433c27e4c3587fe) (ReplayFast.packedGroup 6 0xeda2ebc0d502dd124600080c5800645ac0b740c18f1a28e2000c003018a000420f916a8003031400080c11891069e0d6803500350306147800302d205940b58605006e119c8b583fd016e094c13d8c030046069c61281af0fae006c641803f00be018c0388b9517b61f1c3e29061215a42ac84f887d0c02331c6678bc30181069e011806b008a01c43e387c520c21aa485585d70c0222040f28ccb172a0a2426688fb088100060628037018a000c23380010fae1844062828f02ca05ac05b82530922069c400911100e2011402080d517051246001816b02ca02dc13d87d7051e2fc45f6804500e21f14354888309222e02308c001018a000c0b2816b003a008c010860508ce45ac1fe80b7087209ec5ff895917491246449828911f50006062806b0006000431f84910c220074011802108ce05940b580b704f62e94302916b07fa133c22046118c2200dc147800302ca05ac63d804700e21f1c8308467016e094c0d389808c2300dc14786110f8e01c4023804101aa2e2a308d06100d60a3c001857b02ca15c42b4857702d61814233916b07fa02dc22084cd04a609ec0d38bf9181a011c30a85f900e246cc4dc4491851e000c0b2816b187a011c30a861100e21f1c888906111361dec23380b718aa18e435684908ef70a3c001825304f6069c5f8461182ca05ac40643b7834e42bc2044001818a0edc0d7877b000223cc64586110d720a3c001816902d600dc00d8831007e4522479c28f000605940b580470c2a430c03887c720c2261401b88f308ce069c12980b6930b0a3c00186b908da456c01b898188ce05940b580b704f602fa000c1af000605a40b5801d0002008c47988312166427444948318af605942b885690aee05ac4188bf891e705940b588311815224e0b2816b10622dfa3bdc3b7018a0a3c001816502d630f462886150ef62614406c01d13011dee61e81af00be23cc0b4816b003a006a1dbc0c5051e000c0b2816b076e011430b877b187a31444498b87101a289c861898180462fc4418c46704f602da406c045000e0074898477b876e03143bd8c8b051e15ec2b885690aee32940f480d517351dee022828f000605940b586b909fa097c4048253222201c400e8467016d0ede062806b051e000c6088c19185a011c35c915b17da181c477827b006a09040eb8307186230742fc90de818b0a3c05d88311302017c06283b70ef62d4c60c8c2d228a30723bdc28f0176260402f80c510620edc3bd805d101a007c0108b5716be2d3c5128b6f1696227c0a385f916b6142c5b9480d8c2e02ec01f828f00e21f143548b81101a0a4c61e88f3944e430a406c0bb007e0a3c30b80710f8a1aa40f3831d215a0e5c02e857119162f8443f840b19c2136c82987368ef702ec01f8c4916d23094663801f196d031640680030c7e02ec4c0805d00be20c414788f3168a03146418c2517b621fc0af8cce818b20c44c088f30176017401f8007051e26d44049111108e01c400f802116be2d3c5a5877b0c2a03145b349b5851e20c44c0880d11e62d14001863f0176017402f915902be26d460c8bd12232324a4dac0bb1302017402f803f051e28944da801f00e21f148568a4d0d9e30745ea887f195529365e4887d18b123ce58b8c9b085631ea406c0030c7e02ec4c0805d00be20c401f880d149a03344794a4d8176004c00186050be52036356828f0c4626d46418b5f18322f4463d8c93003e10c44069118936b0a3c512801f149a26d46128bdb10fe333a526c60f0856456c03887c5222242b444d86390bf229345e28bd511622fa2526c60f10fa03146078cbf19ca051c2668c77060e4812512cb69169e2d4c5bb842b10fd23ce05d898100ba001c512801f169e051c4798b5a944b0a3c05d803f1062260402f805d144a29344da8c25232e2f6a526c5e900061ab431f80bb00ba017c01f828f0ae20e5c215861500e21f1488886a9215a226c355840b0c721e642fc86e718622f940909102944b320c5af8c1917a231ec00f843100e21f14354911919261d4c3738c8e94071d4c5cf49df8c422202060c0c119950ede1db842b136b109464d43b7876e320a4c2ca25187a2e1c6248c510c2211d48614831817601ac03080da8c7b30741488b8e851f000c10389b50c7a277c47780bb00ce074610389b513be23bc05d893f0c7a017c03183a10ae20e5c2bb8831045a320c5ed8b95140607444c282b7198e146c6678297051d280e641846f193520c64da863d040e277c47780bb00c620c24efc9df1892089c5f849df845a087c60149b58376081c0b78b21166a23bc1108b1883a3081c31e8627127e0744418822d043e2f6c601860711de02ec00381d5060a05045da4831840e2f24624822717e2181c47780bb000e20c40a08ba8927f24fc117822d187124fe49f8c4891df00d4477498587420e5c8af918d09fd256626b8759181923f64ac88fd166925664ac8c25041a300a4acc21b044e2fb247ecb1d041e2c62477c60704f6074a3e7c07504c506ee47781bb18d21f3c6248211184923be0dd87cf11de304410c8c3891df08ac10a8c148f9f016413140d381a602ea0ddc1bb04c6016402b8bc5179208545ed41bb837600ae003802b017512461c785690d061a04301878484c7036405d41bb8376124447781af04c5124602c8262851f139c5284263a46a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5e0848bd1062e0b6458b4b258b6e148c59250138fee0e1a7f5c8cf0f1d2e0e5c183a69f6b168c33787889f63077c0ee91d89e27017409a4eed8b8e066a616c2d5185939c62c680f70a6e12fa6efc5c70262066a6eec68f1031376e38f849d0a4204942764d93844a3ca263fc7ed18fd315662a83549b07180c36a4d259a7634941128d4298231a546084d1382320562672c71f093a220e2db888299c3360c0ae4ccb8b1a332a655ccab1dbe458c6a64cab9956086c1138ec6999703dc0ba4cc7995e2b5a661c273062532fe70a917f1de932de1b789d699670ee4187827b030932be3d18ada9957349c1078d38994b03dc80a4c9f87fa470401b827c99270ee438386770f05322e114822d04263cba641cc830fe5223e1da888e964b12744414b218b8a47ca49fc93f166a2c841158b24990f0b541a84c838fba056a5adc05716b531fe461877c98ef31b4593822b166d31b65918c3b045e312a62cc39b04f93156315805f040131461da8e71111d0bee17d83a6989b20a43f14c4980ae04ea620c8670fb530f602c903a987301648b04c35848608ec02c90e489cb0164272402d805a0c5a618c0ed0631302e1ee8c0a985b04c41aa4c29823a0caa5a5c5a1169530962de909a911b17241ef888c98430b5c0708310983b0e6c18c4c198e5e1e7260ac3bd1805304632f9142981f1c5c344878e981b06fc1404c0b8d421a7c5cc4c09837e3016339828086ff0dfc14f4bc38ce24782446c88d17862d3a601c66f0f0d2ffe200852b1eb92ff60d98b9e97f307e48144bf78ac247325c9c77504960e9a05ac0b517252fc60b482d7201d2fb63d38ad6816704140594be990221fa25f2c0b90c212f8609d819a97bf1c3418a4bdb81fe041400d4bd58b76426a5e8c3bb21d92f261dc839b05f609f2446d0e3111a017c3084bc58bbe46025e1d0cb111a018c0cd4bb9824205625dac03323292ec61cd838d07422dea5d4ca93023e263a5d2c2d90de12e8618983150072074a5cfc2d700352e661dc900f20420b642f948199e160f3c40c4b95888a2af25c9c5a503092e3e477831897171a7436e4b458e5a2d125c3c3bb02ca0b545bf4b83888e11241284b81a37211025bfc3dd0ee21cb43938b7ba0423c4c1d344ff80be13fa5bbc377037e08f25b9c2d9074d062e092818a96df178c2ef873896db0e9c810824b0be52da60e6828096cf00dc1fe4b63802a04ea5afc6ed0be52d6e02a861096af01640fe4b53810e09425a8c1cb05010be617c83a6969f17241ef879c969704240c24b498d4217ca5a2c7270be52cf634f914296730f5c1d34b29824a16dc0c74b1d838e090a58cc24d10612c5e0e385f281bb0b5406e4b15837e090a589c24704fd2c4634b869b0be52c3e30b8b108aab15548fd4ae78762482a3cdc4290f35294e21190de949f08546ee49b98c2a26e228fc5ab0a3d29362db922294730eb47d848798772442a3b5c22722b50d66025835889430f9425046e58ed61b923b6c76d10f1289e1d889808fab0ed43ea429980a60a62512c6252395287602b90f294070ecc8f1411b8076046a43ec21518090146028887c93873ed43a0874f0e9a3e8a2ebc6070bad05be304816e938300f46c949bf8b4e4802459c067116526d601e904a930b0f7435081ef205126062c8921e92f7418c8b5827c92b3041c0c2493b8b1603dc1da817491f707ac87a48f98b820f643cc48f39ed2052474748938d3a3bd2441d091031d22062db811f031d147e28f901290630f54689480d888a16242af480185660adc040909c8fab164c0bb47d180be43923e7c67b0f0d1dee3d48aa68c7b0f7434e87968c230f7c88945d7806a09ec0eb449188ba118c2be43b7846213fa197c6030e750cb61978381065906362dd90570319069e0228b8082df00ec77640df80ae41ba069c53f0a7a2b9a062c16902d6069a01fc007083100ae02e80d0800300fc000802b02de000c062844122d50316000803f165a2cd459086cf018a2c4c0b7828f000605940b580d30fae2c741488c05100e119c41080b704a60b12069c03702dd031600085d7007f00fc02a80d2807f0e5c1d0802b04c60164158807300b60a3c01f8c7f188a2e4c61082911276325a01fc03f04c60164039805700b615c42bb802b0a260e5c1d082b1051e031463d861117aa137c4e140c5884210b4641403f80560a3c13183a10ae20e5c2bb816700b601d402c805700e60ac428989bf0faa2f245e2829116f500ae01f802b00b6098a01fc491087200ae0158001076e0312015c263005618f41db828f00060e3c1ce805900aa1f3c01f8c1918f62e2c60282910d9e201c41082c50c0a446c85c916b04a61f4426781d303ae08dc18a403f8c7a015401f911b140500fe14783b70c7a1f3c1cb8059074201541588057007e059c3bd83e1051e000c2118c1d17aa181485c916b035230142678b63100a037c5d847cf872e01641d080550562059c61e8c41170e108c3bdc07312f518f66418001166a312414783a1072e326c131805900aa18f450e82b111f211bc03989c0876f1f3c1db463d80b2015461281e917290ede20f8001051e05bc5908b29165a0edc58e81e901aa2c4a308c63d18810ede59a8b290c2a06bc20f828f000605a40b2816b165a181401b846700360ff405b803f00be133c129827b16262c5458c846f0052) (ReplayFast.packedGroup 6 0x1f4e2c085ab0fa64052805c5950a82402a96bc88f22a6063a96aca3922a62202969c3dd0f2d450e3319142a00302f480052d1875a05d2967c3d30325487638d84f09bb716dc6ed4897809a225a0c5c3cb03152cf61278b3ca42b0eb490a520f85be4872512c0651449442e1d080010c960e3c1414f43804602fa400d10b100109d602e82749163014c45847c180ca1f0279dc22104123cea6f5c169241d0a7614e8deb1c120a4c6f8429d9e860a7479352cd876205da965c22b0452087469852c987120d52958c3b125614b1e0078007016d4b165138a08a58735241068f24936316bc2d885ab13614b062668314a57f18b42f952bd806e0fe25b3c46716cd4aee7838510a54f4a9c6ba82151a8115ce2b9856509b14ae61de878886270e4c1c48312a56f039408752b58412087c69f52af835a4aba959c5a70f110be665582f918ef312c591821b182531b663b8c6ca5630ed450c4b4b87762d2a081c4a70205132616c84c89673059c59c4d398ce2454263bcc77045208b46354c8b991634e2957c1b104fd4ab62c1858115594aae3d28aa89b7b097412d8dbca553418c1fa87b30c120c5a10bcd49042e3c92953c213045a3d02952c1190a254a8e2c2858115954a8607b8158a53f0ef490387889917322c94f8215045634ea94fcc8b1a8608446ab529d8cd219bc1fe529b8ed602fa94cd063062d4a5e5948924a52b02a400d529385aa0f641a8410385ae040a948c03107f14a3e385831289931c0c80d44c38992130a946c317062a0ee40e94b6d87722db2945c8f5057a23fa944cfb71faa10ac6b54f8587723e12943c60507e92d9e3028b669a4b1fbc0c742f985fe0be2547c77105aa2a3a117d287045e4a2410782271a4908be943822f04323492944cd2904363b22943d2872512082c1118d24a5133cbc1068d56a50f3bbc76882171a614a169429287041e089c6a052879a5e086c76752859e1a35d41068f409e530e6c1c683189a734a147908f29045e34e2942d2851a9a08646a352858436085c7a852838a4e14c456252818b0a160c55a527fa012426a7bbc3bb02ca2e7e8108b9f074d3d0e14b82911e850a7614e8f76a4fb17a42ef870c9b5336a41328edca4f749d46a5814d1c7d49e618a86e717bf412c5ef52779d22352c0a08e3e91e723cc6a452759e9e351c0a78e3aa4e716ac2744b63801e2d8a860c3df218109ae04a865504d549c61e7888081cf059c073819aa2bb26fc8ae91e0a4df167c84b8784a4db14bc935c11f213a22028c6c6fd231949a62738e749753047c64149ad935a2ea292bc5a7211930a61e58c289603182c3874a77a4ae2c0453b52578df6495a933c60703ad039e07383a6a1ef005416d90f6a1870f7c0b287710786430a932c34106e5039e1a380e6a4c70db453542e183aa00442f182e096bf2d7c2be50c182ce1dc481090c09cef39dc76e40e781ce1bbc1704ec3875a3b0a930c1b713ad3b0e2c68ec2816b0efc05a49598b420efc0588958a4bf018c823525d830a134413e525b8b6a12744068abc92e703d44b952598b8e447a92bc6f914e949560f7882685170a2c19450b58c5242d2929c0f920294946612871d18531fcc4168c28a49f09141d587b498530b341af8c28a49b01ac0ad524b875e1df2893c5e9224d492641182f4a48f0d7c17a42e7901e1ed41738266a48b0f041d35243888e057a920c6090e2548fe13e863f247b181c33e518d875a46348ca523b8112113291bc3df0ee2059c8109237206148e61af832aa46f199465f4b018dfa2c02919c06b04792ee62978bb8906703d41d68161231e0bc42ab8832a46340ac51c518f875a03d48c78a38a44f0e2c141518ba3161e0a912ca6b06c22a0a911c0ed05e1487e0f5902987aa40a290ec4ad0de1483e3b982df074d25ce07c8972a4170f043e75201835a06bc11d518d81fa46328fec66f0f0147ee08f8158a3c71f940b851d98f16331a413c23b104e09025f4c6f317d1472e815817098330f6460c4ddf8dfa0bd25f4c64b0f0126061eb8dde84d709ac5f489809067209441950df90620e6c47d5091a1221f9a154c2a921bd209e01791fc8fc31f8441351a98c0e46a28e4c2db074d46e61138f50a35300bc0ea51a58c961b7a8d1c0f518a1465e41182f2a32b0eb42c680fd02e92ca61e58b28a31f1f9c41282f0a31b40ac17a4c7f8b260ed463f87d4a3170a0c13f9183806a3c6a5a4c69f169146060968610a2ff35243658d4ca2df001c087516380760c428afc31500720c4a838c17b20e1456e2de83d3031d45461de87090b3e1e225a0c3d3168145261b38a8295cb14fc29b8ae4a28b2a0c1b189d6a277103c22049ad824204744d651398bda179c39c51358fba1fca33fc6030cfd44c68f987970b8a44963158738a227018c15a510b836206bc159510983ee476c02e82b49b473d4c76b82651b45440e0f782b4a1eb1dd48a850f1825a049c00d4b738ee62dca876c2b705624396313916097db2fb456c506b8b3a41aa86fc087224942ce8598ad8a18740842d391e1197e18fc77a50c18b461e1c3318cbe97cb04645f240b38b4a0eec05950b38f3e2b6a78ec71f1e3942be25184d90a8645aa854c4ab0af92f463848bd0a13b1fcc848c7dd02b142160769014a0e3412c7828310a0970c443058314a077019409d4b3985aa2ce26eec2451bb9)) (q (ReplayFast.packedGroup 6 0xb1e1638c5c85d7133c88d842318ca1d6c5df814317cd037e0f281dd046e037c18f911b05d631e43ad8ce685d71d3c98242c78eb6324206fc0c103ba107c2b7857511e2030402d802f074615e41cf8575035a036406b808b003603ac306811a8183077420f80df0182078e2818cdc81830e7c1cc8233046e077420f80df1e060d4c1d187712622189415981e31846311c6338cc119720c8414980c083c7037c0ee841f046e3c0c0f2842d1f35037e0f281dd046e08cc10380df058e103206fc41f01be368428284cf05d5037e1cc839f03c60d4c06f831f05d7107c01783a307220e7c30683f922360c540eb904f05d6108c656874f18c90bae1c8839f062a0e641a98c5d187e306c64a8baf192231f419082eb0d9e297a18fc31f081b32042168c7c863f109c14cd30318cd078e0f18299058f109c2118c98853331743b28c8083c74c3c3b88299187e306c9888623191a1ae41498737063a42fc0f14299883e1dcc3b884230e6600bc1c8839f0bbe188c2a58c431462307c65386b92236133c12f831504a6075a0f2c2370466081c3b88c6b184e312c0f28c8500a6188414c831d064233449888623199213f440488470e6e136c206846d19390a6614c8c27190a4264403882118960e641cf83532622188c6648293193a1af41634299990a312c61383a30732327406b82b1172e0a442378a3283cb312c1198c2703ba107c11b81e505320a4c1488cc9114e2e5a14cc0d7184e31ac5ee831f073e0e641a883a305620a643ba877125dd07961198c27046e31ac0ee841f0eea0e8c1cc8771073e3c0c66883530642079406b82b125de0a6664e8b97199211c451941e5989608cc6138293052233244738b9683bb077414c81e519090a660ee8207103a1aa41198c27189642b43b880530c420a6484c90d909fa0d64144831d1712136c8948cc883cb08cc11b81dd2602312a0eec81d215a1aa411b8233040e1dd41cc8771073e22f40ee83510c26185c43e850f03ca1dcc2b787710aea2f3c5be805517362fac5e58bd30a26014c39e84fd0c462f8a5cdcbd90ade15d438b832122e614540f18bd3052627845f1450f90fa185c2878bcf16fa2e6c5f583212132078c5e98293087a229c5f14b9b8ee2132c5e980530532436427e828909b644a45f1450f8c2e1dd43b881e5809e40e488c81e509fa31c463c8289262507760ee860f262107761038233046e207445e86a90ee61dc40ee861310fa079c18e8b89173618a4287873c973742b410386a909fa079c18e887d0af21dcc2b785670ee215d497e873d0c46035c5cd52fd89b6102c86dc0d717192e2611b90db01ae2e2286dc207103a1aa486d80d71745184e1038233046e207445e930d25fa4c2c3ba83a307321dc431186130d554bf697e92fea61708cc11b930aa61b08cc11b8c1726122f2e314931083bb07745e5807b1e052f2e1038233046e207445e86a9261a035c5e5530d8466306c02692ff81ae2e120eec207046608dc40e88bd0d52077406b8bcb183601345c24bcb90fa014c5c64a31983e014c63e41dd81ae0772473c07b114d07764738207046608dc40e88bd25fe226441086a907460e6415881dd146221f45d18321171128c660f82070d9e0b1a0eec1dd1795239e1cf8399046608dc1a98207103a22f4354877507461dc447382b114622f2c43e829325de2e725e5c7750ee22e1414b92ef185d239e1cf8399046608dc1a983a3179628c447382b2946301ec5184bcb840e08cc11b881d117a1dd43b88289179630dc1498ce325df18943554bcb846e2f2c8a3c74f0e9a319a45ec6a9117a304a5e5c43d205d22f661d88bd17961dc43a78c5b0eca311c2658505187e4bbc39b481d846e20746258c3b0eb6315c3b2911b188d300635b8c3f0c4a314a40ec895046e08cc1038399073e4bfc6358c27261a3214029881d0e2e21fc19090db06a62f746008809108e436426d8139032a2e5c2378c9c903b08cc1038237112a4bfc9868c85035a334498a8623103a451a98acc2719920a3464e51478eea1dcc2f9481d840e08cc11b889525fe4c5440e8607228e331298accd10466309c3ba877105120a4c66493138c461aaa988c7750ee606b430685f2a61b08cc11b9301984e31ac3ba83a30af21dcc1d2856f0732159c1cf81ad0c1a10ec85a85f319a20d4c3128321056633241498a30a5ff1dd42bc83a50ade159c0d692ff0c1a42d498052ffa61a4bfa987c6150c2e306a986c7750ee606b430685f30c464c02985cc1726131d3c61b5301a6024c1e3b2874d18f14c069808c6718f2446c982c74118e94c063ad930126071d3c6605301a2361d3c67352ffa5fe31743ad87651922446c64052ffa5fe1d8463852ff8c2a1ae431c85f925fe0a3463287651932446c65452ff982e30cc3b2911b18454bf685686a910fa30bc84f8c1aa5f709748554d9d84ba367297cc60920154bde2de83d11e161a443fb8feaa5eb03dc8488cca9bbb02f46ee4c0b8ee2302a979c11d21360d7c84e5183860e460a978c3b9201e2e4c35252ef863a4262976c44708d14bae18e86a921314b9e00f92e6a5d30114973c21300e1436631090d8a5cb0a2414c52e388022b027ccc0bf1f320bbc72352e187120e2c78188b306a14b7e0db83691dad3e7e7cf8d5902923a7a8b7c01122dd4b760578280a5b705cc96cc8590b9d) (ReplayFast.packedGroup 6 0x12e3ad804b137a28cc59b475b937a012c85d8b2f085631f2025c75b137a107c02889c120c6094c1cc83a300aa016415883910ee2413c353804b18fa2e3460d8c3f191a11c452a404b87320e8c15887710d4e012c5864a558d7a0a4452a4b0d87320e8c1588c4b0ee21a9c5868c1f170a30bc23786bd052e2952586c7710d4e1cf639e8b91173a1af4149846d14a91cf63b886a719920a4423a873d14a9012e2118c431722307c0258ca68eb7107c3ad49bd883e2c3416389bc96cb0a4c4e342c780a20b1a586cb0d103b06b43068495184e01444e08c4b04262072586c41f086636843a3856f035a159c3ba8579074a183485a8cc1099a1d4c67346af8eea15e41d2856f0ace06b43068da1216a1334671874119bd196e31d86af0cb526f60d6860d0ade159c3ba8579074a42d45a38b37165e107c6d0842d16661334473c7411685079659f8b1f07460e641598b23042a07923adc0511cf5012e35c82150096097a163c05b1cf5079614989bc834f1d6c65440c18c5631740f28c8480a301440d38231035a0304305849518ba3214988862b03cb1d3c64a40c1834e030431693108183079432580c100a2069c1188c5d028e2f4c0a9814d19022ebc2bc8567099e47048a0846883cb01440d38231035a079430682c7092b1dd43b992be83cb01440d387750ee606b46428cc50c5a181c2f940c180a2069c11880c10eea1dcc0d68b37164e2cac31685f30c161d6c5a14051834e03040288b3704622c9c988862b0e9e2d1a06fc4cf258101460f288e7034e0794625823118d6011c1ff87750ee618348688cc900a2211442488610f9a037c0108bb7092a054c6584495899e32748e0844f092901460f281a7262218ac66887750ee618348688cc903e607bc3078b0d213e014426d8b9720f22f7206fc1a70462037c63541e5834e4c4431581e50eb61d943a78cc103ba339a309c6cf0d6e314a0f2c1a7262218ac11881e518f107a63158732834f184c0f481a716fa1d4c61948478ee61dc44234a318ade06b430685670eea15e41d290b5186e2df43a08c329373307c5be8c330bf210ac0239311007a294c4dc8c2f112a226c31190ad222230dc0288071178e00845d38305099e43ba0d3c0c10c26069c0f48b7d0ea62d0a43fc6cf165d211e31485010e65069e0f4861316fa2e2430981e9034e202488886a9112a28c42158b7d108e436426d804525ce21fc0f4820716ca07a430982070ee20dc45cd87370bf21d044dc8cac96cb2d944dc85f916ea175c66a4b659946175c5b24a31834e1aa444a81e90c2e184c10387730ede2e8c518874da62218343ba8579074a15bc2b381ad09fa17e46488cbb216a1d346734ba3834e1aa444a8809222207a430b8613040e06b45be860d26222e8c27e4bbf8e8201225d1c0450bee17e45d18c571922335421892e7087245ac5ba44fd89fa10c431c86cf180113f63ba8579074a15bc2b38c7d195242d485e41a7808a07a410381a7083e10c42158c4310fa13f46538c7d114e2e425d1c5f919512e263a98c5696fb1dcc3b78a30834f07a430981a7161f1dcc3b787531462315a478cc5b0dc6315a0d3c04503d2185c309820709fa069c65386cf11e20c1c1828cdf177a17e40108a5f8c7246cc97448f1808a13f443e8b9d0c1a185c0f3831d0eea15e41d2856f0ace1dc40d688f119c642d46468b4d25ce2dc42eb8cd3161e225485690d902422f8c02e8a5e969b1f14856917121b123c602284fd0ee61dbc3a088f094bf01142eb808119a641b458780e111362ef488891be834f07a443e9311034e0a241038617008a079c30987730ede188c52f8b4d25ce2df45c4887f0e822e6c5d185d716022dd25d1c7730ede2c0466a4b9b8c1a1dd43b78307037e33545ba84670d092e260f482070c26185c02281e710fa4c443118a5f034e0a245a68b7d112a42b438f90d896fb0114973831d174632b45bc86cf00e200845e083050bae01245878895215a436426d812117d601748374b4d8c2e1dcc3b787710f8a4444856889b21b21a9c35686390e3e17e45188ce694bf4c4431186250ee61dbc64a8741192228c61838b0091e32c0466f487f8d862c3a0f4c8f10c26030459b8c27008a312c1038c9d03d2332427e86bd1012097c888825300e200845db8305136907a664e88f1184e081c3ba87730ee206b40f4887f0c4a17cc35186070dbd21fe9888c850c42312c0608b37008a081c0d6862319a221fc5ee803d14624ba43e286a9215a43640f384db063a42da518c05d003e00845b590e9176d07a66138c4b0eea0e8c1cc877105622e5c35581e90c4a3212478c41f01822cdc4788a311467239c6424a319b42184c61380c1166e081c2b38575103a26d4183830503c61362478c613184e030459b820717ba23c4642881d136a0c140a08bb691e3030459b88e7884a327245ec6b304bd207698886251992094c0228c4b04be1cf635e8c9c8c27030412040df990a081c038841f085205346d080df1961143e55287a7154d103649e90d8863f007c0108b4c83bb18343b9876f03b90bae988860d0eea15e41d2856f0ace06b485a86250e9e338c357804883cb1dbc3a0914718ea133493e41dd899a1c3206fc4cf176d0306119823703ba107c0f280c101be372c175839f07320d442b787710aea144c39b42eb883e132c6d0911b05d6))) (q (q (ReplayFast.packedGroup 6 0x30bc845875b08da30cc4548ba684bf470430680c1217214640f285fd262201444e0856f0ee215d4311851104be32d46238c23198219cc367821513e61c6c4fd425f8ade18340608519217215d498886230a2247040f285fd00a2270412f82c7051a13443ad8b2e84bf15bc30680c10a3242e42ba93110c4614448e081e50bfa01444e087730ede1c3412f42c78ade18340608519217215d428891c103ca17f402889c10ee61dbc25a870d058d0bae10a822b182d0a365d78bab17762f041468ba6858f324466a8c5719ce30cc146c6730d9e137410a89f284bf1d6466a8c570ce61b3c4f88aff042a28cc60d41e5818217f498880510c1a27042b3857503ca097c21f8cc519620a34845875b199a13645db91c1096a19cc16382eb01ae279a175cc2718960e8c1cc82b319921af41498a56858f32c464287750ee615bc2ba90d10c563324668851108da1374579428d8182097c625843f196207946429311009631ac1468c270c561d44668428d842245cc1468cd10c46332212fd0630182079402889c1007a0e8c1c8839900fa015402c904f0562279c6138c4b0e7a32120f2c43b058d030631d81e5063e0794028860d01821d6c14d83070c764c4430789c104a6012c3ba8773035a097c6488baf0bf2008461f822d0d9e297c27e8c1b113243444108c8d058a28040a08289171a2f4c19e91ee84bf06b43068495018228c498886250c26014414d81e5035a183424a82f90ade159c3ba8579074a42d406083070c7617f430789c104a6012c022889500e2444444d874d0c7210e42fc86af04be315a0f2c05105360304183863b16562d0c4238b36818318ec988860d00a21dd42bc83a50ade0e642b3839f035a03045958b27092a42d43128b37163e0d4c5a3832103c9030631d931105d618b4060474f82da0692175c63b05d60c7e40e8c8485d718ec2fe93110c1e012c0288c6d05d623bc18f8b61187e317460d801f13fa1d3c1498c950c46323218fd3110c1e01444e082530c1a012c3ba8579074a15bc2b381ad216a1894309831f0f1a30ec6388b75182d1e3698480450e9e316c12f8ce285d701444e08253262232246278c6f18561894175804504be334a326c61313c518ee32687750ee6183431d90d1262218ac3b886dd0f1a1e6c6648cd10d7a27923cdc0510ede1dc4309822d13791e3636e87711896314c62d861313c919363ba87730c1a18ec86893110c562cdc59f8b470c2611b436e87710f1918ee31d864d164621fc59b464d8c761ab42fe864d0d9e1af466493110c1e012c0288771198a309c4778b6b003e44344fe464d808e18ec35685fd00a20a6c0258771189e304c4778b59003e312c30982f900e21f1435492e50d4d18ee31d8c4b262218ec59b85fd00a219343118cc5184e33444778213063e22c2326cc270096084c1468cc88c77012c31d864d16462c7c59f8215051919361ff93110c5e17f4028829b00961dc402382f90c9a239c038801f0f3623bc52a8c4e91cf1f149758b4c8f372d641468b708c9b17f40288c2b185e23bc1768b548c7717f498880510536188c31d82f90c9a30ac6098c3711de0c7c3cd8c2313721d3c60b464d80a20a6c17c93110c4617f444a864d18b61d3c5878c3a8c9b012c32692e8912b18340288021063e23bc0248bbb0e9e1d6c637464d80a2270412982c90f910c7e3068051003e0c7c3ad88f08c774c44311805105362d1c3a78b27060e239a2fed3110c1a01440d6864b0bfa251459b86c10c9a18ec595464d96462cdc1d18399092a189458f86d9167e0acc10a8b648c7701444e0864b07460e44141804b262217f44a28b370d8217dc591860f0ede1dc41ff89f5163e18ec10a86230c722d1c44a80af0c9927d62fe8945166e1b0432593110c1a1dd43b9877121a218ac36c8b3f168e2796236878d8f1a2bf24a2c0511382192c1d18391161922a625a8af48dc71b8c4e0463b96562c8c59f8b1f0c7611b414988a91ff517f632586df0bf923c65b58b790e9e2d72371c0af20c517f62fe806b0c961b8c40e8945088223c24a2c6c918951b8e2fe806b0c9615bc2b386c111e2175437148f18c1a012c02885790ace15d48318da113c611a4636918311231d6c8d746e38d8217f40358051053618344e081ad0882125437182f913ea27a424080af13c91b8e32580510dc62702421c75b09b117f602885fd234a270432583a307220a0c06a89e685f301ac1d183a5073231b411682f88dc70e8c1c882828bfb2df421c806b0c964c4430780511382012c1d1839105061b6442186c90dc608b41098c270c5631b48c185fc8dc701444e089e9015e47044f28547090227d22fecc85199a332466883e1008e17f4236863b0dc610244a2918490872df432586d900a227041d18391050610e403593110c1e0a6c02583a5073230fc6298c4b07c2011c236863b0d6217dc5298409128a31b417c8843230618ac478889096fb192c02889c10af2159c83180af08d1297e10d86170d9e297a5bac29313f9211e3a08759168e211c5994b2f8eb21d9463a49fd8426011489692e893cf1dd41d183990ee21a8c353862705611ebe3ba876f24791c86026846f221d193685686a907c206a484c90d90e421c8c3d789fd0c9a279a586c0d9050529561468cd29467137461b49f9a05a173a4dec9fb0f3e27e23adc0392295) (ReplayFast.packedGroup 6 0x17c40d981ad0632402c1de8739124a30ac499871f0fe2164c74a8e830fca096c96648dd8b9623740d24c5386ba06bc0d681a1033a313e49588d50a7a313c1b88905242a03d43f387dd24660572627c16706e61e9449b8909077a3002484c77107be408246ec9bf1801234646888dd1211307e49587a5126d1abe2d386ae9827307c4864b2b898245a258fc1af035a2c7c6258bf3041e304a58fc1af035a2cac58f8c06988f1bec37c890898873b3c10a8f0c987f3bc47a9825b1b5d30ee6a3820d1e41237607a88dc8e471c8c5f54c378a462262619c59509f9234607b80f911a1308e0b185bb184530be2cc8ae30cde4732615d2971219309e46a91951241308e2229154983f0d7c4824c1d82ca1dbc1e19020983717048fb4c1787120d42600c7a912652fae16692388c9319745f590530ac215b4818838d0c912fae1c48395206215943244be7968a420a5f1c72b17452f7624190c897b31a743ce4bcf83d641ea5e5cbcb1a363a640a68e1e97972f2c68481471c8d2f2e0a181411aa52f1e15b873b05612f06848888e977b14846724bbb85aa476a5dbc7670b1620d25d7c24f22852eae25581290a292e9e39587250be52e2680a8b891101295e123903f0562407c52b827c974717143ca4b9da13a063a5cdc3bd0f092e462e085990f322dd48294b8da0023c2a40cc58d01fa2062592c11f16492e2643487f296af0cf45ab4b8584e609e41d34b7d8b2a17542b587118e2213625bcc5c10d4d2dd6311909520610cbe197863f0dfe1a125b8c061082d2dae31f86250be50a1e2df828696cb16c469285ce96c31ce4547873296bb00dc5b383fd16b318243c44b558c8202142264b4d8832179c2264b47884638c43904b43968638242378fc4968711b42388dfc967f016c76d4b2f80620fda595c04b044208545f74b27809608841168b1a963f08841048c26961f0abc3554b0da24208f24fec293003e27f257ec04b07460e4413e916b12892bd6104821f163d2bce1da809523d11e463c8873295db0e6c1c6831095d700f44e08e2b1b3d23a6110825b11d109a60db826894bf027c94a409b814a026a4e4c36d139107760f281dc94674a0c5194a578c0e1cea52ac00b2209294e3d28ab694672b1c2918ace94630f6c7424a018b821e524fac83d0a9127b61ec905293d702ac13e49e781da05d24dcc3b1199508761e9888084174134105821d04420824797420b9372082c6c949e584ca096c7b64945874625124f1c0bf256a4b0a4e5c21f041208846a149bd9d923b5c1098d2893733c841078f508aab127407b85551075254e08981848c9b14cc326494f8172023406d4945809609fa478c3b104c205da135c3b104d5239e0a68e20917b161c42c48af999603dc670475987ba1d62454c53d0b9d222e3de888b0b9d1fbe3f78f0a914703e497948598b9e216490a47ef8fde173a44fc3cf25a9226609092f4912b03d40ac487f811a4b32423c66f23c1210e2c686fd2029207e1e086710f0520761e0905a9033465489984ba8f5f14d4037815c8f37091405e88188f1b120c8ef4765815a2d2a3acc69d056d1d363388b128e7b169405681848d5f0f0c0c2464d81ee4b6a31dc5bf0a21184e2cc8efe8bff08841048f4085330a647ae45138b7e144a2fecf611db209946d2456f8bfe4bea28cc59909fb16fc2ea44b584b6370a24ac8a3103d0d4e2e2857c8643171c0d2431f877206fc60e901885f30b541dc91d285d7408c44742c78b822b8a14ccf7909ce3a42146c0d91b7602fc12d8f6884bf0cdc8cc42198bbe179c34041e581f203d44a941dd939603dc4a741a796ce05bc0c240c184c222f202ac0af1381014601e804b0fae4882025c04b00aa3264028829b018231941838ca90eb23272060c7651939012e02a8c9d0096015463281dd034d012e02a805105360c1c65480c12622012c31590bc8183015464e404b80aa3274025805500a232b414d83070e8232a2025c05105360c1c98886230c5201540258c4318fa32a460f8c9d194e17e444f405580a2270401e804b07460e443b787710182079410c843f20c601f402a904f13ce184c576879f15d508660f29311051a0a64315821900a2012c12f82992622188c0f289c105d60b1c1f388b50c990bae028877113da1dbc3cf89ea858f4c4414c86230c5217f416386dd0f5d0b1e644846d19a508661758c13043230ea14cc1e5051a4c1c0f28299051b097c060860d00a2159c2ba908b1085097e0f280c100a22704988860d0eea1dcc2b785750a32470485c825f21a218ac30988b50a220a344f889e913e60be4236852119010a362b7860d0182146485c85752622097c315851100a227040f291c10eea1dcc86888b50c260b1c1468aff063e314c65c822b18e2422c3ad8cdf096a2ef218fc60d01821464163846d08e2436a146c56f0aea1444146822b05f211b42388c5d190232545c684e117a60cf445742f9991a338c26e8cb8858f079430691c104be1dd43b990d10c2601444e088b5157d0a3661f8c5b09ba311a12fd1c10c1a030485c851903ca4c4402889c107460e6412f8613056618bc45a82c7051a30fc6098c53188e08642368c3b15ea422c3ad8c57096a2eaa163c76f0ee227ec4f489c70d2232e481b875919bd0a3602889c103ca470412f88b50c2618340608519217208541758c1b1846)) (q (ReplayFast.packedGroup 6 0x3400c820701b202ec00b892f036606bc0d881ad18ce17ac105400d91a206bc0d6801911fa005c49782070362313c006837907722a3c6334017836606ec18085f10342005a2f8c01906de081c0d88c1f125614f47a78c450bd70de41bb83bd151d005e0d98c53002e23fc471830111ea06ec3098937123a1796348879a802f006400b81b318a623d40dd81af03622d1c60f85990bc90c0600c80170366314c47a81bb035e06c415e830111fe16640d085e58baa035c2df82b107aa24320ddc1b318a6005c0d78019035a082c1038379107a0ddc0d883bd0dbe06ec5478c1f06ba147403588f5034623541d888ea802f06cc629800d835e06b400c88fd03661dbc103800d0362004c00b88f506de26f41bc8377077a2e7c1ea88ff057a32aa180c019183e2d1c94541b391a20c0400c82070bd617940d880130be206cc0d689250ee2370c5a3837706f23c041ec841d11fe0af447a87eb03a22db2180c8d10e1a0064103837906020ddc4928019035e004c0d68dcb0176036447e48d1835e00640d6820a8e1b006410385e5035e00340d880130be206cc0d68017041632ac58f835d00d62c4c49285c111a201f41bb8d2507b21c346d38f770632147446a83a911d722bc49048d1803206b40d7820b040e0de20aec145029e345200cc01911d605744688c531bb923465898019803223ac484815c8e1f16fc20e40198bca17c4615870f11a224cc4828e170346003400c88d5021a03d47214c2b91d605746e181ad03621fac33985e5001a38841fc48d191d605744688909878206b40d8827d035e30ca468c8eb02ba17942f88b13124a370c5a38933034623441dc89050e1e385c46a859311fe23ac0ae81af001a006408680f518e238e43f682911186373c06a8e0891a323543b888eb02ba06c40d68909255e09f4471864b011a000463f87d52042372c37987e311a2309c8048c2a9c4306bc0d6922a9c2f1bec4824e09836206b480c8281120a192c37d924a9bcf3c041bb4dd19da637447a2820d1af53746113820f1a8936be1de8712924b36bc499490d91c6243448e85eb002600640d6841d124a04fc0928dd1036e241441e8af31241374605f8e7908de37426eec92f0f5624aa04cc07f0131313e10381af035a313a6e5c77107b240826e1c92f0f4e24ca6d7c79f126d34962ca8d249b4f179400690e10ba931b61dc8a8e9877128c2a0851498030f6c63a4b13980224aa4dec1af035a26f46368c3a8387070c5894da5a3124aea6cfc5a30f1107fe8cf81ff0f29364e36e863f0dbd2ff60e58bfc9aab0d241a183a69a870b6c8f8475b84621d6a69ec58f088a157a69dc3c3256534962a385d499cf08d403e4ce5860e3c6a671c27704e20d2a66fc00b000e04ea66ac02f1bcd224619e833101d508de84582371121334e0b491d1221533363d389d8999327743cf89da94af0f5412382b103ee1dbc1e08a5723a205a48e44a5787821dbc1ea8247221641fc52b4cc19c9205046aa49e593ca369a65fc5b524392ef64848cbe970b012c5c24af387962ef2421c59115e5196e07e88428bef17dc32d4cbb857e3772143c541050d2eae2e38baa97b30f745ec472188461c825d8c5bd259d2d561ca8bb088c311845aa4945872225125f7c04b17dd2c6e0258b1a980f012c6034bf380962fca0bec30102fa0442173c3ab05cd06a60d48fb0997305a487b4cb5877e4972656c3bb20e1329e1ee913099470f2c9284c9586ce3c725dcc3671771045e9888116991b0f0491b4bb187462ec25d7c5c5210e2ebc5d34c898b8a2e9c3cc4c8585ba1bc2640c3bb0e7931e61e0867b2019314e1e08c52980b02bc6024c758ede4912638c593036206b43ea8a39011a405c4824c6f87ba0e9a4f5c3bf13d502660138099215531b60d781ad137a082410f8d3a98cf1e8c49b4c538ce24aba5a3c1af03622d1a3a6c3c10e99313e1bb822e988f0c241b94c1d89824332609c3d506b52f3e69e820f1ac52d1e1ee8c52923311bc5a348d18032003408781b3035a0e241ec831918260dcc62388d11ca1237624e881886070dc45e7415d82ba068c46e92010bca17c4181870f06e630741ec8c1e860705740d1819d11ba48041b8830906061cf4486892b11c6246429e811d0796160c5b28481123930ce06c823c95cb14f4572415d91ba1bcc90085e50be20574387870d06e20c0c6198187034a23d4499879f126e17046278a03123213345714c4f921a22e4804909b0b762472619c8e30342307c484c16712112ef608e8bbc82bb313c46e920111ea06942cc815d0a3a14bc27e892482bb069446a83b111c60d740d781b1035a30cc1b9815d11fe319c418415d91aa241407a859907620f3c0ae4c3386ba0dc4384890d1242047497a415d835e06b411e806b115e057449087d9186640244408924989f48041ae81af035a06846274c6781ae08f262bc5a323f9314e34e82b2986716fc2a085d4984f150461948dda4020d740068013003206b447a8c5311c6237449581a311aa0ec462b8371120a043407a8c272016249409b811f0a5e386c70b815904b6478c3ed4c2791aa248461386fd0fce21a47384c578762238c1ae8013003224341b98135023a315c4908c5b8a6e4bd262bc90d023a17ac0d78013035a315c0768c5b0b7e150491790fa98b724344928c2b226a2ee262bc90d0bd6) (q (ReplayFast.packedGroup 6 0xf7431286a4915b14c449144e98a7a13a43d2843490c7218c8a8916b169513a62748434909f1abc2d390af1a7513a627488d7109e22b449c8935111620ea456c939109e24d427485c511ae0f944df90c30de620ec49188e523ee160425b890110ca4024785891e911747844df865d037621ce34c8be290e3171425183df11a22d3c0cd925910d7146c2a188a690c7169c25187090212150c26c44e989d2249a427c7a9086921361ef872f1859212e06580c700350f8e1f083e3111611da274c8d71096047c274484b886a212c27488d690970f841f285ab09d621d43fc8163031e0e0c4a085830b0a235c49a891b0786300c41dc7ab126110d621a892c8c630f0c2d38b5d0d5e00ec0b783fd0c0a34ea296c52d087210ec6ba452d9ac610fc7e144e9833a239222ac1db065910de07c8c7e886b242c21b89270b6e115449c88d3122e14b460f887310ea213c3fc8881079e240460d8931086a247a22bc6910f1d115622a843711a60f941f08917124e235c2da819f11ca0f4c08f852d0c6111560b084571076115448d8593126a242c2da83e507c21c6c46989170a5613a43dd88cb07a61e3c3d18689126219bc36a483b886e249a22bc1610b22115621b88d3122e249c295876907ca0f841f185b50e3621c221bc4370a82248c22a89350b1614741f286f9096e21ac3f681a31276235a22ac455086e150449188d3122e14741f281a311ae163407b84b910d61fb44dc88f72342482c498848d1235115648f890b0b7610dc2a089230a3a058c621893511a6245c2df8191120211544988c1b234224e447b876908ae068c46b445787ca0f8c2c688ad137111562dd83e107c610d4425900910ae426c23b890f0d121a2c60c8938886f0f841f18437127211540d088e5123e16ec0c889011e0247d44878689129506461e7819088ab10dc49c8455058e246a22ac8d3122e11fc48f443791a6245c1f283e30ed2335448d8437091a24c40d181a111ae322447285910b7a20ec3f18a2711ee468449a893b184e248a21bccd512361da4469891707ca0f841f181a30342235c47281610b2216f441a88631076213442987e308aa115c5138a390c96023447b8907181a23b4037853f086d33562cb84fc99a7111c0d84c8982c2235a4a0c3e507c2250263fc6fd097918c663f818e886b0f843188487086930ee2df8c3a98ff423c2754c67806e206a629c415082e177c00383f8985710547e88c2a989f18a418d4c3387ee0fd40038f1098571a645004bb787ea4a1c304878096db192c3798d3a929711dc82a909a832302f40c84949872e0e3c49749478b3217524a1c6fd103125065b6886f09d5244e429845a91a7234c485c1a111c923868998cca91b721b443248d391b6234c6198613127106461f083e30b76415c0c848df8c9634ea46dcc3311a616642ea85bf0b7a0f4c0d188df11b6163447088810a46319a46dc8db12360f9c49148df9866234c3b4816307ca0f8c2de855f0ff20f4c2cc85d50b7e220449348db9866234c2cc85d50b7e16f41e9876902c60f941f181a311ae164446d883b18fe0ef441e8865023e1e144a486f31ce1236e2de83d30ed2058c1f283e30b2220ec63f87e3023e28e448548d391a6236c619893511be165448948df8ece058c1f283e31282237c4a488e10b1624ec3f1883b0b76250a46fc767128e237c2c98c52928f16dc0b183e507c6148c5db8c4e9283166c489c5d50b8224e2488c9bd0db9236e3cf893491a730cc2df85d50b3615fc61384db126a234c2dd894711b6250448880f70a6e0d9c08e8bc091a71d9c0b183e507c620ec2af87e30ff2426c4698f0112261e7c4a549138a6e30aa469c8d31276244a63fc16307ca0f8c2af8c718ff2063a633c7f30f76307a629c16307ca0f8c2db852f106a313e4378c1e9223250c7808910928f16ec2de8946988b1c7c1e581251105310e2c58c2a9867151428e83e51866219c4938c43188a313c49c8c5311ae163407b84b898a716dc60f88750ff20f0c49783c71101313e2db8c1f189b21d43fc821c988b151c4914c438a8a151c61989270b6e248c0b183e507c62edc49a4c338a8a30cc2dd85b7128530ce437851d183e249a615c3e507c61d9c37c8f4910ed307e1f283e1023e13aa25ec4bd0aa612fa5f3d0b317b71ea43d28ae0975f17fc6214ba78e0606c25c7d1510e122e3a5c8c2d5239e0c641b88f0496eb28e46268bea96db0f8c1f288348aa3154c2a8871b09d12dae33181b096bf16643c443138626321a5a4c96d12de1e844b849e59b7a27925a3c213043e3b525a2c4e109ba3a5a58fc0cf05692c5e74b8ea309ba3a6a119c23319a9295e11081bc801b003452b4b13801a334a588c00d1911297e0068bae93fb00345f349bd801a2daa49bc00d174d24ce0068b74925f00345c8409b801a026a495c00d14bd0ba600682e8924b003494f4921801a2d7a48ec00d24dd24360068bda9213003492b4905801a43c247fc00d169123d60068b1691d700345a248e3801a475a46ac00d1621234600692128eff0034904470d801a486a30dc00d240d17ce00690408be300348e845eb801a475213ac00d04e90c06006911c8377003484b41b3801a42320d8c00d0be5006e006801a835f2e140e9404f809e45320d6d1650f0900661c5877f0de1005e30d89fc802700f4672400d8026) (ReplayFast.packedGroup 6 0xa0c0e581cd0492092c21a464d83b6193476ac7a915951936940864d139b1ea44b7464d877238241ef864d011a427414181cd10b3092c58841db833a076c4b18aab139a16b42c3853d0b9e21644438a630fca294c76a8a0d107a26e455649cda12e076e0ed8957139a3c0e3d28a4a939b28fc2d685830a7a173c44387e5144e27fc42c8a2d1daa12fe3d58a4683b727340ed84bf1a731e944b844bf8a7a160c84a85ad0b9e216444387e510ce289c3d28a71143634e440f8acd0de603dc25f49cd9e36076e1ef90ab12623c0470a8b11111a1cac33483e50656076c4a8c96514fa2ae4196c94114c90cae1de87070f05076e1ef8931162219a470a872b07ca14f477a86890e2e160c2d685cf110a221c444885710521f943ee8de90172184408c8f01139a257c1e48367065a2fac0ac832b03b6256c07682cb12a20ef438381c7063127367808a39144e273450490a9142127367808f03139a42be07b8a66a157385477a872b22b20f8c85587ab157d42ae29e8ef50d123c042c185ad0b9e221444488570fba37a405c861102321eac4b68a85159242a61b392a0939b05640ab835d06ce29741b7806b0472273284fc3bd0c361e0a84ece090501425e3d58ab28d1b1a3455f50958f4a2b0a846c90d0d5d421e0eb8039006a1aba83fc90d209507260e49079806208f2170c2e121d941c62a1911ea0df04c4397886aa0bb270c7f945178a2e02fa82dc03107f939e60d88c291cf125ee831897b04fd251612381f9128a097a593cb27164506b63b791e10b4e06b279dc6730dbd3c966a48e8f028238f20d6c1ad185137a62d690c88a2f3cec28b42dd85ba0d6a4a9cdd71be6083c6f445179e4a083c7b542b98d4e057c15c45118a2e144488384a312a52dd61e48b7486a71dc41a9504d828e3ab243dcc8b10f61102820c39b01d64372793d1591e4d13462688280a077171460c503989521242816c73106ad408e86582409e4f39e43524edd8e5206c25d7c4a9175d390e20880689a870a0c806867c990b04ac6a14baf8e52321210bcbaf1dba3c9c1078f728423390c10b8229042125163b986671289408693d927502a605446814ee98bbe3ba268acd4b029634527f3d0e70d663f7c35c8fe68d671acc3618fe0a03705a482e4d3f8dba364c3554b27964e2cda108c2111a7d405e72c8d6b02823ab2806c2830c0e09f2800cdeb0ccd3fee3d48ab49fa31ea44d24fb1926224dc0d8869917453de61d783ad12dd3dde3d48ac09ec31ea45244f2f8f5229ba795c2cd01ea491a790ca6d159225b44a08a849e3b1eac3d48adc9e371e943d58ade9e2f00c42204f118b8a47da782c5c50cca19dc6058937210d3c0e40f8ef1926221cc30d4c118496304276dc62908813b562e383df0f323bd46498695126d3b4e2d189249d9f1bf42ac88189d9323fc52f494b929606ca496c5c5125916162c2858712dd3a8e2c3858112cd30061238c009d0b258c531894114f53a0e01890d49cf705a48544dcb8952199a051cdcb0146006a73cc24b050531be3b8824718dd390e6a98f2b04263d3271ccc0b1001344e68986109c63191491d4a5d86ce2972713c1330256006a710c2030cf129761b68a5c9c2f43fc53786f914cd38261ef86610cda2c426eec3671399373e2b18f168cf30b541ad46678cf2199c0d84dcb9b96006a25dc6f909750bee02582fa92a7158c25589529b9743747134dc9802a12ac6e44cd58012044c35740a1814233526e1c671203d0ca60ed83289b7b11842be4da791d618f269dc011000e044a609c1f9182520268e582f68f6f1edc4044cd58162006a644c2db0035310e074903a985b1a3c87e4c298cee19940d84b618d1e2f72574c7a715a10d2e1a586ef224927e67858aba92731dcc83f41a991d638520c8c19103511eb60c887ac8bbb06442ee47b783221eda3d8c1910f6124d60f5883101ae0902493c53f15d1248e1e5811d123f03dc96b491b8b2628e22b9c3e70a9a15ca487cb7316c1241e2dd8af6920304745b2428b8fe21fcc3da882d051523de2dd88ac91cb1c3436f48ad8d1e02f4785905517b920ee614909a8c930de41ab413b80c604ea279c6230ede057c97882d5227113a63148c42886b24dc43843e38b8a128c2cf876f0f0240c43828389071e2c4490b905287c318241fa4191886a20ec0c887a50f5224e449a891f0b5a0f8c8298ef50f2e19242e288e50e2e249c29383e109e61204487891b11d6360c62b43e3886a20ec3d28939123e1ea449a84e90d321a541f1859f03760f9440e8c570c9623dc573891a87c710d441d8689123e1ea449a8923115a10d42d684e90b0e30b41f1890709020ef4601891a87cb167c0dd878083230e2421a883b0f4a1ea449c893507be0f744728901086a300c48d81910902247a0c8c191123d0f8627484350b0e0f941f089f924e531fe24285ce9887107484480610c2113ce21a85ab07ca0f84279491392261fa2616c4e907ca250a60fc59f0f0a1e041c586750cc623ac4fe901b11fd303631e869d0e5a1c9c3bf86da97c70f64393879c97b312a45d2494b8c8240c24a0c2cd06c24632498c6950c9121ae5a784a30b9218444358514925b1cbc5ec4917819e1842073c0e71c2913a6274843492170efc055818491db171c468819a91af092c1248dc889e70494594908f09e5234e49b8b111746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x439c2d58529217943ee0ca80daa1ef076c8738bdb103a167c40f86f30ce247843d28971159a03dc32687d2a1cf1e9456a5095823e0f3c2408b649b4f24c46d3866920613c8689c92d282770f7c0b38771048e2fc406790110c2204ec1584bd196c61842058c009000e02c48464b8f85aa04245a58bd106e22e3a194c3c906511d663b883dd17e2091c1dc87592336032458985f123222e7a71cc1210e3e388690a8beb0792255a482c1bf0ee20ee459c824907b20b540b38b93039a072c4758905169e38843084107820e01c25dec6fd24a51e0e90a89cd078224c43388bbd0f06167c379925312cd2c664b48a3914d12bb6311890e95cf0934590424f878620c486b824f123904060808b191c7124360558371037e40645768249121a01cc0f8823892130e6c1c6831486530d8c19447ad88a633ca134c52923f5099e1d582c306d206dc1348267011a0e143d64269858609a2454c48115751fae03a80da891f28e453141db891e076c52985c523ee425a392d24d01b5123e39287eb0902123c55f47eb83b61c942408f1121291c9648481db1152033c0ce89810b963c6c5f68e151dea1fac39288ff0f56439c50b8f210656192c55f8ae712d9439e30283e29153076c484819d1e22439c3d282530b0616bc39587e5110e22a2873c3db019e3bb409781290f4a3c442e58a1b21ce2f9a878c65515b9377e1b383ab059a03e46ef50ed838a090a2d7c5ad0b5e2b0a874c07b01b5439e2f88dc29c7338e44df50db8136423286bc69b220543363d28a1a96430f5486b490983b6172c6f290cd0b8a0f747888b210f322fb434f86a1121143368668c630b62160c29e864d0b9d436634d86dca19b379484a84810b962f9c8f0864b110e21442c191b1212943261df80ab203e2fe433e41fb83f60ad25fcc3bf048e02ac80648e387aa05941df82470156407c806893911c623545fc47ada4461aba083c7ad0f8904060838101217f0324066801a8bb707ac2ed88309913169c8f08219120130a61ea8165048e003463a8959019203346444b918e521dfc492484f8ede05941e183d505aa0e9c12690f50b4e07e40fb89250c3642344868669172117ce1e185a7109e032406680d50be60612427c3c3109e30a434d8697123930a61ea82b5241a07dc2f9484f8d5e213c64286ff0e0a30a404d4f058156370a71cc5f30e0a1bfc0668c2983ee235415a47eb87ba17148f9869f16221e6439286a10ede091c1e087eb1852070c8c547eb87820f741238bf11c7215a4000910b0c96029c3f587891002073438088fe9c730f741238f051c561fac05381cd1c711cae3958970a17b160c3d289710e561f9444385cf09022b0a4e4c36f139114ce2d88532a177221485bd00921362a1285ac00d01aa370a196c11d07960cb2859ce7b00350a8615f8245079e111434782a08917289c24592d89f6304741b38b9c9e5749fc3f14f0381ea4bca191c323054522f624092d89147120445e45338a66228a5b4c36308a9092e3368b6880d3036c03485f0839f17c461482830502092c86e81cf036122561b68894830718840c1432386460e1a5c7c3bd171d34f63b38d3c835f181c0d74ce38096338a6f4c4811bd11ace36486b286170eb479542fb86160bea21bc537086d295e2fd8a568e470f3439147918c461e425f6cf1d17d93bc61a1925e9b870f046e14b57846a2d5a181c3d506051f4e29487d28e470484391432f8c060cba484c3c312113a1649883bd1202186c2b187830cd21dfc49b8ba4983303540c2432d81ea4b5a0edc1db065a3fec2408f769117289c507432d865a222c5294901877a186c3c2488b83b60cb4326c48121290cb60ed832d0c9a3c042e5860b1d0a266453d8c190a7a04741b387f30fba0564480888b1559240607b80f912c624045314e858b96182c7808481133614f453e909b023a0d9c3f987dd02b23a1455c888b91160692742c0f701f2259453289019de226fa196c1db07be1934861893116223c0433483e306560cb4556848115710cb619684811d090cb64b2832d14f919360ed848989122acc2408abe891312242478aaa83b719340ed8a3d1306160c7818f01145e0f2c480464d8c9a4a040ed85cb1fa22f9c1e78f011202317e3d48a868c9b317c32687a5156e160c2d8853d2166173a395ca27143519367808c5f079e193484b8a7b0a7a04743958b648c9b317c0ed864c920314f4480464d8a7a160c78083cf0b622d942e7811d110a40243264c5f83b6317c631c7a5134d317e0ed89991e0226241e485830a7a1eac1b389a31bca26fc8f08bc30c0625fc7d882450c161c042e7898706e6221416683ab18be318c41750b3910a40247858ac2a13b02ac5a54e098492092c2264c19a13629ea395c587255a222c4b1410582ca0f6439785c518321dc416a8a8f020a03fc97890dd0c4e04cc33c464d93123c2c53e460b8b5a16c44cd42fd944e28e450242b9a58a257a142ce150e4a1cac77a83df02ce0f04704860b191a30a43c182b90b3e191c3498b9305fa0a12305ce0907be24c484e881f0c162c420edc19d03b63ddc0ed8ffb03b6193429e85ad2502173c44387e52157273451390a98f522862326c1db0b962f9c29e81db25023c742d685cf110e1f9432689cd250228e4797464d9c1210d43264e0987be029c04e80d511d910d61dc8e09213a) (ReplayFast.packedGroup 6 0x24cc818873b20f5297e59e8c1f07ca1c1435089fc8aaf11a41f8844900350b9e17386630cea3b2449b82f18e022f62173c5a325722cf476987070d42297a12bc8230fca05d40b882f105ea155c132825705cd241e2db8906a10f07ac2ed893305690bde331867511d5099e13381b705ed41fe1d382a706b52db633a8ed285ef2db417b50138a464bd2549c88115253fee1b98e8504853b0e0b290f519112f56499879895272a4c5ea8af68bb70f542ed4e858786169c8f290868daf1a6436b4ddb9bb6423c0c54deb87262f1e1cd82d9178d2c661e189bf240a21ce498863d23ee15840d9466992620f940dd86691bd61dfa195c8731d0904f64988b19027a1cb41954e6389e62af2605ca45124b23dc55e48018fda05e213fc3c1048e09fc80f83dd0ee22fc40e688010d421a7c60585691249196e76191330cb5395624191b096c302f45b04e3f926e2f6271ccde9158d388650a809512d537ae4758f189bd3127429089428977127425d4dd9a2d613343c04da78b6647e269ed0530f3241dc311815f0e7213dc90c4cb9877a24ba150c4830b760a82646d0131e15318e2ca84d8986319b436f4c298ff234f25e8c69511d52f0e47588f8955b1c043bf455f8abe1052511d2870dbd27d6383870111aa1b724b1c599120113ce2c88655012a289c6ec878c850b0f7c77a8e1502ce324c605828509e51e76475879c92730b5418c41ed848e07b41568deb0be1070e1e086770385228e1bc8b2106ed0786004800703c1157e31288b3056a033420b451f800e03421a3c34716fd138e2358481177a24c42d384e319aa2402271c13b090211ac5de848f2186076c557898b2179123e8f086691786169c49883c302ca1dc41ec8b191b4e24e2235c13b212e04ec4b184810276076c6f28ef50d322ef4235848f077a182a247c587155e14a453d812116ca298a235cbbd03b637942408e1509d21c5c77a86950d32161c0b0813b0b9627d43938aaf091e222c3bf85ab0a521f8c3f287ed07ca21b444385490222228c2e78e551cc611ac28f8aac88d72ecc08c84e30c22157c06a8e3f08d636341308a22977b04ec7fd4b75823e0ae2305ce150c161ce25b2c35f05730ae451c41a7834e28e23e1c5530f85262e090811f13152c6649889011143177c4504a73867a040a4fac9311dea385434c832b8e4e23ac3bf832a914703d407b8a7291431a644fe47d3a2a626e2326c3cb0e3e220a2aac5550fc5123e2478962890304ec52941a781ea0db4848413b8276067415d413b8f5604ec0d3858303b625b45688a170b5614a4240413b8f56193415d81a703b62b442948f1b15a232342cf8ac9093a3bd470a83df12da059c4a18a6d027613ca240ca270fca221c240455590da47721a2c7e30aaa1f9a15dc1a705760bf63d589a28577069c17e8de50c9a47844df8603078605940ed87d30d02190c31f87ab15a2122408f85290b621dc42c185cf16ca221485d83c7079e402484183a7148e29341a282ba8fa71eac0d38de50c9a076c56889bf0de6160c24480ab0d5e03b408f852916ca1f4c1e783cb1592291c6148a848f072954877464d834e3c72240c4890b9d0bf60d38f1a857303d484841a78f06222c0ed864d034e14f43c190c31c2a1c5c77a86990d2a224c2c188a30e72182c1de88a10b5627d424085cf110a221c41487e505fa0ae471c895a93eb28fc4b28a6516ea29f2451c53d0b061c9c475877f07ca0cac45085ab114612042e788870fca219c17e895b177a259a451c96514ca2ae424e894291432aec2d688a2911719c436f4889911625923c1c64d034e076c70a87171dea1a6434488930b0614f47bb85ad0902173c44288871112215c41487e510ce1f746f480b90c2204640ce90ab0f061ce462f86e70dde388479783b91362228418a80ed177122861dc811906ba45d40ac81bf18611e0e77a86951c2a23ac09681270be2092c58c87831e5d182e77a8695112638541ef81670ee21b9c377881f074e09445a98bd0834f379430583bb1142169c8f089bf107a069a450c1db0c9a379430589f518c61a7431e85290b560eec0b287710b063f447bb811f0902173c5b288850796402462f8a4d16420b545c380b9049a2284884907e98c7076c326860b212a27d62e5899f18c604e4540811d0f522b4c4fa853d15761204756460b83b619346f2860b197216ac87390950c7a1c5c7978c5f10763f42873cc41217b04e429485cb078624c452e83731d36152448e8cd58d321b7265cc60b0a5216ac2c18cb90d3a18f460687171eee3f44240811f0b9e2214804886d149a13c405c8475056a0d3c7594cb987b205943b89095178624c41e191e10cd224e64fe8699197224743bf8939118e335412850958a52160c7b08f77212a3f42305c99f14d216c46318a8110761c5c31e860a98c726c4606860b8a7a182a620c121023e26225bac12116e9182e3058583133e2aec52184810fdd26c63d48ad2914725a453488a31575155643481610aa9193685e819d03b626c43d28c6321ee43340ed90e70a7a2f6c85e91e10cba26fc6208a710c36193408f858316ca0f3c86c8a4a9883160c1b690fd159a03e45de8c4104d143f64df86f323c219742c181bb0c9a0db41d5811f0b9e2d9487e8885079e06dc8048a4b13ba293405c90d6a1fb173c5b288870702465a85ec1db21ee)) (q (ReplayFast.packedGroup 6 0x6de5fb83010f3106ce1d880b2803b007450a410182420a8200eca6b020225ac07a8161003a2a0c166835f049e0eac04b8373036e224c06783db15b61da41e6871d04aa3bb408c8beb105606cc5ec425595062b6c38e83cd0ed20b341af8737159e3d6439181b3105506de4b580f502c22a0c166835f0756025c5228245079220cc0da81b713ae095456d8769105e1f8c04981711562023412d866f1b45095661a8e14849f04040d241b38756208c12a87b48203285400e8097020229ac0ce8b8b13422a0c6518ada8203040400e83731d0a29ac52289d7057a4b7a080ca6b012e00748a48373033a04040d989bf23c21c1437f865d24aa06c20d9cb1903662a0c65189a083672c0c4d98a9901f214dc08e8ddf0fc20562080c097003a0dcc4df8ffb104e139436e401d836625ac50a8a6b003a275c0db8369012e04046068adb07aa0de407e81a5158e033c4c08acf0b6a1c6c29782670232066c1278ab10cde2fdc1f387150f71093e4b58a1501fa2b1c2cf80f5036e0da41d58a271c4216443f487e7231e2044412838504da2fa41b541b3942a29ac00e89d7036e0da404b8101181a3a141bc81b30be6211c31841b395b60f0c2d38acf0e363bcc49986dc820304044b58a1514d600744eb81b706d22914122809706f203f40d28ac707ae057c56d83d104d620cc0988981059631541a8415f926222843344101942a00745228097091e2b6c4eb82bd033a26842f28abc803b025c00e81eb020206cc0678b1f21ae20c44c08697071a24740af41b3812e007408081a482f30f4c0bc4101981a2b6c55e85b903d604046068adb033a26841e983c30b4e29ac93183d5158e03e429b8b9d023226fc8f08693240a1dfc0d982dc82f340244628b4122b602e408c9203181e176a080c3c30b4e040460c824e825f24ac2ab409392d638842c88178803b498c12b81a502ce04bc3b48097040e0c743b78929142a29ac522896b07560f4412280f504d6136c09889810b8e02e455e85b90d2200742cf84a30afa110c049878f0e2e41c428d88a70db9024e0b082450756232446687e50f6a205c3de8171059e0a8c23e808f0126103484c84030f6d007655e86910b72260405c83d112d629ac0888ac7190a1bf429b88af232a212c40c87e3003a1574462881310ae11ec3c782a3116211f2135ca6b12d60f44567815f0b6a1c6c2978abd0d221e3c46488cb0fca1eec5138a390aa21164558426781ea056413582b884af06740978207063a025c50a8a6b148a268412283d10b7a095c55e80bd0d223c2c3fa8847102e1ef455882a3088a2e3423e847f0819095e0b183d1075609141e185a70ed2087493687f101da203c92791e1030a0b9432591ec82bf29ac5678e3912d504be04b8adb1262123c45081a51c2a1c9c3bf86de812f025c56b412d8a563c7a094c4a306a5025e50a8cc7012e04a41de90c104ad04a6535836d02520de44eb82c30c663d42094ca6b06da025c0948373025e033c0ce898112d62b3c297834b157a04b4663412f8252291415f8267198e025c53583731e02067455e896b06da2b3c6f4852f158e04b456783e716e22a8c2a68bfe825b16cc07a8611023204b40938159057224ac3ec855310da13ac20090e9154504a6535809702be095c663819d12d6033c1b683ab02ce1dbc2e48611157a046462d8ac71da62a0c1508acf20d604bc09484491256006c03b80da854303d42978bb90e3e16cc5b2826b8f861f6212bc0971562067417a415f998e29ac04b8a4504ce06744b580f502c20afc1b683ab02be2a0c16683c91282095c56387db102a0f9c55e8aa3185a14fc05c8d1282bf025c2e48a6b033a25ac07a85a306da059c3b7826b159e37a42978ac71c2a3bd417b815f0f02111c2618f4e84d741bc0888e3a84cf025c558826b033a25aa07ec6fd01fa4654815836a812f32bc04b8a14816704741b38c5a812f02cc04b89a115060f2c08e8267148a0a8455882e7157a241c5498acf0fe614bc579871f0f762b1c278845988020f9c55142a18caa0a8417ace6312d50a86541811d079645241508acf10c62b1c2c48537157a111424185bb21362e743f880ed10a2116435742a1823a14bc5798b290c9a2b1c3f8855d0aa62d2c428808d08b5099e4d08cbb157902ce04b82a1157a06944d08cbb148a0b9c567852f023e16ec1ec83bd02ca2e3c059873d04ce2a3c56380ed01fe275c65b824d093a006c161863302b207dc3ec87df201221b44558a4d23ba13ac23a871708de41ec369830911bd0a864d0809705aa0f641de8ab1157a0a842798a451d8625aa133c5a705aa0ef4181837103d62e1c49992932212071c6108136812f285404b826714d6268454181a5059a0d7c1d583c30e7a03b455e85bb213620ec97987f110461d0c17a426794d61d3c4d0809712d62af465d8a451e020db41e1873d01da02b41d585a3159e047c29781590fb21f6c804880f1046293413380b913ae421c50e80da812f285404b834b9cc62ac204bc96b1342025c5358ab11506457455e82a10b76291441d871725a5025e605896b1e020f643b78165078645748f089bf25a6086430180970dfe2dfc5aa834b0565302e6058ab094bf297c60f86630cea1bfc47f89fc97b305845ec4ed3819e18441eb90c11c2a0e341a782b09d930ef48604bd981ea0b3412b4b3d877a) (ReplayFast.packedGroup 6 0x31fc553447b88f627322a8d0230db914e612282bd23d50dae60a85cb17ce3c0460a8c5f0a7a0eec1e785b106d514c629c8aa68a3f0e1404984d1982a3f4225fc5cb0911127e78587f10fca23c43cd44898eca06921c2c2cf01260e141e8c7ab15a10e163d589a30b962fb441e8ac90b0214c41c285b1157e12243f743858b962fb41e78f1b1e022a1441e8ac90a620e144b6920b157e285c3e98f0a870b16c41de81db06d71cf408e836701da2e721b4c6f5093e1c6416986e486a70f64352879685eb07a464342cf945a12fc1678c151ec10b3e09d8a3c8127024c0cd8093059e04ec53142cf8126100c797419b8f5629b20acc7a514e1049e2008fb681270d4c0ce846b024e0f440ce846b015e0ee42e483df0b960b3c6028093209e24140df81cb07360ddc0cd853d06d2152462f8e1524f204143d483671d3604845694127833a11ac2e5815906d6032c0ce846b070a049c49582f4870b067423582cf070a14f475189cd25623ddc77a8e150b5a1a54475847b0fce1f9443488870b9e12141f48aa1153e2a9c07b84ba88f7332c76a4159833a11ac2e5815906d73b245f64159833a11ac2e4877102ce172c16789cd18be3bd470a858725621a5434c84d10b3a0dac29e8b6f0e722484373857301da042c0ba847b0fce04643ee836702b1134677a8695033a273423583df0a7a0e5458883670f522b2c44c8ad2891f1554665447b8c22116e081884a88b3071c94744578d221a3221ac68f15850d4e5ed83bd06a61202206c5791705100e33786de87b7368460240cb819646021e8c0af0772385477a86231e4d0f361de835287570fac42543958cd61b7a1b4c01107ce040c03e90fa81270ee482782490ce6024c057824b182230142e483df086a24dc4768da106d2212c21c8baa824f049c081438587be260481d884d0e5e04c433c837104050dae2e4877102ce41ac224844707de24dc1f888708337212c06d8c4903350da647688d10a3612ac4254353a182300c78d4351917a289a1a5c29b18090c8e4498be685eb3854172c72d0e4e0b86386826c85bb0f3c88b42a98b7a0f4c39f878e850b086c6ea426da0fa0fbc66941238716048a09fc00b000e04fa11cc05d20e600aa0facd6d2512109c6af41ed80760fe20e1c065026d06b6004851e806b01e403a801a803b0074905803482bb05740d6815102a634420d6ce65029a35e20aecfa11c9e053c6ad410581c2434a058d27702ba386c0a48d02806b007444580348127029c5a84035806a00740498285198d024e00e80350126091c0d280ab0b4e26fc80c8cb48127024c0d24097872a2162049c0b101260ddc8a2801d0b4e207408289a1198e007404989bf006a47842d38cb30cca324c04b89eb1d160e54588813881cf188c0d840b1803a00d404981a5037e02ac35780b123c226fc07f89eb0cca311c30d90dd00e607d411c4097803a19c4049811d012d024e01a801d01261dbc0069011019a2c4a049c09301ce0692082ca4515ae0b044eb40e7806a0074663867101561abc48684d1137d024e04981a4819f15a42b88bd51469024e01a813d003a0f0405586af121a32dc07681051342024c93683cf1489025e51b82a9131d00e6003810c806b007404b80391e0a06946e1874d006a42d412383c102ce28c406783db18021a5c15882e103da070c8684039998e00e404b83dd003a091c1e0876f034a033c2e480e68073025c663801d01561abc12389eb00722fe40ea8165078226141ee81ac812f09b404b8a4515620b7400e8a8315ae25ac2c88a6b12d603d41d682cd07920d7c1e0817512821f8c3f38ac7105220942cf87a3192a0c2c56d8acf0de6128c3c486650cee24dc0d2886b02321c4428e82b885bb2b5c0ce892513410aa654b8a8d11ee2a4204bc09704db222c00e4097a3b2498c04b8adb15ae29145358ab1157a2684347819d12d6164451c87e310ae09b4567898120de02e45638bdd0a6e3b3a136c59114721f8c42b852f0b660ae45f28bdc812f302c56b409395ee241c52c8b07115a2bc200ec097003a0ef46018a15003a025c1368ab1059e20f4563853705522a0c8a482dd033a25ac1d880f725ea00740ce896b0762024c3f188130f7e058404b82cf15b60f343b482e50172033c55e8a450d22091419142e5823200740ce896b0762024c3f188c5012e0b3c56d871d079a3bb41ed8a45157a16e422b42dd95b62a0c38e8ac70a6e16243b48737159e15242da8121093a32f48ee886f172a20d2154c01d107a2b1c04b82cf15b60ef43b7819d167225ac0b083b101ee024c3f682dd05522b3a16ec76924b50b3e09e82ce855326040678b530552197436d42cf877a3bd419586990c150a8636d870111a909b616e8a4504da2a0c4d082cf15b62ac400e8097184a1fc43f28a27054225aa16ec26d150626841678adb0e3a4bdc55e42cf803a0ef404b832b107a2b3c5638ddb01722af405e8a450c7a1a74439862b056909b64d081a5003a2e3c56385a702ca025c09e8adb05aa0ef43b782bf159e09b452283d5109e2c8487a824d059e0d6c3988b90859f04cc09590da84db025c00e813d15b626fc8f087010efe2af413685e5057a275a15fc3d30e362c92150c9f5137d09b62d383bd06e207cc11d8241114a03640c2426b8cde24c436b83e484af032490642558716305a127ce7b1255))) (q (q (ReplayFast.packedGroup 6 0xc2c1228e17070e0f9c3b3855b0a623dda09dc589003226c47808c5f1e223d842e2877102ca06747e885b10a6620ec76a871720d62e8c3cc8f7708861a241c486d30e7a173407692f2824f3cbc4d88f1106d503fe0ed813b155d00662e582bb0d421eac00c82bb0b0629b2065c3b50ece047c0b0849d01ee332c96b87e3201221b46d381891499006606582bb024e1eac2e58bed08f6482c4b68a1701fe2a1452f8abf0b962fb41ee85ab0a4e0d4484b85a30cbe237437987810f0a19d417b90830f3223fc2b5801886a3161c1a84353933613cc4bf40ff8b0e03fa065c7ab019503fe2948352819703fc32d82bb024e172c536896d148e14a42358587113e0d4c4d18a850d42059c2d182bb024e25b42e48e151dea032c39682f71bd21e0432f81bb025e129c90c46f587164b22375cb6120aa0b7232dc2bb1e39099e1b6826689d339d473982151cfd0aee09384e90576305423542bb89d20aec09385ab0a4e34e432d846b0917122c1f392aa8b3f138c857448b8b3e2074866848b0806294a245c5870915196e27482bb024e136c32d85a30cde1e0437992830c7a34e424e86ea8cb713a415d812709b64a0c31e849d1a72196c866881f0de61bae40c81588cb7049c15d8d390c7a294c04a87a50cb629c231ec7a5159913a62e582bb17cd138e07a80f912cd120638686da85770aec0938e2e8577049c15d840308d50aee09382bb0b0e149c7e8846b11263bd4049869506a6317c1ca81a886a704845b242bb88d6100c4e6419989d23852093c2bb0b961a8409390c3033203fc15d91e1137e0f0c26d85cb09021cf433182fd210214a408f86f505ee0d4c26b920483f707ec2718a6525e629f2271c4e325e6281465d8a6c89c72a1465d8a08890311ec15dc127108e138a093cf1d0b962f9c0cc8bbd033a3d8409380ff1fa20f3c44087f110ce0f9c7978e172546494c76a4127833a3f440cc84db0b9603fc2a6853d023e1bd43468f77082a049c3bd41fb859e4bcc5174199890218f45c591e1137e180c1e183dd0ee206740b284db0b960aec905873d0cc607ec17e85272102047c37a8a5f11d627f43898d3b0f321bac0cc907e8deb04e452e83731d35197e3d58ac885772e2c0ce82bb212d18f678e8481033a16ac31e869d0e2e3f4427185831e5e1b6c41d86050cbe27f462f44818b962f9c24085cb108e1a8221ac45708690d2e3398c05069602bc715452587fe4a9213fc77107ba0e145f8827f217e192c33b8deb0002403a093c525024d1b960e589c0825f1674097412d8b6604b2191c32317d912ee2c584ba8daf167c6ec46d38b762e3229cc3c90a711abe2c68ca48d4b178c71f434b86962702350cf1b198d0e160538384819f0e3c06746938b62241a346c5e7114103fe17180fe86d70b8c1b5413b889e04ea145c3c9051519c6103887a8acb15944a5466982d2372232ec9e5017d12d625a8da904c2367225acf0f096a3dd2326c65921e1190e110821f1ad918ce1e983cf14950d8616683612355121615b81f916a9049e24281268c6327e4521435b87b20d6a30dc8891555182e7478f6909be3d6a2f9ceb51fba137c7e0413f827e4b1c82180b6881b15ec20645e58c9600042484189831211cc27545db898212422e7d00922b516b602e91128b4f05ac573455d899a15722d2c72b156d160e2c183b905c603fc12385cb0b12482c8278bec8b13138c23d45798ee20f745f883b9015e15e48858c6e8af30ee412380af01920e14141900d0af2006a2c1c1fb09c607ec60a82e301fe172c5c58be6854307e433c41fb83f62ef40fd82e301fe0ef424082a105aa0f7406790f5191211aa150c1fb0902076c17180ff08d632248ae8f2083f7172c5f682e301fe0ef43c385a30cc6240406482a1015a3c6c84686a1019a07ea150c2a11bc9160623380da849b04e408140c9849a0324224809f011515e60668bc684d3177c2f08b6c815302a413445738ca21e322b8c4910dbd15764e084cf062d155e8978c8a8aab10947e145538ac646da28fc07721d900b60e2802c89a34364472402f805e46ea25fcead09ce3eda1e6c4c9036107be0f78240861f157c7db42a1861e138c17180ff061e172c19183bd0cde3ed438382a0861f172c1878bec870b091c1dc9190861f06741e6846a84d300c406d418598520b720abc8e71a3903fe1c2836b059e024c07f84bf09c503fe2e581a50a5213441e7811f09c622043f987dd09b6172c2d28c8101da03fc134815700d606145da867308d21524602844901b60c3c01587571d71061626884e30f52169460a83cf15962c9438b83bb02ca172c5f38af30e96317c9368a8f210603b4463818489a3134427143859e3a0e14905847a870b3c7478d80930b9606941de836b012605942d382fd137e47843838701070a0f6454780830c861abc4fe830916790e1626d883d137e0ef409c838508f704ec84b43858e7a02b418784db0b96152429e811f070a364473e825b0f56285a1c2c5cb0a7a152474842bb889e0aea1b5c36b0b060e141678093133e16c43d48ad3107a4a0c4fc9009110a22a42e7436b870a0dac557438583b60dae1b583850f523054569436b8a3e0e14167836b182a172c5f38553182a3ddc2d88f0b0fe240243f2888508f5154e1dc904f015e092c04b447b982a27342c292b108f60f9c3d485318a62) (ReplayFast.packedGroup 6 0x2b1a2d1c019159d166e00c89a08b130064494458780322b622c2c0191561160e00c8aa28ab7006456b453d803229d229dc01914d514de00c8a148a6700644e245318032275a294c01913ed144600c896a897b00644ae44b3803227ba245c019157911ee00c8a4488d711ac1108227164511ae59b821f1895115e220826b8a8e47020edc26b03b5110e4b783458f3e25c2187c247247e407a154c2a90886076a154c01915b211ac00c8ac115b20c3c1a28ad30a822b2c154848b12de115c4dc8a1907b611ea23fc009000e0e14068445780322b64187834515a6150456582a9154e122c4b780f70a3a110c57085b907a63ec454387e30fce40243ee8f0b08ae29240bc89da88f7006456c830f068a2b4c2a082a91445110e00c8ad903422694187834515a61504565851d1e022b0454385bb07963ec407b84bc868b006456c846b05522a9c9718ac10032047c1a28add0b6e0c3c56c847b15c2306c2218a4910ea1fe416e447b861e1474626847a868b0d14560447d8e160b541b881c708b20c5c1d489e68887006428e8ad909e21c5c38d871f15c223e45434345823e136c1548aa70802121c2218cdd082a18941a28eb288870aa455384871eb61b347dc430f803214a44d28ad9061e2ad41638ae107a6110c5698ac105522a9c200888108fa047c1a8c7f30f7632fa187c529134a110c56982a9154e2b04200847f06a22924187847d855214fc55343458d1e0d14524445786de1eba09dc72f0275110e00c84431596309c56c444380320aa45538ad90b7e14d422185d4868b006456c86890d1647d457042bb8b761baa154c01915b2068c00c8ad9068a309c00c8ad9068a15142df8ae3003225bc56580f715b20d142a282a915ba2ad415d8ac1090614dc72c42bb82222b2c4b78457003214dc56c83450a8a0aa40d089a5023a2a1c5608ab50b1a2b7424188f70576326464b90111491115e00c8acb0a6e2ad456c83450a8a0aa456e810508f90d1600c8ad908ae2b4c29489a50b6e047c1a285471596127428e81a3188a25bc543858d01ee23e425d871706f6123a1a2c01915b211ac00c8ad908ae17041a2907515950d1600c8ad90346115c2e082a90baa0064569852312de047c56e8ad90b2e2ad41a2847d9d5a120c560434581ee163429184b10b6e061c09c8a5511f2428c38b8bb3164a0d141bd817488af0aa40ed42bb956a2b742418a1925620aec341809519421e347eb8c2310aa12cc40042a980322b64235801915b211f456582a9184e2b4a15bc8d516aa0ada154c01915b211f4565854708ae2b841e98ac10b76061c15484db0a5e047c440871b0fe61fdc97b88830f76233c524849b197e1e3c86c846d08ea3ab47ee8e0100ba43cc8c984d8897b068c4b7447d8032115c57082a915b20afc56985bf0a8a175222bc01905522b642e081a3183625bc2ea8d251492151456583cf15a6163407b84ba855300645608ad90b2e166c2ca8ab512de2b2c29489a505522b4c22b8ae11836292407b83cf0a210aa600c8ac10a5226942dd8ad90b2a2b2c2cd896f01ee0aa45708c1b1e02292454383cf0a6e3ec2154c01915b2166c4b78529134a165456580f70a8a2b042dd8597156a11142b485670ac2158c1e985370a621f8c4329195199629bc9588fb1150e4044524869108fa0aa425e4531803214a44d283d315b2151456085bb0ac2158c80488c522b6046428a87170f1e149634486dc88fb233c3fb88cd0f7a16ec05e869105ba149423e45298032068456c45278fee16f47f5451180322b642ca8acb0afe12ee2db811f0a462c945c487451739122e00c81a315b111ee08f8cbe8887006456c85970b2a47042cd896f156a107c1fb90c7250e00c41408a19012a370467984310885115e00c8ad908ae11ae0d089a488af12742da876902c60f4c40687f91101110e8638dba87c726943d089a287a32b4c3d08ad087931dcc3ba81b087870f7466b4387987e09741308d9686d7006400e8be686a316dc7858445080211fc05e905685fb0bf482e89c31f561d4480142fd8de620fc4e18ff50eba3eb2173c019142a498453542cf8d56360a15dcadd1432195455a426b8f4e1e7c56f41fb999a276a0edcae10f462b720dbc79f134d066e32986511419062629084ba82b3115c0ac418583763c620acca470d1628fa09dce270a29049e0b1818481ff015c09b409381ae001200cc0930032172c3508be70b1216bc4238d3909160f9c29d92aa812700642e586a117ce16244238d39182a056490a87e710d203d462b86f30c7a14f425e40198b96024c5f6801907a2049c07f819b05ce0daa093c01901260f44780812702760bf42d887ab0a7a25b47818a848277049c2e5809317da03fc2d182e300320f4478085c502ce38541ef837314ba04ec1f181110a7a138c7248d3d0a0a245a09dc6750cc624da093c0ff0b96024c5f6920b05c600641e88f010b8a06741e191e1015a0bf439e86750cc616c407688d3126e2c4428883dd0a3a07ea07fc47b0127006409d812712620624788832b01260b3c53289871e161fc43f280ff04d6300c62b920b108e19bc1c49205140a256c751887f036d06265348b8b06d504ee00c813b080603fa09dc2e3003226c47888f011ec2317c16683c90b1204ec2c28f79139a058452e918f242a06d43f387e50f7e301441288872152)) (q (ReplayFast.packedGroup 6 0x41e2c180fd1552306c51d852f011a2a742d989151062258453c90b10e3e0484278845502b610144e781071812282a083c08f020d0bde54e858301fa2aa417b8c1b034228ec785899685ef143c080c83112c2040454d85910b060bdc41e8a6107ca14742a08aa106da2dd41cfc39f132d0bde54f83dd05ee29821eec1010b0603f45548cb907ba0f641ef8a79132e2bcc550832b023a0aea1f2c58301fa184c55442f781fa2aa44188961128237a453c8f01154104062c180fd1552184c54e858301fa2aa44a485990b8220c44b08697107a15045308aa1020229e447c89ed05ee1cb4260921907c91a5e54f851d01fa2aa441889610fbe29843f7849d15423c0434b47ef906225843ef894314c11f7e54e858301fa2aa49058a0b182a32e455283dd07be28ec65d89968d2f250453c438da066044207ec58301fa06ce0d0899681fb06cc07e8a790f16328c1c687de8367160c07e8a791062258454f81b30fdd03f63c587df073e265c2de883112c203f4550811f0e360afc2978267153e0e3641e8a6081fb160c1cf89970b7e20cc2a08a9f0b3220c44b0838d103a282c4dc87e320122d0407e8a3b017a2a7207ec39f132e160c2cc881d141616f4418896102f2273c36e80fd0d361a5c4b18a60871b2a943c5838c9067251c2c1472b81ea1caa418c1a30b05198633086950db51fbe3c587a30fbe282c8d08aa48a7b158c89544bd8fde363200cc0190a7a12f2417ca1f003920ae6e98e971d3a16c474c482987f24be41fb478d9fce1acc36586c51ef51d6636e855a8e2712747a488be8dfb1d9c2228837140519b606a8b4a8af3068438942b7a1ae0ada22dc19508b5073633681cd0e163e12187c06113c109fe37e8a6c811709fc15487590af209fc1ee83850ee22fc485f903f0d3e432404587a712d9022e13f82a901161d643d38abe81170e143b883dd17e242fc123827f0af20ee43ac808b0dd6203c81f830f011a1e342dd88290b2620ac3ea87e910a615cc3ea90b70fc520ae2bc82470ee20f7413f83b90eb20e145f890bf01161bac407903f061e02343c6882914f616ec79587d4905309fc154478d84fe0aa41c2877107ba2fc485f8247056209fc2bc83b90eb2022c37580630c2226643ac8579077209fc1ee83850ee22fc485f903f061e023412382b101161bac03186111346164c328878d10aa1fb43ea46eb96261baa413c3b30a6d1eae00e8586861748c418546918b4616cc2c180d31e3d155678085a283eb07d434885550f563582411c11f024226323bac77513162a2a37ec6fb0dfa2c1240fc3c916f5206e5f78bf304262c6a40cc5990039205652a807c90270e1c6d148119ea23d2c32a8dee901f0f548a746e18cc21b82400cdad1b1e052467847ef8fde053c0a28cea8fdf36240a48ce888531dbc214459f8fde0fe2271c59f09c6256a3f7c03b20151c6653680f50e311f861fa928716b11f7e553879f15511f4611e8243067e1f423e1c3770415153e2a78ae51f4514f607b853c8f7f19d45b542f986e20be2318c5bf0c62267a106c7bf041a3a240a08e368f7f3a040a08e328f7b04441bc8e4a8f731e8c4d346b19f2a1ac47d786c11f511ac67ca86b10d6e3e9a3dbcaa112c216dc08f92d68d631ac47ca47af9d32354c0a48f90850b0a1467e8ded041a3782142c28519f6083c67c4285844e0a1210dc21b1e6e083477c421b844e086c76546458c8a11a23d5c691084635d2348c1f50aaa10b42108d628aab10c4217855488670f640ed44298ee2076a0fac1f5251210cc2148fb8886b271c4f4869113f5056621a815915bd19261ec88eb0cf219223d4c3b912711e9618c82d506ed1e7626781048f372d147c7479787b21e723c7c4dd09be3afa3c4c11f15a91dee08f89688cbf26244af8a2f14fe0f3c32f8a8084d709ac8314775931604744d442ef85de29b23b2c60916bd112e6d0916308951d763d38ab28ea31e9c4d1474da2024284500474388f60f3c2cd443582b210d452542bb954a2a6c51d8a9d0576265a0c2c18503610e861d088d6889723041fb881b1b3d02763d18ab68117092404e808b0896350a395c36d24d91c8e46d91dc8e3b00745f6471994da03e44ba4715894612ac08945cb8b322e6a2dcc01d0d5a2fb21cfc1a10b050e363d18aa8868f03b40c443118b7a0f4c641818e82af055c7118e9f029a34820abc1571c9a05046ac4157828e050c68741518622055c0a9815119fd0c4668b8e9b029e387213ac11f0242264209ec39f00960c42096c36b003a2fb42e585b906da14ec09e835d0e963c0424585a30b660d1c2cd811f04ea11ec16e87f30f76477409685ab0b0601ec6c98b15163a1b7c1f3868484eb0d1c78083d905aa1a7447d91e714aa0e341d08274868f385477a8bd1038e090c87c80d70c2109d616a869d03d623ec181892d068e0ad413a904a8e2700745f687119c2a3bd434a89370e0f181436f46eb87720e9c5cf8bfd014e1baa1b2c3650b5d1ace3598fe70d7a1b3c7fe47059da2084c69846eb87163162369cda125b91a862dd818e8d1f11ec785848a85430f5439882a08cbf16dc08f891e803300644b9401d8032007232dc01914ed195600c89188c7b00644d645cd803248922e5c019229116e600c8cb68b63006444b44938032124a24cc0190931125e00c84968b5f006454145ab8032) (q (ReplayFast.packedGroup 6 0x6ee028804b007a1f5c8e0845d0a0e3bac118862d136a44fc1ec81bb03b618b469f41bb85e21efa0aec62d17f5045630691210112470404080e1087218b45fd8eeb0c5a0354071c55317ee11a428a84471db9038677584390c5a165c2318bfb1b9e1cbc05886df0d4d02c636c871c81033bac316808102562fea040c03d0fae0224775834901620d0c87191c10096448421c80510462019c00d80871aaa02044da830d05f902d6284850d0921020604080b5170a470c2cb83ab034902c601e860d0096038417480871aaa0bec08a81d68113012c01e87d7224210e402882310376131426b80b101120ba2058c4c5007a1f5c89083e708720144118860d0c5a2cfc26382af05560a940f582fb03ae42fc17d804b01c6406c5c282770db2135405380b102ba0d7c53644d590021ac43d78ab308a63e7a263c62d00ce012c01e87d703761314263841d09ae448421c8051046218347758baf0362022406881a10b8e16e490c8758811318b4033841d0112141c17e44c5a24210e402882310c5a2cfc0a180510462012c306803d0fae18b459f912108720f9c1a481950376019c778902109aa03a400b84d9054a131420e83a702a219a4784830d0bda2c021afc35f150913563eb80670036401404484a322ad13163eb862d00ce42fc157841d01d21434334857d0c821b64359855a83770144118862d167e448421c84d50b2a16842628143828606ea262c19503490d2615583491dd512f62ea81518c5a019c38741438286054221ac07700e6006a1f6c05710290f0685f82b4875b00540864335948e1e8c525400b8016004403e4155a40a1062006c155001a0f0440c911b0f0907c61bb8177106507563f7897082ab007400683c12416055403b807b09dd0556006920b078220640aa90310cee416a0e7c7a315a9055600e88190baa16fc1e090310cee482c309800d01b2068403581a3234200c441e83791392075413e8247039e25b45598a6d0b2203d496887e70fba1edc0aa41cf8d4e07062ac8830837705446608145029234120aec6c90d7a3b040a58ff6816334540a981471d21029e2788153209901a640c84fd0039005e00a801101a1003600e83c1001a482c00b8609099a327c0e7878907f90036006806901b6073c1e0801d014e02bc27783ed1032184c8d090310f0a309c41e866504f61bfc26b81bb20423b6c12189c9020e44bc4de8c8b056a057421a850f1f3501a600683c100d207040e780b10f9e470412141cf90320f040578b5c838301a400e881903420f0423f920b07fa47045ae8677050101a641e806901aa02c61e0801d03420a6c41a827c80d300740d083c10162029c03440b181aa0f043e7800d003a0f0427783ed002e1bfc73c8107048244ec897400d90320f04006878480d3070483381ac802f20641e08784801b206400e83c10c120034266920b193e0ff45ae8788801b182437988190782005c05780a716ba05bc1fc84c50e121bfc1bc8373020e02c411880690be201940064069a2460b6c19c806881630f0411e921100ce22440e74069820e08f40328271245231d2006c08d003a184c1ae81a3234202c406a837906e6003489186a70be207c4034922d036a09ec3598a6d12da0eb407a8808802f00740d083c10ede442c06d883704fa31e4141897b002606fc8e0823102de199420f83730376309c08383350c4a018490f80d1002a04dc00b881d097a405a40ec14f028a1d2469144bd816200740d191a10da21edc40e4017816200740d084bd107620fc67f8e19002e389241fc6d10f6d20ee72c8e1f0292342241bc01d01b6068441ac2470492034403081068f1306840048007237a036a35cc7a30f12269a246c48d0049156635c85591e991ae636786b91f2d20ce41886cd0d963d32418cf930da23d42256c4ad00352076559896d14da16440d347ef81ee2b323efc97913ba0afc4e947b7803a46843d8c9a30ecb047c56846b786de27620a1c1430296051c685469786da29b22fec9a315a20dec936459992122e7a2c1c591122605ca2acc6b71ea9143e35e86cf1f5113c66b5814b1a3513be86a876507f10e368f0838c846708cc18b44418c0a42e2202d12f17f60ac2200c40100490f96297889487bb15ac2538be0873f03d407b8a0683df01ec0f743239aa23a5c0a08e4485ef17f417b8d9904ba36da17bc25b04c23bea15dd0390e1907d651c80f519c106ce575828082ef0dbc6ee406f80de0092083c441020d02a606480a90035041e0fa80248203124486a40fd8e0e0fea079c1a1003a0c8a077c06513c10246278855909dd00962c180251542309c54f883112c2040455383b50b06024453c80b3036502460128aa101fa3c0455440258b0606cc54e85b301fa2aa42c18091004a113c26d883112c2040455385930b82061c297811f01962a7c0778a3b05763c2c1e7889f0fe21edc53089ed0fca03b434a8a271786073450540ef81fa2aa42c181011836143a048ca790e3e42c4297839f106225840808aa70b2604845b28a61178203bc0798025076a03f455489150b6e2ca43f887f30fca1f7441687bb144e05dc0ad84f114160244023808b0f6228ec3e38b6900e1009654d82f70fe21fcc3ee882d0f760404553883112c21f9448d8a61076a164c0ba80ef02ee00940468ccb153e03f455485830f4e2a9408382e511f1) (ReplayFast.packedGroup 6 0xa8615080d08a0f3c0428343cd85aa11641e6450790322f9a15ec47b0a6e0af429844818d1a420c393848089ff023404041a98df2148438941a58e3a069477a8707035113f60b18c8c80331a1c00c81110cb63942278c81b15ea31da277c6e7248113861c4917c83531a540d4430b8a761bec18544df8c3211b435e8300897f17cc25f84e109ba3a9226cca890f3e2a1a26bc7072579135626a84d71c060d246ff44d7865a0e846fd44d59c0237f41aa8e0689972ab415244b397861a544f644238d360f22203cc270a7a16fc248928686eb0034774431d809a11bc213840685db14f428942039cee011676f80bf0d96132c05f8edf008a375c32a84391db1011602282ed1db1011676f8375008a32ac10382031dee13fc7c38ee31a4e132c05f804708da0c0626a840885db0dd40228cab09960c742a2912e808b135c0228ec706ea349c77b80bf09963b7c00f84391db2185402382ed00e23b8c3e28203055e432c85687d1067a102c9348ee6808b0dd469380bf09963b7c30b804501aa365400f80710f92444421c886111363b64212842b05da114c2fc88b11dc63b847728ee70c7e0c021bac43f09950c7618e812d1dad0c76265843f1a4e10e476c80471dbe185426f84db0a86102c42491c50f9a108c277831d047a0abc86587d106e23b9c3a084d91dc90c7669380470996080c7638cab0966426418e8375003a14a437c8ee5061238a4010807089df02fc6eb865501b61b045b38ee08847132c21f8d2708723b640238edf0c2a136c205884510c202fc8528ee308da108a26fcedf0a9213343a98ee48997132c76f8d27068602fa265cedf017e0d5476c911b09963b943a08ee689b3007434344d781aa3652213d0c5084d13564228861084505ee0bd916e898f001c1fd44c59afa3f8c1af8fca86a311c4236835117610f4658b83d11f16139c7d243d189be1e6a1c2c3d115a909f616a83b92216091c1c28e2b07aa06bc13e44bd8e0e40920a1c03b028512d608f8126862b132418a92b71749045608a806f115d12662a28518892f0dc40f582e889271334083436586ca14c21d9c3b5076625520c9c53708f616ac2cd848b0b461be42c58163079e1a4c05e811f093a064c37e87f10b0a219c842873c879b23ac1e64487927a1022231c79f055111861808c6281cf1b9c07343018c460c02225caed20a510c60188828885f197425a834905ed10b61dc8282883f3d7c79b82091df101c620f80708857107c31c4427883e124a212c41f0931108e20f84968817107c2054409883e1022203c41f080d009631a80248843121c01244058a7e0092036c06d00490eae2178024874f14ac01243a3885600921d0c42700490d7e212802486ab108c0124349884200921a1c43100490cb62168024813718dc012408581360212190d05908090c361d183a085fb1ab40fd42fb877a112a09dc5c50275049e2dd812685e3163c2b942e980f6090216dc1c50dc90aae2f686a4854f2064480413d872204f2152c5cb0039033e1cb80ce84f732e400e427990324ae20bcc5bd02f109de1e48920849b0f245cc41bb8f3e2b0a01cc977111e2c22008c011007106062cd853b091616bc28885bb065905fe347859a82bb06b400b810e814f029c3d7413f9e9a3d4c3608f50826b03dc62841158a6a0092086d0311b5e1e02070c253136a204a050c29909be137474a409b8f1e3adc2738ff4810f3a3414c84e11ecd02167548fc309c23f32040c5870b361f548a9868e80cf2ddc1b94051807a183402580670c5a1f5c0288b3f046202040438eeb01b602841fe808504e2338c05582770be2355416d835520be069461d841c810b021c4da860d007a0284040804b07fa1f5c3168b3f01b63bac033912f09462604070801b0136021408a81a521c215f2070c12b02050286025803d0fae02043168b3f01b6019c056892b014212ac20e40a18c5a019c8b4815106421072044cbaf0e52429c13784491c4d021e040803d0fae448421c8051046218b459f806703d602240708087054e0ab405040878c1a00f402591210102022407083fd00a207ac118862d167e019c07980db0bae09ec6f5810d010e093404d40878fae18b459f80db01e60ff40f5843900ce04fc0818115010d043606d80f30fae019c230810d016e095c1c481150676134c18a411582a20692086c09b0302040c2868e7a81c318b459f85808143036c050803d01c2050a050c03d0c1a012c17d817b03ae043413b901a811302043168b3f01b60454025860d007a1f5c89080510462022415682a7087218b459f806702860bec0eb82772036028408641158096183401e87d7224201440f58089144a045409a91690a12310a09ac0810c5a2cfc06d41158c1a00f43eb912100a202040f58089055a0a9c3168b3f00ce038602580f301b6411c09a83a7002a09dc0bf408988721b643c680890ab5021e00d892b026a02141fe833b0285020604082af010e1b643c6855b0c1a00f489084390113438425e40878c5a2fec04491c101020a94155804b007a1f5c306862d016a42fc04381d704f24002043c2d705f647c2040c08923820144118804b007a1f5c890862d0c1a3bac04080e1022a11740ae8507010e171c06e857d1b96075a043d12102ba02248e0811500a202040708eeb0c5a2c2c04381bb037e31e43338687175d))))) (q (q (q (ReplayFast.packedGroup 6 0x71c1ff8b810d09020e36e836b0d3a11ec00d85af011e166c24580bd0e86020429b82450d1202c416e87f5102e0a8c0ef81630f561d9c41387f10f6a0b441698589003212c426d808309121612041c2dd0fe222ec1228659088a049c501876d09421bdc2ee40818dba0dac34c86950d3a006400d909d0b5e020c0d8870309920aac38b85a3011e166c23d848b017a062c3f9882d0fba0494288801d025a11545dc80810a6203b4046831e81070dac00c909d0a221b7434e808f003a13fc125402b85ba168c14581291d1637bc224802a80370dac055801d0552209c3b38537034a023c2cd8019025a006c23d83cf048a020c29d86fb014a1a24245817f017a13f43f887f50fe60b2c45d88170fba280c151858503b202b4172835b0aaa046404784db0a5e08e439240a5811e166c00e82a92076168c93887f1117603e2041c1a502ca00645a58113118e020c36d401b834a0f6400c869d04ae034c29d82d50cda2d2c90182b5014a32b40fb8a730035034e00e8f010b461a7429b82a90df6034c07cca0309021612069c2e3011e166c08f85b7003a0aa441388b9117e4024412818f149a0e0405c82f324060b9a055c36b0032023c2cd812d034a238c84e80ab0b42256423d890b079e03b493685a30b8a40ec38a86990dc203e40698baf04d9042e1aa8f7281f302ac1df830d0505034e2d084a323860fc4266813a818f270465540b1811e03e42d740a18e0e4a42047c36b061616e42ad808f01e6028444680b1025a1c4406380f301a6168c297810b01ae06540a1845a82173cb47a78f9d1bee0854148853281a7061c10382e90a3e0904069845b01b23cb47a78f9d1bee36b430b88b6818f023c2dc855b0e220c2c05083df0b921dc40b38377018e116c085807300f60f742b890d50b721b7c2ad410b8b72156c38880b10332041a063c08f06160ddc079888d05b641e2058c08f061616e42ad81c506ee0d9419480a101e61c442a680b1039601e40858cdf057a351c74581411c7502c604785b90ab6031c388854d061607141bb836506521474050819d0a221eac22d861102322f04076855d011e16e42ad85c907be0ddc050877102ce07341f380b101b62d6c1be40b187720f7c2dc855b011e059c477827116e602c40d887390d2a2d3a058c69901610df61dc86eb0b32382426141c586520c2c0df81c50b72156c050819d011e1c4422d854d0c2201ec874850f03322e02063c0c70c221c445b14329811e03cc44685b90ab60ca491587110a990da638580e68653023c079888d0f8614c2185c08f0f5606742888593061616ba164c4270811075e306803d099a0c1c8e08f3b03ad0a7e74786cb1d250a5e3d08a11001a2b2a12cc60520b5094e2558512849335347b583ab1ee506e6890902d083106a67ce83551f15064e2db91dc83230f7c13d416d84c233b207cc11d0b35014e0298486811f0dac0ce81a4803306440b680f9011e1eac00c80a1034a0eec0c9869d0db105b6325816c83230064050859b0b56168c57985ae82db023c3d58827003216ac2d1858b0df206a43be4113951e0eec0d240f98f56006405087770cb61a1c2a48a330b3616ac2d1853b023e03e475c87831ccd025e4e584e8811f0064050808f0c7a15245198139025a3a6c1b98377037e39f410382e31d22094c35680970a2202ac6c8802703720b243ff409781421d3a047c1a5011e1eac00c80a1077e238c39e859b0b56168c245847b0b0a127425a408f834a00642a487ab0eee0284471808f0b3616ac519812d091611ec05e86f91c16401c6fb408f91c608e44718017035a02ac1df816507b2044c5e48c6d121a092c5c982491616192200cc7ab1e2200640478511077602842cd85ab08f6162c37c816d0156092c34780970c960a5a04bc7f3105a1fc445d877d06fa3c0404b85af20320474194853082db209c78885ab0df2162c050859b01f71a3c3f888bb01e346943be408f8b560064050859b02da06942c983b50b8a16bc24583cb0df213943f887f50fee1f9445d881706d21f54447877d011a03c407d864b23ee11ec05e808f0a6e0ee41258296811f023c13086570c9e09640c8829e89cb47dc3474297812e0a0a00cc777025a0a5c0d2837300310a5e2e291f701421ddc32d8687025a3c041b9854f1eae15e46fc847b05220a5c7988fb309ca467c06d833b015a47022bcc1ad002e044c7898e511d42050406b8d5c814306742bc8511034a1eac1da812d0b5616bc61b85a2810f028404343af875e161a232c5972385093e232824e8ae7008c10f80708ac72afc05e89a284cb09946774561880a0a722acca0107862f12226c99f023a2a0219dc07b048507b60208070801f07b419d85df089a003c20c45438f4a0de229fce5b0ea6397a29acd0d06aa341a295c7a70551009603780251ad9045650b89d9159225b435b83b1022914a65028a2d197629921f2c11f0b6e14bc39580f506da0f9413383810fb61cfc92443e387c6269a290cccb0fce21a435786f3054914662df91891b4a144a28ac5e90bbe0864086450f96c6337c05b444d8bc20fbc226419b8552066c50b86530c9a2aca225c44b0f310e7e1cf89548a1b35ac3d68d768a0f141c78085d30b2e165440c85610ac60fd43068b2f2552041c1b88cc90a1a366c8b3450d880a4a12284c2a90f3e2ada0eac79f03a9) (ReplayFast.packedGroup 6 0x30612980c1003615ac0d1801901b22fdc0058289222a035c26a8205126a052c15586ad051600641449115037601841d384011e6a3d745278fc28297094c060801b003200c406c8bf7118218140d18289222a052c31786630309030612981a30032035c1449115018206a48c98623065a1b7415a815883530304129801901b22fdc01888c101a615ac0d1800b0036035c14491af143a437c12a83290296449c3c8414b8dba076a060c253003203645fb856b0346002c00d8289222a18ac0f587331a7e41dc00ec1590659006e12981a300320a2488a80d709aa034c00d873700320a2488a8139065a052c36e82c506ea070457c401b85120064069813904a615ac0d180d917ee002c03980311182181488a80d709aa1cdc00d80a90182040c46a8a5d058a06a441989268037094c14481a3003203640698139222a0aac1458357003a0dd40dd83a700350d5e144801901a604e412981a3222a0d5c411811f080211921abc2530023068c14481ba8017006401888c101620a2488a800b00fa0f7c02c8381002205dc20281a8802300441ab438180320a2488a8031065a1b741e08158802318fc31183810d562eec008437d80b2339a1bac36714f9052e23884751f6e3e240a58ea486c300641449115065a13541b082b50ac229421b0c47108ea10147db42e5881236ea16fc13902060dca168c42107d906a60d48f90858b00641449115074e021425f8087052609d42d88ea685770de433c83768527021425f86cf010d0a2600c81df0512049c00c803101620aec1fd81050bbe0a4a15dc4a3256d0a4e8d683608513094c1ba40198032036c01b829305120fec2ef810707421052149c407020d0a26093801901b645ac08391212142157c3c686d915a200641d3829d148d09264b2899b07ca29920dbc1b7055106ee2318ad481830b7c09c873701d645b4907406d82d2129c8b44019880a0064083406183760aa200cc061082e01b46a58d6b114e35e435e806101aa33cc06980c10492113c14980191aee44840688261254e35d414485f7092a0b12149c1df01aa01b46a58d6b114e35e435e80c104922ccc59880d30922128c6d088c1035a0a24172424996662cc4559837d0a190306453806d01aa101c0ef8d4b1ad635e435e8b3316621b6415d84910c5a128c6a08da105260b92036c10700da01bc243834305a22dc406a8061114e02ec890840704923fc46e08f411962030405a8fee85a3121c1a1806f01aa041c4538b7105a2368489082491fe237047a08f0d04b61202168cc4f05a1121e037806d01aa041c4538f691b763f648908f3901823f5c64c80d500c202ec1be8b70850f041414390f289031af4401447b832a2fdc0ce4291852223a210ac87d05220854403882112050b966798d2f11d235d2142c56305090b7616e82e520ed119639b846502421c7c755446593261e7c4ca42678e361e8c3d8896d04ce29b2230c70707f1116e3d18ac288ab049c20b4197824e1154006819688ab314c08341978852049c0d2818108aa2dc424984c10f0a1e041c78605032d115e40c8bb688ab1b5c06d438d90320e32224c4a70a9510c6820922701d5065e0cb8680884f32ac5a389cb1a6d10266d983551b81101e01f812718a500fe1fa8b2f07ee177c01f810687db0e9c2008fb687bf034c1f643dd905e076a163d0cb058d08fe0e3823e879706540b5901c87871d444d243a183be094a1a4c603206d0146120805104850cb61a4832d1fb20e847de432d865a0d547e243499fe23f241a48fe08033119400c43bf8a3200621d7c55900310eae81a80188703118400c437d880e00621bac43100310bb6176801886d712cc00c4365893200621b0c513003105460a8801886b7318c00c4329a36a0062192cbc300310c5e29e8018862720a400c430f8b3e0062135c26b00310c363a68018861718c400c42f3928e0062173c45700310b961e1801885bb280400c42db98560062169ceff00310b4661d8018859b349400c42cb99ae0062163d1f500310af61638018850f0a1c00c42ab96f20062151cb7d00310a2e6178018850724bc00c42578c260062129cae30031092e47c8018848b17ac00c4219a1c200620efc5bf003107362a080188397151c00c41c58a8a00620d2c5950031068e2e080188343170c00c419f833e00620cec5d5003106662e98018832b165c00c418f86ea08620c5c01913da18fc5e14187a2721e520c0c5d1003105fe00c85c107d21e5a0b3c0d90287006431385970e7619140d8413b8032389c129412d8852044a094c2b5015e40fc87487eb07aa4582093cc270031049623686190591044e2ed88c081f718ec00c40f986aa0e8c6b940d383420062058c1a3003102ae159830f0561029606b8c8a811f180466c401980321c72041c0591c59020618b8a1d062500ae10591a91915007674c8e9d065a3a6a00dc4011d4d006600c86dd06d61a7400e80810f56023c2cd853b0b0a0ebc37d858f01f5006600d85af01021b741b5869d0032006c3d5859d003a11ec3b3808f0b36122c2e6853b03020dcc0b180bd075e0b341b080b102ca00aa040c0810dba0dac34a869d0d12006c3d58767011e00742cd85af08f61d0c2458537104e058c12280bd01620b743f887f50fe61ed440b87bb0a720a8c29881d9064a020c2d186910a5e48ac03d80910dbe)) (q (ReplayFast.packedGroup 6 0x4cc09580d304aa036c05d80b10f3a092c11b80b1004a03e41f981ad01c21b7c36e84230921038621481db092200341d58379139203841cf81a884ab24ac863423788ae288c0ed422f8ede3322096c2d511661f0464340df86be0e8c757404f9aa635441aa8d56804b04b4012804f07e2133c26680df0302072c36f8f3b1072270408983910a8504b6012804f06f220f41bb83ef07e2037c0c081cb045e192c000812c845f41f422381f5864a076a06fc025030207340e580af01be133426789c1009e056c2a18429071e2caa0add0a10db9037e0e580d9004a1b8c0c08493099e013c2a1838f07222caa012c1cb004a028401281810396069426684c1099e418c06f84d70e0e0de41bb854301b620f43d4838f072215f471886db0c821a12037c24b199100960e581cd01a6056c0378205027e3a0c012419b801a0aa204dc9d5023e25e2012c197004a0bf2037c7b113b201bc04d8d6d07be3aba0adc1f503f607d415481cb02b612343ae415b839601bc06f8379045e034c0e6851d15a2268c3d8815b0622026c3ec8adf033640240459271148d08be35b848d06de27420fac83d06f2037a0cdc1cb039a037c1bc883d0d06066c069800f02ae0f7c3d88eba81bf02c40e59063099e133428e92991392037c419896d156629b42c880f51f3207d41a18e4a81bf072c26784cd2532272406981cd08c2001c52a8031179608bc12a404f8302133c266804f046e27242ae8909015e19cc216404f809e072c21483f1098204b48b48267139208da027c4cf099a0e741c7800101be192c14d89c9009e2fd45d682ef18e508de26680b1030208dc419896d05120a343a98c72851b072c11b8181106610a41f884c1025a45a4133829b01c24b7450b4267899e1334133428987e2133c26084cd0396392c6358c69025a45a407a8a6d04cf1574484842c84ab133c0e681cb01a6118452a803106460d541af8d56846f0fc426681cb03021b7c62b864b0002044c3b88c6b01363322117c41b0db9081635f86c71ed5055e3688f7a827f3db43668fde809f0de44e4813f0d861b247c94027804e07140e5851d0dbe034c058804f14da25b456486970b1a1ec415c404f8d8e072c05881110d8a138c71e4023804615bc3fe8572804f072c02780270d0e385c7c140278396009c0588110823703a40ed877113da15f490c8e3107d20c92013c1cb009e1a1c21f86df016208140ab835d004e046c38c81410da23ac2102c0d30dbe013c0e28139086607140698139030202c436f804f087e072c10281db0f320d3c12089c909c63932102c6df009e49940aac2cb03b5046e72e8e6f0da209fa027c1c503961474058838d105e1b7c379804f09c63902027c0b109c602c472e86d114da2b244b688dd15a101267f48f831f9e3ffc2d88e12804f003c6b78d4f0da2072c56480b112da147407b88af1a1e0ed41c682a8801f003c0138d651ade0d546bd4027804e0d0c1af8fc6804f3f7c1d18fba801f003c0138cc502aa44847a2804904263dea024d1211e8a000c00581e322023aec024804f100a418410281df09ea07340a091691b4239a46e28f150236007c2fa85df037a10641718d3a840b002c0f18ebb040a133c0a08e68801f009c662800318a6077c00783130012001c20c8b4d0bbe0fd4269830e82ab35ec013c237001608bc0e68c33045e07346d08d330bf6140c6908501009213d40ef8b3b000645a467b9121004e35146e8804f100a41840de82e30e82360489e8154845f0814266822f1b0108de1a1800b046e08142678e5d0282078c75842378a021d1c024400f801e1eca117d101177d081620b84150bbe131a0d4c37913921ef472383551c89061629a8d088297036c23f80070176002489088a716e20c6c0f190790dba13d4150842906ee05dc0f88491045e204c4dd40f981f20fea085c43f006242e407cc8c101310306337883d077a1f8200ec00b0152446c00e80c106aa1d4c7f640c18152007488d87531fa502a600e80f91ad20d0c7e0401d9f9a00746bf835f1fc9007600e8cd1199e10147fa80311d060604089401d803a3f3204cc6df075e004200ec4051fea3f9488d900300923e04364819901ae1e0436f8e1100371de42378afa80330e8c1aa8d08802318241ee400b803200c414491150016418c01f83f91d06069406c842f05021b7c0ce81a3097a1e3450b400b889e0064144803101ae0364129856b03462fdc30288c1001608dc1be8011003a006c8c986230dba0ad414e8334803b004400c803100160df412981a301b2035c14483a706c20a5414581ba8037006406b8289000a445426a80d9042e0b9400d809904b60a340858f5c803717ec3008ff28023006401880d7051203641298bf7118218142b5800b046e00141be81a300220f7c1bc883d037600641449115074e0a642ff8cc88023006401880d7051203641298bf7118218142b5800b046e00141be81a3222a135400d86ad051600441d3806107da10042048f351eba0a447e1401184a6006c00c80d90516004200dc01900e600c4005837d01b2094c5fb88c10512445406b84d501a6006c09c82df058a02a415583608037002c12981a30b5202c40698371080a006414491150036099c56182d115bd006e0e78ad08017006406c825317ee068c2b58289222a002c00d80c103e607ac69f90510039) (q (ReplayFast.packedGroup 6 0x9cc33980d1002a12bc0e983ca81a3081c06980db114603420d9c1c50a3a1cf41ca813f12da2b2495887b125e9029607c820704922704052843b0ce1029607c8207015e06cc1f48667137a18b405282b4849303e421e81c50aad078e0f19101040e009489081950416145c1bb82bb049202c41cb839907b213ec22392ef040e1b740ed920b04ce070c08a4267840e1b4408a424987aa0aea11bc00b029700942a540f9840e016c8908195001613c46458025220208dc6d0856d08be03e4069814b06f108de103805b004a152c6d088fd09f5016e02d82368483278c65589cb0d9e1c1205dc169125602ea022c46b164e01141168c06846f10ec8c34225846e088e9658203044608946a64237846e34a4101822d1ddd08de11b8d570442351a11bc21f237107fe785806083e745fc36886cd1ad9075e0eb850903e6068c033800b0dbe034c11b81ff0e0e0daa11bc50903ae019c0938a2283ff0c343ba8e8301bd07ce033800b0dbe03840f980d30272441c09383f683e7068c1b5824b0c0e43e20eec29f0da21b3475741d78eba2ad20e9c1a303b5070e0e186bb0d963df20e1cf6b0d6a3dba0d0c8c1020720bc1d584ee81670e2c1c9828280c3070c059840300c102ce0e181d3182a068403381030a960f6c0588965256202ca0e9c1a100ce040c2a58f0101622542081c1c31e76068c0e181a1072a0dac0818a5d06e6049c06981390ee2283c0e98bcd1d1613044da916909220e1a081c1270386034c0d181a1072a0dac09c8cd500ce0b6c08181d7004a019c0d1877101b210d417081bf0795075e06f81d3904626aa0e1c1a10162075c03081a300ce2e2c4b282a9147e0a341da80b301a62aec2a581d3133600941e7888103861fc41ba87e508fa0daa0e1c0b103ae01840d0806712ca0aa41da80b30a96009466a80d31336074c55d851d24d6220407687f10fca186c3ea8661186202340e140b3824e3c040698ab914fa02cc4cd41d78162075c5c58067111620640698a3f0c36266c3f183cf2012220455d8127176d075e56181dd0806075a0eec78b00c2222c0ee80b112ca2ae430d87e710d239c421b86f3054a29920eec12701a61b74344899b15761c6c13a41d78f1601820d0c0b10016019c0d0806900c106864b281dd05e6068444581d7141e0ec40e941d783ae077441e83ab054a181412c87011222041a0eec00b00ce01820ebc2530342002c0ca81a900ce018460a8c030752074e1248aba807f067412981a5007d070e5d3831e837f12a4252854a833312ac224413d8a96002a09bc79f143504ce013854a82371ee44d140b79586286c4b88adf09e62ada019c033075a02da062c2a90faa2d22056c4450b7611dc638885a8133206414c903080db2d9c0e5916a80cb04e40258065004a06041b8824100c607cc1a78137099209ac036826c80cb04e42a5806501b606040cc90050dbe0eac0b4811a80cb152c52a806505ce026405781d280cb012c09c82d514aa01940e180b121e6005405680b7001a06fc13886eb06724a3493e841c815b02bc0e9912f06e2090204cc099038a009c099803707fa0864056809f08be428c069813906e20904121813d00c641b406280e904cd04ce2ef81c7163a08f41b88063027203cc82440998a9600dc04c83fa813707140138a55170a499a033c1a3059a019c058811101a61b7c5c582d1038a04cc125813906e6297417781ff0056077404d8e1c82671b7434c8d930dbe192c00081a30162019c5c587930266065433586730cde1c3413b83c50dde1032099c2d101a61b7c0d182cd171610fc3028b6703c20ff2033c0d30dbe068c166813300f61b7417582ef03ae019c865823683af04cc03d82eb03ad0bbe03d86df03460b342a8823685d7068c1b583711639075e36f8cd50996068c05882d1038a0b340eb82a9150225a44cf8ac5076602ca0ebc2d102661b7c66a84cb038a04e436e8d9319aa1b7c325800100f6068c05882cd17160aa4620865f0e3e0bac86581ad0aa208f4302906907fa075c22e82771d8a1d4c75f42eb8dbe068c166823796ce43a2099c7070dbe192c00081a301620b441668b8b0ee20dac1bb86dd0d2a1a640d882d902660b2c1c482370dd2446c17580db033236f2175c64b000206b4172c49107f904ce36e86950d3206c416c86df0996068c1b5837705a2071432580010ee21e4c07386ed05ca0ee409942e58346112c6618ba085bf0d9c53f8989164a2a02168c1a3033a0af436f82cd1716034c12c906916ce0782162c0d303590ae615484e305d61df213ac3d30a4e087210dc21b04e90a8626282a107460d546b842a19ace0d0c7df429d837a4194215429987120b2a14ac04f0ec21d5c262428d8b261644577428989960eaa13acbcf1a55089e65589cb044e34ac1aa8d30844f0d7c10d412b8c8635241138f6a81bf037c0954267830215f212ac275152a04744d7415784aa0e12095c12b1a31037e06f8ea906863a9209fc13f0d961b140ab413f840a04fa12ac11f07c508de8af83148353077c0e2819c830b1b7c36e8d930e0e189c1e4813389221a12027c04f02663e241a18f8c82670e8c1af8f928257347c1aa8d1a8033061400c8e5706be396a00cc18500320d0c72940e1804a03840954099a2d6141404c412b81a6441c09c850501f1038601281e31082152c0ef84f90a0a) (ReplayFast.packedGroup 6 0x242f4801100260fac4e0829b0072080402a83268073002416c83b90bda17a42f18207007224fc043824d00be0ab4094403986ee33948bd89450aee1bc2009c011040e0024112837906ee0cfc01c82dd03b50046103800919160de41bb801120ee004c0ed80398e020a92009c1a317c5004600881c5040e0024645837706f20f5400982bb05ba081c0048c8b06ee0f541bc85ed0bd21a8c0ed9029056616b438089c121e63ca2009c0090dce1c9c15281da8023004c00840158a5e2b42009c0090bc6081c1f58c8b06ee0de43b985ed0bd20654009907702fe076c33d909e80270de41dc810706ee091c45183d50b4e15ec05283208023002410383eb19160ddc06389c1254e48d4120852f15a206540ef8088801300240088013020d00260088009040e009400a8067038a004c0ca818109a21b7479d86df1a7e189c0418ff913820744337845d24fa13c4072857c802b00440698039002a013a01cc0b50012081c1f481c5004a065401c8467021a04fc3b283c28073004400a8181016a04640048039040e0de41bb83e9038a065406d804502ae092c4f688ff0316490c23440458022011416a83e9038a081c0128013077a0ca43c3917703a21efc2488663095e005c0fc8c131956086c46c80e71396137c1068d34802b002401c820706ee0fa400a40b5801200e4103837707d2071400880b5002b2704057800d002a179c0fa40b581620d7410380250a3a0214120833d03b90216564896d25ea03dc2fe404f825602fa004c2070026004405a80251b420894022808501c2052c012804f06f245ec0ef851b0aee0cc478081db04d20ef4905878707f6097c3df86630012304c128404f82ee0ddc02740b5840e00946d0801100261b74042862711c9021611389e2807300e40088085191607e40fb80bb010f081c08b8224810b00e400883e7040e089414d89c105aa015403ac3b90162036c00680d302ba2f7a02ac20700a900e610381770022004c04180751eaa351c7a580391e9901d603a8d51045a3e32041c011040e089464583e9138202bc0a1407580ea070455f407580ea356c1168fa880eb11b46a98059845a3e4a01cc047089e0492008c0d300b2081c0088237007201d436e83951e76020c2ec852f087e085a03ac0110072081c11b80d907ce019c0dd8c15051619bc0994039840e0164008823707ce02c401c807505860b045208a3f1486260c4ff89570a4616342d9800d01960aa203ac0390386016405a81950556067201cc207002208dc00980b507d20f9c02c806b00ea02ec04280b1010e04e407f823901d202f404180f9007102f60ca80d102b21dc40d1857d088e1e5a043c2070026016400880b5046e0f9c04280870072182c227842510ba42b429780a39ee63d7406b87211be100e61f3844f040e25dc57f8af9135e296c07b8f0b01de1fc44e087e5001a00e2043c1d9187a021c058897715fe2be44d78a5b0b1a03dc78583cf017a1fc43fa87e5102e0dfc0ba408581ae01640088207046e02d400983e715a201ac0428ac90a4603e45ab836f1bee3e747c586551f21021603a80bb07d23c5c035820701f630f40fe8085044208ac00283d113821d6c19b8331015e028c07581af0aa503ee1f380f9840e14bc10b89c10162003456486b712da03ce45783b515b903467b78f7d1ec619546fa40b5840e004421f8236812718cc350401180b2081c1d08025038a024c22090b91b42042c0088bc5187a40ec3e14093840e009422086de80b3134406480f3040e004c06b8059087e0fa401a8093056a01f461c80b50c56034425583be81a304e4068825501f220ac74540f986c62a12068c29303820d8c54040b581ae081c02c809307d20ddc03ec2b507aa121202cc0b101ae00c4103800b00fa009489e913700b2368427085430415024e064803507d210fc0188013032a23fc07d80d1021e02d410380c9006a0f5407c8013006210fc1f488ff01f6059c22782170a2e035c04982210412107c6f68f4709ba0c72087c3e9040e01d447f90e506ee082c4e0800d03b503ee255813b0e6a03ea068c3e902ce081c064803501e6034409c83d501f210fc009844f042e14bc07740f980960a6c5f889c081df035c07740d181ae10fc00980d1010e0fa447f8207089e03e415680ef138200341c240f9887e004c043820707d2113c0b382b1048e2704077c2030a2e254c18e841f041e3c8a068c3e911fe065405ac623036241442238de2813f06540d440979882113202dc3b30551004e07c83e9013e004c07781b1088e0f9c21c83e907920fac0688207032a11a4325828f00b64a1465580db0162272c5fd81df016a39ec04b810f028a052468040ef81f210e4103805b002618b494286290e92109a072c4af06ee03a407281230a85027e04f84670dbd027e07c8013015e0364103809f038a44bc12088fd044a0ddc1bc82d5008a009411180d301aa0a1452382b509c20f5431289e11146207c87a82a702f63ca433f81b2813f03e400980d9032a00dc1f4845f01a6027c052912f1956090406a8285148e0ad431280ef13c22d5404b880f04a903460a88252814b077c89d8411079242ca009c207138202bc10389c101f20fa400a840f0826004a00ac1950362199c9764013840e03e405283eb0872016c20e85ef08f6081c4e080131d9a0a6c17f83e70096)))) (q (q (ReplayFast.packedGroup 6 0x2f41ec827b15ba2b443d8896d148e164c001838f01810206393869f11fe07ac1b481c7010208fa060c1a503460f3c93888830fe2126c3f2921908fa23aa001c3d904f62b74393872d017a25b42c98ad10b6e1a241e6869f0c7e191c5238abf121e0f3c00192d7093e03b417c8a16817b0b540b283bb02122d2c547845905f22d54463401b87860aa43d38ac915a21ec424e858b0b6e13b400d886f12da219c1dd901501da2f7a050c8e10d5d00fe00e836d0d2e1e9c537401d803a1d843ab80670142068c16d803f233a3f2a00ec7610eae1d8c00e80c106ba02f41b680c701ba03840e580e50dce3fe436e40e5937e0a9408884e31cd503867ea8ff300c21b9c8c98ff90c523fc42368fc281bb002c05087371116152c41e8a63140a13344df882f0652256c970809500da36e2063c06704ae152c41e815f14b902f660a866f18ae297405e806704ae057c2a540bd8dce3fe436a401d8ec21d2c3b180c70eae02f4125801d005902f652e8c150179033608c801a818f1d2c1b380c10346019c3ca824b1c2a1a640508a81027210546208eaa8183118c016401d86da0d7405e8c15108e300c534895b0dea16d408c801b14ce0f9c66e801c817b3fd480184cd0a9610fc6bf814d02de39b205dc02d0f3e1e8c1b380bb14ba2a1c542881906ca03041d540bb83be00b43d1836d0ec61d2c3b0835d017629b40ed86b70ede20641d583bd0c9602f43988565000247fc0ce40bd8606291c063819f0179031e06381c51fe9031e41e8ac912da03dc7fa801d1cda140c8b781b8817b046c97b8abe817700b43cf836d06ba049c05d8a6714de0d9405e80c70cde4a1a063c81923c240c44ad83a90dea332c08c81310fc6173c4c340bd824e1ca4398877f020502ee016879f017a1cc405d40bd8ec61d2c3b080c681770a24154402d86da0d9c1b787630eae1d841ae8a8914e2277402980bd01760334093802d038a3fcc1a486de805b1cc409381df05aa141c0ce85010a0a23ec06e802d0541037681b85e1059d00b601680fc819b1d843a583671512014c3b180c786ba3fd40e2801d0a0634b205ec1db017720f440c82d500b706a417d405386ce2a241b68a7105aa0dbc4ee835d15aa014c02d88fb149621d43fc80d324e2269a02dc05310ea1fe443788bb10ce1f941b38a8906da29c416a836f13ba1d8c3ab874b0ec20d7405d85e90bda0a9c0ed8ae1017a1c0c26488f510f20d341a7897100b6286c17485930efa23c409680a11ec902f656a836f13ba0db4538836715120d74566813d03120ba403d8497029a438c6bf40bb95aa02ec0ed883d159a1abc05889708177034c4d38ad505aa02ec566849d0d5e25c41dd80bd0512424c93880b921ae292a05ecacd15c20d1c5ef40bb95aa20f457080b112e249c44408a4d0b26292c1e380b908fa0ada029cad506ce2a241b68a7106de1d8c3ab874b0ec20d7402981db15be0a94380883d159a02ec0cf809112e2046400d85b308b502ee3dc86b9032502461eb82f501b9014e56a80bb00a6047c05e405395aa02440508eb71d7e3af40e586e723262b340f4860f23ba3a1c2d9805281772b5408c8091014202ec56691dd0b6e02f606989a681770ffc0e58fd5020e2b0c06b846f1c0d006e39186ae801f10a42a584cd0982060400d800f000201247ef87531fd101260d2857d0c0a12443208e830175003e00d81810a96069421484c1000215f4024800f0c0a179432080bb832e19f2024c01b00020604058814b040e10a42a584cf099a130401880d701b20404024813f12da1d4c7068dc51cd23dec7e3807f01ea11bc536818301763d1200dc1810a96069421484cf099a13040a5864b105e076c00d87530d7e0a8401880c706aa323c2be807301b23d9405e8db8818f152c266801b0ea60a8406b86bf099e052c29f8e05016203647b8896d1b7e03d410a8a6d01763cf200dc54b099a192c417801b018e3f8a00dc54b099a192c41783c3030210a426784c102961b1400d854b099a192c41782a10ef22c2408f82950e7e037c8bc80a88037192c41781a5006201cc06b80d904c615f400d8f7f018f1de4154401b8d8a192c41781db017a36d46e3801b1b0d02f6325845304c22acc1f7812f088e0c9409c8431142d02ee11a8232816b261c08f8a68814b1dec4a640a18016020c0c080a5016a2c6c05d8355165a028405f40bb96362cd40508d30816b02941ff8083027a002c24982a1004a06d4121823d016a0d5405d833f0e7e35fa05dc00b0dba1b7c865806d01b502d61ff8083027a124c15080a50ea635b2052c3ff010604f400584cf003200940c0835f0746327464d80a1048608f40a080df01a63bf2050c00b20c600f408986de8113003c32e835f01120974132408982da080a041c13d001600940398263099a130403b81810106022436f81010ea632a2044c083027a002c012807304c6130403b8181193a021e08086de8107035c1aa813d001613040c0806108de2e5c05080558bca1b7a022c73f003900e60058067036e002c03380b1129a0584445806905e616a4030899f12fe269c1d8876900722674665849d1bd21fb44c3880d182a266201cc00b01622534445897f07ce20f44cc8987012a03d403084450dbe192c2c1401380ce00242f481810dbe34fc0e8846701921dcc06d80cd07d612b42484011840e) (ReplayFast.packedGroup 6 0x5040388e530f8e044483082e3060a295c05f40159eb600240038fb90d9a000c0c081cb038a147405880d318fa31ec7528085200a295438386df001f03a4172400b822205f41848371065200540fd40098162034c0028d5f1f6e054c0a4814f1f123a94729805d208a0d0414340078032001c004800b00a610a400783dc8033001400490630016288c26b84610dba009406d9079055e0b12003c009000e2e2c00284d708c2034c0f040078012418c0058007004a052c0288b2f1bce0892007c00900aa002c32592870002130402440078012418c0058007039a00c411e88b301a6003a003c00b0012152c1fa90c707ee2cbc2f185df01b6001c0e48f012196329c824400980aa0024022800b01a602c4002804b001e07346d080190bca04fc026803722d2319c150839d071e1fec417831904fd0136369804d142d006600581cd1b42001400181bf183a066427b80df21a602a400c814103e6028c38c800d07561d1c0368cf51a9a34c412d8a2901ee2552025c00b000a034c00480550dba1c1c36f864b00da179400080db037e044c46a81ac801301542ba87710ede0e943b9804b15fa00240ed822f000a061411e40558302002a022c00b008a13042f281cd099a01545b88005105e036c8b4839722020552022c0550016152c6d0850109ea179436980b10216078c5868045013207ea02ac00b00ae152c27a805480af002c0e6815a809b022417b4045809a0452002c005223600c436e802b008a227402b80310dbe00ac00284411d06100c02d4057806200ac002902f0102015c0418c90808b00ac0028073205e01e40699179008901e6002802b205e00c4001808100ae020c62e407380621b7c0028073004a1102039c0310dbe00ac039866f1d0501ce03980310dbe0014220805b80621b7c32580010056049c041805b0ee22f4c03bc02d023e06ea039c07300621b74015880a806300ac03b8207046e02c40028025000601ac01881db01463c040f84031800a01dc103802500560014018809480ef01e4039807701a601ea03bc07f00f201dc002800300d602c4051800500560252051c51d12da03cc56440958342042a03fc00500f204fc03980d3088201ee0158005024e115400740798056014611b89d903e23c04026c7a313b900fe2fd829c805b034c0db402b887e0016005843b000900560338cc8800b035c00a80051c061d7c7004005802a00140018f931faa002c03d87490eaa0ddc7f28fe30682142c75781451cb5001600a800b01ae01ec001802b0ebe3e447b486cd0e8e1d4c1bb8fdd1fb6471c1a0908b1e720bb414880048057005406c875f1b75005606b80d9002a00b46d98dc100563612016c0d901ae0054016875f1b0d00b606c8015005a1d7c6da402d81b20054237802b017a36aa015c6cb0ca9005600580d701b201e403d806b0056113c04f825303462fdc028842510be217483086a9009a00fc00a802d00c23cec23789c10a5a2884002402d801600b42378b430a5a414443e86271e6900561f38015253a14bc0dd403f8016035c015844f04a6068c06c8bf700a20f9c04f80d300f2000c035807f00724a740dd852f007d01fe00583e700f6000c035802d00fe00244be89f313e2148c01f407fa04e2d0c03f846d0ebe383a03fc75f1bfd0136005802b089e035c12981a301b22fdc028842510ba42b4051875f084a21748d38f5f1be60134092807f08de030c06880612219014635686cb0da2070c7af8df320a2183c028402b81ae02ec01586cb0da23d7c2378df28057030400580d7016201e403d80c7001a2704002802b012a2aca015c00d0162034c00186dd0dbe00e494e883d06f2204412d8a13136e047c01582211d3a0cbc15140c7818202ec00580d90162034c03d8317000601ac0eb845108a6031c03387070dba1b7c01c81bb20b643ac221811f055231448d183b501da0d6c379877d11724024594821d01262a2413e8a70818f075c06c80b1012a031c0d281d30339031e8e08259050102564b68095142d030600580d9016201e4001806b0352049c17688190432470412c811903ae1c1c09f828112da02545148135145502ee03080bb00c2030409f81c30c0a18fc0c787cb04ae1a8a060c061157d02f603080bb8da22afa059c6210c3a3cfa048c09103cd015e817805704c6016c040c50501010246090840a810f0d9c5424081824e042a02dc00b006204f406984c10302021c0074053899a0f82028c04d08de0b2201fcba9149900b622d8abe803701ec00d82e906761b7c36e86271b26019c1358467161e43a200ec7d322b5006e028810680070d74001801b1e0200740938a5d06ce2a143d382a9103202cc02d401d8006006c780812714ba0cac1b38a8714fe2e2c51780b101a6257c4c4893b0fc640240ff401b8176000e00d8003003a0d9c01687a31509006e00e800303b61d5c3a5835d003600b434b8ad10b6a20f41528ac90e0200fc15f811a807f2b440cf8091019a25b200dc0030f46014a001c00314ba006c13d83c7107a06443a582de803700741b38a870f4e2a12001c01b0006034c00e803f048a0db434b8529130d006e00180d304960f6400e835d139200fc0f580cf016623ec8448257001e026c11d400381a600741ec827b07860b540d189ed04961c9c3b187570e960d741b781fb003614ac04087270e5a)) (q (ReplayFast.packedGroup 6 0x3e007801701a600544ce80071346019c01c89a7038a1e7c4cf82a91bd200344c3897f054a0ec437980a0801f002406989990d5a005c00783c2802f02c4069894c802b001c0e5801504ae034c01c811a802b034c00381cb00720f8c009c00703960694169400f801a0d4a004c0d3000e004c004899d039600e400b4009801e034c009899f002a0024154801b876a006a009c013001e00241548ae90026005c00a8009055200443d38ac8802f002400381cb057a076a009c00f002a001c033801315aa00441f38acc8027118c004c007013e0022008c5b7023e14bc07b858d09760dec05092f50e8a123a004c009000e004c33780d3000a004400b800d002a007c00e87df004226744bf89a7076216d438d848e8043004c337801700422b243d18acc8043004c3318015000e03dc2c68de9057e2bcc25d8a71151218cc153837103dd007600b800d002a034c4cf8a13158a007456a401f8012004c33780d30f62073c00b800d002a034c08f899d12fe37a41d885210169002600986630cea034c00483250272025c0ee4015802602c4069894d002a19d4331801712ce003c4b482bf15e625c4192895e802b02c400382a9002a019c1a2401987fe11bc0004009802619bc00b86750162034c00381a304ae14740e2818b0011005e1f380068027005c0098007004e0eac0e581c50dbe0aa41da801915922b4400dc6f9014100660098007004e0eac2954017800e1b7c009802707560056058852b12d9004e00980b1000e0f9c4b38013002a162c00780b101a62534154896904ae0afc4b84015802602c44b280b10026034c4a681630dbe25b400383e7032a16ec00d900910da3c2c84d895712be00544b480a5093a148c00b8881149a13ac434838308e621da00ac0c9000e0fa41f580191c4e036406a913b0029006e05880130dbe25b400383e7032a219400b809f12d100561e48014802f02c424e8523002e12dc27186f304f20aa43d082d312e100660ca91c308d2389c071873104dd004e009847a802f127429184b8802704fc36f801301ee0af42c6808d02e61f8c804800701a6268c56f821d013e2b42009c2bd000e0f9c36f8ac9159a0a5c00383e70026027c562401583be001c06c845f049e07dc72140138762001c1f380d3133a2b341e988810fe21f9436f8195016206745fb808d018a05c41d584e2801f027c003400b87aa107481e83210736304a004c08704aa0212000c001000e00ac0834001800200240028d1b0006003c6a9800703960714058801306e200546848cdb00160c244f182a522f60cdc1658076802b034c0588015158a03dc4b44015823e267407b894c802704442718d08801f346c00381c501a6025a004c0070002002401580031aa500260008009001e02fc00381cb038a034c058813922f22954002833d0166428c6b68d09009e07cc11e802903ca00fa007c007038a000400780d30272295400283390666026c3068371035e0192007c00702d605a401a8b2c800301ac083801706ba005400980d300d6001c0e581c50a3a02c40c0808503ba081409f8a55027200043028b670316036c0ed90050ede003a009c007038a005400486ad0dbe1c1c069801314aa00f494d8eae802701ac00381cb16ce036c05c818101a6192c0008067038a147400b8015253a0ff40dd802d002616dc5268cc90fe61eec00c8bd71d5e0b9424d874709d9006600381c502720ccc19e833906e2026c9154017802a01ac00b820704220064783806301a602c4143801b00b23d3200dc229029a38f200cce8f04523a6200bc003002a01ac003801700323a6405880d3000e007c01088330036021200bc023002e3e4a011c83313b100860a78e470162041200fc007038a02c47c88105029e391a00bc00700d6041c0e580090d5a019c3b580bf0536270417383b9116a02bc827834b0736449c03a401580d6001c08c8015028e029c5e58c6118ca3d340e580b10302005c01d8f9310664adc11689d90e0e0b9436f4017823201ac00a80a7002e09ac1214017800e04640358015014e072c5e58147016204440c080d3038a3194630801f07d6434c41992b705ae09548b488fb002e036a00fc01b000d005600a811900d6001c4798f25039602c408883091ee21d4c7b54015800e007c0e58015043e02fc11681410162336c72d401f80d6041a00ac06b002a3d0c00f8021020e001c0e580b119b6362c5b38027060e14fa00ac06b020e001c004804700e21f140128141215a00c43e3906100d6072c01180db016200bc00a8110805f38d40178e608063139c30e840a805f017c00381c522f60edc19f87d1058e1cda012d0ad0d521884048402382820024023800700e21f14354802501aa37344ef8e35004602fc118802f19ca0ddc1bc917b054a01ba011c00703960024023802316ce3972012c0070396011c03887c720c206ac00ac2e306120c1405f8a57037a18047f14009800e3d6c0028d5f001203546fd8041002a394c0128ea5028e05247c48fb7039606ac1718309060a3efc05f8f43043e023c2b94025802a394c0028009000e450400cc1cb020d005600480d51bf6034c0028d5f1eb6001c0a7814d028200847db8f891d4a07148bc8139067a3f04799861f04260d6486781ec8013001406d800900063e2400381cb1abe36c400f80b11eb63ee411680150086) (q (ReplayFast.packedGroup 5 0x3c2005c013000e00040e280690552019c09b4005802a004c0038001038a01a415483b5035215fc09380b11c2e469415c4001800a0054003801300ce003c00480b101a6005c154800d00022b545578a13144e1f8c804915b1682046404b80b901b64b1c00d82cd107a00441858061006605140a4800b0032341a00dc005000e004c03380170552000456a800f00122abc00a800d1426289c3f19009168202e406d881900360ef45ae401b802a002400b82a900022b1400680070026019c56a800f155e284c51387e32012034c8ad87e710d210dc05a4011800a001c0098067002e0aa40008ad5001e00245578015001a284c51387e320122d0405c80db01a6456c04b80030162072c166883d061602d4019817901ea0de4724400180060054003801300ce003c004811f0a5e00440008ab7159a164441e81a714e10006297800f023e004c3568007043a1c6c18887f304ea1eec65f83ff0c32011c00083510601005e3cf8015076a001c009806700121ddc03b80030376404c0eb8593000a003c05880d3159a0f9429781cb14e22f0418b806101da0d6c379870b0e06005c3f887e5117616943ea877d07720234229864b01b63ab480f8238802f003c2db80070026019c84d8a4d01262a2405c88d500f9005600780b1000e004c03389710f3e0aa41b289690e36149413a40138162001c0098015003625c43d382a9103206a400b401b8f46005600980b112d9004e0078009003e004c00a8ab315be08743f887e5144e285c0068462802b004c004809d003e004c22d8009001e047c26d80b111ee1114241800107fe44bc0c680b9002a02dc5258247056a02ac34483c701590056241800107fe003c1e9868b0159004e00f84db0346008400b82a90026006c00a8ab88027007c26d8021002e0aa42c9800f0b6e004c00e84f3004a284429180ca8043068c0108015159100860078011003f003c003801f0046008455f8ad10b76071412b82a9004e2b244918f011509009e009801e8047007c0048007155e071412b81d68043007c003802309e600940108a12804b120c00083ff088a003c47b85bb034600341548015000a009444787e30fd2215c4298479129e0bc2012c0b101ee290404584e28047007c0038abb0043071412b852a803f001c00f8ad115be06a440c8462803f002400380210352049c2bf88190552007c0eb83b519961fa442987a10ca23954561402180122abc55d8ad509e61e840cd8a12803f1e84566401d8012075a00bc1a30012001c40c800d04ae072c28a8017003a0eac153863f030d00761b98a5d1065005e003825703460f6413d80270c0a062a00ac2cd000d) (ReplayFast.packedGroup 2 0x3c009800100c2005400381c500d20aa4008888f0fc640247858009000600345e0811d000a06a42b4856703ae049c033879f09b22b3452586f92022210c00540118026001c00081c500d20aa4093806701620752006c013000e00040e28069002a0aa41da81a90afe223c3f688c30eaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33868 : (runProg 6 (evenMask 217) (s33868,get4 s33868 0) p33868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h32 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7835 u116 116),(R u1 Z4 1)⟩,⟨Z985,Z5422,Z985,Z985⟩,⟨Z1770,(R Z6377 u116 116),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z7145 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R (R Z5657 u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,Z6576,Z2032,Z2032⟩,⟨Z2783,Z7316,Z2783,Z2783⟩⟩,⟨⟨Z492,(R (R Z4379 u32 32) u96 96),Z492,Z492⟩,⟨Z1345,Z5845,Z1345,Z1345⟩,⟨Z2223,Z6750,Z2223,Z2223⟩,⟨Z2979,(R Z7539 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z712 80),Z5213,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1473 29),Z6116,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6875,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u128 128),(R (R Z7676 u88 88) u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5469,Z1002,Z1002⟩,⟨Z1823,Z6422,Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z7181,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3809,Z281,Z281⟩,⟨Z1172,(R (R Z5711 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2107,(R Z6611 u104 104),Z2107,Z2107⟩,⟨Z2831,Z7350,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4526 u32 32) u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1369,(R Z5982 u88 88),Z1369,Z1369⟩,⟨(R u60 Z2245 60),Z6774,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3015,(R Z7567 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5263 u32 32) u96 96),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1496 93),Z6162,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6957,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3266 64),Z7714,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5535 u32 32) u96 96),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6462 u88 88) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2713 113),(R Z7233 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3878,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1208,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1208,Z1208⟩,⟨(R u98 Z2164 98),Z6648,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2852,Z7388,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z567 12),(R Z4623 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1396,Z6018,Z1396,Z1396⟩,⟨Z2269,Z6811,Z2269,Z2269⟩,⟨(R u60 Z3054 60),(R Z7612 u116 116),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z921,(R Z5332 u103 103),Z921,Z921⟩,⟨(R u93 Z1535 93),Z6228,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),(R Z7016 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,(R Z7774 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z5598 u32 32) u96 96),Z1111,Z1111⟩,⟨Z1960,(R Z6502 u104 104),Z1960,Z1960⟩,⟨Z2764,(R Z7270 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z5752 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2199,Z6694,Z2199,Z2199⟩,⟨Z2893,(R Z7507 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5138 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1417 60),Z6068,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),Z6849,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7655 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z957,Z5376,Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7089 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3437,(R (R Z7804 u104 104) u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R Z5443 u32 32) u96 96),Z990,Z990⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7154,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R (R Z5662 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2038,Z6584,Z2038,Z2038⟩,⟨Z2787,Z7328,Z2787,Z2787⟩⟩,⟨⟨Z504,Z4442,Z504,Z504⟩,⟨Z1349,Z5858,Z1349,Z1349⟩,⟨Z2230,(R Z6756 u104 104),Z2230,Z2230⟩,⟨Z2991,(R Z7543 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z741,(R (R Z5247 u32 32) u96 96),Z741,Z741⟩,⟨(R u93 Z1484 93),Z6128,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6901,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R Z7697 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,Z5490,Z1006,Z1006⟩,⟨Z1827,Z6430,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z7203 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3824,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1190,(R (R Z5716 u32 32) u96 96),Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R Z6620 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2838 u103 103),(R Z7364 u116 116),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z551,(R (R Z4533 u32 32) u96 96),Z551,Z551⟩,⟨Z1381,Z5994,Z1381,Z1381⟩,⟨(R u12 Z2249 12),Z6795,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3041,(R (R Z7572 u88 88) u116 116),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5279,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R Z6186 u88 88),Z1500,Z1500⟩,⟨Z2382,(R Z6975 u88 88),Z2382,Z2382⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7719 u116 116),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5540 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R (R Z6470 u88 88) u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z7241,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z329 72),Z3882,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z5734 u32 32) u96 96),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2174,(R Z6660 u116 116),Z2174,Z2174⟩,⟨Z2856,Z7490,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z574 12),Z4651,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1403,Z6030,Z1403,Z1403⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6821 u88 88) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7625,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z925,(R (R Z5341 u32 32) u96 96),Z925,Z925⟩,⟨(R u29 Z1564 29),(R Z6246 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z7029,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3353,(R Z7783 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1118,(R (R Z5602 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1974 u104 104),(R Z6510 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2771,(R Z7278 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5775,Z1322,Z1322⟩,⟨Z2210,Z6714,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z7513,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5142 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1427 12),(R Z6078 u116 116),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2317 109),Z6854,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7660 u88 88) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,(R Z5393 u103 103),Z962,Z962⟩,⟨(R u98 Z1750 98),Z6286,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2512 113),(R Z7095 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z7809 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,(R (R Z5457 u32 32) u96 96),Z994,Z994⟩,⟨Z1800,(R Z6402 u88 88),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z7161 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3767,Z256,Z256⟩,⟨Z1154,(R Z5682 u103 103),Z1154,Z1154⟩,⟨Z2047,Z6592,Z2047,Z2047⟩,⟨Z2807,(R Z7336 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R Z508 u76 76),(R Z4483 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1354,Z5954,Z1354,Z1354⟩,⟨Z2236,Z6760,Z2236,Z2236⟩,⟨(R Z2995 u124 124),Z7548,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z5254,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R Z6140 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6925,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3254,(R Z7705 u104 104),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3591,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1017,Z5522,Z1017,Z1017⟩,⟨Z1837,Z6438,Z1837,Z1837⟩,⟨(R u60 Z2645 60),(R Z7209 u116 116),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R Z1195 u88 88),(R (R Z5720 u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z6632 u116 116),Z2136,Z2136⟩,⟨Z2843,(R Z7372 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z557,(R (R Z4539 u32 32) u96 96),Z557,Z557⟩,⟨Z1388,Z6002,Z1388,Z1388⟩,⟨(R u60 Z2254 60),(R Z6800 u116 116),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3045,Z7585,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z6202 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),(R Z7001 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,Z7725,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1091,(R Z5560 u103 103),Z1091,Z1091⟩,⟨Z1939,(R Z6478 u88 88),Z1939,Z1939⟩,⟨Z2748,Z7245,Z2748,Z2748⟩⟩,⟨⟨(R Z352 u103 103),Z4138,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1266 29),(R (R Z5739 u32 32) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2178,(R Z6668 u116 116),Z2178,Z2178⟩,⟨(R u64 Z2860 64),(R Z7495 u116 116),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5077 u32 32) u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1407,Z6046,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6830,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3062 60),(R (R Z7637 u88 88) u116 116),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z930,(R (R Z5364 u32 32) u96 96),Z930,Z930⟩,⟨(R u29 Z1568 29),Z6258,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),Z7054,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3375,Z7789,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1127,(R (R Z5607 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1987,Z6520,Z1987,Z1987⟩,⟨Z2775,Z7285,Z2775,Z2775⟩⟩,⟨⟨Z466,Z4314,Z466,Z466⟩,⟨Z1328,Z5802,Z1328,Z1328⟩,⟨Z2214,Z6720,Z2214,Z2214⟩,⟨Z2942,Z7517,Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5147 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1441,Z6088,Z1441,Z1441⟩,⟨(R u109 Z2321 109),(R Z6860 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7664 u88 88) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z970,Z5399,Z970,Z970⟩,⟨(R u98 Z1756 98),(R Z6354 u88 88),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2519 113),(R Z7111 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7819 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3542,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,(R (R Z5462 u32 32) u96 96),Z998,Z998⟩,⟨(R (R Z1814 u97 97) u103 103),Z6414,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z7175,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3795,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1160,Z5701,Z1160,Z1160⟩,⟨(R Z2056 u8 8),(R Z6604 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2818,(R Z7345 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z512,(R (R Z4518 u32 32) u96 96),Z512,Z512⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,⟨Z2240,Z6770,Z2240,Z2240⟩,⟨(R u60 Z3003 60),(R Z7554 u116 116),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5259 u32 32) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),Z6150,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6950,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3260 u128 128),(R Z7709 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z5531,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1846 98),(R Z6450 u88 88),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2651,Z7224,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R Z1199 u88 88),(R (R (R Z5725 u32 32) u96 96) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2158 u34 34),Z6640,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2847,Z7380,Z2847,Z2847⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4551 u32 32) u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1392,Z6010,Z1392,Z1392⟩,⟨(R u60 Z2259 60),(R Z6806 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3049 u124 124),(R Z7605 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z904,Z5321,Z904,Z904⟩,⟨(R u93 Z1531 93),Z6214,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2396 45),Z7006,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3327,(R (R Z7770 u104 104) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,Z5572,Z1105,Z1105⟩,⟨Z1948,(R Z6486 u88 88),Z1948,Z1948⟩,⟨Z2754,(R Z7265 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4149,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1287 93),(R (R Z5745 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,Z6682,Z2185,Z2185⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z7503 u88 88),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5107 u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1411,(R Z6056 u88 88),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6834,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),(R Z7641 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z936,(R (R Z5369 u32 32) u96 96),Z936,Z936⟩,⟨(R u93 Z1592 93),Z6268,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z7084,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3432,(R Z7799 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3735,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1139,(R (R Z5653 u32 32) u96 96),Z1139,Z1139⟩,⟨Z1999,Z6528,Z1999,Z1999⟩,⟨Z2779,Z7311,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z475 12),Z4330,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1335,(R Z5824 u103 103),Z1335,Z1335⟩,⟨Z2219,Z6734,Z2219,Z2219⟩,⟨(R u60 Z2958 60),(R Z7533 u116 116),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z696,(R (R Z5197 u32 32) u96 96),Z696,Z696⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z6096,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2325 109),Z6865,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),(R Z7671 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z980,Z5413,Z980,Z980⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6368,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2524 49),Z7125,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z7825,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z7840 u116 116),(R u1 Z8 1)⟩,⟨Z986,(R Z5423 u103 103),Z986,Z986⟩,⟨Z1772,(R Z6378 u116 116),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R (R Z7146 u104 104) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),(R (R Z5658 u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2033,(R Z6578 u116 116),Z2033,Z2033⟩,⟨Z2784,Z7318,Z2784,Z2784⟩⟩,⟨⟨Z495,(R Z4390 u103 103),Z495,Z495⟩,⟨Z1346,Z5846,Z1346,Z1346⟩,⟨Z2224,(R Z6752 u88 88),Z2224,Z2224⟩,⟨Z2982,(R (R Z7540 u104 104) u116 116),Z2982,Z2982⟩⟩,⟨⟨Z715,(R (R Z5224 u32 32) u96 96),Z715,Z715⟩,⟨(R u29 Z1476 29),Z6118,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),Z6876,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),(R Z7679 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R Z5473 u103 103),Z1003,Z1003⟩,⟨Z1824,Z6424,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7183,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3811,Z283,Z283⟩,⟨Z1174,(R (R Z5712 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u109 Z2110 109),(R Z6612 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),Z7351,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z528,(R (R Z4527 u32 32) u96 96),Z528,Z528⟩,⟨Z1374,(R Z5984 u88 88),Z1374,Z1374⟩,⟨(R u12 Z2246 12),Z6777,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3018,(R Z7569 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5264 u32 32) u96 96),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1497 93),Z6164,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),(R Z6971 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7715,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R Z5536 u32 32) u96 96),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1871,(R (R Z6464 u88 88) u104 104),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z7235 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1214,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1214,Z1214⟩,⟨Z2165,(R Z6654 u116 116),Z2165,Z2165⟩,⟨Z2853,Z7390,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z568 12),(R Z4627 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1400,Z6020,Z1400,Z1400⟩,⟨Z2270,(R Z6812 u116 116),Z2270,Z2270⟩,⟨(R u60 Z3055 60),Z7614,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z922,Z5334,Z922,Z922⟩,⟨(R u93 Z1536 93),Z6238,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z7017,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3341,(R Z7776 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1112,(R (R Z5599 u32 32) u96 96),Z1112,Z1112⟩,⟨(R u98 Z1967 98),(R Z6503 u104 104),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2768,Z7273,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4210 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R Z5762 u103 103),Z1307,Z1307⟩,⟨Z2204,Z6696,Z2204,Z2204⟩,⟨(R u49 Z2895 49),(R Z7508 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5139 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1421 12),(R Z6070 u104 104),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2314 109),(R Z6850 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7656 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z958,Z5378,Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R (R Z7805 u104 104) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R Z5454 u32 32) u96 96),Z991,Z991⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z7155,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨Z1149,Z5674,Z1149,Z1149⟩,⟨Z2041,Z6586,Z2041,Z2041⟩,⟨Z2795,(R Z7332 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z505,Z4447,Z505,Z505⟩,⟨Z1350,Z5875,Z1350,Z1350⟩,⟨Z2232,Z6757,Z2232,Z2232⟩,⟨Z2992,(R Z7544 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z745 u16 16),Z5249,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z6134,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R Z6909 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7698,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1007,Z5504,Z1007,Z1007⟩,⟨Z1828,Z6432,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7206,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3829,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1191,(R (R (R Z5717 u32 32) u96 96) u103 103),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z6622 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z7368,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z554,(R (R Z4534 u32 32) u96 96),Z554,Z554⟩,⟨Z1383,Z5996,Z1383,Z1383⟩,⟨(R u60 Z2250 60),Z6797,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3042,(R Z7580 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R Z6188 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z6976 u88 88) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7720 u116 116),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R Z5541 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R (R Z6472 u88 88) u116 116),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R Z7242 u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z331 72),Z3883,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1254,(R (R Z5736 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2175,(R Z6662 u116 116),Z2175,Z2175⟩,⟨(R u64 Z2857 64),Z7492,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4671,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1404,Z6034,Z1404,Z1404⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6822 u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7634 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z926,Z5345,Z926,Z926⟩,⟨(R u29 Z1565 29),(R Z6248 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z7039,Z2435,Z2435⟩,⟨Z3357,(R Z7784 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1119,(R (R Z5603 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1978,(R Z6512 u116 116),Z1978,Z1978⟩,⟨Z2772,(R Z7280 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z455,(R (R Z4270 u32 32) u96 96),Z455,Z455⟩,⟨Z1323,Z5784,Z1323,Z1323⟩,⟨Z2211,Z6715,Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R Z7514 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5143 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),(R Z6080 u116 116),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),(R Z6856 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7661 u88 88) u104 104) u116 116),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z967,(R Z5395 u103 103),Z967,Z967⟩,⟨(R u98 Z1751 98),Z6288,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2514 113),Z7100,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,(R Z7810 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z5458 u32 32) u96 96),Z995,Z995⟩,⟨Z1801,(R Z6404 u88 88),Z1801,Z1801⟩,⟨(R u49 Z2577 49),Z7164,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z264,Z3773,Z264,Z264⟩,⟨Z1155,Z5693,Z1155,Z1155⟩,⟨(R Z2052 u8 8),Z6594,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2810,(R (R Z7337 u88 88) u116 116),Z2810,Z2810⟩⟩,⟨⟨(R Z509 u76 76),Z4487,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨Z2237,Z6766,Z2237,Z2237⟩,⟨(R Z2996 u124 124),Z7549,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z750,Z5256,Z750,Z750⟩,⟨(R u93 Z1489 93),Z6142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6946,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3255,(R (R Z7706 u104 104) u116 116),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R Z5524 u103 103),Z1018,Z1018⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,⟨(R u60 Z2646 60),Z7211,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨(R Z1196 u88 88),(R (R Z5721 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2140,Z6634,Z2140,Z2140⟩,⟨Z2844,(R Z7373 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z558,(R (R Z4546 u32 32) u96 96),Z558,Z558⟩,⟨Z1389,Z6004,Z1389,Z1389⟩,⟨(R u12 Z2255 12),Z6801,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3046 u124 124),(R Z7597 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5306,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z6207,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z7002,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,Z7727,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R Z5561 u103 103),Z1095,Z1095⟩,⟨Z1940,(R Z6480 u88 88),Z1940,Z1940⟩,⟨Z2749,(R Z7257 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z380 72),Z4143,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1267 29),(R (R Z5741 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u98 Z2179 98),Z6676,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2863,Z7496,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z585 12),Z5081,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1408,Z6050,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z6831 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7638 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z932,(R (R Z5366 u32 32) u96 96),Z932,Z932⟩,⟨(R u29 Z1569 29),Z6260,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),Z7057,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3382,Z7794,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3721,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1128,Z5618,Z1128,Z1128⟩,⟨Z1990,Z6522,Z1990,Z1990⟩,⟨Z2776,Z7307,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z470 12),Z4318,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1329,(R Z5817 u103 103),Z1329,Z1329⟩,⟨Z2215,Z6724,Z2215,Z2215⟩,⟨Z2946,Z7520,Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z5173,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z6090,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6861 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7667 u88 88) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z971,Z5404,Z971,Z971⟩,⟨(R u98 Z1757 98),(R Z6356 u88 88),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z7112 u88 88) u116 116),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3463,(R Z7820 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3543,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z999,(R (R Z5463 u32 32) u96 96),Z999,Z999⟩,⟨(R Z1815 u97 97),Z6416,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2588 49),(R Z7176 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3799,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1165,(R (R Z5708 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2083,(R (R Z6606 u104 104) u116 116),Z2083,Z2083⟩,⟨Z2820,Z7346,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4519 u32 32) u96 96),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1359,Z5976,Z1359,Z1359⟩,⟨Z2241,(R Z6771 u104 104),Z2241,Z2241⟩,⟨(R u60 Z3005 60),(R Z7555 u116 116),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z776,(R (R (R Z5260 u32 32) u96 96) u103 103),Z776,Z776⟩,⟨(R u93 Z1493 93),Z6154,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z6951 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3261 u128 128),(R Z7710 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3601,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z5532 u32 32) u96 96),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u98 Z1848 98),(R Z6452 u88 88),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2682 49),(R Z7227 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3874,Z314,Z314⟩,⟨Z1200,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1200,Z1200⟩,⟨Z2159,Z6644,Z2159,Z2159⟩,⟨(R u64 Z2848 64),(R Z7383 u116 116),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4558 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1393,Z6012,Z1393,Z1393⟩,⟨(R u12 Z2260 12),Z6807,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3050 u124 124),(R (R Z7606 u104 104) u116 116),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z906,Z5323,Z906,Z906⟩,⟨(R u93 Z1532 93),Z6216,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),(R Z7009 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,(R Z7771 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,Z5573,Z1107,Z1107⟩,⟨(R Z1949 u34 34),(R Z6488 u88 88),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2757,(R (R Z7266 u104 104) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4159 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z5746 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6683,Z2189,Z2189⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7504 u88 88) u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5116 u32 32) u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1412,Z6058,Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z6835,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3067 60),(R (R Z7652 u88 88) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z941,(R (R Z5371 u32 32) u96 96),Z941,Z941⟩,⟨(R u93 Z1593 93),(R Z6270 u116 116),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z7086,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3433,(R Z7800 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3737,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1140,(R (R Z5654 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2001,(R Z6570 u104 104),Z2001,Z2001⟩,⟨Z2780,(R Z7312 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z477,Z4334,Z477,Z477⟩,⟨Z1341,(R Z5833 u103 103),Z1341,Z1341⟩,⟨Z2220,Z6735,Z2220,Z2220⟩,⟨(R u60 Z2959 60),Z7534,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z708 80),Z5198,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),Z6106,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R Z6869 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3171 64),(R (R Z7673 u88 88) u116 116),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z981,Z5414,Z981,Z981⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6370 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2526 49),(R Z7137 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z7830,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7844,(R u1 Z18 1)⟩,⟨Z988,(R (R Z5432 u32 32) u96 96),Z988,Z988⟩,⟨Z1783,(R Z6379 u116 116),Z1783,Z1783⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7149 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z5659 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2035,(R Z6580 u116 116),Z2035,Z2035⟩,⟨Z2785,Z7323,Z2785,Z2785⟩⟩,⟨⟨Z502,(R (R Z4426 u32 32) u96 96),Z502,Z502⟩,⟨Z1347,Z5848,Z1347,Z1347⟩,⟨Z2225,Z6753,Z2225,Z2225⟩,⟨Z2989,(R Z7541 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z722,(R Z5227 u103 103),Z722,Z722⟩,⟨(R u29 Z1477 29),Z6120,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6894,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R Z7680 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z5476,Z1004,Z1004⟩,⟨Z1825,(R Z6426 u116 116),Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7184,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3813,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1186,(R (R Z5713 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R Z6614 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),(R Z7362 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z531,(R (R Z4530 u32 32) u96 96),Z531,Z531⟩,⟨Z1375,Z5986,Z1375,Z1375⟩,⟨Z2247,Z6793,Z2247,Z2247⟩,⟨Z3037,(R (R Z7570 u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z5266 u32 32) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1498 93),Z6178,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R Z6973 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7716,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5537 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z6466 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z7239,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3880,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z5732 u32 32) u96 96),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2170 98),(R Z6656 u116 116),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u64 Z2854 64),Z7395,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4633 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1401,Z6022,Z1401,Z1401⟩,⟨Z2273,Z6813,Z2273,Z2273⟩,⟨(R u60 Z3056 60),(R Z7618 u116 116),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z923,Z5335,Z923,Z923⟩,⟨(R Z1552 u96 96),Z6242,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2420 109),(R Z7022 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,Z7778,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1114,Z1114⟩,⟨(R u98 Z1968 98),(R Z6504 u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2769,Z7274,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4211 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1315,Z5769,Z1315,Z1315⟩,⟨Z2206,Z6702,Z2206,Z2206⟩,⟨Z2916,(R Z7509 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1422 60),(R Z6072 u104 104),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),Z6851,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3072 60),(R Z7657 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z959,Z5386,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6282,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z7092,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R (R Z7806 u104 104) u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R (R Z5455 u32 32) u96 96),Z992,Z992⟩,⟨Z1791,Z6390,Z1791,Z1791⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7158 u116 116),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1151,Z5675,Z1151,Z1151⟩,⟨Z2042,Z6588,Z2042,Z2042⟩,⟨Z2796,(R Z7334 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4470 u32 32) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1351,(R Z5907 u88 88),Z1351,Z1351⟩,⟨Z2233,(R Z6758 u116 116),Z2233,Z2233⟩,⟨(R Z2993 u124 124),(R Z7546 u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5250 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z6136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6910,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3216 64),(R Z7699 u116 116),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R (R Z5510 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1835,Z6434,Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R Z7207 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3830,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1192,(R (R Z5718 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R Z6624 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,(R Z7370 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z555,(R (R Z4535 u32 32) u96 96),Z555,Z555⟩,⟨Z1384,(R Z5998 u104 104),Z1384,Z1384⟩,⟨(R u12 Z2251 12),(R Z6798 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,Z7581,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5298,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z6190,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z6985,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,(R Z7721 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R Z5543 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6474 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2742,Z7243,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z332 72),Z3884,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1255 29),(R (R Z5737 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2176 98),(R Z6664 u116 116),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u64 Z2858 64),(R Z7493 u104 104),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5062 u32 32) u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1405,Z6036,Z1405,Z1405⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6823 u88 88) u116 116),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3060 60),(R (R Z7635 u88 88) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z927,(R (R Z5352 u32 32) u96 96),Z927,Z927⟩,⟨(R u29 Z1566 29),Z6250,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2452 64),(R Z7045 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3359,(R Z7785 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3716,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1120,(R (R Z5604 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1983,Z6514,Z1983,Z1983⟩,⟨Z2773,(R Z7281 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z459,(R (R Z4271 u32 32) u96 96),Z459,Z459⟩,⟨Z1326,Z5785,Z1326,Z1326⟩,⟨Z2212,Z6717,Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z7515,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R (R Z5144 u32 32) u96 96),Z671,Z671⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6082,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2319 109),(R (R Z6857 u104 104) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7662 u88 88) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z968,(R Z5396 u103 103),Z968,Z968⟩,⟨(R u98 Z1752 98),Z6350,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2515 113),(R Z7101 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,(R Z7815 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R (R Z5459 u32 32) u96 96),Z996,Z996⟩,⟨(R (R Z1812 u97 97) u103 103),Z6406,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z7165,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3793,Z267,Z267⟩,⟨Z1156,Z5694,Z1156,Z1156⟩,⟨(R Z2053 u8 8),Z6596,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2815,(R Z7341 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z510,(R (R Z4513 u32 32) u96 96),Z510,Z510⟩,⟨Z1356,Z5962,Z1356,Z1356⟩,⟨Z2238,(R Z6767 u88 88),Z2238,Z2238⟩,⟨(R Z2998 u124 124),(R Z7552 u116 116),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z5257,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R Z6146 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6947 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),(R Z7707 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5526,Z1023,Z1023⟩,⟨(R Z1839 u34 34),Z6442,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2647,(R Z7219 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R Z1197 u88 88),(R (R Z5723 u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6636,Z2152,Z2152⟩,⟨(R u64 Z2845 64),(R Z7375 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4547 u32 32) u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1390,(R Z6006 u116 116),Z1390,Z1390⟩,⟨(R u12 Z2257 12),Z6802,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3047 u124 124),Z7598,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,Z5313,Z883,Z883⟩,⟨(R u29 Z1510 29),(R Z6210 u116 116),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),(R Z7003 u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3321,Z7730,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,(R Z5562 u103 103),Z1096,Z1096⟩,⟨(R Z1945 u34 34),(R Z6482 u88 88),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2750,Z7258,Z2750,Z2750⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4146 u32 32) u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1281 93),(R (R Z5742 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2180 98),Z6680,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z7499,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5091 u32 32) u96 96),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1409,Z6052,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6832,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7639 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z933,(R (R Z5367 u32 32) u96 96),Z933,Z933⟩,⟨(R u93 Z1590 93),(R Z6262 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7082,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3384,(R (R Z7797 u104 104) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3724,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1131,Z5633,Z1131,Z1131⟩,⟨Z1996,Z6524,Z1996,Z1996⟩,⟨Z2777,(R Z7308 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4326 u32 32) u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1330,(R Z5819 u103 103),Z1330,Z1330⟩,⟨Z2217,(R Z6725 u116 116),Z2217,Z2217⟩,⟨(R u60 Z2949 60),(R Z7531 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z694 u16 16),Z5174,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6092,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6863 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7668 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z972,Z5408,Z972,Z972⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6358,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2522,(R Z7114 u88 88),Z2522,Z2522⟩,⟨Z3464,(R Z7821 u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨Z1000,Z5464,Z1000,Z1000⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6418 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z7177,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3800,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1167,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R (R Z6608 u104 104) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,(R Z7347 u116 116),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4522 u32 32) u96 96) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1360,Z5978,Z1360,Z1360⟩,⟨Z2242,Z6772,Z2242,Z2242⟩,⟨(R u60 Z3006 60),Z7559,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5261 u32 32) u96 96),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1494 93),Z6156,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6952,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,(R Z7712 u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3613,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5533 u32 32) u96 96),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1853,(R Z6458 u88 88),Z1853,Z1853⟩,⟨Z2705,(R (R Z7230 u88 88) u104 104),Z2705,Z2705⟩⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,⟨Z1202,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1202,Z1202⟩,⟨(R Z2160 u34 34),Z6645,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2850,(R Z7385 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z563 u76 76),Z4565,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1394,Z6014,Z1394,Z1394⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6809,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3051,(R Z7609 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z907,Z5328,Z907,Z907⟩,⟨(R u93 Z1533 93),Z6220,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),(R Z7011 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,(R Z7772 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5587 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u98 Z1956 98),Z6500,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2762,(R Z7267 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,⟨(R u93 Z1293 93),(R (R Z5748 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6684,Z2197,Z2197⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R Z7505 u88 88),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5122,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1413,Z6060,Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6836,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3068 60),(R Z7653 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z953,(R (R Z5372 u32 32) u96 96),Z953,Z953⟩,⟨(R u93 Z1594 93),(R Z6272 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R Z7087 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,(R Z7801 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3738,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1142 u88 88),(R (R (R Z5655 u32 32) u96 96) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2003,(R Z6572 u104 104),Z2003,Z2003⟩,⟨Z2781,Z7313,Z2781,Z2781⟩⟩,⟨⟨Z478,Z4354,Z478,Z478⟩,⟨Z1342,(R Z5834 u103 103),Z1342,Z1342⟩,⟨Z2221,(R Z6742 u116 116),Z2221,Z2221⟩,⟨(R u60 Z2962 60),Z7536,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z709 80),Z5204,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1469 29),Z6108,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z6871 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R (R Z7674 u88 88) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z983,Z5417,Z983,Z983⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6372 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2527 49),Z7138,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R Z7833 u116 116),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7846,(R u65 Z19 65)⟩,⟨Z989,Z5436,Z989,Z989⟩,⟨Z1787,(R Z6380 u116 116),Z1787,Z1787⟩,⟨(R u113 Z2555 113),(R Z7152 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),(R (R Z5661 u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2036,Z6582,Z2036,Z2036⟩,⟨Z2786,(R Z7326 u116 116),Z2786,Z2786⟩⟩,⟨⟨Z503,(R (R Z4427 u32 32) u96 96),Z503,Z503⟩,⟨Z1348,Z5853,Z1348,Z1348⟩,⟨Z2229,Z6755,Z2229,Z2229⟩,⟨Z2990,(R Z7542 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z724,(R (R Z5236 u32 32) u96 96),Z724,Z724⟩,⟨(R u29 Z1483 29),(R Z6122 u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z6895 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),(R Z7683 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z5477,Z1005,Z1005⟩,⟨Z1826,(R Z6428 u116 116),Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z7202,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3818,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1187,(R (R Z5715 u32 32) u96 96),Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R Z6616 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2837 u103 103),Z7363,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z550,(R (R Z4531 u32 32) u96 96),Z550,Z550⟩,⟨Z1380,Z5988,Z1380,Z1380⟩,⟨(R u60 Z2248 60),(R Z6794 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3038,(R Z7571 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5267 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),Z6184,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R (R Z6974 u88 88) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7718 u116 116),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R Z5538 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z6468 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R Z7240 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3881,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R Z5733 u32 32) u96 96),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨(R u98 Z2171 98),(R Z6658 u116 116),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u64 Z2855 64),(R Z7489 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4647 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1402,Z6024,Z1402,Z1402⟩,⟨Z2279,(R Z6818 u88 88),Z2279,Z2279⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7621 u116 116),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z924,Z5336,Z924,Z924⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z7024 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,(R Z7782 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,(R (R Z5601 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u98 Z1969 98),Z6508,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2770,Z7275,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4254,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5774,Z1316,Z1316⟩,⟨Z2209,Z6704,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7510 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5141 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6074,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2316 109),Z6853,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7658 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,Z5389,Z960,Z960⟩,⟨(R u98 Z1749 98),Z6284,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2511 113),Z7093,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R Z7808 u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R (R (R Z5456 u32 32) u96 96) u103 103),Z993,Z993⟩,⟨Z1799,Z6394,Z1799,Z1799⟩,⟨Z2575,(R Z7159 u116 116),Z2575,Z2575⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨Z1153,(R Z5681 u103 103),Z1153,Z1153⟩,⟨Z2044,Z6590,Z2044,Z2044⟩,⟨Z2797,(R (R Z7335 u88 88) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4471 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1353,Z5935,Z1353,Z1353⟩,⟨Z2235,Z6759,Z2235,Z2235⟩,⟨(R Z2994 u124 124),Z7547,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z5253,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R Z6138 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6921,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z7703,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,(R (R Z5521 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1836,Z6436,Z1836,Z1836⟩,⟨(R Z2626 u116 116),Z7208,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3840,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1193,(R (R Z5719 u32 32) u96 96),Z1193,Z1193⟩,⟨(R Z2133 u97 97),(R Z6630 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2841,(R (R Z7371 u104 104) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z556,(R (R Z4538 u32 32) u96 96),Z556,Z556⟩,⟨Z1385,(R Z6000 u104 104),Z1385,Z1385⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6799,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3044,(R Z7582 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5299,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z6200,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6987,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,Z7723,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R Z5551 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z6476 u88 88),Z1924,Z1924⟩,⟨Z2743,Z7244,Z2743,Z2743⟩⟩,⟨⟨(R u72 Z334 72),Z3885,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1260 29),(R (R Z5738 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u98 Z2177 98),(R Z6666 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2859,Z7494,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z580 12),Z5075,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1406,Z6038,Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6824 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3061 60),(R Z7636 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z928,(R (R Z5363 u32 32) u96 96),Z928,Z928⟩,⟨(R u29 Z1567 29),Z6252,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),Z7050,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,Z7788,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3718,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1121,(R (R Z5606 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1984,Z6516,Z1984,Z1984⟩,⟨Z2774,Z7284,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z460 12),(R Z4282 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1327,(R Z5794 u103 103),Z1327,Z1327⟩,⟨Z2213,(R Z6719 u88 88),Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R Z7516 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z688,(R (R Z5146 u32 32) u96 96),Z688,Z688⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6086,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2320 109),(R Z6858 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7663 u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z969,Z5398,Z969,Z969⟩,⟨(R u98 Z1755 98),Z6352,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2517 113),(R Z7107 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7818 u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,(R (R Z5460 u32 32) u96 96),Z997,Z997⟩,⟨(R (R Z1813 u97 97) u103 103),Z6408,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z7174,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3794,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1158,Z5698,Z1158,Z1158⟩,⟨(R Z2055 u8 8),(R Z6602 u104 104),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2817,Z7344,Z2817,Z2817⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4515 u32 32) u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1357,Z5966,Z1357,Z1357⟩,⟨Z2239,Z6768,Z2239,Z2239⟩,⟨Z2999,(R Z7553 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5258 u32 32) u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1491 93),(R Z6148 u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6948,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3259 u128 128),(R Z7708 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3595,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1029,Z5527,Z1029,Z1029⟩,⟨(R Z1840 u34 34),Z6444,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u60 Z2648 60),Z7223,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R Z1198 u88 88),(R (R Z5724 u32 32) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2157 u34 34),Z6638,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2846,(R Z7377 u116 116),Z2846,Z2846⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4550 u32 32) u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1391,(R Z6008 u116 116),Z1391,Z1391⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6804,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3048 u124 124),(R Z7599 u116 116),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z894,(R (R Z5316 u32 32) u96 96),Z894,Z894⟩,⟨(R Z1526 u32 32),(R Z6212 u116 116),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u45 Z2395 45),Z7004,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,(R Z7769 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,Z5568,Z1101,Z1101⟩,⟨(R Z1946 u34 34),(R Z6484 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2752,(R Z7259 u116 116),Z2752,Z2752⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4147 u32 32) u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1286 93),(R (R Z5743 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u98 Z2182 98),Z6681,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R Z7501 u88 88),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5104 u32 32) u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1410,(R Z6054 u88 88),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z6833 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7640 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z934,(R (R Z5368 u32 32) u96 96),Z934,Z934⟩,⟨(R u93 Z1591 93),(R Z6264 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R Z7083 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,(R Z7798 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3733,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1138,Z5645,Z1138,Z1138⟩,⟨Z1998,Z6526,Z1998,Z1998⟩,⟨Z2778,Z7309,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4327 u32 32) u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1333,(R Z5823 u103 103),Z1333,Z1333⟩,⟨Z2218,Z6726,Z2218,Z2218⟩,⟨(R u60 Z2957 60),Z7532,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z695 u16 16),Z5179,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z6094,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2324 109),Z6864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z7669 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z979,Z5410,Z979,Z979⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6366,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2523 49),Z7121,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z7823,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5467,Z1001,Z1001⟩,⟨Z1818,(R Z6420 u104 104),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z7180 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3803,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1169,(R (R Z5710 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u45 Z2089 45),(R Z6610 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2828,Z7348,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4523 u32 32) u96 96) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1368,Z5980,Z1368,Z1368⟩,⟨Z2243,(R Z6773 u116 116),Z2243,Z2243⟩,⟨(R u60 Z3009 60),Z7562,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5262 u32 32) u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1495 93),Z6158,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z6953 u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7713,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R Z1039 u116 116),(R (R (R Z5534 u32 32) u96 96) u103 103),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1859 98),(R Z6460 u88 88),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2708 113),(R Z7231 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3876,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1205,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1205,Z1205⟩,⟨(R Z2162 u34 34),Z6646,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u64 Z2851 64),(R Z7386 u116 116),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z564,Z4574,Z564,Z564⟩,⟨Z1395,Z6016,Z1395,Z1395⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6810 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7610 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z920,Z5330,Z920,Z920⟩,⟨(R u93 Z1534 93),Z6224,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R Z7013 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7773 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z5594,Z1109,Z1109⟩,⟨(R u98 Z1957 98),(R Z6501 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2763,(R Z7269 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R (R Z5749 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z6692,Z2198,Z2198⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R Z7506 u88 88) u116 116),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z618,(R (R Z5127 u32 32) u96 96),Z618,Z618⟩,⟨(R u12 Z1416 12),Z6066,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2312 45),(R Z6848 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7654 u88 88) u116 116),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z954,(R Z5374 u103 103),Z954,Z954⟩,⟨(R u93 Z1595 93),Z6274,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z7088,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3436,(R (R Z7803 u104 104) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R (R Z5656 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2031,Z6574,Z2031,Z2031⟩,⟨Z2782,(R Z7314 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z491,(R (R Z4378 u32 32) u96 96),Z491,Z491⟩,⟨Z1344,Z5839,Z1344,Z1344⟩,⟨Z2222,Z6748,Z2222,Z2222⟩,⟨Z2978,Z7537,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5211 u32 32) u96 96),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1470 29),Z6114,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6872 u116 116),Z2329,Z2329⟩,⟨Z3202,(R (R Z7675 u88 88) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z984,(R (R Z5420 u32 32) u96 96),Z984,Z984⟩,⟨Z1765,Z6374,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z7139 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7834 u116 116),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33868 ok33868)

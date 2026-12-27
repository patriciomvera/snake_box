import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s36785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 135249057988616) (lf 57349)) (node (lf 125906229436549) (lf 1134993975838007326) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091037) (lf 7084333437505344225310) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 1144052852273938510) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004101) (lf 3490077) (lf 9002839851673342902292) (lf 13490004101)) (node (lf 26941055082509) (lf 12080144436) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834058006599) (lf 9371765739143089799212) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 698140415144149006) (lf 1876131) (lf 1876131))) (node (node (lf 1225023082331226124) (lf 3490125) (lf 8707800048277673082928) (lf 1225023082331226124)) (node (lf 105564995961004) (lf 13691805772) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 1008901980485697582) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 882796796832153638) (lf 15638257865) (lf 15638257865))) (node (node (lf 237595) (lf 3416479) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 86871887822876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 8265042170506912530496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329300565) (lf 1130533262130511942) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1597579) (lf 17114783967) (lf 9002749775282748817420) (lf 1597579)) (node (lf 100617059360903) (lf 954870334929666092) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 105563719991326) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 137998104748044) (lf 14832803997) (lf 14832803997))) (node (node (lf 3020136461) (lf 3260711) (lf 8707601875600417259542) (lf 3020136461)) (node (lf 130304812884133) (lf 12214255651) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453701) (lf 9371864818334892130348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 10403037198) (lf 7852630117) (lf 7852630117))) (node (node (lf 3556941829) (lf 3391835) (lf 135252279214136) (lf 3556941829)) (node (lf 64325255864341) (lf 138551552344142) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 819754093462863924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 828759096714264624) (lf 1941613) (lf 1941613))) (node (node (lf 12684861581) (lf 819744752848519196) (lf 12684861581) (lf 12684861581)) (node (lf 1581241) (lf 95667980976156) (lf 1581241) (lf 1581241)) (node (lf 1761367) (lf 117660629778496) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 15570526312) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 82472901722126) (lf 13221568645)) (node (lf 12416491657) (lf 864786790463569966) (lf 12416491657) (lf 12416491657)) (node (lf 1581245) (lf 9371900839435329765406) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 1130504670667014152) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3408183) (lf 91270471270436) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 963875879145463872) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 138550008840236) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1130511268542185492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1237015) (lf 3309923) (lf 129756331606096) (lf 1237015)) (node (lf 6936804533563976614036) (lf 1144030866671910996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 1144013269854961716) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598572) (lf 1107982275759226928) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15100797085) (lf 13087506460) (lf 15100797085) (lf 15100797085)) (node (lf 1564851) (lf 8265042150715703230492) (lf 1564851) (lf 1564851)) (node (lf 999917328870719638) (lf 116561655005256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798732086115580952630) (lf 7674476113383164837896) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 127552879132686) (lf 4765048839)) (node (lf 7181033515) (lf 819754099167117364) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 95669054717996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 1130493675819008012) (lf 1843423) (lf 1843423))) (node (node (lf 86871016292486) (lf 3547567) (lf 127554355527716) (lf 86871016292486)) (node (lf 131403384938639) (lf 13423370312) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 7527136368864564609070) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 792723704772952100) (lf 16577847527) (lf 16577847527))) (node (node (lf 819742003734659206) (lf 3178869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93694038668630720082395158) (lf 1144037461594194016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 9298077847537477845046) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 13153894427) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1466531) (lf 900806791725080606) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 9371900838335818137628) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 117661435084876) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 6789194527430081380360) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050138345532) (lf 7674485122781442850828) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1144021518340046878) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592303) (lf 9297942726354516951070) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 138552693194836) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033271307) (lf 3440927) (lf 7674737328758622568468) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 1144013272338382900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217785703672605851654) (lf 8265006130714777223212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1130494775464869902) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 3457359) (lf 129754184122416) (lf 82814444134824463330082835)) (node (lf 7717969971) (lf 1144026468625399884) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323589) (lf 116559910174766) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 936839992360697894) (lf 1925227) (lf 1925227))) (node (node (lf 1286299) (lf 3539325) (lf 1286299) (lf 1286299)) (node (lf 4362543159) (lf 7084324429206577840156) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319301) (lf 7822338327135587500096) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798452) (lf 1130538759688732742) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1089541) (lf 17114833089) (lf 96766418878476) (lf 1089541)) (node (lf 12416508069) (lf 11544059948) (lf 12416508069) (lf 12416508069)) (node (lf 12819226783) (lf 9298059819944828796958) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976408625308) (lf 137999849668635) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 81000834017453136196747268) (lf 3375405) (lf 6789194535126662774806) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 1135007172595253302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 1135001672419491884) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 1130533258372415502) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626131) (lf 3318163) (lf 8560226106682844512324) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 1008922875703066708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523106831) (lf 9371765743541136310324) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 891809493645049904) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302559) (lf 864776894858919964) (lf 1302559) (lf 1302559)) (node (lf 499739) (lf 7896017197248293535772) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 9371954901322555981888) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 16846274670) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7305649321597894688782) (lf 11074183301)) (node (lf 15637881009) (lf 954858789453594670) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 123155906297886) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1130517864806744072) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154239499) (lf 3359035) (lf 8707655926492527198244) (lf 3154239499)) (node (lf 91277957943850287122137102) (lf 12885426211) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936859236700815496) (lf 7527082325669036064814) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274567) (lf 1130500273559961622) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691241495) (lf 3260777) (lf 134155988795496) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 14362894422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223439) (lf 9371909858729212428340) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413527748780) (lf 1130512370469748792) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 15033680028) (lf 1144003926019784732) (lf 15033680028) (lf 15033680028)) (node (lf 1466539) (lf 7822338307344378200092) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 9371954905720602493000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 6789041405042750504968) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 82473304375316) (lf 13355786375)) (node (lf 15772000427) (lf 864790088998453300) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1130512367516958732) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3342661) (lf 101166210285606) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 112155421147203) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 9371810776238875213870) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870386419851398) (lf 3309941) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 16913031292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 12214452278) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 1130531062973005892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10773348927599370608674) (lf 86866653634590) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389107757) (lf 9298167905236374257692) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 139651667968076) (lf 1810587) (lf 1810587)) (node (lf 2007273) (lf 101164197019656) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1335429) (lf 139104664527037) (lf 81373255860236) (lf 1335429)) (node (lf 10847144912192639614982) (lf 810742495423397932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309023) (lf 9297969747952281223198) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 9298167937122211463254) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624254603) (lf 3178789) (lf 127553281785876) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 864791188510081078) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127007083520135) (lf 900814488709169196) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990851) (lf 1130504671069667342) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3424597) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 12282388627) (lf 117660831105102) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 9298122879135705120814) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 1130531060959739942) (lf 7449960491) (lf 7449960491))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 94568469331996) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 12885540928) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662517) (lf 16846028880) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483134469) (lf 2072769) (lf 108861046964236) (lf 2483134469)) (node (lf 11879637129) (lf 1135001672419401772) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 9371864810638310735902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523620447) (lf 1130480481410842632) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049477) (lf 3359023) (lf 7674674279463350894614) (lf 95118293049477)) (node (lf 1433647) (lf 1144014369366499382) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 9298113870836938735660) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1130538755930636302) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670533) (lf 3473761) (lf 135253084520516) (lf 117108525670533)) (node (lf 99517816152213) (lf 14227767363) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028197523471) (lf 7527172400960118521908) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 11812429872) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10551960982613777399822) (lf 954852741669879836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516123) (lf 7896026204447548293148) (lf 516123) (lf 516123)) (node (lf 12618104422856248573974) (lf 112163608428616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975162455) (lf 1130538761970434152) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 7674638246268285353998) (lf 1006706695)) (node (lf 1044931881714614408) (lf 1008913530592428078) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 16845438984) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3154370575) (lf 3277117) (lf 101166076067876) (lf 3154370575)) (node (lf 97318524477583) (lf 1135012670153392192) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 9371756733043346669614) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927719) (lf 10403102742) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 1144031961552699459) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 9372080995515052818484) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291535) (lf 1130533261190987832) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15033958556) (lf 878297595452440606) (lf 15033958556) (lf 15033958556)) (node (lf 2056363) (lf 963856087936253980) (lf 2056363) (lf 2056363)) (node (lf 1007709) (lf 954875276826361932) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 7305577260705321746440) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3375385) (lf 6789194534027151147028) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 98961281540148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 9297969755648862617644) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 10403020812) (lf 942187) (lf 942187))) (node (node (lf 3288457225) (lf 3293511) (lf 7674674293757002055728) (lf 3288457225)) (node (lf 35737416622125) (lf 963882476215304259) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 9298059828740921819182) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 1130531060825522212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3825393673) (lf 3252619) (lf 3825393673) (lf 3825393673)) (node (lf 105015642742935) (lf 17047249022) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 9371909859828724056118) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 12148121765) (lf 963859941058854942) (lf 12148121765) (lf 12148121765)) (node (lf 12953559213) (lf 9372080982320913285148) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1144030862041055310) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 7674737322161552801800) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529086) (lf 6125057699778824273932) (lf 1335431)) (node (lf 15503581351) (lf 918828892922937388) (lf 15503581351) (lf 15503581351)) (node (lf 8523341855) (lf 8264961087021922041886) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 139653010145376) (lf 16980386013) (lf 16980386013))) (node (node (lf 1155085) (lf 3309861) (lf 6789140491931134230550) (lf 1155085)) (node (lf 97318390243469) (lf 954863187500105782) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 918828887218683948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 1130512367651176462) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3424599) (lf 114361557975096) (lf 1220629)) (node (lf 1482805) (lf 639043) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 138550143057966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 10478164998020038606860) (lf 711654507528044572) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1515703) (lf 7527055294175667142684) (lf 1515703) (lf 1515703)) (node (lf 1098999269653364884) (lf 116561118134336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549813) (lf 1071971070926241872) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 129751768203276) (lf 4630814725)) (node (lf 15637733513) (lf 810743601377476654) (lf 15637733513) (lf 15637733513)) (node (lf 1441187619047669808) (lf 1134993975838097438) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6376054815) (lf 1130494775062216712) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3391797) (lf 114359276273686) (lf 774704907278172292)) (node (lf 61026184060943) (lf 105558351306816) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 9371909854331165917228) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 792718756500865044) (lf 15906676901) (lf 15906676901))) (node (node (lf 954848892909928580) (lf 3162467) (lf 129755660517446) (lf 954848892909928580)) (node (lf 101716973625493) (lf 1135023667417153620) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465358) (lf 7822338320538517733428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1130533260654116912) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12819095695) (lf 1008913529384468508) (lf 12819095695) (lf 12819095695)) (node (lf 1548467) (lf 7822284264148849655836) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 963880277192065096) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086116386390102) (lf 1130538762373087342) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617368583) (lf 3490059) (lf 107761669537806) (lf 2617368583)) (node (lf 1400875) (lf 1135002774548742190) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 1130537656016338952) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 81605370723245044522893318) (lf 3440961) (lf 8560172045895129923620) (lf 81605370723245044522893318)) (node (lf 96218744414351) (lf 918844286085726280) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996939) (lf 8264961095818015064110) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 1130534358420930582) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985488007) (lf 3244399) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633258023) (lf 15033983072) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034097868) (lf 109963377180726) (lf 15034097868) (lf 15034097868)) (node (lf 13503516619794991923246) (lf 891820488761327684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 417827) (lf 819741998096760862) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 1144000075715428380) (lf 4362575925) (lf 4362575925)) (node (lf 1007711) (lf 8265096220299510841420) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 82472499068936) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 73735) (lf 3375389) (lf 9002803822876323872788) (lf 73735)) (node (lf 59926672416811) (lf 1008905283517022260) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 7896026213243641315372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130534357749841932) (lf 1892581) (lf 1892581))) (node (node (lf 5435924489) (lf 3293515) (lf 107763951239216) (lf 5435924489)) (node (lf 11879702701) (lf 1008918479804039244) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939107644646129676) (lf 9298077843139431333934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140266056) (lf 1130538757407031332) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 153935386165268) (lf 3187075) (lf 153935386165268) (lf 153935386165268)) (node (lf 9076653869361651925158) (lf 6641539521041959993372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 138550679928886) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 13288128539) (lf 2007157) (lf 2007157))) (node (node (lf 15369412773) (lf 10940039198) (lf 15369412773) (lf 15369412773)) (node (lf 12685058205) (lf 7895981169550786134046) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 15033172046) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 548869) (lf 14020088513050675347548) (lf 5460875833932270125068) (lf 548869)) (node (lf 8412526040113556504708) (lf 1135014319085289502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 7527055295275178770462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321741) (lf 117661971955796) (lf 6510321741) (lf 6510321741))) (node (node (lf 109960357789828) (lf 3522845) (lf 7305793440084505690132) (lf 109960357789828)) (node (lf 59926672416805) (lf 13087703092) (lf 59926672416805) (lf 59926672416805)) (node (lf 56630687948871) (lf 7527136367765052981292) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 1130485979371716622) (lf 1925351) (lf 1925351))) (node (node (lf 1225023082331226120) (lf 3539277) (lf 8781587024572645507120) (lf 1225023082331226120)) (node (lf 1466419) (lf 1135019264605519939) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 11677581358) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 1130511269750145062) (lf 15638241481) (lf 15638241481))) (node (node (lf 253979) (lf 3441021) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 109964048269376) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329300533) (lf 1071965573368102982) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1335443) (lf 140204310388959) (lf 6789149493632830849036) (lf 1335443)) (node (lf 127005875364007) (lf 1008900885470511148) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 900806792127774750) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 85221681618958) (lf 16980353229) (lf 16980353229))) (node (node (lf 5167620109) (lf 3309863) (lf 9002749780780306956310) (lf 5167620109)) (node (lf 130303739076749) (lf 12215148598) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 963864884029276204) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 16845488142) (lf 7315693637) (lf 7315693637))) (node (node (lf 5704687637) (lf 3440987) (lf 7674737355146901635140) (lf 5704687637)) (node (lf 64324987297813) (lf 139648916504654) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523139655) (lf 7822239241346715402292) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478797) (lf 1130504673351368752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14832345229) (lf 819740898585133084) (lf 14832345229) (lf 14832345229)) (node (lf 516157) (lf 9297942725255005323292) (lf 516157) (lf 516157)) (node (lf 65426781003847) (lf 9371909865326282195008) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 16846225512) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 15637880997) (lf 900827139535339566) (lf 15637880997) (lf 15637880997)) (node (lf 12953526449) (lf 117658348077086) (lf 12953526449) (lf 12953526449)) (node (lf 17114603743) (lf 1130511267736879112) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828892453707908) (lf 3424567) (lf 7305703376888051138596) (lf 918828892453707908)) (node (lf 91277957943850287122169894) (lf 1008911880586788928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 139649520484396) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1130512368053829652) (lf 1892455) (lf 1892455))) (node (node (lf 2080563219) (lf 3342691) (lf 130855843250256) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 1008923975214694486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465229) (lf 116560312827956) (lf 5436465229) (lf 5436465229)) (node (lf 1067481769849749676) (lf 1130538758212337712) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15101075615) (lf 1134996726765027356) (lf 15101075615) (lf 15101075615)) (node (lf 1564843) (lf 109961632350236) (lf 1564843) (lf 1564843)) (node (lf 1108007568553951382) (lf 8265105225299742343240) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783987) (lf 76974940848136) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 135249460641806) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 819754092724666420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 1130500272888872972) (lf 15101305041) (lf 15101305041))) (node (node (lf 95667109314694) (lf 3178821) (lf 129753378816036) (lf 95667109314694)) (node (lf 7010555477762724118670) (lf 1135017065582231619) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 864786791201767470) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 792723702625468452) (lf 16040911047) (lf 16040911047))) (node (node (lf 963857191810515078) (lf 3195253) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 1144037459110920259) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718232147) (lf 9371864823832450269238) (lf 7718232147) (lf 7718232147)) (node (lf 131407344877742) (lf 13154607172) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1351717) (lf 918821190502998046) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 117658213859356) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 123158993305676) (lf 1810643) (lf 1810643)) (node (lf 16577896633) (lf 7674638242969750470664) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 78074720927756) (lf 1106053)) (node (lf 10846928735012479320070) (lf 783720896249823267) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592287) (lf 9371729702649489375262) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 139652204838996) (lf 8389369941) (lf 8389369941))) (node (node (lf 80396297311661228071944203) (lf 3473695) (lf 108861583835156) (lf 80396297311661228071944203)) (node (lf 90673421238059478307651620) (lf 1144013269854871604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 105564659515436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 792718756098211854) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3539279) (lf 130853695766576) (lf 10134659219)) (node (lf 12282405043) (lf 116553870327875) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 9298113871936450363438) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1130517866820010022) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302683) (lf 3359103) (lf 1302683) (lf 1302683)) (node (lf 4362543157) (lf 7379472334386467536924) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 112163071557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 13959299099) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 2089185) (lf 9002803818478277361676) (lf 872488965)) (node (lf 11208532105) (lf 11543273516) (lf 11208532105) (lf 11208532105)) (node (lf 17114325167) (lf 9371846796239801221150) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 96767426125872) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3391789) (lf 7674638250666331865110) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 1135007169977540662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 1144008871808450604) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1071941932995690510) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3375457) (lf 127556503011396) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 1008922871206674499) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 61028331806735) (lf 7527136372163099492404) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 1130512369932877872) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10551816850382935736334) (lf 900805692213452828) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007677) (lf 98966515908636) (lf 1007677) (lf 1007677)) (node (lf 12618104422856248672326) (lf 138551351017536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975260759) (lf 16846323828) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 90169483231246) (lf 13221666949)) (node (lf 15637815433) (lf 963865988708352046) (lf 15637815433) (lf 15637815433)) (node (lf 581699) (lf 9371954882630858309662) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 9127026696) (lf 17114587295) (lf 17114587295))) (node (node (lf 5301723147) (lf 3391803) (lf 9002803831672416895012) (lf 5301723147)) (node (lf 97318524510375) (lf 12886237248) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 810743595673223214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 882790749182656534) (lf 7047274535) (lf 7047274535))) (node (node (lf 5838725143) (lf 3309929) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424645268) (lf 1135024764781297750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 123157382692916) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 1130517868027969592) (lf 1957999) (lf 1957999))) (node (node (lf 123158188507292) (lf 1144000075715338268) (lf 123158188507292) (lf 123158188507292)) (node (lf 1466523) (lf 112160655638556) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 138551887888456) (lf 778333) (lf 778333)) (node (lf 17114783959) (lf 7674485120582419595272) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10134610055) (lf 3358995) (lf 6493992585651732906004) (lf 10134610055)) (node (lf 11745452171) (lf 900818886352986164) (lf 11745452171) (lf 11745452171)) (node (lf 125908377215173) (lf 7822230229749414133804) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 936833944040112140) (lf 827459) (lf 827459))) (node (node (lf 1006739465) (lf 3162439) (lf 107763280150566) (lf 1006739465)) (node (lf 8781505959783715618958) (lf 112163272900684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 900815588220796974) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 1130511269615927332) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551422750854) (lf 3162487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 17046683683) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 1144014369366589494) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348923200854310916) (lf 107212987547678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107741) (lf 9371954881531346681884) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 9372081008709192351820) (lf 1827027) (lf 1827027)) (node (lf 2007225) (lf 9076626821371245559816) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 6051207673089068548108) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 819749701120606252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 9371756724247253647390) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 138552827412566) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476787339) (lf 3195173) (lf 134150351650836) (lf 11476787339)) (node (lf 130304007577771) (lf 900819985864613942) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023044231) (lf 109962706092076) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 882790748645785614) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3539285) (lf 107764488110136) (lf 14161207443)) (node (lf 16308953267) (lf 123156241842254) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 123156980039726) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 1130533259983028262) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10478020865789331144716) (lf 3473791) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 9297933718055750565916) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 1135012667535769664) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1044949473161969744) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630618117) (lf 1843393) (lf 114358605185036) (lf 4630618117)) (node (lf 15637815463) (lf 1135014320024813612) (lf 15637815463) (lf 15637815463)) (node (lf 11806208975238779568176) (lf 963857187447881758) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 1130481580922486792) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093893) (lf 3457327) (lf 101165136543766) (lf 112710479093893)) (node (lf 26941189349415) (lf 900825483422752832) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1130485979774369812) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136348821) (lf 3490145) (lf 114362497499206) (lf 117110136348821)) (node (lf 134702322573477) (lf 14228676692) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644900102929465414) (lf 8265042163909842763828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 16845766704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546511) (lf 954870333855924252) (lf 10671546511) (lf 10671546511)) (node (lf 1007679) (lf 100066027552796) (lf 1007679) (lf 1007679)) (node (lf 135804116164807) (lf 9298077857433082495048) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162423) (lf 1130534364192292972) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2617319431) (lf 3358987) (lf 96766553096206) (lf 2617319431)) (node (lf 1044936279761125512) (lf 11677319203) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1130531058946473992) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5301854223) (lf 3350935) (lf 9076626836764408348708) (lf 5301854223)) (node (lf 131403519221927) (lf 1135012667535679552) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 7379517380278345973806) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 16845553686) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985488019) (lf 3244397) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 15033172003) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 8265006136212335362102) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438291503) (lf 1130534360702631992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 303139) (lf 810737553727979550) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 1008892084881047580) (lf 2056347) (lf 2056347)) (node (lf 761883) (lf 13690847308) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 7674512142180183867400) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 96766955749396) (lf 13355901063)) (node (lf 1417261) (lf 954862082686738484) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 9371756731943835041836) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 16845471756) (lf 876611) (lf 876611))) (node (node (lf 5435940873) (lf 3342663) (lf 101166881374256) (lf 5435940873)) (node (lf 3288719405) (lf 963882483530252364) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 918829986730311726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 197919140266084) (lf 1130533259848810532) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3825377289) (lf 3277175) (lf 3825377289) (lf 3825377289)) (node (lf 135802505322647) (lf 1144052854756982908) (lf 135802505322647) (lf 135802505322647)) (node (lf 16309182611) (lf 123157516910646) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611185285) (lf 1008893184392585246) (lf 11611185285) (lf 11611185285)) (node (lf 12953559197) (lf 6420241643651337650206) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 1008923970718318670) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 108860778528776) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 6493992581253686394892) (lf 1597575)) (node (lf 12282290311) (lf 94568939372588) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 100066161770526) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 9372081019704308629600) (lf 15101304989) (lf 15101304989))) (node (node (lf 3020005387) (lf 3326245) (lf 7231862349700968775702) (lf 3020005387)) (node (lf 130304007577765) (lf 954863182198366262) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 7822338316140471222316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 936826793187565582) (lf 7852597349) (lf 7852597349))) (node (node (lf 3556941843) (lf 3490135) (lf 8560226100085774745656) (lf 3556941843)) (node (lf 64324987412517) (lf 1597518) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 139649654702126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1130538757541249062) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537312397) (lf 878297595318222876) (lf 10537312397) (lf 10537312397)) (node (lf 12953526453) (lf 7822203199355556839452) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 9298113881832055013440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 1130534362313244752) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 6789068429939049660430) (lf 9463472261)) (node (lf 12416589989) (lf 810743594935025710) (lf 12416589989) (lf 12416589989)) (node (lf 1441187618913452080) (lf 1144001175227056158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8523604047) (lf 792708304429342728) (lf 8523604047) (lf 8523604047))) (node (node (lf 918820095354028164) (lf 3424565) (lf 127553416003606) (lf 918820095354028164)) (node (lf 25841409253391) (lf 954868685058244672) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 123156845821996) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1130500273425743892) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087519248530) (lf 3195235) (lf 134153707094086) (lf 954862087519248530)) (node (lf 134702591025317) (lf 1144030862041055267) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929432590) (lf 112162266251316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 1071953478740197424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579343) (lf 10469269532) (lf 14966579343) (lf 14966579343)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 13422411848) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386390070) (lf 5239505895649074839560) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4764852231) (lf 3522827) (lf 108861181181966) (lf 4764852231)) (node (lf 3154485291) (lf 1135014320159031342) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802128) (lf 1130538755527983112) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 96217938911371) (lf 3473729) (lf 108862657576996) (lf 96217938911371)) (node (lf 131403384971431) (lf 109956397858883) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214667) (lf 100067235512366) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 1130537656955863062) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171532423) (lf 3285391) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258007) (lf 1135030262339436640) (lf 65424633258007) (lf 65424633258007)) (node (lf 15034097864) (lf 9371846809433940754486) (lf 15034097864) (lf 15034097864)) (node (lf 140203773485231) (lf 1130512371275055172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 8265096193911231774748) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 116561923440716) (lf 778267) (lf 778267)) (node (lf 135805189939383) (lf 8559964864919107715080) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 73733) (lf 3391773) (lf 7674674278363839266836) (lf 73733)) (node (lf 24741897609229) (lf 1008905279020490804) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 8264961094718503436332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1130537656284774412) (lf 1925349) (lf 1925349))) (node (node (lf 5436219405) (lf 3375437) (lf 108863462883376) (lf 5436219405)) (node (lf 106114751783085) (lf 13690830883) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 9371864819434403758126) (lf 114912724082885) (lf 114912724082885)) (node (lf 197919140249672) (lf 792724804284579878) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 153935386165256) (lf 3219847) (lf 153935386165256) (lf 153935386165256)) (node (lf 9076653869361651925142) (lf 7379409283991684235292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 139650191573046) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 13288824902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15369281669) (lf 10603749406) (lf 15369281669) (lf 15369281669)) (node (lf 16980091061) (lf 94568603549726) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 1135030259721961550) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 548871) (lf 14020088513050675347516) (lf 6051171644292049518604) (lf 548871)) (node (lf 1368103) (lf 1144003926154002462) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 123159530176596) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3359007) (lf 7674728321559367811092) (lf 1138699)) (node (lf 59926672416781) (lf 1135006073083625524) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834057990151) (lf 864785691690139692) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 738675560569667598) (lf 1990887) (lf 1990887))) (node (node (lf 1225023082331209736) (lf 3359055) (lf 9076734929752535203888) (lf 1225023082331209736)) (node (lf 3691421747) (lf 1135019269370642508) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 1135002771931119662) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908965) (lf 891803996086911014) (lf 1908965) (lf 1908965))) (node (node (lf 221203) (lf 3473789) (lf 221203) (lf 221203)) (node (lf 35737953558581) (lf 9371657643955939688476) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 9371846814931498893376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 6789194529629104635916) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1008913530458210348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 8265042151815214858270) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 137998641618964) (lf 14832738461) (lf 14832738461))) (node (node (lf 5167751181) (lf 3326247) (lf 9076536757075279380502) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 12214362166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 1008900880974069804) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1044920335231418382) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3473755) (lf 108864805060676) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 139646433083459) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028331806795) (lf 100067638165556) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792478765) (lf 882802294390292528) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14832607389) (lf 878301993364799516) (lf 14832607389) (lf 14832607389)) (node (lf 499763) (lf 9371729701549977747484) (lf 499763) (lf 499763)) (node (lf 47834326425623) (lf 123158187999296) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705544077493) (lf 15838961772) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 6493992582353198022670) (lf 11074117765)) (node (lf 15637717129) (lf 95668451000366) (lf 15637717129) (lf 15637717129)) (node (lf 1581241) (lf 9298122870339612098590) (lf 1581241) (lf 1581241)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3506487) (lf 96768029491236) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 1008911876090257472) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 16845537300) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691175955) (lf 3178857) (lf 134154378182736) (lf 3691175955)) (node (lf 9002857885867424759956) (lf 14362001443) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 9298113875234985246772) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930401964) (lf 882806692436803640) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 15101075613) (lf 1134992876326379548) (lf 15101075613) (lf 15101075613)) (node (lf 1564827) (lf 9298059818845317169180) (lf 1564827) (lf 1564827)) (node (lf 1108003719927611542) (lf 117661166649416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880279) (lf 5460875831733246869512) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 6493929535256949604372) (lf 10134560903)) (node (lf 11745468587) (lf 878301994975412276) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 9371729710346070769708) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 1130504670935449612) (lf 1843421) (lf 1843421))) (node (node (lf 95668115988618) (lf 3195205) (lf 6789194543922755797030) (lf 95668115988618)) (node (lf 8781505959783715651750) (lf 1144024264971190339) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053954476615417994) (lf 105564793733166) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 1130500274499485732) (lf 16040911015) (lf 16040911015))) (node (node (lf 963870386419851410) (lf 3228021) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104703966975552176150) (lf 16912769148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151123) (lf 963870381587415094) (lf 5839151123) (lf 5839151123)) (node (lf 139654017663150) (lf 13154345028) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29140078338053) (lf 918841536971112478) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107765) (lf 9371909845535072895004) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635)) (node (lf 2023657) (lf 96766150443016) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1138821) (lf 16980549869) (lf 6493920523659648335884) (lf 1138821)) (node (lf 10847144912193109418018) (lf 783720904101576748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523358271) (lf 7527082316872943042590) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 9372081013107238862932) (lf 6241820701) (lf 6241820701))) (node (node (lf 9597722763) (lf 3490079) (lf 114359142055956) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 1144021519816441908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023060679) (lf 9298023798844391161900) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1130500273023090702) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3277139) (lf 135251742343216) (lf 12013707411)) (node (lf 12148170899) (lf 116561319460942) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 9371900848231422787630) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742795) (lf 11140382747) (lf 7315742795) (lf 7315742795))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 1405158271937331252) (lf 7527046286976412385308) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 134704470319253) (lf 9298077853035035983936) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 13959913552) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483101701) (lf 2089153) (lf 7674674273965792755724) (lf 2483101701)) (node (lf 15637733541) (lf 13087637548) (lf 15637733541) (lf 15637733541)) (node (lf 17114325151) (lf 112160789856286) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 138004682096667) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 3457325) (lf 96767089967126) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 1135014320695902262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1130534357884059662) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3408225) (lf 129755526299716) (lf 117110136283283)) (node (lf 101716973740197) (lf 1008922877850550356) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028197556295) (lf 105565196386356) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590572) (lf 936845489918836784) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10551960965571011592206) (lf 918823944650850332) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516147) (lf 9297969746852769595420) (lf 516147) (lf 516147)) (node (lf 12617996332616565440534) (lf 139650862661696) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975260727) (lf 16846340214) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8560027918612425900046) (lf 13221798021)) (node (lf 828759099600830600) (lf 963877534318641198) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 614467) (lf 138549069316126) (lf 614467) (lf 614467)) (node (lf 1144037465621446814) (lf 10402988040) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 2080497671) (lf 3473723) (lf 7231952429390097743908) (lf 2080497671)) (node (lf 97318524510351) (lf 12885450816) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 98967723868206) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986864231) (lf 1130511268676403222) (lf 7986864231) (lf 7986864231))) (node (node (lf 3691175943) (lf 3342697) (lf 3691175943) (lf 3691175943)) (node (lf 1499191) (lf 1135024766928781398) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 138550545711156) (lf 6510223437) (lf 6510223437)) (node (lf 69826438324303) (lf 16845832248) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 123158188507292) (lf 774706001822973982) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056371) (lf 9298077833243826683932) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 139651399532616) (lf 761939) (lf 761939)) (node (lf 17114783927) (lf 78074452492296) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3391763) (lf 90169885884436) (lf 11208351879)) (node (lf 15772016811) (lf 918833285130903604) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 7896017206044386557996) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 1130517865075179532) (lf 942183) (lf 942183))) (node (node (lf 3288457229) (lf 3211591) (lf 108862791794726) (lf 3288457229)) (node (lf 8781505959233624260750) (lf 954875276826345539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 8265042160611307880494) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 891802896575283236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675913) (lf 3211639) (lf 1543675913) (lf 1543675913)) (node (lf 100617327796375) (lf 17046986878) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 116560447045686) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1071964473856475204) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773348927598900822020) (lf 954852741804097566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 95509714830349899516968988) (lf 138548935098396) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1827019) (lf 14227767374) (lf 1827019) (lf 1827019)) (node (lf 1908921) (lf 7674728314962298044424) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 6493929530858903093260) (lf 1138823)) (node (lf 12282355879) (lf 864785697394393132) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 7379517371482252951582) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 139652339056726) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3227941) (lf 6125057705276382412822) (lf 13624270987)) (node (lf 130303739125925) (lf 900827140072210486) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 9298059827641410191404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 1130511268139532302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161436819) (lf 3359063) (lf 7674737348549831868472) (lf 14161436819)) (node (lf 16308920467) (lf 123158389325902) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 10478164980977407000588) (lf 3506559) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526455) (lf 9371720694350722990108) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 1144019866924728384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549861) (lf 1130531063778312272) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 139654889996480) (lf 8707800028486463782924) (lf 2483200005)) (node (lf 12416508041) (lf 1144008874291871788) (lf 12416508041) (lf 12416508041)) (node (lf 1441187619047702584) (lf 1008893184392675358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 1130485978969063432) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552835717) (lf 3506479) (lf 107762206408726) (lf 112711552835717)) (node (lf 26941189316623) (lf 918839882200670272) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101424440460528091144) (lf 8265105209906579554348) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443613413) (lf 1130493676355878932) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283269) (lf 3514795) (lf 8560226107782356140102) (lf 117110136283269)) (node (lf 134702322573461) (lf 1135023665269669972) (lf 134702322573461) (lf 134702322573461)) (node (lf 100948774286038799349235726) (lf 109963242962996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 1044931880975925296) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12819095703) (lf 963856087936163868) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558540946620442) (lf 9297978754052024352796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 118211661586583) (lf 9371864833728054919240) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 1130537662727225452) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764803079) (lf 3391755) (lf 7674674275065304383502) (lf 4764803079)) (node (lf 1044936280432230536) (lf 11678277678) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 193520556818524) (lf 1130533257969762312) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 5301985295) (lf 3375425) (lf 7305793448880598712356) (lf 5301985295)) (node (lf 105015240155279) (lf 1144019869408149568) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 7527091332868290822190) (lf 5302231115) (lf 5302231115)) (node (lf 7986798631) (lf 1130531059885998102) (lf 7986798631) (lf 7986798631))) (node (node (lf 118208171532435) (lf 3162479) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 15033720928) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 105565330604086) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438094895) (lf 1130537659237564472) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 319523) (lf 810734798842003486) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 10469621788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 1135019264605536332) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 81372987424776) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 8560081965106489327636) (lf 13356032135)) (node (lf 26941055131685) (lf 954870335466537012) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 7527091331768779194412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 1130531059214909452) (lf 942147) (lf 942147))) (node (node (lf 5436219407) (lf 3457353) (lf 9076626843361478115376) (lf 5436219407)) (node (lf 4362477615) (lf 1008918477656555596) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 7822338317239982850094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 1130534359360454692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1261038683465875464) (lf 3342711) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135801968320663) (lf 1144052852273938499) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 9298167919530025418806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 936857584546742342) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369347237) (lf 1008913529518686238) (lf 15369347237) (lf 15369347237)) (node (lf 16980123837) (lf 7084324430306089467934) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 14362001486) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 114358336749576) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 7305649320498383061004) (lf 1204363)) (node (lf 15503646887) (lf 954857689941966892) (lf 15503646887) (lf 15503646887)) (node (lf 12953575599) (lf 7379562407478526738462) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 139654889193596) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167489035) (lf 3162407) (lf 7305649325995941199894) (lf 5167489035)) (node (lf 130304007577741) (lf 963870386754863158) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 112161729380396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 936833944174329870) (lf 7047258181) (lf 7047258181))) (node (node (lf 3557007381) (lf 3539287) (lf 9002947957855609290808) (lf 3557007381)) (node (lf 31339638464533) (lf 138549404860494) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 9372080992216517935150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 828759092217905179) (lf 16040943787) (lf 16040943787))) (node (node (lf 12684861589) (lf 810737553593761820) (lf 12684861589) (lf 12684861589)) (node (lf 12953526453) (lf 7895990175650529263644) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 9371900858127027437632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 1130537660848177232) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3227907) (lf 7674512145478718750734) (lf 10000343173)) (node (lf 11879620745) (lf 878301994572759086) (lf 11879620745) (lf 11879620745)) (node (lf 12953575601) (lf 116558836432926) (lf 12953575601) (lf 12953575601)) (node (lf 6375989279) (lf 792708309462679560) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828891447050372) (lf 3522869) (lf 6494001601647080685604) (lf 918828891447050372)) (node (lf 61026049810471) (lf 954868679756505152) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 9298167914032467279916) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1130504671472320532) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087049461892) (lf 3228003) (lf 135253218738246) (lf 954862087049461892)) (node (lf 103915996881045) (lf 1144030864524427348) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644899552838074382) (lf 9298077846437966217268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 1130534360165761072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8191210140077751713934) (lf 10940022812) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 9298023790048298139676) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1135017065582280776) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386258998) (lf 6493884492663606050824) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 114358739402766) (lf 2617434119)) (node (lf 3020251147) (lf 1144009973803499566) (lf 3020251147) (lf 3020251147)) (node (lf 55531042086981) (lf 783720898397323308) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 698136016963354636) (lf 15101321425) (lf 15101321425))) (node (node (lf 96217938911367) (lf 3506497) (lf 8560181053094384680996) (lf 96217938911367)) (node (lf 131403384971407) (lf 963880284506996808) (lf 131403384971407) (lf 131403384971407)) (node (lf 99740291179273090748661770) (lf 9297978763947629002798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 1130494776941264932) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782210711) (lf 3309935) (lf 118209782210711) (lf 118209782210711)) (node (lf 65425170161703) (lf 1135030259721961539) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159329734856) (lf 918834384776822838) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773452463) (lf 936856485035114564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1368227) (lf 864780749256523806) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 116558702215196) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 9298113888429124780108) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 6789149491433807593480) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 598025) (lf 3440925) (lf 101165002326036) (lf 598025)) (node (lf 59926403964965) (lf 1008913530995081268) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 100067101294636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 698139315632504846) (lf 1990885) (lf 1990885))) (node (node (lf 5436219401) (lf 3391821) (lf 114361021104176) (lf 5436219401)) (node (lf 12953460911) (lf 13691543628) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323595) (lf 954858784151945262) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 1130500274633703462) (lf 15638257865) (lf 15638257865))) (node (node (lf 153935386148872) (lf 3375485) (lf 153935386148872) (lf 153935386148872)) (node (lf 9076626847213796245654) (lf 7526983236581629083676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327672045637) (lf 9372080996614564446262) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415221) (lf 16845946950) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413499013) (lf 13087522846) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 9371720695450234617886) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 16912449614) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 130851011411976) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 548883) (lf 14020088513050675216444) (lf 6493893502061884063756) (lf 548883)) (node (lf 30239724199943) (lf 1144001175226966046) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 95668115193886) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 9298167936022699835476) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3408159) (lf 107762072190996) (lf 1006739467)) (node (lf 59926403915789) (lf 1135006070465912884) (lf 59926403915789) (lf 59926403915789)) (node (lf 98530627489893313900199942) (lf 7822284272944942678060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 747682759824424974) (lf 1892547) (lf 1892547))) (node (node (lf 1204243) (lf 3408207) (lf 127555160834096) (lf 1204243)) (node (lf 3691405331) (lf 1144026463994478659) (lf 3691405331) (lf 3691405331)) (node (lf 121510062301381) (lf 1144009971320078382) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908937) (lf 1130512369261789222) (lf 1908937) (lf 1908937))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 3825655861) (lf 6715389547731715719196) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 918839882334961728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 64328208916533) (lf 1130537660177088582) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 7158066364012550996100) (lf 2089213) (lf 7674638245168773726220) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 11543085091) (lf 11879637157) (lf 11879637157)) (node (lf 17114325175) (lf 109961766567966) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 137998775836694) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217805837) (lf 3326251) (lf 91269531746326) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 13087719478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 11543363628) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1130531059349127182) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371454885892) (lf 3539291) (lf 114362363281476) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 139651063988302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806791) (lf 9297978767246163886132) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429645) (lf 1130511270421233712) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 8117414155484147122316) (lf 864780749122306076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 65427317907527) (lf 9298167925027583557696) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298262528114529304756) (lf 16846258284) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7231862345302922264590) (lf 13221601413)) (node (lf 12416589961) (lf 107214061289518) (lf 12416589961) (lf 12416589961)) (node (lf 1581233) (lf 9371909846634584522782) (lf 1581233) (lf 1581233)) (node (lf 17114587351) (lf 936833943771676680) (lf 17114587351) (lf 17114587351))) (node (node (lf 2080497675) (lf 3277113) (lf 8560081973902582349860) (lf 2080497675)) (node (lf 91277957943850287122169870) (lf 1008913531800387648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 6715425586424339398702) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986815079) (lf 1130537656821645332) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080563207) (lf 3211625) (lf 135253889826896) (lf 2080563207)) (node (lf 9002839869819446395028) (lf 14362001475) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436465225) (lf 117659824472116) (lf 5436465225) (lf 5436465225)) (node (lf 9298226494919463764140) (lf 1130511270958104632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12886196380) (lf 1135014318951071772) (lf 12886196380) (lf 12886196380)) (node (lf 2056383) (lf 9371846795140289593372) (lf 2056383) (lf 2056383)) (node (lf 1108007568553853078) (lf 123158724870216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 6493893499862860808200) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 7674521155976508391444) (lf 11208302727)) (node (lf 11611234443) (lf 864790095440904244) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843409) (lf 1130511268005314572) (lf 1843409) (lf 1843409))) (node (node (lf 95668115988614) (lf 3293509) (lf 7674638259462424887334) (lf 95668115988614)) (node (lf 8781442908838841073806) (lf 1144024269602144328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 9298023799943902789678) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1130504672546062372) (lf 16577781959) (lf 16577781959))) (node (node (lf 963870385950048390) (lf 3277173) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 16912449603) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102158438002440724053245970) (lf 1008906378532208694) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139654017630382) (lf 16845930564) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 55528894341157) (lf 89620801503262) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 123155772080156) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 138552156323916) (lf 2056413) (lf 2056413)) (node (lf 2023609) (lf 7674674271766769500168) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1204357) (lf 16980484317) (lf 7674512144379207122956) (lf 1204357)) (node (lf 10847144907794593103878) (lf 810742501865848876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 123159664394326) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476770955) (lf 3522847) (lf 8707800032884510294036) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 864791194952532022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118210990497927) (lf 9371810775139363586092) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 828747553117241358) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3391829) (lf 9003074054247129382960) (lf 14161191059)) (node (lf 16308936883) (lf 117653516173379) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 117659421818926) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 16845684774) (lf 7449960523) (lf 7449960523))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 8264916049926136627228) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206597) (lf 9371864829330008408128) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 13959651408) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 2072801) (lf 107761535320076) (lf 4630585349)) (node (lf 12416589991) (lf 1135001675037114412) (lf 12416589991) (lf 12416589991)) (node (lf 1581121) (lf 9298077834343338311710) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 138005084799003) (lf 6510338127) (lf 6510338127))) (node (node (lf 112711552835723) (lf 3506477) (lf 9002803823975835500566) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 1144014371850010678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1130537656418992142) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626117) (lf 3440993) (lf 134153572876356) (lf 99516339626117)) (node (lf 101716973740181) (lf 14228414548) (lf 101716973740181) (lf 101716973740181)) (node (lf 61029271330887) (lf 9298023803242437673012) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429720636300764741676) (lf 1130517867491098672) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10551960982613777399830) (lf 85767142006812) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516139) (lf 7822239228152575868956) (lf 516139) (lf 516139)) (node (lf 12618104422856248672278) (lf 9372081002112122585152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 65428660084791) (lf 1130534363923857512) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1105927) (lf 3547567) (lf 6789194530728616263694) (lf 1105927)) (node (lf 1044936280432230564) (lf 1008901984982138926) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 680003) (lf 139648580960286) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 9127813128) (lf 1843297) (lf 1843297))) (node (node (lf 5301723143) (lf 3506491) (lf 7305739405685070168100) (lf 5301723143)) (node (lf 131403519221931) (lf 13087801408) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044949476249747592) (lf 9297969756748374245422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927751) (lf 1130512368188047382) (lf 7449927751) (lf 7449927751))) (node (node (lf 5838921751) (lf 3506539) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508531) (lf 1144031964036055126) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510223433) (lf 139650057355316) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324271) (lf 1130531062167699512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 15033958558) (lf 783715955963707422) (lf 15033958558) (lf 15033958558)) (node (lf 1400987) (lf 9371864809538799108124) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 9372081006510169096264) (lf 761931) (lf 761931)) (node (lf 16577781975) (lf 7231790284410349322248) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 91269397528596) (lf 13355835527)) (node (lf 15771984011) (lf 98966985883700) (lf 15771984011) (lf 15771984011)) (node (lf 125907571875973) (lf 98967589650476) (lf 125907571875973) (lf 125907571875973)) (node (lf 843843) (lf 9395462156) (lf 843843) (lf 843843))) (node (node (lf 5435940877) (lf 3227975) (lf 114360350015526) (lf 5435940877)) (node (lf 1450033) (lf 954875284275494988) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 109962840309806) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841))) (node (node (lf 3825393685) (lf 3228023) (lf 3825393685) (lf 3825393685)) (node (lf 135801968418967) (lf 17046683715) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 117659958689846) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 954849988058832926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 139648446742556) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1135023662652096590) (lf 2056415) (lf 2056415)) (node (lf 135256306679992) (lf 107761266884616) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 82472767504396) (lf 1204359)) (node (lf 11745419399) (lf 864785690951942188) (lf 11745419399) (lf 11745419399)) (node (lf 8523341871) (lf 819741998834958366) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 138553498501216) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 6493992586751244533782) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 918834384642531382) (lf 130303739125901) (lf 130303739125901)) (node (lf 963880284776317062) (lf 9371846803936382615596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 891797947900542990) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 108863999754296) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 1335374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 9371954891426951331886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 10478164998020038606868) (lf 3539327) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 6715398554930970476572) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 8265096213702441074752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549845) (lf 1130533262801600592) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 127552744914956) (lf 4630683653)) (node (lf 15637880999) (lf 1144008871808360492) (lf 15637880999) (lf 15637880999)) (node (lf 1441187619047702576) (lf 10603839518) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523604055) (lf 1130493675550572552) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3522863) (lf 108861718052886) (lf 112711552966797)) (node (lf 61026184060967) (lf 105564055650368) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614661) (lf 117659287601196) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 1130494775867523092) (lf 15906676933) (lf 15906676933))) (node (node (lf 810733704834072708) (lf 3539297) (lf 127556637229126) (lf 810733704834072708)) (node (lf 103916265447573) (lf 1135023662652096579) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364581849158054887438) (lf 918833285265195060) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590605) (lf 1130531061630828592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14966579351) (lf 1008892084880957468) (lf 14966579351) (lf 14966579351)) (node (lf 1564861) (lf 7527136358968959959068) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 954873077803106376) (lf 135804116164759) (lf 135804116164759)) (node (lf 65427854778423) (lf 1130537662861443182) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1543626759) (lf 3457291) (lf 101164599672846) (lf 1543626759)) (node (lf 1044936280432214152) (lf 13087653934) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 1130534357481406472) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43433863667727) (lf 3408193) (lf 107763145932836) (lf 43433863667727)) (node (lf 131403519221903) (lf 1144019866924638272) (lf 131403519221903) (lf 131403519221903)) (node (lf 7181279307) (lf 819750794927980590) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 1130533258909286422) (lf 6912794663) (lf 6912794663))) (node (node (lf 118209782145171) (lf 3211631) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 15033172035) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027423944) (lf 8265042165009354391606) (lf 14027423944) (lf 14027423944)) (node (lf 13503584176538450182190) (lf 1130538758749208632) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 352291) (lf 819744752982736926) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 1134992876326469660) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1144026463994495052) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 7674521149379438624776) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1122313) (lf 3490073) (lf 8707655917696434176020) (lf 1122313)) (node (lf 26941055131661) (lf 963869287243235380) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 7822239236948668891180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1130533258238197772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288440841) (lf 3244363) (lf 7674728336952530599984) (lf 3288440841)) (node (lf 4362477613) (lf 1008918473160097859) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 112161863598126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 1130537657895387172) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 153933104447496) (lf 3449251) (lf 153933104447496) (lf 153933104447496)) (node (lf 7010591510958326464662) (lf 1144052856904466556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1130517868967493702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12148056197) (lf 10603487262) (lf 12148056197) (lf 12148056197)) (node (lf 12685058221) (lf 7379472335485979164702) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 1144031961552699470) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 8560226073697495678984) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335435) (lf 17114783983) (lf 90169349013516) (lf 1335435)) (node (lf 15503515783) (lf 954857684640227372) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 7527136360068471586846) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 137997836312584) (lf 16980353237) (lf 16980353237))) (node (node (lf 5167489029) (lf 3211559) (lf 8560027923010472411158) (lf 5167489029)) (node (lf 103915460010125) (lf 1008906383028650038) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 9298077842039919706156) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1130517865209397262) (lf 7047258149) (lf 7047258149))) (node (node (lf 5704491029) (lf 3359067) (lf 9076734934150581715000) (lf 5704491029)) (node (lf 64325255864357) (lf 138546787237955) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 7527091336166825705524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 828759098861748272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14832345237) (lf 810733699330375708) (lf 14832345237) (lf 14832345237)) (node (lf 1515701) (lf 8264925057125391384604) (lf 1515701) (lf 1515701)) (node (lf 1098999269653250196) (lf 8265105220901695832128) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443416757) (lf 1130538760359821392) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 81373390077966) (lf 11074084997)) (node (lf 15637815461) (lf 864786796906020910) (lf 15637815461) (lf 15637815461)) (node (lf 1581247) (lf 9298113863140357341214) (lf 1581247) (lf 1581247)) (node (lf 8523603999) (lf 1130500272620437512) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828892453707914) (lf 3359031) (lf 7305658340891777351716) (lf 918828892453707914)) (node (lf 61026049777679) (lf 963875884313002048) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 9371954890327439704108) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 882790749048438804) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087519248516) (lf 3260771) (lf 127557308317776) (lf 954862087519248516)) (node (lf 134702322458773) (lf 1144030862041055299) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 12080234548) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 1130537658700693552) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12953313437) (lf 10469531676) (lf 12953313437) (lf 12953313437)) (node (lf 2056381) (lf 7527172387765978988572) (lf 2056381) (lf 2056381)) (node (lf 1108007568553951430) (lf 1144024264971239496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798700558169410289718) (lf 6789032397843495747592) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3244303) (lf 9002947934765865107470) (lf 4764917767)) (node (lf 3154468875) (lf 1144021519413788718) (lf 3154468875) (lf 3154468875)) (node (lf 46734412128261) (lf 8264925065921484406828) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321425) (lf 1130485979237498892) (lf 15101321425) (lf 15101321425))) (node (node (lf 783713206178758790) (lf 3522881) (lf 114360215797796) (lf 783713206178758790)) (node (lf 105015105872015) (lf 13422362691) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 9371765740242601426990) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 792723697592205339) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782145159) (lf 3482023) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633159703) (lf 1135030264486920288) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 112162400469046) (lf 1728595) (lf 1728595)) (node (lf 139654017663206) (lf 1130517868833275972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1400995) (lf 864777994370547742) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 9298113862040845713436) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 9371900864724097204300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023669) (lf 91268592222216) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13490004103) (lf 3473693) (lf 8781478922788425629716) (lf 13490004103)) (node (lf 59926403964941) (lf 12080930868) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 9297978762848117375020) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1130484879860072462) (lf 1876163) (lf 1876163))) (node (node (lf 1225023080049508360) (lf 3457357) (lf 8560226095687728234544) (lf 1225023080049508360)) (node (lf 12953460909) (lf 13690830915) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 963865983540903982) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908967) (lf 1130504672680280102) (lf 1908967) (lf 1908967))) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 7822131141761518780444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 7527172407557188288576) (lf 64327135043605) (lf 64327135043605)) (node (lf 64329148440629) (lf 1130531063107223622) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 125906229502117) (lf 1134996726899245086) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 6641611579735509680158) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 17046683726) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p36785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b3e01d92a4a49f074c92752c583aa4b12966c1d506a60844965d2730df1217e4b8885ea593003c0058160a58f002c0b152c58d960174108449588a612521a5c06f093104d60fb8135068f0d2c1dc8346a58719242e14d2f8cee1ee449d897b12d9319e0b48d2f07d2319a0b4c3df07b20f6c638416582d2005c0b24749821604da3a2c7490cf61d12960c5510c2e148295fc7f30c1e02949218729051e4af64c288ad92be22b295dc6c90ded4ae612d82c6a56f1afc101436b86ea0dac12752b58b1617f2959c08d01710896212842904494ac62118376a55f042c0b15169858e1fd48b452ad8d6e469a0f5c1d300620a1c0f552ab821604f2954c13306894a9e04680dea54b023405e52a383ba4a863748224a477107491d529f81c6099c04682aca53b19242df529b86c64a664c888c392ee230a94bc7fb07a94a5615382af04ce02ea949c08d01754a460c7818901754a3e2b5877692c725ec4b1528d811a0382945c1df04ce009a944c35304214a1e00c8694a50b1b5c244c44b09114a0e225806109154a0644b896792b6259a93fc30b07a949f60258138a4f707743728694a4f3076c34a52778dea49d610792738eca2512911c017244549c625984a71c8949be13282e29d8f15246dd431d9eaa0c74763526d8b02260c488c977122149ae020847aa4d31a543fe87710bf907be0e980310d3e07ba933c5491be949961da88d5131a23224bfc4090865211e4bf884724c724b432a526187be2012230c44908c1497e4bc88eaa4bb074c0f548058fe6201292dc065010549661278257042e020a92bc2e30ec51db63fe876ca4ab112434e84ad08c1217642e8894a4a709941ea525185260f523b6c76d0bf9493e18e869f006a07b2926c10b0271492e21480e68187135430184f4817f02fc00680c2a47f48fc32a52498c3a119428c5247830610440a481aea48b060c20a80d70361485620492148f271e843c98694a4870fa43948808a483195c91fc437247b24cc49a88dca477099417d82e8a473180432852378ff2187c3cb8812907716bc09fc849111104ee09d800f027d20e6004883b107148d638d84e4893b01cc24e52338cae2074918c98b125548be497887592ee21d224ec4530b7a1b9c24e522d88562092915c6b108e948a636286f8a44f1a7c0f5458f8ec61c5415645898b12163c2fe522582c6488e00e80e0a443073c30d81c6a43f0c4c1ea521d8c3a147290dc79f0fdd48661858378a42706cc90980dea42f012c09e521587be10da909c01d02c548464bc8944a41f042c0b348258ff62092463c95b118d483622881db009a009a905c5690bf925a690486f692ab25e44aa4841908225a2755cead1d5617f2904c893128d481e25b91f2a40b1afc0268478a40724a44735201836605848ffc01d01bd224e4bd8892a3fb06cc07251fb897a47e636e91f2a3ef04341ea499380920cfc09e489b8366264a422c8451135025e0c780969237025407048859236221224bc453092d47d68e584cca3e7114c24c51df88a6477a8f8d1a91d1547be19986bd0ede1e9a8f6c1f3004d474e8e98884a3d71d2c17451e98a6a479e425888a90a3214444251e58d721d0a401c7f31005264e070801d02c124264c98908a3c71c543af51e18ff6089437286e91049477e3758498a3bb077411251db822205828ecc10b02c1475e13282f905d147560c881d0920b24148e9c98d12554746098812b004d473e30e8596a39b1b9c8e5c4530939472622986eb0939471e0ee86eb0449471630b85510a31470e0e08c2c90bb25c442e51c1931a24124a9c97112a546fe70b873d197522f630b8518909f213c45e48e592f623928dec92b122b263448a51bb90f624b2425c84b121122ae4c088aa90a321444958656a373458c496491b931a25f248cc935123521264248918a36f239c4948898a36b188c28f51b387e2463a8d8c70709a146be45d897710f946b637b91ab91ca25ec4a351a98316063c07051a78e2a1d028d2c8bb12ee260a8d1c26505c94686132873b03ea0a9a8cfc6850d161d7a8cec6790cf61d7a8cdc881130d466604c8721231d465e09a84730b3d46561c0919387920bb28c8c1df03c20f528c7c2650555238e44e897911c5463617b8c92a31713842fe51898ff20ffc39e8812a2db1fcc8b6516f880e45ba8c3d1710869461642588650201460e46b887b930221ea8c0d1710865219e46e8101109b2134433517f83e20fdc1524c9587be0f6c64a48b9930222e28bec45508ae17f227fc4ff0bf945ee2b085aea2f304643bc8598a2ef0c2c8bac26507ee0f528b9c1810c26065a8b8d16311ad45be1828362a2db184c40347678d7611ea3b2c9791139039e3b286830ecd0396072801501cd45ae4cb843311bf213c46f48b7909e22da49cc7f50c76207241bc837127219da8b4d1691039264e4af8992a2d3264c459c95f116522c64c688b0a2cf042c01351658ad216628b1c98112fd458646a915f931a22128aec995111b24d4446498b931a262a8adc0990555456613282f922af0fdc1535155886e454e4c5898d11a9454620483dd03020bc421b80a111ba0664440c84d1101218e0c080a10332040443d898110c510ee3178656887310ec1d18438a29f060430383dd032d45360c18633081606ba32dc4df0a2d196632d85cb0cb1452e1c484070871) (ReplayFast.packedGroup 6 0x411c36492cd244d4b8696e90df00ca496c020803b001e059c1a690d5203a14a4914901981ea03bc80d823120314076077901ca5bb019424b52cda356490a86cd2732485435624b90d921ba12b486a52bf8d921222942c059267149de365820ea4871a7437a497180b225c2914d28525ba4ada913c4ed24a9436625384a121b1484e9b2904b218a430436b82b511e723cc94252018d6e11e28f0d3670dae0ad447951a1a1b6129c87048f391e622941075197a1b6128486b516f8dd6126a4c6c6dd0935204635a881093031b2c966486387ce218a4bbc04326a925ce365927692e31b2c914495f8d964d024adc6cf25c1253e1f492be928701ac900494180d6484a44dc06b113524fe0ee91e0927b11449b1493580e24d2a499c353261d24a603092fe86ff112c1bf492780c24c52492c1d3244d248e3f992428187150406149218c3a465a0cbc181032d06ae0c181aa8363060c0d8480b8fe6202a0f4c1d303d107b60e981ec833306040cc41938302064a0cac1810329247e1c2916e835f060c0d741ad830606b2109c1d50425082e0ea820a8917112c245420f83aa083a106c1d5041920663fa881890371fd440d48178fea205a470c2f92341201e3f98806890f112c24348098fe6202240ec7f5103921664708858911f2384447488391c2220a434c8e110d1215e49a8856920324d449948d3926a240243bc93510ed098e46982629087234c421486d925221b241fc929107d23c649488f0907b257c41e48ff92be23fa47ac95f11e921964af8864917725dc45d48a79302229a42dc98110b5214e4c0885290ab260442a48fd930223f2465c98d119504264c681088117263404548bf931a22fa2b3c95b0acd0fb64ad83ec921b256c4b944dd92e21372389c94f0e2519de4a1867691f3250433b48f7927e19da468c93d0ced177e49385de919f248c2ef48cd924a177a465c91f0bbd229e49085de8acf24342b344dd91ee1372436c8f909b90fb646883ec876b233c1da486b919a0ed242dc8cb0769098e4538262821321ac084485390da0422045c8530115216642d808a90af2164045483d90ae022a004c83d001120fe41f80089087210c00453678dae01842948488a6331b8c24a52e580b64c6295bc06125c90d2e229834a844b0774112528f83b64ada352c7fd251d07ae35281eaa50b0184942523588aa48d2922c63d248948ae228922a822f063408b47778ffa1dda138c1df04e1139622a84e4834f06240d3420383b6080a23bc45108ed11f6228847c8e3f1ffc38f449b88a6126a18bc1e1062d15d622b8574837b062c0de48138ff2204a8b6c3eb22d911e6228847888eb114423a49578dce255a8e3c075238d48162289204a313188c8c4536580b6018482153638a1611e29b0c3c907860de29afc15d042a03929aec5690b7d0abe3cb883484231b2c0ea933f04210aa615483bb055d4d6e25d91f2a6b31b9c8f9535780d247ca9aac19b026e007405c535380d24d4637191f2a69f1b1c99f92c4a69b1c5439f52118352073a1b9c373036a058244ec6c9113a484495d52fd8d6e4bf28bbc42322ed4d2e085934aa5db06cc06f48a591a62292475c429039d22760ea844b113a23ac10892ed09154d2e1ba8166a69300f492d527589c21472914c1d524520adc93a534780c6020a9a2c00d01c549de0ea82b724ed4d0e323922ca6834a2499fd2730ded4cf6496890f9302243a95ad183086116462c892b488c71124231533b83aa0842984c1d50d964c22970c1d526320afc97052a180e207741ba92a08bd707542f553398d964b8a99bc06f23954cd634e86c50de94cce34d92baa6631c5440f875ea65f1c5c2fe532d80ea47222dcd1ab257516ce2dc85b292f7229433b88d31285255e22980730b7a126a49dc7590cee255c4bd893aa65718742cc530f80a61b5498752338c6248ca994c191264f10bc0e3495192f62542992c6a70afe1e2a4acc97112b14c8e0d98162a643010404148c9931a23241da531f8e0a1a5298ec3f706914b8e0ea92e2a63702dc09c53198d9e14c424453178d161d8a98ac35125c94c4e01e8082a6231c1c041449988a61b742608498a61f4a243b589798f7e25e4452459f8fa60df22cdc59b0bc6167a477c7d30b8911ee228847a90bf217c477530d8be617b42df530b8076020a984c35104214bf6228804725f90cde19b832f07a94a260ea9288a60f1c2c39753058336071a981c1b301c14c063438689004d4bfe225835f06fe4b9496ed2dd11e14bf628a84788a27144c28185fc8b6716cc2fe52fb8562038a97cc19b008602ea97bc1bb01c149463e1869492f3234c4ba48e792f624ec33b48118e7e1d0c408925090832104473496b92f225aa97ac447039d4bce0ea805325131b5494452f1889200bc23152ef8db21d8a976c5a125d70d340b352e98b7617f23e0c87b110d1ef613683d48cdb1f0433687bca5cf075436a835f04214b960ea86d70421215642a808aa5c70ad410752e191e24b7410752df8336010c926494d929a229296ec92911454b6e14e851501794b6634c86f6a5af1b843ee868b0ed14b5637b926ba4be25122f5c2b7041d171e22984bb24d517162e285eb0b8d477e03a91dea5a715a42e1476788a21d9a968c04303364a4a962c35f25892536469894d0de50dfe36985a909150df61be83c106fd)) (q (ReplayFast.packedGroup 6 0x47aa45ac88d11694ffe45882c6a7fb1af435c8812a7f71ca4307880a9247183c49153f98f0a46929fbc4d509ed4fd64888584a7e705042d753f184424ac29f7c83f11f14fb6206881aa7d71c5435a873ea7d30f943c28806923324642d753e788fe16fa9f2c1f106814f8e1858344a7c3212c29c53dfa2e2201a9eec6b708f54f6e8c08806a7b31ea40a0837ca7af086c1bb53d5a2e2202294cc3632532206a8d2c3e5234a201a9e9c8c311114f4635d8478a79f262c40e53cd8ada045a9e5c88312254f261f586130e4220229e3c1f106854f162b485c0a7871de41a253c189aa14e29dfc06d004d4ef64c393bb920219429dcc07323b1479e8f38538a76f106440d93b5a2ba06c29d9c72105554ec63aa881ca75f04740cb51a5a34a0ca29d6c81d121214e29d5c3c9054d4ea620e82e8a74f1ed440d53a5860a23229d0d3a109e94e8e10282e4916f22dc4855397a72e05d29d0c8ff10fd246648c8994a73f1b9c9ab539d91a6261a9cdc4e50bf94e664c288ff09ed4e5e43d8872a72b0a94134873ea727012c900539182821ea41bd538f842a0b8a9c6c073092d4e2e432888aa6731aac99c516780d6459a9c4c6d7041d4e0e0868316a3ff4e0c101514f80da453a0b5c1b300d647fc0b5532380d64c8a435c6cb00a649dc99d8305081e0b1c459886aa70f01bc9a850d58afe43529c2c8c911520a3a9c1c0b702754c5e3429316a6f31afc9bc538187aa1dbe3b78316a6ff245c2d5537d8d7e013423e5235812248d29bdc71d04e14de6026847a89f713ec2fe5377857e49da49ec4b712794dd634e9374a5ab1b1429392d4a59b012c966493d808e24f29bac46308c218242b084f711fe23329a7c6b1269d17ae36885eaa6e7066c959536d863e4db29b8c07323f14dbe3558460a6db1aa40f6536b89be1c7a9b4c30b06f54d9e0359196a6cb066c05c52ed80d64bb29b1c1b300d64a329aac06f23f14d3e25c8478a6974d1404153418942413296ad2d5091146b68d68460a67300c4140925ca62b01741a8933aa613244446752fb8072128c0f6920925754bae185842306f54ba62f085c2a5c3251492f91cd0b42122a96dc5b525d14b3e01f8082a59700fc154522992d2249224cc0690931489e00e813ca3c300e434f86f5128e2394449846124ba139c13992cea00b1a7c37b48c18d964012290c8c106c5146e28d85e50a4147363b29197256e007497551978dae01843b292fb041d453e17086e523b9412e212837a90bf1f742b98773022d1be63648947128a239492f92550a86122202bd04b00ae08e437c448790be121a047c2970e32023a863c655203b229c49646f9a29e407402d90df0a521be424f80f5232e431a8e4c1d121a3066c1a346a586261a9280ed14f21be434480e51a184da1a528a7c23100ad43863cf879d08f943662c9847ca1a71a0c39f50d180ae019c8e450cf8e3a023e0478270a19b1e7c2ca50c18c9e073a85ec5950279427e2759254a13b109c1ea4d658c9e0722619cc330292359284dc87b229d425603292aea08b1b8c8e5495f80ba4c2202bc6f90e0e437c02b895f208941b630a8596a09b01648f05045a09a03d4863495f80ae1be44af90dea00b4364942495f893e412c4af80f52179257e84d90c480af015c87048a3833604ea02bd04b12be1be486f90c11146015c12390cd0d3a1b2c03f849f0dee4d3c4a290d324be4d9c8e690ce80af015c24f8351200a435a451c247093e12ec86880572612228c478936721b5257e82586f9093e437c822909f212a257c84e936724be251483650dd8d3a4aea836c49f0cd1257e123807f093e12ec8e6895ea08b1be48369045098d42fe364848924be25149215045a0da411437c90e1093e437c86e90bf0a52016c8cb50dd80fe020424f90df2342436c29493672452497c1a6894502ce007496d92d921c541b682286f900fe020424f84bb21be438486080590d96435c34e9005069a059c37b801d0216251c86e906d11ca00dc92a52138c2e145a86ec4e709d602f414e90e2a08b437c077901ea00b1a7410846f9a1be1be486e80670462411498580fb2009437686f86f904624b82861c12d022d428634d86f68df700cc91346f9a0961be437d90df2142430a86ac6a708c5430e86185292425430e86a90daa143092c37cc6f9209540660a7848a8df3465437d90df0df2406429490dd217e430c84dc6cb25964a1280cc0f52426430a37cd1950df6406486f82472136015c850852921ba42fc86793090eca1be2850c6fb1b75426e86f909d213e42549b386c924be2514077901325764b6434e90a125fa426a987c04125ff1ac423c51a18d961b5c86e46fba096437c37d91a104964b8607a90c48df71bec96ec04124d701a404151978d9212249358668a14b0c3408b50998b2e17cc28c495fa13e426484d90a5212a1a7402c895e8df7465c034898d21ae12b487046f9928a19a637d86690df11bc64a286f0a59b164c3b3519580d2125a86ac0691319412632581bca08f138404b50438846465280cc06524b6411c4c6803b21be092c80c90430a52401407d9044a087412480ec0f521854066823823924b601940078167069a43544c6803b21be407491490192085407680e9048a1ab0194823898d24b601048cb90dea08f496c01d80410052019486f90d525ba4b848269049200a) (q (ReplayFast.packedGroup 6 0x9a028c0510a5f391c79a818b0a5e002c078928d1d4914be7d280fd1d163e4a060c5152521014606080511c8e1bd444c852f1c56114ca5280471ec514be72380510dea114c47694a5008e010c022852e91db391c02880c10dea22647d2818d031e24f490688ed21be3e647968f090d3e25ca49ed1a91e4a03c474948ed8d6e24f244ccfa52972002c94846f5818201447238fa50dea002c0378e8b11d91bd644c80510dea38ae7d283cf078a515c7a046f591321a740608e4700ee1bd47968e23008a0942711ce8b1f491bd68d480f11d0e1bd44b9c05312e5226602884531c8e5294022889900ea01dc1e78189078a062c8d482e9238e095c1ca81c6913301d4a2e889891db3cb4474c0f11d39226675080f11e611be675c80f11cf91bd62fd85f10bd217dca45452f83163ba475f869f1eda1b1437a89471126493c0b68eca8a17062c94640c18182002c07e80f323e105fe36586f481830304723817f1f4a06240c780fd01721be48db889882ff4a4472340c19c8e3e9407e80c080a3391c285817f00a200a401780fd29763e92028cfa50312063c02880fd01763a2c05c88ed04e60a8c474852f21bd23b627394b3297103a615180b880a33e94005804301d2388c273805111ca52cc07e94b881d30114021800b04e60144449892501e251e2028c051031a062c47680f101d21b2424585a12352058c73e816d1d0103a68d48e9680a3063c0c5805500a601440744e23831202fa0bfc17f1e512266273850f0a2a3cb492a8f248df33e9413982a3124a3b82060c189031e03020bfc0551f4a06240c780c11f4a06240c7817f01763a2c05c84e70a2a3cb413982a31e4a495477088e90a5f2114492417f8d9238ac04c817f0312011c02294691e4a3b8429780bf04e62494448889924be480c244848b08c2135431a854326e914be0238f250d923e942878f2d0df2490a285ce4700ee3e942858f291e76015471180290a5d388e79d8189031e02ec74585152936132c6dd452f8d9238ac04c8fa502fe0624023804528d23c9477092d51e5a143c05f8273124a224444c925f24061224245852f0a5a4dd2285cfa50bf617c42f485f701e203f42858e231d563e64a5b8e8a9c471b247d281891c4652e494880bf0052011c02282731dd21a7c9144e238d92015404c817f031600bc99a869d128e2514472925f08c2122424584e70a5e14b4948937500164a34711450b9f4a06247c18f750a1e3a2c28580bf005201147ac82731dda4cd49048924a9774a44a5cc50f0a2a3d72060c029005e00b47928ee10a2a0a8c06054b7801646a280cc76524be406495b54b5879617dc4068776a9671a7423054b18fb21722a4bc4b71e3d3d0638a86e30ec53c7e28492049df71fb478f484190824c92745c50f252133fe2f881410bee17241e283cf05c63cb47458f291df63cec7a09497057e16a467f54af807a04e2a56c145107152ae01c94a9a6de23a4422925c8a17011c2859290a94f129424454a5831a063c0ee8075004d528e01d80baa94318fc0d8549f9e5a3e642f58f08a93b184c1f58808a9373cb42938f28a933458421a54978a5614a47c154958c262022a49c88313122022a36c7cb0b7d391e73894931e6206240c580fb01ee51b472354939e6239740318e7101da3a82a46c1f301054ce601c86ab291a4ce272ece5d0312062ca3654919ec63e842518f7aa8cb1adc02084c328c9523e22281c6a1bb128c86e548da36e1182977c4bb270d39ae38a92ee9cbb39ac79891a9291a03d472e548da91a39aaa2dc3cf078a516a735ce6b1e6203b48d48e9ca91b03ec798548ba3523aaaa44c78d0eed521e7b184af1f19072e0c4818b039552161528744a8b70b94a2d54838312062c0e4548187260d12a3fcf7b094a3d8aa3ec4b11ec551ee44989470de551e68d48e84a8ef1b84998547580961d22a39c055091551c638a927aa8df076c0ee824ea8db199c0e4546b88a2114c26654698d3a1a7c792804d1dc1519e36386f6a8cb142423c5301831a063c98054638f861fa43bb54618d061d1a782c4f109621182074ce9701d23c12a2fc0770fda0932a2ec18f031603a617080e89e8b0c8c6354ecb9d963d141b492c8a84318cca10545b831e062c0745257879e0f1492b5459881610d2a2bd1a905c551563f48812a8a7052c0d65451814e0662a27c6b70d6a1652a26c605230e2022a25c6490fa605742e15449880e0d8421a944791862362a22c7ff0e3617f2a21c1df03ba0b8aa20c607275d50fe0aa815b004d50f62b48596a87709ac174543988a2115428b54378c064fda8b4c25b01aa45a26d1c62d0c62368a8b4c2f3082e1d548b454358c0e44d2a19c607226a46ec32a54318a9218bca17c607226a50b68dd8656a857034c2a481b12853474c32c54278cb20404434c869126d509605981a6a84717cc2f685c2a84306c4148d1d30ca90a3614883a7051944d61f380a1033144a62ad851a9fef44a47fb84a52269507e10d837ca83b15842c242eba46a17f2173c2eb07860b9aa0dc5611195506610a837ca82f1ea41bc54158c1213daa09c21528234d84172540f9322206aa06d15310354e8e12c93a2a8170ba411782eca81322c4160540784b60bcc4a754058ae2045a9fad3f51305500e20c863f103922de16388b70a714f0e08c93c2a8031dcc9c151eb818a) (ReplayFast.packedGroup 6 0x460c21c54c785ee253aa62c40719b1530e18783d4a98303440d84d01a6620d2261ac3d5232209a434a4c05986a34040698c04986b034406a8c34a97f526492354bba53e52ec03784cea97b458421854bb80c64a7aa5cc04708f952de00e8166a96b1dc434a54ab8a1e1562a54c0631d09529e26884c700d2472aa52cde317ce4efc702549f9bc602dc5f3549b88ca145aa48c0d30c7a06c2a45c2f719754f1e30e93c6a90f07f415452d587ee0bbc17a8d1303e24b52a40c64b085a2092a3ec133034d51e63ae8694865b0cb4156546985ea4852a33c0a527ef150c9fb52fb8e524beaa31c0a50201517e134936aa8bb101c8c3545b91be10d2a2bd16d02321de42cd545387fa02dc15554518eb64daaa26c3fd016e463a4a7c3df1246253c4c483af286f237c21b542b884a0f529fdc2f9231d4fa62f98516a78f07449e1c3f7026602dc0d353bf82664dba9dbc1f904ad4ebe3d487eea757184c89a53a786164e3e10a8378a71309948ab53778e960b0a9bac4670d814dbe232859aa6831a54980822306f14cfe0fc8694a66b0c2c8f8533187920ab2987c77b11cd4c063e387d10d294bee052828ea5c70b1c45888d4a0970c2c82552d983e2095a96ac265054d47fe02191fea4671fd491948ed894e23b2948c6cb25b14a3e1ef944ca50f18bca155277894e4b52355c6ab25f5230625688c0a17f128c85f4f598f3e3d62784c6211e11495e316917aa4ab1a6ca33525180aa529a918c541286d45a631d9168a41f18e4a2952098c7e4eda901c3e3275d47c61fb93c6a36f014c9bb47f780b24b8a084c1850211159e22785668e271fdc3894853830a214a42bc18710ad022e0c3808a90b3061c42c483d830e20f242ac18710a9098e0eb826289bb113426e486d889a21b27c1c2f91f053dd61f38f749e8318fc7a04f2d88263cb274bc3eb1d2d46a601c936ea2df01849c450d58c164fa201bc03721a90dfe1f493fa80bf017c1bf45118d721442715c3351c5525ce35d8972a1b3114ca52504d898a4c3a824c07522dd3e96026928e9f331fe40c4840110261cdc39885fd0ade1a527c9c41922be262c31f8f41035e1ea40a085c29f0710ac3ae821923453dee0d392cd22513dd630894509edb481497e82a49ec704c40d34f59861604cca404f418832206a79dc3eb0c2621ec8b18197278645b279ac60b023e0fac0cb4f31842a4ac2796c637274d3ca61ed82f708613c9630691349d1f18447474f158c621952784c1330f3e1662780c30d1d493bee31686070ca939c67398e710bf920ee41d81ae8bb7262c40e88190bb60d644644eed8c72052c0d74ee98caa3b86918881a9da3108c9c74ecb89aa18242ef4ebfa47a195a75cc3c9077207c41534ea585ca0ba404693be9d3b0fdc74e4ea187ee0e7c0f88e9da7564f1a74bc61303313a4e025859127b93a3e05181989d171f249284e87868204a49454e85885a4122288c0450546080a1b3c5010a2217f21b2c367075a0d92740c70b0ead39f631e91e9035938ae086876e99ff014c93b4973809643624adc065241d1bd60c6818f0de923ce38a86e30ebd23b603092d49133002c8f945e984760d12285c64f10690f1623284d080af4cfc107405180a2015c72640e99ef63d8c2508f8c80af17a472e818b251a17a472e895b1f4a03a402b849f2522145444c818f031202e413984e71d16142c71183c48bd301fc02bce4712b63e940c485f10bee063c74580b901d24bf413988f32602013c034806700c601942e0805711da524436c86db0bd233fc76848ed831e062405c82732522139c7d280e91132388c47648f39f4a256c97e88f312e6020a711c6ab295525ce4ad92911f4a063c0c480b90e6a09cc0748e8b009e01a403380632922495c2f4889891e7256c7d2818f031202e413992fd1d1608e49ab8973009e23cc03185e91e6125ce9858e5c92b7002c01d8e5c91db3d647ae8f01209a3a4a474c06111d922667708f250072226237cc06112b517a62f48fa50312063c05c82a30df117a62fd85f10bd217dc78a8f6d1f323e0c9a08eaa8df30f1428580c111221d942f5949f01ea3a1a285cf5d01ea3a4a1e2d0df01ea3a12060c0390d564972028ce4700a2127c7d292fd290e3e9437c8e8a80a31be40288e231c8d01460288f31018203f47ba40c19c8e030428588e91e610306798806f11d10146028802b1ce23e9437c8051005a00bc1e280c11dd10f167d286f901d306240c780e880a31be47d28e471d1601447238f31078a23a40c588e380da4a321e2c3cf078a062c17280e511d101467238f311f4a0144356871512e61cfc3a0850f054638ac7d2850f0db21c543b182b111c60b84474c0fd11d1238e7d2850f09ce015407e8f0929724e24471936e9c5703f486f49739f4a391c37c8189031e02ec39e80b8927b006c94348f38032006c35687150db21a543af83cb0bee518a44ccfa50312063c05d80b909ce09cc1518ee10d5652a237cc00b1cba010c37c8eb900a205cc77d46f980a222644798237127a05cc0058e5d00861be249ec0f11d1d23ce005850b1cb92266479800b1cba00440098fa500a21ab444c800b28b603c474348f380163974102804528be014244cc7150db21a5444c852e91db1b5c4794899a66252d2297c73f016a1d02028cfa51c8e014424f92fd28fa14ba37ac1db008a)))) (q (q (ReplayFast.packedGroup 6 0x458c0e88fdd073e07c41fb8835039e192c216881f049e1fa475094cd090a538a7eec39f298a453c1ef843111b221d446b916311aa22fc18c803303a23f74aa9c07d1b8d3fae39a86949fbb07c47f58d73106a3f740e74feb8f8653327eec7fb03120fdc325842d103e0f540f8955304963f743f487e5068e3fac08c835f02e9554e18195530f861fbaaa9c7a90f960d8c0a78e0eaaa310a48ba554f81ba0b8aa71c2a5054e02dc39094e31011553605882a4aa9705048bd55498fa605741bd5547a2fe0f241a0547d8c4251f2aa2c63f248d1bc63d687b3106e1bc2aa1c0d52a83151c0814e07861653048bb87fd1c0d54fe203838908694a06940878aaa7b192c216881eaa770c340858340aa730f7c40355378fb22092a9ac22b05c52f4e5c7916917a554ce31d881a9c0f0c2c8bb84230ffe4d02454c0a1030222a414481e306820d1c181879f1192381c43c8f249153060445488af119222041818f25068a1e7c70354fba9f60a22998c3f726620d02a98c099014a069c3128de4aa5f1e740fc8346a93f527ca96c5431bf146160699184a9af535c74753f38f524fcaa95c1f7068154a60fb8346aa4f078c1a1493f88561d7417286e92901207e49f881f290154968af9490aa470f7474753b18c764ec2a90c40b2921547ea2d89969e030f041e48f00aa3b3d04a8dd15d035d4e467a09391035d54662f185f30a3d542e43d82f72a15545e0f094f2a3d7500c8f594a0aa2b0264a89c80923363a5aa88c14106f5543e3ff826907a953061fb81ff0f3a0d0a2edc63f29810b0e2ed82c2aa1b32ec9d58be6a9bb02dca6e550b91ae10da8c2d1851115317e62f93ab173d54262a384810a69541e04c921caa0b0c0c4645503882a06c2a80c18d061a45d2a7fc61307d653e40cb54e78e06539aa6ac0dd29a94e76491939d25a953f60979424a9f7078c1a054f9a33645b2a7bc8ad10fd53d60fe9292a9e31194a1e48418ed62102175c1a3016e0baaa04c409242a096ca0488d4a9df18a42fe54ed825204bc01354eb8bc2069aa6fd1610355535e8c18436a9371874a4d54cba2c210da954c3f92551519e8b081b0a6371c8440252d58c1e1ca4a3347c987ee0f2419882a4806700cca658d4b106a1f24a6f87cd0f521f2c3ef92d4927f4a8449f806d1d094b568a783df298a10dc46a88bf1c1e4b541808c1921e54b56a628d731832053c1b1830323e1453e17a8d128f9320d46a594cb00661f2240fd14f127e01c40de47c9903e1f22410c73f00864c6a3e4c3df1a260bd490a88d722c648b43e1c7790f3e201c3058e048be309641ea40338be220d46a594cb29be00cc0e7450d87920eec1e791a080671f343e487e50fbe20846f980330f8610ac3fd92d503f20d1c28694cd87920eec1a1450d8d0219fc0c59343239653343a286b7294e133427e850d010208c42fe82ed021e535606d8026a99b4d0c0fc86810cfe1b049ba846f0ab2133c11894cd05d94b5621592d50d0219fc0fc834704ae02044ad8e85299b036ca6b81d0a5ab0374a6681bc8f871f343e187c90fbe00cc96a54cd85d20b9c1e483bb126a0d12a52c4cf0a1213329a1c0dd042e0bb296ad48b07be32ec0e687091ae6253c13684df080e1c7c21b872111ae524c8b194a50c16202293cc30f0eed17c641a8d4b29961d6c019881f0be253ac3a045f1906a352ca6585f124f2119c381879d03f21b02420c841006d49e641a8d4b29961d6c3ae87090f22207c916c7070fdd47260bc8f8390ee2372784c38918f530661c48d728e132d545ac86948be300cc0e6d48b1bc6253c65d4033a4f200cc0e6873b0e6a3e0c38441cda9e20f7c0e6826528a21fec21594ef25aa1c2437e87c9245a17c48bb94cd086e235c8b187ef17b71de43cf880722da182c5ed470996b210ac3fd8709245a1f7c1fb842b0ff6539474583cb03b60d0a384c5f129d90736132945107ee10ac3fd818b290246445ac8e8a806749e460c80330cf21adc3568df30ab2529a019d27918321cfc38486830e2e3c240e68df30e421fec0c49177006618ac91687df0fca1214a6a4033a99a0f7c0194f099be61fec0c5864b29021f7c3f28559294e53542c88e7d83e20d1a242c3f7026618840d382a3068d00ce3f98b5716a637e46f18d731892383c26a80d30c1e150c0a88183036239f44438483090a23f48b188a727ee13cc40585650ac600cc04e86a727dd306613283f7183207fc156879d239137ce3e59342983349e40e887fb08564b5413283f707be06248bb919116b23c2491694810c56191ca66843711aa457c62481b1035e306406981511be53c263f287c90f963a2c38f85f31e1253562ac94a729aa11f2a79c30d004d53c60ff87030f3a4dd2a77c26507ee062431280b722ea0ab419881a6a9db2d64a7252798eb61d7421587fb103e49e2a75c6b50d5a1fbaa74c2f9054949e61fb8b5929d21fa438194e50bee0f2c3bb9279068553a60e594e529cf1e743f754e587ee45d48c8830f0d29538e307860b1bb1538630e846527d21652a49c3e90c26524c9d554dfa902073aa6ec625034d536e1358026a9b3085c06e82e6a9af04a401354d5a94e002c02091cb099d09c626f84e104e1534e21681cea9a309ac17654cf808e13428d0d19123420f5260ccd6701a63062a66c40b080e3062a62c4092989532e1cf8d4aa993) (ReplayFast.packedGroup 6 0x5602459c485106a32ec6898e171166106c70c88b304b6312c17988b5189122ce6b98c4b1c320fa43f9825b05e631240c180d10bb64824443888b10b622cc1ac82c0916b034445a53918c7e10648af898b272156261a086bd0689561e2128378ab0b105c06a87550c76150c26a88b6a9f70fe404c819b29f533662128cd8a8570c2ca1554638a86518a99fc13325520d1c187933eab0304cc8b25555849e095c03391dc84e309c41ea48d391a613da454c1d1106222a22f8c5f1173d53dea7b828e915322a45f3552783f20d0a161c41711620b0aa82c42f03a14fbe2068436915322a40e84c5f8412081c9f74b9f87ce0d0c1a281e30232317a454cd1307de2e7c24294c511520c2c1a1834503c60464a828cbd21a20f9cac05505a98a0fac8b9887f115a32ec050825b051122a62428d13298a0fbc5cf958304b654146ba840f11521fd4aaa48a981420f9c0c088a90232064c43c887f119222b418195270511541612d80a107ce1214a6281810fe64eac43c887f115a0a240f18d730686103ca825583890a32eaac0c25b18bf317c0c9557b8c9206f297dc7cd06f52e7e5cf81d0a57b45c421b4ca5a2e245b25cfc799173d2fae30e851697a721d40bb4b9f905a2e7c6528beb090a2f4a1bfc3e906fe4af497d55158c9205740de4ca5973e32943bc8d151c3645a46fd4ca5890a32f465f8417090a1de48b6897d13164ec465254f991022652a62c2f3197522d6a8985db040a22d268ad4f92755317ea7b8288973f1de42428b9e9017220c4054b9f9a2a2e7ca7c8c5e9897105420b8c4a916b22d416050d1997a02845f44485873e0fdc242826503e20be4152957b2b024342242c39f090a5604a8a91f10616209c6d294c5229e306421c88d51316344c70c93b11bf156063cc8484aaff192c8be46db8db21b6aabec0d5020155eea8a81d0aaeb460c21a483b8c7220eaab3c26505f20a9aaabc60d2aad4eb631d93acaac318341ee9557823e065aaa7c06300ce0b8aaa3c11f283907f61fb81fd2a995476343868d0ebd546e1fb81fd2aad54564188484aa2718fc20c830b06f2401ca88c7a902825472a69c0a30329527e1f58e8e9ef71d2ca014485890a3dec21094d2a52b0fac8b94f7b9ef620d293cc56f0f8a1e4493c4f7b887e12125edc7e729011b7e20c863f2a36500a242c4851b4a11145ed81dd0dbe0bec13283f71ef607c48bf8217054e0724a8880b70cfe1a3439f4f7b8dbe2f6c0df8e1705f654544dc81dd105a3dea7f8c4a31fe12f6e22286df17b60bec416949f252a3862a54c4192a9d4a566b992951891527e18583792aea401a94ac4112a9d2f6e22286df04ca0bec17181b317b6401e185837697b71b7c70b82fb037e468c3a5882d1ae638642098be71bf22f6c31d93ce8dbf0e7c36f4feb80ca52a2743c45b224d301604c956694a30fac309951293eb53e474b480b9312202a36fc4851b4a558470b83f71fd607c4a8a90070dbe0c2c10d91f106821de40e481892aca066c099819f025245fc15483d125161c843ef8a5113ea45f4596837b01a218ac3058141035a221440146df83e23a1c12b957d03e23a1c12b86df23ba01b40e483c922fe02dc0cd8c05293e156482a903d02e63f2a743c1f103ba0fdc033954723ba1a1c0e4951122fe0f2474350079c2e5584a8a81bf17cd3f8e39f92949f8f3f1c80380f920a13ef67e38fbd01de3f8a7f5d56103e2093cabd8feb039154560f883f707d654548f883410ef204648b6919b22e5545630983eb07923ae48bf87212a2955eeabd957d8fd247c2abdc1f1079245fc0cd95798fd20d1aabbc06502c13faeab081f1049a093c0df954703e21c1c37f87050fd2020c8f88ea1299a005400d8019061e45fc7f580baaaeb0c2c1fb94c10fa21f4c3e387df068a4abc0e4893d0312543a5edc61307d60fdc43c897d22e63a5c5ed8809023202641a2872107920aaa36dc6db1049551e0f883f7007a00ecaa353c38c424f0aab9c3d50bf2025aab8c98f1e5955be44689951e81054631c84191e5a0544a8d556d8eaa37e29cbc3eb272e45caab5c33107a955a64c388811e69559e4408e96aacb0fdc0fe812f0681558e18587cd06f1558617f84851b4954460589510aabf01f46c0555daa76556e0328166aab3230c1b2555780760a92aaac82d1c35553e13282e3234603143a58d17294107fe0ff8e9caa230fdc0cd80ab29e60d02a71d0291fca03ac82953d7893e1bda7bdc26522fe07c49eb82570fd247c41a3830f061a010c7bd8ea4a7af09948bf803b27ae1c1c11c954f01054f5e132917f03e20fdc153818b049e08648f18ea51e025404a60950f0ffa1a5292cc257049e3f7603392a29ef707c438286ff0fd21a5438a8e9c9bb34c4c1a34d67807a0d1a68bd15d280533660ac93d6890b10bc70b8cd9073e0c64019848504ca07440c483f703e20be4153917f016e02c492c86ad0e7e1ffc346868f0e2a3c048ba842b1c3133b622c8582890b121466cc8151069260e390851c890b07441fb8319006607c4242830b072247c41a081190266453c1ef8cd91306262443a88df28d210dc68b8ced080a01f43e6951102ed33663bc8807100a17fc307860b0e42376405b8f7a890b0c64019914f07be5314242843711b621941c48cd91aae01f4aa18d66903f05047424485a98a453c1ef843111ae)) (q (ReplayFast.packedGroup 6 0x22aca458f1d1e463c840e783db16be2d6c5aa822307f2062445483d504b209ac42d94fb204a54c408c812f02525354013904f01d63f840ba806706ae43921bfcb5504ea088c454848506320dfc0f083c9079a0c3c18681cf173e3694a45881f144a192c49f803317d21d6c2ad894f2b021a541008feb29aa3ef40cd952e98f7151c6e34be98c9612141e488a905d234540e64a2584ea20d240fc48511522e7c6d283df07920c0c7848c7b144a0b8c1028835103e51225cfc30f079a0f240f088a9090a3694a458b9f106a192c49f8da90eb61e7465a869486ff2d5413a822307f20624454848506321ef40e78da529160dfc9548345068604bc094819f0336076c2f88d97106a192c019917d26f23faca6a91290aba3ef21bfc485291622a41fc81890ef22e7c6cb83d504b20dfc41a864b2b0236a43ae879d0f222fa26d4c7df2901365e60c8f22973f1de43cf8b9e9aa71ad43a04d17890a32f445480c50376379468ac30d079a078427394c52b025352100c12f04020d1a65ac94f2b01289618681e1144a53540979528995b354c6cb8da89913547c40e4be98f7a1a548d08ac3153e0bdc1c48f22973f32247848c7b195a101c1ef860b27be10d25aac27511d622a2471c1df03ba0b9213ac8a90446107413a81bf105a22a470c8c49042a544a13ac2751c2d1f0e9e9836086b7500c20c863f27690d3e17488e305c909de031928c84eb088c0df882d04ea1d2c6b98e191892345caa2427584460d6c13a95831152107441681bf04ee0f2417482e500da476c18181e107d21fcc1fc8b591ae63864624834f0832060caa2814912fa221c491885b1bc61894a628f01034e4054198827b212d09de111835b115210741fc882d037e062413b45f18d721d0213bc8a91ae638646249545111a26547968f411c1e1ea493c85f10f8509d6ac183e9115210741fc882d0fe606fc0c48b591ae62d5470c8c49069e10640c19545029225f44468923132a378c7968f4128061894a628e0f0f521d2c93c85f10f860c0c1e48f01076a0ba40d3827704ea226c19890128f871ef41a181f90e1117c637f87ee86b7088cac183e91152107441681bf0f8625f41a7cd731c320d6c62442238446074213cc74b102d088e13c88a9090a560c1a781c9044643445f485f10e960fbc20e830b03161ef41f38b5f16b620b46cf89b91c3638441a28b9f0c6e04641d7819329f220722f8c8a907de10741a7830b0392062c3de822317d22d7c5ad958304f212142f889b986161e743c893408f7b1ffc3de422384461d2c0e4834f0616560c1f78279105a367c7238be701423cec5cf8e191c1e263c1d786371039088eac181c903160d3c18588a9083a0fbc13c848504462f9c2f8c3450686012405085f107a2398c95982e884470d3c18581c92b0622a420e82790ef21e743c887df1a2a0dec1bc89b90366088c799850d05d10d3e70b81c92b0609e4416834f17ce1d2c6b993ab10f238644c58413103a18ec6fc434f9c8e2f9c454841d07de20b42428d7307d21fcc0c58319030202849d58d15292621e4350872516a62d5c70c898b082637e431d881b0f5a1ecc47b89670f16047c65a90251cc640341a785f10662232413e901a996b54ac65a4e478ef2482a65fc5690c3a11942ca4b8f8d061d021adc98b1ef61fd4208818322be262ca50835b018a2e3c4644cb5883a0fbc959946305d12e3e12c82e893eb05640a9802684f30744454848507de09e41858f31171e482c5ac8b550ef20d141a1804902164934a4181c929aa336476883d113e92e3e18583ef197a2e3c79d898f1446289420e830b042a0de43d48f3107de20b43e987df0fca32fc65a83450686095431b80490216019484a8817004e53543a5943a93eb10741f79191068a0f5409694da90331044a484279903209e4ac180a117cd09e61f788a9083a20b42428e4713ea1de465d8e171c322d646b98be70fe654341f484130302524c43c82791316232479683031c1e0d0c93c81f91bf218ec40d834f06b23994811821923410d6e209863f1e820d6c0d74819905a12141f788a9083a53f4a9592b30172063c135943b0e9632ec70b8e191ae62f9c3f9950d07d2104c0c0949310f2220413c898b076a2064181834f06b60d141ea8e91023203c49cb54c38ffa530aa95c043008a0d1aa7ec099090a1de44fad20b13e9518e1e4826b01724dee021952aa417385c68a8be693eb32f44fa8b8e9f8f1874905409381264dea7decfbd1f8e03ac07990269bcb518c6f24307830a0c1c4644feb9fd6020aa62c62507f253f2454c39f1152209ca62558d8ae217f2aa1c3f9025e54aa784cf091911531668995831c3245a46fc537786aa05da854c3db086d22ce3d192a8915322a424288b31a265314ac783012a8632f46d3825b08120f6c21b88d511ae22c4ac6864b085a42a43e69563104a08149bb50a991560f6c1fc953d1aea0e2478e90e51e42216c181835906ae53ec87a90a9204a1f943e5953112b6095238ec71d0ec5550e689958f090a531418c8da5006648546e388db00fa2194aa18df8ab272224ac8c87502f1563e41688b2ab1b22ccac5c82d039d22ce45488b3037e20d2aa4c779023250726cfc4252a912bd657a8af9004d365e6cb8d9f0c6e1ed47968561029e2462ac0c18922fa189457c4c4b8f3e4aa245ac79f0c42) (q (ReplayFast.packedGroup 6 0x25ee0ea897b0419569e14e8300ab4b56843d355a387be2022ad0c7c50ade16fa934c6e724d1567e01f925aab3b048ca0e4d77882210646bb559b84b60f8442d55998eaa4aa2acbc6790d725552acac3991e61564608c8328ab1f0e1c1945227801a489aa88c0b1034d0c6e2118215083218fc798951106f10a2e455885b06360a2aac1d19d269956063a594a0aae70ffc1ea556d87320de2aafc1f50551247e1c2891eaa53187428f95290a39554e15287150d721cfa092c3e3024a253aa9bc01d002e038aa98c7cb25a554b63e68824921b24343dd520ba4160df2a94c4650ab554561c38362aa271c8415453a5881e4e92a86c1190b39202e1f1811d1016480aa7ec7750ae20c5aa7dc40d27a5067e20c819ea9b70c4c1bc54a985f2085421194a8a9af0c1419354a185f2085421191a29913103464445738ae61ddaa24c30528914c46988824ca8930e14a24511589024452a45c7fd062a0f52a3cc6890d1e1d7aa31c01d001e02eaa23c01d0175510e3c2860b024646921e2c7070789504617a93f987ba535a9efc94f233643529dac3eb27694f4e1c595752405482e062920aa76b263c4cb85e928b54aa626a85430a7112169548e18824b0494242539783e602d415452a9aada344a6cbc14f1b2d4a6e188837aa417081416251afa2be262c5aa9403018a46ba433c867087144468af911084ff09fc46451eb86ce16528edc0d3241d46be3a582eca333109ca9b51738dba1a5288ec00b01c5446e2129514a223235479450d18e0e0952827c423042a0bf41ca904f111a26547a094030f521d2ca08504f872a0bf420c863f16aa06bc062814120473b441e48f30a02b564443e501385ee10e22f4c3eb0bd115ae2b6856b062d3dee2038f2881270b740494f0985fa391e10a9361283206cc7684da9840a0d826cbc4130f6a4a6c7964d7584420b8a426c36d05c50b2e16593608593457c4c5939107922132162c2c9075e0b1260cc6b30551247e60c891e9a2b1e6c3c78ac6995b184c9014c19a88e10c24a7c3e30c1a04940cb493f8c2604949fc48bb90f622be46b88a8908315a442048a9880e10d240fc3eb0c2621ec8b1881e909b10648f548418f52170a40fce9723322022405c87d11760c922f4c87b22c645cc190916c8a1f0c14309811d240612168d78328839b1e6c34a41bb8c260fac4058e96836f115c2288594806700cc1fd87f9115236a472381890c4e073c214919103760c2c1c88cd91e620f54aa181b702a609ac28741bb9c8e00cc1fd8627039a069c242832f195a204c41381bb0e2a3dea0ddce4700660fec31381cd034e1214197830f079222a43fc81891b52073c2149191025204bc0dd894f195a204c1768219046217a439887370e1117a62ac8d750bd240b47f380eb20a917a660c8da48a1f45f40134485915236a40e784291c8e062401983fb0ff20f5413582592322189c0e681a7025e51f465688130e42121449f8801104e0e7c1a18d1503c6207c60c843911ae22ac8df83db05150a362f48348839b391c0cd894f195a062401983fb0ff222a46d481cf085246443138827073e0d14a95834707920c340dd822705da547401983fb1c8e189c656881303360e7ca978485115236a40e78429068a0f243fc818923220c34a9581bb129e0d1c11382ed0e2a1d0c28a850f047e08f40f1830f104e026439083190d2a23cc37084cb039a0a3483d9111223a3f9c88f911b09622102146c93f1e120a34457884d020a3064aaf494f80660fec7238627195a36a40c487f91152073c21491911b2e069c097812903760fec31388130ff210a4413894f07920ba4171871504321d7a4a7c1a7025204bc0c4842923222d6421481890f7a0e7c4a794d91ef71d7c790c6ff0dc21fba6cbc0331c8e189c6568da9031222a40e7819b07f6204c3fc84292322209c1cf952f068a54ac1e4830f061a06ec17487151b2d32b63cc8032958f1d6ca3c481f958e207c656428f87b60a3a780c22705d9391e6d481d09c37002c09c4e11a0ba37ee81980eb1fe937961a28049068536a641880329b4f00f41264d9785c60ba4a8e927a837706ec8be94d49aeb54b46f14d17802a002c05e4d158f7a0d0c0fc8742997b008400980b8996b18fc20c81ae98f70fec3d1861f10252d5620c94a0859b187428f85f30b39073663d8df8833f10d48b09544806700cc1c98b551152108c10a9563106900ce70b819f16aa0c646d280332aa5067e6b988a9033e520c5aa81cf03a20bbc41a87fb0c9607341668e85028236941ef8407086e236443a838902f50b3621483f9059a32d20e6c485039a369265acd1507a92fa624684ce973f09ac056904696bf09f44024b55888e067a512c63b281924fea458da4903f50fc40f419f873e067a40fc4290c9206f406e80db298a3454013812928090d5e3a580c505cd09d62b4822388ca473a0cfc22304ea0d5c45481cf127e207c185837f08460fe40c48345025e04a40cf819b129e3cc40d981b71da20f448be494f804e53541359572927f207c5ac830b07f2108c0c487bd1371207e21181dd288606cc803437f82b24fc21abc275044622a42428b5506fe32f46ba8da7080e522c0e783891e52235446d88bf10ca0d5c18183c9106a37ec68b82e31d0a08140a0836086af09d41bf8da71aea101c2428cbd07123ca446c887511ae) (ReplayFast.packedGroup 6 0x250c74c4eb1869a09047588f1992863a42758d6790eca4a244a18eb09e2708ac7874eb78456114c01f87ff0ffa179c2fa81db2cea1a5478186bd03f23c6401b90bd1d6d334e115823d2cf23ccc3b287fd0ff6334c78986e70b7a1f741a68f0f250a083415889411d453c4e78980611ef93c4e1158cd3047a0f441e38f1305ca1b843ff87fb0ebd3c4e783805b23fa3a22669c22b047a0904b3c8f330eca334c78996811e0e016c7445681a50a018474c4f13879a0f1c7894cd399a659f61e683c704560904789c3791135334e669822b047a0904b3c8f330eca00fc78992851d620d4c7484f139d1203d478584bf24b5334e1e683c7045609041bc8001047a59e479987650ffe0f443fd8f1305c6334cb3e9285056e59fc756567d8ffe1fec74482b92cfe3c5a669c20d19a63a2425f92ef81ea3c2a789c453079a0f1c115824106f208f4b3c8669128e23943b287ff07a21ff40ed967d041a250c17286e3270e4bbc34a84bf1e061ae4785909f1e2559fe3718768acfb0ac41e683c704560904b3dc379128559e64a286692ce542f608590bcacef1b843b456758ffe1ff40ed84510d7e1a52b39c2451f4559c61588768acdf1b243658f06a8cb3e9ca328f90acdb3c3c79992851d453dc634e869b1ee159ae0309664acd3016415a9664a03f0a0c80f566786624e0ab32c6cb00ad06ae20583d9060a10c40d588d4909b0f244265015823e4054aab55c981a61524ae4566387ee45d4a878762acc3137c28e565f8fa60582941c6d7250550362068637281a57f2b2ec87b2529547ea8f93ecacb718c49dd93ecacb318542ca56578be617942ca56558c824f126d8c54f0a9a36c2770c6311dc1594e30e85949c37005c70d565182921044148564f8c36069ab26c61522c934061fb81f11a010cb61fb83c90659592e3098651237245b2997d44f0e7e1ffc99747c1a52a1f040d75649860a365ab11c7992c45591e21795d6aac71b7424a47a18e6e1e8440953f5a1aa1e149fa54d3882e3ba2784c3951e1151461c99562a8831844a69534388524d0a9dfc79f277d4ec613694509eb3105c9d8457387f23d621e7c3e328810c5618a8572877b0f3c0288721077a0aaa44ec06111393e663138f98a39b01ac8e64ea591c63a92b1bc3f929da545c1a4548b87ba58da357c18d291507fe35781fea79f18c49e78654ac8b0f1c2fe5643abfe5774b20cfef095a3fe2b1fc3e9100d58f600e8138ac77181430389c6ac730f9c0cc5637aaea0662b1ac87b1e6958ce35d847c9c7b034471e56318c66498ab17c0710dd958b62058eecac5301c4957562590f63a5c04c83f705560f2479d515b9e763a5c1e4915aaa070344a814fc19f7a03c407680f51f813eee07e80fb1f75538e3758694a01758a487e4fcda9c658947e680f72015576628a95d8ac5709bc38f4c01980258a407e8fccac53300482e5601abfe3fbcb008ff8ac4f19e424d562581da03c47e1562387f6204a9ddd3bb13293b867708656a79f4f3c495562185e6323ab0fc63127d9587617a82f718c9586e1e083b706855866318840d2481585e91e8438ac2b007400780bcac27043c09c560583b65812a7ac3f7054e53d415556118c4e204ab07c40d246551f61fc947ca18715b4861560d80fa05eab05c4b1224d50ae0c5942aac13181c431560787ba0662affd5ff2256129489b560583be0a9ab01d5ff1fde58062518ff2abff12ac2589124967318143008b38abfb0f7c9f7552baa564a92afdc72100a140d61418281206939ce73980f71ca157e6358847aabef18143008d9aa243103495e50e9a16644841af90e8abeb181c3018601179157ce7df8fe101f63f9aaf8c6030c022bba774c6311dd157be1fc9517068a0d0c0ed94ecabdb189428b55eb83b6077412955df83b6577aaf4c63310a206b2af3c2f705ea2832861c30d2185518633c9460abcb4dec05d55e38f4a0d0aaf0c6050c0e180c5e640df801a002c06f4c3587ee30d25efc6050c0e18045ef55df83ba0932a04c2f128115776899913f09563fd2aedc6b708e9576635b94b8ab970f741ed83df17250a463198291035d519e2059466a13b1fec185909c97eb572c5fa55d78c9e0742803c06b00da401aaeac0a3171130be3028603185d574e1ed83df145d574630286031b19573e8af9246ab9b0fe40c494f3a32253cc1ea4c0181e203d47fa4bf597ea0bcc60052bd87be4af4a9c55cb85ee0bd45f95029a0520a1c86255c98c66102ca10c65723a606c271ec415284138ee71e8e3b1191377630286030c02377282bd05701e23fa2ae3d0ad1fca05b483955c580fa153c25a55138c5a16aaa5bc015296d06ae20a8183035507363c781cca92b3dd48c190a886df062c1b781bc85770fac43d91631d2e525404c95128357457c45f88c903560aec1b055918ef25642ae1c3052b35570635691a6ab7f0e6410a93611da10dbe1b783d4aa5f0e7ca97554d83e65532adcc6210b2d0dbe1b795b8923f101c48f55bd80764a4a88ec00d223956ee006800b01c152d68be94b50bf956e608887738ee60c5aaccc63b01aa5662adbc61f0b2956d635a87a6a2d745ac7965171a2e225faa6ec3fd29b93d8e31083fd01623d8a2edc4170bb556ce32492d28593108c16455b1a2be3bb2092c305024956be1ec8328ab5b10bc0e755ab80920a92ad4c3112b29))))) (q (q (q (ReplayFast.packedGroup 6 0x3f47cd489d88c219a423086cb00a64cec37c96750dc2227467f82b114864b141a6894524be4a0c2d08461009a08ec769816b2cd9290e07e8f9e913b59d437180fd1eed1be602985eb08c24a14b3a8cff056203dc7d486e30dc21be474c8f891cd24b1404692ed1d9d1be6b3a846100a617ac37c89451f521b8410592851f5a39cc75192c5011a4d9c76946f980a617acb3a8461009a090c37c86e11f511be694880530bd659d444e86e30df12276b3a86ed292e3eca37cd67519fe0ac43fd80e70dd9118602682431f450136230804d1f451ace911932288c31bfc230448b8cce3e42230c1db0d66118411f848b0ffe1ff4b3a86951efa17bc1e387fb079a17d47b384a50fca0de437c870715ce2a543da85bf15b91be678d8f4307a20f1c38390bd05ca3ee415b8a428917013410581db1ca608fc35986ff2cea390c23087ff0ffa122c34a46d78fca396a245ce3f1c721ffc3fd848b20323b52245c4590fed11863ff87fd08a645ca026c04d0be10a6e36586f2809b013414d8f2b02821fc444e844b0d92015425586f9005e1a7486e90bf128e25144a588e50eca497c9788461091618242b084d50c6a260446788490dae16ba4c0c185030e38a40ea883e8df312ac02a8f0313023dcc33484ab00aa1b243fd89450eca497c107933b09160ac41a685a125ae3dbc37c816b1d2922760268f6705363cac34e84b1113a3bfc47289470dee05fcb37849d1e353bfe14d894d0d3a00bc258846109ce4bc42bb8f2b053622743ff87f903b60124085813d027207e40f887471dfe3e040cd802b1cd13bfe3ff85f907a617bc2f3845324d23eb244ec4b10d3a1b1c37b89450eca1b5e9798f0e8533114c934404d85361b5c2f882991e5625340858f0f009a227473dc69b1f552276255889d01d601ac7514299929a164c77f404d8536082c37782550dae17c44a68f0f1e56042c255804d0bf217bc2f385f51cf62274738801505324d9273dd6750ff21a6434d8e7b1f6a0a6428a94609dff1afc3fe87f90f4e0cfc4a6c1731d891b5eb3a86c30d7e114410586ef04aa0a6c3ff85f907a617bc1e385e70ff60f340ed86d71c72391493486e306f2396c72b83531e2635ec72a8eab128a1d9410687551ad11b5e36b820b0dde09547898fa68daf0a6c7be96750bde1afc0ed84510bce1ffc2fc83d324d21a643618fad1e1e2534979429b9e56082c1e383cd03b6390477f80530dae3d1cb3a829b1e923ec436e837904aa59d43718f530dba3d3c36180531e3259d436e8f4f0d863d442598f4b292e3c1214dc6d71e8e59d414d86ff1e9d0a6e36b8f472cea1b0c1058e411dfe3cac377829b04a93d469488f131ea10a6e25587ff0ff23d5c948829b1ea13d5e25580530ff625143b2925f041e122c15885a101ce3d4c37c91cd1d211b5e77f820b1c823cac7ab8f490dae12947c28f4f22de3d4c37c8e91248601ac25286d700a64b828b7c69d0416390425280530ff6599415880e69f0b082c7208f571e92129477f83d1078e076c11f86b31e463e1438086d905ca3d4c15b8cee9f0b3c8c77f87ff07a21ff41e38695217a0b947a982b71f0942f63fd951ca0330f441e3874b056e0b947c2c70714853d5e3ff87fd03b6114c7ab8f4f0d6645ca7abceff03b63cac1058e4100a63ec47ab86d5079a0f1c1bc845309623e143718f532486014c78cc9450eca083c8db82b11e313e1634e86d504163904224805303aa1ffc3fe87fb03b61a5435c86bd1ea23d547c2876b128e251447387650e16083cb388f529f63114c3ff85f90ffa0f4c2f785e70ff6255c2de86e724d2127c3ee86970e0a0d341088f4e9e573cac7a64faf8d96014c80c89449f0b1a7425886f69e0b3aac7a8402b80561a647824f2b8be205c47694ed782e23b5a789c7ff0ff20a6a76ccf7d1ece3ea437196748be3082c728429b853617c276ac75f1cad3b0e0b88ed49d571a6437949279f4612ac72847f79ca23df42528f66841708ac11e82410416127cb3987f71d564e7c4934eb79ece12b47c84927879a0f1c1bb83d10ffa17bc3fd85f52cde170475887dd0dc20b947a689271e563c1c7678f8506a20adc66d4927894e3c3ca328eb700c2249c76485eb1db13aae3fb96730416090411582451d5659bc24f8eb11e264de47a48ecf02de3b0c2c987ee9eff3dfc25384ad1eb53dfe7bb84a31ebd3c4e2538f0f1e9a3eb4a32806125123ade34c894c9d633df42518f669d57082c034849f259d334e3ff87fb2cfd1fde105849f2b3d082e1228cd30fee082c7bf47f799a60914b3c876504823d3c1158f11047a3cdc7558ed524be1fec03086d722de4adc94185eb0fee0ac41a68eb10b424b5c7d7420b99a60914b3c876504823d3c1158f11047a3cdc7558ed50ffa1fec75b8ea7056a01643fb820b25121b0c1a690bd1f613ade122822b047a09046698f372cf21d947a78f111d563b5424e967c9d571ffc3fd805d262a0d442f586c3041659c47d74cd3acf21d94120823d0ffe1fec7998cd31e261b2c769805d262a4b1410785eb1ea63d5c158967699a708ac334894711ca334c36186cb1d6e59ba669c23d2cf23ccc3b287fd0ff6334c7899285041e4cec158834d1d623aac37390bd8b7a1f72755d25f0eca17ac99d834d041e0ac494285f90ffa17bc2f387fb0bea42f43ee86e112863aaa85ec5a10916) (ReplayFast.packedGroup 6 0x21ec8b18e9709e25272440c8d30c26214e32b862b13011cb6469861310a6195c315872c90a71af4228892d0ece214c577472d88a6115c32b862d0c622bcca368b088d7b234c4a683eb0c26009400d801308a2008439688810d7a214c4968add162a2bd426a8e8f14fb028c9d046bd910229f439688d3129a0fac3098b2d15de260435e8656910329f439688d3129a2b843098457152a45b44c3888112024a5408c8223165a2b764c08656952b29f43bc8b33036f18740db4a7590f6184c0c8920303a229d41ce84472c4929f639688d3129a184c9ef889d1302195c521d63512591cb646986130bc218ac3968657125a21ec79a845508a218ac46986130bc21cb432b892d22c65274390887b1d2e026428f885301462bba396c8d3129a114422b889d27be2cb439681b69303114c22b862d0c5e18c4588946d164d253633384511ebe3d7443b46718aa219c2469c8d315c1252e43e89110b05252659681bb15f124d6206843491a714fc228845311471c1c26346718c2e19c2348c68d0d0e19fc3488708913b00cc53e48778cc219948be487196361504580485390f6458ca2b929490731cb42ca482389da13ac5284769a33652723b3c87b22c64a542bf916c8e27114422b86150e261cb62cb872b8ef20464a7f471388a2115cb2c46f98ff6190c8be46bd925a21ec747467188aa1144a1c85190e4217c604c8a508377115422884570c3a16545f585190ef21c8404c81ba8bd700eca6745b9a21a16a485645378e2a1c6417445218cf21a0c3a144d7a10e05cc889448980821d9a231c4ed267111862cb93d10b310fb6411875e876b00e423143638f9e16fa19dc48d0b7d0ce61f5918729390c261c9921a85af0b5c07342b38ffe0f441e387fb0ebe039c37282e2853714b4465420b8f5a239a0fdc7f90ff61114333883482d71fec0734107888e20d204ecdbb0eaa373202acf7d1ca212a47c8404da4e239242558f76806f3d9c7be84a11f2100ae026802b093e477c105402b8416076c026810703f207ec35e86b902d601542f88229044e08b42f385f5006e3cdc7918f3f1e720acc015403783b6013408381f903f607d435e86b902d601542f88229061200dc026822d045217c40ed81070d7a01540fd81f906123b0c7a74037813a00dc76b409d853619a201bc02b02e23b6a015c669128e239404e8037005605c42bb8eb31146397a184c5e70bea0ace2ca8f4d255625320b5cf6700ab015402681db02d5082e02a8f7c82d71afc7be81078ffe1ff422994e281172544987872a80ab082c02a8e5080bf1b943ff87fb0a521da41708e3280ab0154026822d1f45015625586690116013402a96750dd2087c10e82190ffe1ff435f845124f612ac3648227128a497ca3985a1020e3d0c79e805f25ca3b240b58e8c820f12ac364894524be51cc2d0817302e203c476994b702ce038c0858e7e811701341148f4c80ab12ac0268229044e022c02a8f231e8e3d5408381f703e2437414dc02f128e2394a5984e701ee03c473292a51d21015604584ab0d9201543f88f67005e0acc717817305350ace083833f005e12ac36480550fe205cc712829ba1ba42fc4a3894511ca497c04e94b328e618242b0858509aa18d498441078d7a1ff43fc87a70aee43748d5809c811712ac3648055009a08a4113808b2142251492f9473091216847a387ff0ff605cc0b88ec11d9a24d4038810b255e059c9918e47043a3a543b485311edd022e0268229011612ac3648055044e00bc04e94b3006e15e42739333128a497ca398489020e3c8c75e80f701e239949688e90820f01341148227045a3ccc0b8857701ee041c7128e2725be3882083c4d50c6a18243bc87f1119e21249d7917a81171a6c25585b8809b3c3c2f8846101161d944a2804d095619a4230404d81161d944a284610d96013414d87eb0de6041c259866885371fac7b8829a813b1a7425892f08117014c230804d0476022c25884ab0139041e34c869b1f6a3e74a4b8f86813b3ccc2f58ed8811701343f58053009a08ec23086f9013a17ac94286cb26760d3467f82b1020e0acc0458fb71d5e334c7c389431f5e3b6a159c053009a08ec23086f9013a03dc4a285eb250a33fc1588f6f1d2a399c04682b3258a3b340358cd3232e3d6a159cf6f0ffe1fecb3b8f728117014c026823b08c21be404e8107129603dc4a388e512a225247b88cff05664a14365933b081e07541c187f1089200bca5992f1006e15f42bc898101fa0bd4179808b11ce0c243b5877b0efe1cb419c84d910720514429852086730cec27b83b512060fb4084c8830329022e026823b08c21be404e8107005e03f44a388e500a63dc497885790afa00dca59844901ee258c67f82b30bd64a14365933b03aa0e0c33884d706720cec39188c50f120c141b192c502f221c4045810910710d8e2308cff009a08ec37c809d05660e0c36580532676103c017830505ea03f422480f7128e17ac94281d50ff20d8c0a28faf1072215448385370742364a19dc87710ae52b40bc433989ae234c38941079ee205fa04ec6cb00a633fc0ea8f27005e1a7419d8f3f0dee1a740178449128e2394a5992f1006e139c2bb8ebb00920ce409e81071072032404e8e8d25a2398a19dc69d0ffa1fe419d86bd0f4e15dc23191ab02fd1be6026823b1e66014c2f586f9113a)) (q (ReplayFast.packedGroup 6 0x69a5a0c93110ca0412546cb77151a43545a04f05882648ca429c853079d388e1418e229dff1a7401c91ac9db70e0c9b445558aaa2da276cc01308aa114401080b90a3d3b5e39f95669dab102421b4ecd80560a9a764c11901320652761c11f28813b06a168f7487cf0f9c14281989d7700ac1e883bf05f60a9a759c68716b2198ca8e4e9188aa114431280b70a3106ee17d81ba997b1a3433f845508a232f428c851b0c461d02331c82d0cc52be60b990688cc7198c5678e4715f217fc32587fb169218b4748882716d219541ef8e27125a2c4431091631666201c40490d50ef21554541839326693a465a48acf154e18b47238af90bfe195449b88df1142209c5b44e7f87be48fa73ec3d9071622a2739d62d22c25162732c3992831397e316923e9c9f1154228853f0a2e21c2723c64f2b1538a632795ac9c4f00dc4e0499b933600dc52d4e258c0e18044d944ab89563fb2710c65311fe24c26ddc8512c590a460a5829099a748f421a4beb8a82195a57cc18b15f12c16302860316092f4e317863313d52cb606a92a8962b46ec1e74b11831218948be4b0d8c3a1672584c1b1292203445234af98ff655fa57ac17d10ea236421a4af38f0a41e2577c38b08692bae8d28989075a516a573c7a926d12b7609e94dc94eb114422b95b8944310040d348c787de231a4f2c79913030fec1a249638616109c97d494d87be4f6a4a4c3e523024352486c7f90312189c8be48d3a306065a463c30b071e0d12450c3df2a7d2276185838f112f106c1bb4877873e39f2429d1bb0cb120e606281ac9047105c9e747f7881a3ba23dcc54916351e264968769a2c643523b3c42728a11be62a686568da70f8ca7d46a785f646ca343c02f0d0e1c1c570468788a2114c2f0865d8cce131a2f0c02f15c116e632085be8b4f27f40688a568aab2c043948a2c89af16e487d438d8c8217020ddc41d24dd06de00d802125ed00be2aa802e81d30a0481c402f88a2114c0db95ff0b4e17843f487e501d220540dd822d0cc600bc34341bb836e114c228838d227a44ec876876b25e60d4c36a81ba871b1294898912f21d61b4c3b592f306a606ee48688a0805f06ec40a85e1036e009400d8451299a00bc2529131225e435c369876b005a4db4448896b0f721eec2d4834d02ce42d2017c1bb0632114c22881b728fe009400d8013224a44f489d90db005e1a9c3b5936d112e259c3c5857702720fe484e816702e21972074c45108a606dcaff87e50fd2169c2f080e9004a006c00984d7005e129489e913b0d4e1dac3b490ed045a436c9b6831f0df2225c40088c712ce20d4992878b085e422c2bb838d027205c41a687670cb91da6229913b0ed64bcc1a98173113e22848458963118e06ec18c8789071a2004217883483770094009845108ae06ea26bc45108a606dcaff87e50fd21784012801b0026115c8929131225e135c86b822d21d624cc0b985a10b52421c85a816702c6109490c81bb837604f226bc45108a606dcaff87e522621fa4897876b0bc203a4012801b002600b49b686a9063e1be444b8801118e259c41a878b085e15dc1c6817109ae0d3485a81390ecf06fc0b0472da67a160a37cc02d26da1aa418f889712ce1e22343c1b70bc205cc229845109ae1294845465d836e114c22890b7094a42d22f0c1b708a6114488b84a52225169e2288453036e1fb4aff457d8c8e17f22a9c7970bc106ee2ca8621026d06de2298451036e580c3f48ff8836f114c7f9857d0b4e12040dd81b7161906ee24f81bb01d2154a2f0c45108ae56da2d3cfff0cba15fc22884532c063fe42be8ff3090206ec29f80e90fca40042d485a7162a48e45e9892e8afb2d242f0868708a606ec29f8fff1fe6392c727865d01d21a3422b86f90b7e18ac323875f1ffa2d6459985790afa2c6c296901d24711be622884532c061f947fc45e188a2114cb018ff908ae16542f08b490fca16fa331c64710a519762288fee81d3114422987f701d206ec22a84570cc506ee229845103763fbc7f984a11fe906ee2298451037612a425791248377114c2289127094a44ca074c45308a251fc72640378cba06ec2298451006e21dc33380e8806f114c2288667006d198e33186918cbe17f2166c30b2ad906ee32e86f90a9e1a4432e86f908a6128441182cd0322009400d801300422bd44a481bb0272047c84546f98d220b3432e8453226612942aa8ff4896312c47f84691859a1144893845308a2449432e84a908a215547f746718ed24a522aac49f0df10b36348853f0ce2155432c892d10f63a5c04c9163293a1c8494a811908a245b43bc82cd10f64eac5109163293a1c8453a45558cba127c2aa471394fa527a37cc01b0026020a35ec1d703b2216a338c53f0ce2290c32c465d8e5a19743898b2d0ce34f7c44e465d8cca004c0c8802115c219c405d86bd11a620e43b388870cba2534245898122fa1be43228b0915d6279454ac0d316a926063338f8c929b1af42789569293920e63898b328cbb115422b8e710cba40ca389c71310721cb444e83190322009400d801308a2008430e8af5293e220c4c4916d0ef204dc2cd488186160e3c79d483988a2115c41c485388a6115ca36472d91a6184c42988810e5a1af4228892d10f6458c3b392951d2e45b4a4e811901321de439082cd1665220635e8881125a) (q (ReplayFast.packedGroup 6 0x3bc428b8e36809b0bbc01582b3009a1a7c1288669128e2514449925f124a00040168e491c8a49dc95f805f1cad0ace1598f948eff1adc3a0428180561dfc97e828121be38dc07c8e6085030a0473680fd1c611dfe177874701fa00ac71b82831ca91b063f686c08e8f3c8c7cb46c185de00ac8ef825089d700ac27589c71de513ae14182811ced118e01583d1077e0a9497e8ecc82d71fb40b58fa2856703f4729416b9f2213ac177802b07a217e41df85e70ff205ac360846305661464a4242b3a616018c1594463895a118c4e8803b046a020c78b806311823ab2231cf430d8a12b434e87ff0ff2118c77f900509ce251c4a28893018209cc3a386b513b647843bf80f51d5d1dfe01c889303da23941da81d308921fe43fd89b30efe373c6de874d106d276e2fc85ef0bce17d473849d180563bd42318e788d8303f4728416b80563bac0b582811cce27443608f0300563bac34f803b13b659a49a38e9493b700ec9358f7e93a303f411a8e4282d705ac360c0fd1c8505ae1e882ef077e00ac36082a51dd61a7c01d816b1ede08d478188ed24d63d6a0b5c16b046a3c0c0158eeb0d3e0bbc1e883c705620b8c9c38f5b1efe59aa360ceb71925145e2598c9289d71fb42758f691d6e00ac7758f6b05060f4417783bf054e324a275c5e70bf2145c17787ed00563e9c35187eb0d82276c27589d121be3c8c01c947b12492746275802b095a274477744eb80560f4417783bf054e3bc47ca828309d632724edc0130bce17e428b802b07a20bbc1df82a70ffe1ff4361869513b63bc47ca828309d628624edc1dd0d963adc78584eb15b127463518039050648a24e3c2851cc127066fa8d0f0eaa385204ec09d19dd26ce01c88e511260ed43c281ec934b010492d443b8a9210ea4cdc38b1ce524362b4859490e3069c2cb8599008e1aec2818478832b047c0ca47b9a8d245842ed46f580260aac153808d23d9198e009842304ca0c2c8bb9501031e0ef49bd8027200e35d21ddc3c907760d022aac7450d6e14622a9c0130d7251c2276c0130dea397222bc00f258d114e2298457206613ac817445789de13c48934453a28240e4276912c85373d648ae9244806f1034017c2f7215100861859390803718dc3fa85610c021944495898b122a206c40b85ab07620a6a009cf1300362b3c009866316e1004e2068631002628b417b83db004a48fc3008b690aa62cca009c01305ea008401b802f14ae3acca5086311256262c9f687a9126e237c8af8aa708a6115c79688a1248e2d3494e8a02806f1ee4759899b2c76271c78a94a1126e269446f88a0804318c43dc8a570aaa24ac8af898b13823acc48694a1154e3cb49238b490c9227f2009c40d0f72004c01b8a570aaa24dc46f843707b210e41c1914b04ca3acc01082f9294229943cc81f122fe462497c83468aab3c5432c86010aaa154c4d945558a7e3a444384037804a1ee452d89c7006e2374480802f9e2a19640178b04806f3acc8a594a11559009620686310c0a39fa009c40d0c6200dc2aa8013247e0f645414013804a004c30189d11c4a2b74af849d187fe48dc39e8b008aab15544e84037806e27445828b39278658ea4e8c40d0c624f3c91f875507be2c8201bc799231221c432c892b131600da3dcc64f0036475237cd09b12591a361ec8aee8d0f1f4c73245a787ba24d201bcf591635006e3438b59006e20c400d85558c0a2da201bc1bf138200dc4188b68805f14fc748401b805e1a1c5ac8eb3003600843dc80e117a6195c91d892b22be262c2aa85a713fa195c495915f08a6115c58495e9082a10440a08a3d241e293432394b0836f106c0db467f871e4862326c41d05f6468a2aac02f1d66006c01080e1247615545938a5f248a28222aac55513d6176c5234555952a3d644e844558c621be2017c831005d114608c8196805f00bc3438b591c4e271c5199431164106de1c79368805f20c43438b590d1a19fc3a0864d16720fcc2aa853f005e3acc229845508a2198c76c86251622147c315855b1e7e10740df819b036e195c495892d1316458c223834f05ce0f241d08707042a133465e822b0f520d045468f411036104c4ed4f3f9db21554343864d16b200bc588845508a21894346867f0e82147c04c862b167214fc00d81bf0336195c953893110ca169c08080ff207e01dc222817320ad19363268ed98d0e15642aa4a7588323bb2326ca75037e0624017862122fa1a1c22a845108ae3b64326943d0b2a066c40691b49db320a453ac6210d1a19fc22a84510e82147c0cd8a749c9f1814b1f4cbd88a6009400d81610b8a19322f0c447088a095a2aac5550d1a19fc22a8451197a57b441887408aab1a3433f87430bc220c42aa914095c30a1c14091008bc31a1c4388b58805f1a1c5ac802f0bce1fe4346867f0e8250e4727402f805e1a1c570855908aa11443fc868d0cfe1d042f3851f01321a1c2f0853f16b2115ca358ed900ee3cfc0df819b17a6165c59986010cae24c443285a701fd3cfe79f83d1078e3acc174823105d93cfe3fc868d0cfe1d042f38f3f0d0e15627a3c4170eaa03549d64f4380563bba2f0c7070bc13cfe00d802101c206fc76c4f2b908e2022791c02b21be0a0c7974e4f8d1a1fe433f87470bce393c2aa8f969d9b0f447664f198c16158409193f49e271a1c5ac4b77827a) (ReplayFast.packedGroup 6 0x4cfa18fc01329a90c7600994e485af004c8d042b580261432140c0131c0d08ce0098ea48463004c745420d802651c20fdc013268107be0098f9883d3004c98040c1802650fa054c01323a1021e009928a80cf004c93d406180261e4a02ac0130d29009e009802680a747cc34184e4809b01a49ad40398c0a18c4795403180864dca016c60b27e90016020847680030184002803900a6000401585f90bde179c2fa8eef1e9a1a7c0268f7d2576251c449924f1d8a4b347d5805526da07a401680311ca239c411892fd1e660a0c7d34061800a00e402980011ece477c0158eef0d3e1ff43fc8f7d0d564aec18c8055128e239444983b5235203042bb87a70d6a3e9c3948dca809b477c01c40058002014c01c804d0ef200ac34d8eef00aa477c7be86c928f63df425386ef124e00ac77781e9000a0182026cf4d1f5601348ef8eb080c308c4799404d802600ac777869f03ba1ffc3fe86bb259a1a5476286c328f6493a01cc0530dde0004015825300a61bbc000802b049e014c00080611e8600e49a48f4d1e1e3b1492788910eca01341a987df1f59013678786cb078e0f3495b933b041a3df402c82b112ae59ec75140399e861ffc3fc87fb1e9a3c3c769895f113e2394449924f1d8a4b347b38039018209cc6a98fa7213e01347c840619e86000402986ef00c24d240fd87ef12ae014c000806100560f341df83431a6a269475840618002014c03086ef00d24d643f7406180020f1c1e6837700a639ec01583bf06861bbc1e887fd0bde179c3fc87fb0bea1704223804d106a1fbc3ee86790dc201847588055008211ec23c859909ce020c00b8063026e0bb4140819103360c0403382730062021c0f7885d01510186b3786f7128a1d94787823300c2122c93b8fa884673d244af8ece80ab3d3418f8faa80a73e8c029824b00a905ae6a68c6f0e5234ea02acfa300a6000402a823302d61fa472c416b9c7200ac71b8e410ffe1ff41df83c7079a1de418f83430dae004c3d4835306f229840b5405580563bbc0008055056a00ac1e683bf06863d347d5831f1a690ad63f48fa280ab014c3fc87fb00aa3e8c02980010dba1fa411987ff0ffa1f94382893d131a16847a68fab1f5a24cc7874055809a0152029cfa300a61ff400087ff0026577c0b542b38ffe1fe4356873e84230e240cf41fb805607ec7738ef706423ad20fdc31d063e0c8c75e417f805613ac7728e63050e3ce2029cfa30472000402983c7079a05fc3f2837882ff01942f785f50fca4dc42df8167001e020a029c00100a600f404180190ffe1ff4009816b8dfe4c7a083c8330391014e7a68ed302de3b12026c667020d00160158eef05065194758400183f60ad400087eb1cf5000600087e71f59000615a816b05663c3c000894702fd00060008211056a05ac78786cb03aa224c02988e6800301340b587ed05660ad400080051e1e0d743658463070600ac3fc87fb15ca2b8c12884430dee2acc4a283df08661d9446a8cff13163d6456d4211809a05ac3f682d705660ad400080051e1e0d641ae86cb07061fc43fc87fb0ed61eb437b8dcf128a1fac1d087651c5e3edc6c28cff057a0f7c105d2650865014e026816b0fda0b5c15982b500023c3c3fd8dcd0d9600ac3f886f7128a1d9467f874f04c23e6c77a8e2d005a07b449280f307c221aa002c001056a0acc3f6804d02d60b5c01580051dea3c5c34f80530421001600082b5056600ac2948053041600143f38ef88a5305ac787420b8d8a00ac029933b0eca251492a80050fd63bda002c69f0421000623182b505661fb4026816b05ae00ac3f88e3f1c9238e472b8e371c3e110c365869f200a23b44a389451c8a224c3b289550a5238cc2aa80990d82000402e81ed124a38d413989571cb6001410682b1060100161f0800503aa081c1ae83050df6082c3ab46fb8e221c2c9c246c1805638dc3659005128e224c2aa806f128a1d9434f966505621f9c9538e5b258a06cc71a4555805638dc3ff85f90bce1fe4718803103d6249472a82730aaa1d02231c2b505661fb4026816b05ae118c123802b1dfa3b9479e8e8d0d3e14a615f80592cc9118e123806300563bf47978ee50d9640140418947008200ec4728f270df6398a15ac7ed1f450ace3f6804d05660ad479b42b3809a0acc79942d79e661fec3f587e7048e0b5c2314517805a4972231c7fb0d82015407382b108c6145c7228e491c6638e429488e88d8300ac3ff87fb0dc61d8415882b508c6145c72d8e371c6638e4363869f00b2015a28bc5170d3e1d1c4a286c10eca33fc785474782fe1bdc3638f1a8d8325143b28cff01e63a2228bc02b1dba3bdc77c8cff24e64952231cf951d4e03cc72942b59f460ace1238e5109663e420b5c04d045e3cca026c7ff0ff20bbc0b584630efe0132033ce751cda129c734405f8c26522a026c16b009a4c8402f87ed02d601347a182ef08c60f442f783c70ff6019c034806500c606f417182b505663aa474c8e83088a0a0c4948bf52412325a159c0f505650ad69778e8885673e54785869f2cd1017e3f6816b009a0bbc23183d10bde0f1c159806700d20194031805f037a0b8c28b82b50cd203d43a3466998ba034c5f9451785023a9a159c16b26420132140ce9f094e3a6202fcf111e0e129c785404d85de05ac23187ed00561b04140804d21be)))) (q (q (ReplayFast.packedGroup 6 0x15e62bc852d1ae6255c6aa86050c0635e44938d5e8af3255c6aa8327183614b46b995c91ad10c9e0cd81a10a5a35cc4ab8d5503122a8c19381b5036615e42ce82ef05ea0bdc66d8c7d04ca475ca6e80ab01620b8c3a58d5f0182085c30181672c1e044494b8d7a8b3b15e41938141034602642968d7312ae355432c9427125a24c449789371156458c432887511be04142f3807700fa0e0c1c58d591a4a1c1c2ce90a9086e31f41ef92d91af20a74b11459d833602642968d7312ae35541d783a3081a35ec4138d790c0a54e43bc834703c607c41448c7c8af314b44728d72864f35a40cd81a1034602642968d7312ae35540c4862f0a9219644968931126e22e447e886511be255466d842913720bbc17b8c7d29ba09946af860309aa15e40618ecd054e11641ea81e303e20c0c69283d907161a34193832507620ecc3bc857f114e35b42af859c9373255c6aa80990a5a35cc2a486591262219449b88df0336041421c817302e241a24aac2f52af914b6296882f1af11db67c988d48a5b14b469281c11836255c6aa840b12aa1a32296c1c118361db46b688b51ade20ac296476d8c16255c6aa81c11836102c4158d7b0eda0f7c205888722be458c46a8807101210dc41287790e420bbc7508c7c93674584922497f85e225fa4abc957105a35ea4abc1c51ae606fc60d88311af218146b487f1952a1f568e9843a8f7721a4081470d8c5a1bba2f3c17b01e210e22b5d4c5173e0302241c57102aa170a186c3f9104e35e44168d5507be1fcc4158d730faa10ac3fd8aa515462a846b7862d0caa24b418688ab22c635b42b595a32a721894a6286a10ef21dec6b48213003a005c094950109d6179c0d38c7d04b2078c04c82f70511084e2b0862d0caa24ac48a881505620c7c742814102ce45ec36b804f00e2120c3dd896d12ea239c452870d04263c3486347d7803a005c34a456b9ada35bc2b08d730c5a54e43bc95a30e420f7c86a8d250fe6357c4918c7d1ad2135486383b112ae48fa186c30d105a3552186c8271af224b48b187d51ae610bcad195390e421de40e883df15461fc42b58383071634940998c4b061a0c3c09a952f07920c7c1da8e852686059a2b5c621126e237c49688fd1172062c21587fb087210d417782f7075a31f41fe8ea104ca0aacab38d2528a60f546b4809903c6357c2b580c3064a1164a8647d59ae618144138d788a4f1f5c3ea80548a471fd42918527114e263c40b49a58c66540a4afc3df27aa10da4abc2ef1d41255646a95251ad124ce1ee80a12a1658e2494c4010c4e04c4a12492785de0bd417b8cdb18fa1cf4a2648e58a9235a2423c6310c02211c86a476da92235a22c2d33d0b0915e63908d730c0635a4317854109aa139c0c48657125624b447e9163246213cc04c95a31af21fe449383ab07520f6c1ec88cb18fa34942af873311ca51f466d8d6d0eda15e42fe84e50ab2203404a80d520bd249e39086030c5e150432b892d11fa48c40528c7d11ca336c492c40905ea4902472c0990e4218bc32b892d22c6568c6bc8401034e1fe4495915f11ca23b421584291af62a5460d48ed84ca18bc32b893711be06241ea95c9183623b417c87c891db3494a0094811af623a6206868c91cb1d2cb0788c1904e35ea2a9c26505c6463c2a982a491270f7446985a690d70464b2e485d8b3251d42ca47f18c421fc2412c2f72bf91fc645a8d250ad206241ef8aa3071621ac3f587e710ba45944be898902621fc48e088df1af61a34a2c87fb0c8e20ac2028c1b0bfa170c2df8d73104a134c060847f0e9613846b48d5f0c5e1504299486b916a34941c5856915461fc46bd864710561f2c4358d730b8616fc4be8989028201cc8af88df229a1a3460d84092902336c371835d23e61654448c4b90fdd21ae2b4818915461fec323882b0f9617f42e185bf1ae601cc30295390ef245942ca87ef026202a4270934e90bb22d4692838b0ad206241ef8aa30fd61f9c8b287f11af61fec323882b0bfa170c2df8d7300e6181405491d91012138c270809129021c846af86e3124606743b193fb18f91fc62b483df100210bc40a840d106a10d432088d51f26070460d4793881a1dfe1ec861327a51db630484e70c5635a426a876d1836191432586491ae635ec6b785410fea1584329892b119615647c5476d9ad21354304862b03061db46b986430c8235ec6b787f50ac2177c4478a948edb35a42a0818309aa1824315876d1af6191c6b785610ca624ac8af88cb07663bb23b6cd690a821824315885115291d86ac981ae8a5b052c6bd87f50c72060c419882f1aaa1d846bc962d1ada182c36f88871112158442488a70b5a14b46b44761835216840b2814b1aaa58b44468995105e3d046bc87a907be39cc4cd83831a4a486c38386ff1ab235a424a8481216d1d5e43d9163252a45e440342a1aaea555a14ac29505420f523a3c08d0086004a0fdc68307260c2c342867903f51c4617b94c922691bee03784968def1c5437180548b131db42c487a68ddf180432a46d78ac218b42d646c98c824d72361c0472bb211f435d88128d831c5c04884e48027004c8b34695802657ba2f3c0132c6d15560098c348a53004ca8b450d802653ca275c0132b99122e00994ec839b004c0e64463802627d2221c01313710ed60098ac686bb004c68a43538026) (ReplayFast.packedGroup 6 0x2a8a45dca2912462bf2457c6150ad245943f185c2912f0e1421c42bb857622ba334c1a9038d143e390895e833f0774008801903b64c44a374125906604920bfc1dd03c2225a092ca7f11760494417801100462b2c1ec838b02fe070455d81371056067c30a91650ef219a44e48b730a1e2aba334c61522ca1de41c583d90c8219a44e18aa9023a0c1419488b911ae169a334c40d0ad20e2c1ec868900321e4c4d08435060a235c8b195390b96183c50c89ad044647ca0cfcb3513621e4c59e417f95960e2c1ec8125105e05fc59a89ed03ba077c4159459167a23543dc819f14922a9c54c417f917648844e985690d1200648f9817f0b2e166425c84bb0fd657aa0bfc8bb0c8248844178acb038e274c4e8882b28f21a2400c91f307160f6449f843511b221d42b481890232066c0ce817f08ca24343ef87e90b8613440a0807702e905fe00c801f01c21a3c34081dd03be076c39f84e5055a17f41e382ed2bce0c047468efd1e7a05fc15f866893a315a40c486410d1e1a2434081dd03be00640ed801f13a2165c0cd819d01c247cc2a884bf0e7e139415685fd0ff60f1ca3c82ed2bce0c0471f8e6301d63a324e9c6410032008c9e2965f0d9127463448019240d22ee41788bb038220ac4e88acb004600640b181dd07b20e2c49f843511aa457c4c589d313e22d3ca018b55033e3d043a580c5153a1ea45a590430f72292a4e9c3d9133627e24e8c0230032058c0ee81e114ce274c5428a7715120f7c73987b902a228e45308383256126767ac89e6927f102c2068a04917720bc5b289bd11762b2c415879316d922ee0e3899d14ce29dc49f8a61117620ac54448bb880e184c0ed87b5126622ec507493f8c2607740f081db084a20ac544840d1266283c45d87a92ad922ee31b940d27da0bbc15d898e824b20bc34081dd0022008c34981e10aee1e9c09e8a65151a071c49f8125084a20ac55d88bb0c1627444ce8a771512558431b88791126262c1c1941727d927461c5878514bd22ee0ee81e1150a27444e183e3202a05041cc8376824b20bc5328a8d038e24fc0928abf07be1e144ce8a612ac227f445d4abf905e299454681c7127e2a144e18aa90c1a101c5164125957e2a144e1812515512afe55f94ff13392afe55f94ff13412afe1c5894f860a510a49fc57714ce269c568894f0c1a1e1443e8911283a2afc55d8a8f13fa0c1449f4abb83ba0784212815d0fa60e02546ca650022008c2bb813d0d021a4c41787a7038229fc5468ad10f0a424a556c39924592a3654689ff155a20ac5b94aad8c7e102c1c583d903ba077c346819f0a5a23545548a59154f108c8d74a8d951a20ac5028aa1881a2a0a546c40b1507282486a4a65824629fa52fc3992101296e52d8a5f211212bc8414a5f894a12a48424a5b9fa23f3c2508fd294af01f40be4a4d9062071a523d111292128f6a488b22929f269c4a78aba94671e5c8b24a2d87c64f4a50cc5bf0b821ea40a092989413262446f868c9407191ca9849fd870e0e2453349f58022008c0f081db06860d043cf813893d706243fc84012321276ea33843893a32a141c58ad093730c14a8a4125870a04922a9c42304ca0ba40c483fd07aa0c441898553015602c4013452f9f7a3f047dd8fcb01ee40221e5c549194d0a8e05280a31729041e15183ef0796041c9f242a3937210748ba82a31d71121e3028bec877b0ef47eb90b102e6419a1dec3bd1fa605c483d43bd82de05b47f342a3890e193c1de841d137209941f794c3020e540415183470d6a083429782332a361fa496c452f85460d1c35a880d2322540438a852f0e7e0c7c05b81c8841b0ba410682e2890f20cc01943bd84ca45fa198c549186d040e08188690cad0c76a3b87ee820f09944dc83ef083a041c3e483bd07a9041e4dc841d04ca0fbc0cd831d22ae0cc41ea818b020d036624380d8863b0c7420e8265008626e4a808233105a467218ec41d13721c840289175066a0994021950104661c54790831c938f1b643f749b9879a0fbc01583430fd21e7401587ff0ffa093ca37821900a9238e17488e3063d255e00a800b0175249ea4c81ae91db185423291c50be6165a460c6110146522a2bcc73d28a515ae3f9860b114d14b620582f52996540a193c6350a8e120429d4213842615e460d42139ad214b46b9854912ae355431783271182336c214856b125624dc109898b11be35ec206881d0e961a3469283f928fa35b430089271af21fe431381a711da00bc63e49278a5a35cc193856b126e237c4ab8d55042635ec206868d1a4a51f46b68601125a458c4608cdb2b4657f439089268ad735a42968d73061b152432c4213926e237c496916311fa192c4608cdb0852255c6aa852d1ae635a41938aa3104e35e430295a32a721c843508779124e10e41c1838b1a4a51f46b6877b04260be463e92d51abe53143eb831f037a15ac1864213864e51f46b687210a5a35cc30287f30c96230466d84291ad22a945518aa11d4231f496a8d5f298a1f5c18f81bd0ad6084c6b74927864e255c6aa82ef05ee31f41fe918e918335a42968d730a92255c6aa840905ea249c6bc86591256262c7ac88c0924f14b46b989571aaa0f7c21b88e591ba240432c457992ae14b490843278a5a35cc4ab8d5501320c9c60d840b0af235a42f3d4910a9246122cec54f0cb1)) (q (ReplayFast.packedGroup 6 0x2a1654281c116b527e6223830093cf279c4fc830095df181421d49f988562db24f3cacb060210a4202819f2ba60bbc21b88d522be26864fc8815134208444f34ae58c0a4ef486a4ae187ee427256ec1df03b60ff41564ad9a2be262c65a93d91e812106320884095ab10a44aa4acf839a2b1e31080a922c92b0e3118812957f037406d802708c656a21b8c255007e093a1b6c37106da0f5255dc31128092ade345874286271f1c189837a8bbf183c26a85de955f1004b084aa7801e002c0b34aa3970643545bf4a05940a0f3a54fc3dd247d2a7683e816d1fd12a66570902694f306a471444438726110a4d6c54913590a56015829493370f644cd41958c1a0652532c18b2aa10fb637083ec94bb1a6498344b1895a12c2426c3c1109929561c396488d8b1b147554a4f818a3f02519c61f1465120e32484828faf003c3eb467f883619fa486c6151219258e1c989628f43188c3d042b587860ad2522c21317651b0628286c0947f0efc7664a398e6a517a51ac4bf26a50a2e1f0828a9453075462f42c38fea0b0a175c18905d5110e2118442923f0f6448f4a2387b2512250dc6ad2b2d283631a950885030e4c14041ff8d5a07fa15ac3d1056927ae189877693bb102c01749a79062073a485c59b25fa286245bc4090b96173c29c88b712160e9ca1b498599a619524aac7f92ae523ae0518a50915b10ac1ea45e7881a0ce21abc35728b111061c283052b5d1086203862f2481072e0e580d501a6273a0e5ca4501a2279a0cfc82f0ff211041ff819f2322072c2238984833f10fc41781d1153210a421284050842179c0cf8a5490c31524abe45e7905e2a7c2108b61006629e456183d9149e0e1417a843111aa262c514442188820ffc4d8882f0bce108454e45e788820ffc4d88a98888320bc008801f115a02e40d089eb0882179c4d881ce8bcf23ac41785e714462c4c527916916c1179e008801f115a02e44f584411472101404c8861134e179a430c011003e22b405c89eb147210144aa886110ca262c46d8a65215228d24aac011003e22b405c89eb1472101404c882f13ba29944cb88df2152286c4aa8a0c94532c4c7ac8a4e93bb2d845918a5d12ab15244aa48eb8022007c45680b913d6110441788ea8bcf27742f38ab6888310f42204a158b3615d24d6c2f301aa5822456c8ad105e26b44568a2908520c040b449a7905e2b0c50a8ad5156e269c8b489eb085228fa4d3c9a7142a50c455b4a29953222b641788ad145210f454ec9eb03912a6641781ce951f24c421d4a8d9d7e10e253fc3e31d1d28a60ef81db07ea0a9422049f9a92227e2456c18b0ff222b20cfc9eb083e067c56582f516da18c454689eb084a2a3c551419f93d6107c56589eb083e10043008b2f084a1e5c0cf89fd0c06174c2e8840505ea10e45518afd14fe235c8c483052b3628a252ac42914a92a3e32b893711be452a546c549162d2a26302895e93b718f420283b703c2076c92280d722be276c46a8383086e48541ec8a7f16ca20341a14a6594ca2c5a542c86b16b52a0e3c1877d0ced284e0f081db07ee0d024fac3f7072627d2502c87b125a3bea4dec7cd142521ae4358b6483bb07740f087d306f121ae4de812514ee27d41fb83b7085e04944158a0510d506963bc81a494ef0e7c092486b83b621ac5b64a6f83c2076c98e4a6787224e9a502c1dd03be0bbc502947905c921ae30991212bfa1de446b886b068d29967ac8a5494c30d0c395834094730bbc0b4416383ba0e4c0b1837c945f020c7fa435791aa457c4c5835694430f7ca2e8806943b2a0c1d69442942707740f084272ad9283e319924693af1814a9c49d3994a10d24d8c18b14710a861ee82a086af2d541ab9402935b27ac0e849498816101c4eb428387f2067a13fc6050ca9069608c964c833f07840ed8133069106764c58631103905a62208acb033e1fac0ce819f08820e7c09281cf03a20e644e98383135a05a45328a39034206944a4828322ca283c551868f0d021d0422089b103b6101c182843111aa09fc5144a0f82d229845078a8514ee101c17b86051cbd0a0e0b4828314c2283c542840705ee181491f862f14dd0a0e1418a1315322aa417b812315e50a0e347868103b6101c182828305ee3dec46a874104fd0a0e50e8a83145d09fe1418a2106463b8c76f901b04fe43224a4ca79153e2d6c511840705ee299c8b289491651299e54f80190046076c0b38b43029e419484b8323215d29964d6819f073e049453349ad833e11041cf8125039e07444f588271359067653289d3033e11041cf8125039e07440ce8a3914cf110441a4a6593a6067c220839f024a073c0e8819d147227ac4d6c4291359297e0dc833694970fe4b274a3d8c0a4af251cc7fb085a4642141c283221d2886835900d050e41da50cc627144126c64d88aca93fb27f4530838b151d281652a8a2905e22b2a4f8c3a1033d110621f8445088251bc3838000888311044f8428385060a1c14290ca85074084141902a93e3077c0f083d513a7004400c801f031202e472e498583be07841f896052bf60f52456c41f07ea46420b1c1dd0032008c0f081632b0e059a147c985131222b446f828f075e10ca4e8c4071291272651e8a0493871cfcb0249b185ee28a24d6ca2916da2c5c8b48a54934307740ef8019003e51e407082ed0846) (q (ReplayFast.packedGroup 6 0x15ac4e7412787120a82001c00316cd001e44488491379000e41589c9106620ac001866903062b34093844d089e15ac20583df000e21bc493400783061fcc09388630c1e1134227856b22c6102c0a0814b11da27d446a915f2922262c58583df1082001c58748ed8306049c226844f0ad621be1c58805966204cc540412788160f7c44388d7036210dc0cd866708922014093912701de40ba402c44b226603bc818412785de12ec527400788ca24343bc819b100a1c8496040039056279c3f98183089e11340018ad70832001c4538887152a2ae2003c9a90c36183c3058ab5157a276ca78897d2b622b02001c82b000606a40938007038d049e20587f30306113c22688cb114e235444389f5024e06ba003c60b1662183c30d840b1056000c003888d035e3bb40a0812713ea23544c5884129e2524458741278892112c0b8908b210e12ec7ea400788162374450868d150215cc9df8a968007279c3f981830cea001c001844f0cde113408c88ed136a27b4443888922be22348b1856b10c6212446a89950c1e276c20588a10d1a049c4de886f12d61efc9f689cb167e2a2c45a8b5093b726a455e89f9156a15442328223016e166c2f98a170ef2526c1f4931a936b279c0e289be91db279c0b6816f13b611140b6816f13b6052c0a48141023223b44da8a91158222bc55e8123072629a2457c641115d26d63f98183089e11341ef945911aa235c4c588cb0ad617fc30789f11082112422594f108ca088c4da91251fde15b405680b300d2009a4f8d15f13f923b60b7814b028204643f98183089e11344f8856b10c6183c4fc83df28b223548af898b11da27f659f8a95161523b64768841960e2bc442093ec93f32af44768ab493e305bc0a581410232263c46b89f515ae2b044f88f410c82048c3d492d3157927d61ef945893e326a45258a6893cf1fcc0c1844f089a184c1f588cb114e21e446a897d110e4a54aab9203100e491c08c877913ce27b40a5816f28b22af4b268ac093db32d40d7840b15ad279e08c89e7196a2a2c4638ab093cf05b40b7844513b711242259117222612ec7f449cf922e26f24e4c63d0c7e2c924e1c779197d26f6227844b029616b24d9c649278926c61f7927e859708541cc84232b7e0b2c17640d1936203540688c369363340c0698c0693431b9c026499d833656ac09e48b781aa10242a4862f116e490421d83a727fe24aa4c3c1db0379260618583912a8633640134969a9ba1392105c40d0fea096c1ed820a86af108c10a82e506ae0f241c1831a92bf2a8c5bc490b8f2e2abc9b7890a92930c2c4c0493f8d12173c7a348bb8d0246ec53f486b8c1e1152431c44d089e229a410c4232825204e1ec811d2aea064a2eac61d29fe45b408c8987180a4262016d0d5005a261c2ea89010ddd186630c88128e8f40d454c4709993631a45c693df193d1bde021944702711bd617c8ed083ff1bfc0f8915703fe3a74134879100a91a4e21182fd072a504a13cc41b05fa3cc4a0c821507921ea413c82e48d1f18c43198c408d13105c2a4875524651a0630184548cc71114083455387b65862293c61110c5122e1e0919283db25a40f6432386464a040f6401180222b3a231c011158d110e0088abe887b00443a343b580221bda1aec0110a4d0d4e008855283f700440fd431f8022198a14cc0110de9004e008801285070044a5a42818022122a0e6c011039908c6008829883df004423141e98022110a0f0c0110769077e008835c83bb00441a941db80220c7a0e5c0110501067e008823082d300440f74125802207a2060c011018102a600880a880c30044030405580220152013c011004d008e02e92e680230494011801113e20742092c19f002205a40ed81df07fa04941524023905e008a0bfc64123950496008868f0d020ff405b89c2804700440b4868f0d02077c01181e103b6049453b91f122ae284c8bf879f1041058e3e59480803f0e24522401993664852008c011033e2d92008c43d02fe193c21781cf02fe10bc327819f106a072c0b1842902fe0bbc00881df0032007c3fd84eb137a10bc4fe843911ba24045778b168397591c0bfc17f0d121a04349868f0e1105fe2238163033e0784415812502fe2b445b98a8513fe072cae9839f0636084455441cb85f2058a0bfc19f10560494177843d10d62bcc49f817f0396182c0ee8b3d0f3e0a0a0eec2ef033e0f7c21b88d522be2bcc0b183df134105fe21e83df05de067c579882b127e10dc46b9163088e049443583f90cca199c34786810022077c00c81e103b6007c3a0839f13ce0d0445d84eb033617e428e4163888e067c0bf8835033e058c4fc82ef03ba2b2a0bfc2ef033e27e40b1817f03ba10f62238aca83bb2bcc4a481dd14b227fc55480d122960524a6f41dd90d62bcc4a483df0396172c307860b024a2bf49e189ed0a5a29220e5c86b12be267495e417f93f2111c97a89b107fa07420b1c44702fe058c0e8417f888e27e40c483fd02fe058c0cf883482ff1fec213919082c727e40928393142605fc1fb81e103b60d0c415819f05de27d40e0819b15962b740b181dd087a0f7c0e5443d94b227fc4ed8b1c82c71f7c0b1417f824a0e4c00c843d02fe070c0ee92ae933b1de43908add033629bc09241cb839624fc21b88d522be262c4e48b55133a273a579c1c110d5) (ReplayFast.packedGroup 6 0x26644d18425075626a441889c50fe618144168397139621243d493690b5a0f944cf48498c5a113c225951310c621241d8940e8b5b26a41cb86050caa18143f98449089e112c226892b125a24c4465916311ea201c3bc85ad2b8a26aa2d6c449089613e67bc88911ec10eae00380032a09086e227844d0caa16b449583ab0752232a003c007108204fc10d89af159a05040a784f9120a18145988b67080248dc4138aff0e7a2dbc515840d05ee42a446e8901111e1962482c62d120a11242258655126223d4ae289cd0ae62a5c9df8a92939b26dc224844f089a29b45358465139a27667b090c6939b11247b249058c5a2a6c21289b714e618b4227844b0caa24ac48a95130f52277a27cc62d089e112c301865512562454a8987a909f22af454d89b7084a277c53944f98c06195449591c109f20264a3e89d9136e298c2128603136e0264a3e865512564704225844d0a9a02945088a7110de241429980c5139a28ea4ecc6030896113454884250a9a029450b8ab910de241429980c5148227363a591d6936f0f641c585ac935f001c420813f0436247600181ce91f71de48c445ad889e11344c283b10766431a10dc14f029605043168449089a0fcc0df89ef13b2188410d81a711f6278c301854d09f21954052892d0b5a273447e80a904ce13cc39082ff055523ee31083f30436069c20d844f089623ec32c892b0b5a2454054951309c21ea41ca837b283203941e48096843718b404c84f913c602b4059821b11f715244f4421b8836113c2258659125624541ca95130f520dec1be83110436009a2d6c44f089624ac48a95130f520e54a0f44f988921134301854d09f104fe42089bf027e16b44fd81bf1599223e2a48b188b5b2104225844f0c5a16b4424892f0cb21954302888f104e152458f488f800e2cc4420862d0896113c2d68849137e264448e88df16de1034796868d148a15cc540413f8896113c31685ad123a223c0c1813f035e0ecc47d8605196a06b44d789ed10622dd24d7c9af01a620a458f49af904e2b4a467c4010c4e1b0c50c804b12e611f435b8aae800f001c420c00316ad001e003844910823d8400388410c0218dc2bb85a1089626dc7bc88cf135e392a4dbc0071082180431b844b129226be32a8449089e112c495892d122a243c2d6816d0b0525267bc84bb1c95233e03496270b8d23361c989489083180431b87f5089e113486344f99c4213d2003c0070006113c225844d09f226dc4e589990c5a233c38687a9125652048e089150e9616b40a08e85018a14f44d744f989f221044668a0700062d8c316860b089e112c3c288cf0e1a2a2c3d4892b122a16b40a0814f156210944efc39326d123363058003089e112c46689f30c5a1e1438689d5125624542d68141029e258c4ec4905889611342a480d50ca6241429a49bd8a922ae2467c44f0896544c8de870c919b06fc30587850892113c4668583121e24b43868003137a29ea466c60b0f0a1fcc001844f089611344678a6914f60f7c31686ef218e24ac49b83b1122a237c46648cf937a18b446786ee937b000c01948cf889e112c226892b126e245446588df0b5a0ec41d48141029e05bc21a896315212106001844f089611345ae8b75140218b4377892b238224542d685ab02821ea47429481018a1d2c29e8b1e89f31124227844b089a189c20088410c5a18044138a07119e160c2c081190ef2069c55781bf01321c8456b86ef125624b449b891511fa237c2d684f902de2c1c21c918905ee28da467c90f24c52106001882716c5001e001844f089a060c09f8639029626f4420891d1092223c00381af0766233c3008b63158a20a45ae4863889e112c4314003800620cc56647138892113438949db89be015247dc44f0896276a0d2d16310f64a540d2916c91db190496948cd8b5a05bc21a44b5800217f2001c00315be12d42a38b18896b20ac5b7840d096a27ec4768b18896b20bc5b3882b16de1fd40018adf089e11340e089bf11f6060430989df168e18dc46688f50969277e309856913be512c1c48aa494a3125424b8679001611e2527c4791219292603991f29427184451649ff940223b458f49fd8dce0d2a3c2c449089e43543c2926c91db034c47649e780fa3fd24b5c7a90b55218e431937e896b1124225807d096923ee4df89e7166104fe31c89bd027e58b22f8c3dd07164ad49014003800617c447d853f0aa22bfc4b581c1137d247e0a7891e8007000c4fd49f988da50f2124c249048e13422f8c5f1105e2d9a4f3c449089e252e306811f129655822f8c5f113ce272459849f18616367a4f3c5f113ce20ac5b749e791f6184c20689330baa2bfc515879301464fe45408a5105de1e7c3908ea08be326fc00181c113f5175623285d50ef25384b2b87210be249224efc40d07be224c0d289d293b7218c48b85ac91f720ac47d49cf8ef2202439094e09393184c224844f023e252c79a49b5a796555a47dc833105e000c5698ad713be2ae44da863b0fe61124227844d0302184c46588fb139e2ad42a189c8939f184c227844d0fe60604465887909ce0fac3098e97032e026408c811f13f1272605184f4936b07044d4496b88921134a91861114f923b6225844d0c7a47a40d840078c7e10640038eec90df112c22685430a69000e4178002908318e40c1844f089a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55848b6949d0f5a1d344f6c6a112cf1e2c4b388f693d31ff490f49e1838227824f1c26505f2514a4f0c3df13b338546218211295235ba4eac40d0816311a4e7cdf52922310a4e5c8a10d1a2ec40e58ba89393254c46849c580fa55024dfc9a3100a343c415946911aa262c70a8f591be90cb619696628007000c541408b8006022a4bdc00312f526f60018a288de3000c378400980060022421c0031085234600188d091f3000c47c48e78006239a33bc0030ced23de00188f6906f000c41b483f800620fa4dbc0031a5d26be13381ee9347268c6d049ab99722a5465149a39066201249dd38b01fd249626386e7294d20164028e0e90df458c3f995a324c2174c1454805a4ce384c43783df0c0a24ec40289a305ee531c6f08df5124a18bc5779241125a24dc203916311be084c4eb84390ef20e2c4b78d469347384c43783df0c0a24ec40289a31bea32dc57783fd125a24dc8b188df2b4622843908213135638542069619086a1a3417783831a8e28fc18f49ab9142084c132818b15c2351c1c590d50872380c17787cd1ec6110cadf49a387be1814492cdf51a1e18bc492486f90de3682207c40f137125bea6283f906160e4c9f1837f0fae0a044b6c1db173d254617a840904b64b8c794493f85ee154a49dc1d110df21bc7074909ab3224247ac486f905a24ec7098805037e21bc226896d10de0bec1f88be3103e24b449f493b905a384c402893b037e25444b6c53f0a9a153c6a38be31bc237149ef85d51c052546302895117ca352458a893e92a318c432b892d10f6351c1e78be29277499c0df893b10de24fc496887b22c63a5c94a916d293a252604c81190ef21c84680493f8c0a2bbc32b86311bed21be65b886f0c62385249dc605173a2f943448bd08573152449f4105820a0ae407f4805900a073a48ec389297d24164e78806911f000c1f484190c0a195c919892b125a457c4c59163152a3d04b1f88090ed61b343508725127521bea198be290c7207c496484986163cea420c0b70d4d2016402882d1c2920167078e1318862014302904f2ca235ba402cc431a1e0a6c6fa47bf973e009a3c2c7a90cff06dcb14867e81af135492280d70eaa479a397c19f29011cb61fb81f106162982157c2af231119ce08886728e2710341ed8f5905e24552339c07102cd198e2a087552c1d18261858391063515e613282f90af1113e0958222889b0bec331444b8dce18221aec35d138911261ee953e8007000c2248191120911264168449000620c4396867313922cfa224c8310e5a21040018607089e11343f98181218e1c4c2bb84490896223c32c892d1262458c47a916d2b8a1de4420862f0c5a26bc587471380062104303854d0e251cb63398b75085e26aa33ac7d3036d19ce42080030c0e113c22687f5030218c4863466f8f3e32fa335c79f118d18268e5849d00de3a122d6c7cf0f8a01522c0c5690c96170a2a2c409282114ae048802689f30e2c50e43ab8716102c52343a98c9203040de421b9412568a09fc0ad0166009a075c62102b6030405489f8800f0f7c3028aeb13ad000e00389bf123a21040018b470c0a18c43fa844f089a268c09f90c707623ba43d48605075219544969163100e1de449888f512564704224844b01d606fcae289e1043627bc1d589d5073a13e210dc62122c903ae224844b02321cb40df819b2b8a27bc4f08cbf13c63d84737854d129227a40758862827f1fd430286310892113c225844d218e195449888f5027e57145598f611ef212dc4de8f8a827f181422786310caa24dc46f844d0fea431c1d4803907623ba49e786750cde009445087bf12da25bc4a889590c0a195449b88df125a23f449591c1089219bc335867328d216b43ac872f10de03b40614003800e2d1c0018831137e000c48e8841037e280420c87848007247442086310fea26fc0018ad30a562c0c301813f136e086c5008a8707060e244f88aaa8a57103431887f50b022cdc2a2811902662a1c1ec868d0716235446c88dd1912457c4c588751202587c0bc86590f52050429595b3140114ae5aa852b163d15163128449089653c45718b1f0a8a196449888f52b891606227844d0c021bbc39690c7126e04641d488df29ba10dc17b8a308007247442089bf00062b3444785810aee196449b88df11d220122c0c659023224b44878b310892113c300858280072b344df8841123a205400188490b020abc4e54581943218c43fa8449089e11343048655218e24b448789d9155e1de42c08b3093b3112428a8f609093247442089bf0c621fd4224844f089a28cc42488cf13b11826300860929ba287c1ed840d05ee10dc46e89010cb21524585472d8892113c300872d0ddd277e10e8054939b1b0455749cb8c4e45924e2c0c12b6526be5748b0b197e2b6a48ec00716de24744168acc935720b4569491d908224745a348b785ea22da48ec7cb123a52043a5888f0cb224ac8e089aa923b10bc48e49ab9632112c226862f0a6526a649182f122e1268e227844d030618cc863499f8ae2055409490a493331fe42b4879723d648da482c00303a1218e225844d0c5e14d2304c00310922cac3048af6909318043018aec8f0b2c7c2a489fe8b5b18143f9844f089a0bdc86383b1247d0eae3058784827f113c2268183218d001e420862d027e05040a5814f000e) (ReplayFast.packedGroup 6 0x73c344815502ba062404e8f6302b6021c0da83fd0366030405580970bf20f5418b86850ede19241b781170c0618842b485590b7e1654026852f05f2374c536c2b919ed1a2608b86030c0a0274318864f039e1a2469e8d8d07b20e2c206843511aa262c40d87a92b651a2604e85690c9e073c32483fd1535045e32788350c9e073c08b815502ba062404e8f6302b6021c0da83fd0366030405580970bf20f5418b86850ede19241b784d30c4215a455787210ab216fc2ca8459009a4d3c29787ef05de0e0c17c8a7d125a24dc47e88df087229b4279868894fb1a0421d8dd2822f193c0e78649022e06f42148405013a15a431885c30f52206c4ca898b12021a0421d8a7d0d112a6e91b85c303731ce439985ac822f193c0e7809d0c922a6c08b89b30c4215a41fe818900de038c04a85fd00564cbc94f41179ec618842b4864907fa062406e80db03b602a408b83cd0bfa06e434184631366170c2cb88710ef21ea43f1804d096e2a8c53683bc9547587c4c7899522c62404a9c86810876375254dc64f039e027431085690c920ff40c487f90bfa02542728733246d027604e8a8d8c02180c6ed4a8781620302542c5f50b7d2a0e2b785c2813b02742854a7b84ca0ff40c4899d231e0a940d382950bc6170c3e9877293cf099417c8a82932718c421d8a7a9023477c9c391a28373192406d8a8503b5027632781cf1326189c3fc8649031215640dc911b013a05540ad81b50a2200340588a99143214bc54686891536087e46787f907fa06243b7950f1022114a04ecf151256262c31387f90c6219240c481bd07820f0c20284291036039c3d48969155e1ddc39c873300aa1bfc10f8a871e2a24ac4c5863110361ea440e8a6d1532171424689e701392a1e5438510951b0ff417c8a36932706e488d88cf0c4e1fe432481890c9e15644c9815502b606d4288800d01622a6450c852f05f22a3454dcaaf0e660a4c27289550bfa15bc9c14a8d8c4e1fe41fe81890f1a1e543b7950f00aa139437f85fd0b6a1344b218a8c932719240de83c1078610a4073896913252a660588a93807a2862546cdb1013a583a4c9c6270ff2062455787390e6616b45438aaf0e661ce407386310eee015437f821f0a222a0c17785c5091a1fbc6d883831519087e249821f0dd925a61fe878d0f2a1f7c40685c52846120c38f80550926144405881f30559144609e80270156286214bca17155d09a613482ac837306cc0dc8a932a6e0a5c4c98aae852f0a5c51d829da68a04f214bc7330c4e1fe43248189143202ac4b4829d0a220a5c07185fd12aa01b4031856f062e2a5e1cc824c93270ff43ef880d0b8a120c03780e3253e02ac4c98a18952706e431387f90c920ff40c4826505f228dc5418a1903b615c42fe86c1155e2a463ef848295170c441bb47778ade1dda543c01d150b15c49cd4a8387fa5532534cd8f0c9e29a46c241e78156079a535c60114d52a0630286031bd529f646a892b0d1a1a0469b4a7b8d021bbc6e84a7785de57f2539cd6b1be2253c7004a7187be5862344cd870d123382537c94f1b3129b62a4854d1b0d29ae3018dde94d315747434a6380d21712530c62f0a822b9252cc48f0b81253e1c3894e948f1e9c35a929e948338ac9c18aaf0cfa2ada51dc017001604f251bc18904ca26740868954946313f42ac4a2b857620c40fe4a29a06643f4076905c943b499c7074a11a9925582503c82f057527fe110904293f70f641c5812308623e0c52b41fd857620bc0fe46738ce60b8a0f3c0b1004d07960f281e713a907f6707926703fa368450389ff196e385420688e52151113e2b6844e93b33a143b8cb9f03dd15d6091817884671dc4089857483fb383c50889fb04ca0bbc15d83ff0ff2281c6d08e15081a07f45f183dd0c0e28b44ec8d47285645fc6b780990712522a0fece15081a099415d857924ce378430186812c1e24dc3a588df0d1a351c3cc81fd03e245fc1cf87d72c3608ca508c1d11c1e0aec5088579140e287250fc171087128766d09267031238546f08631081a1a043019241126e0f6446f8d472296072c6b74a178e721ccc02a4a119422383a504c39103e20c2c504942a9423281c6878e15057237d2504c3bb19b255941338129004d281e41382ba93ff27fc65b4a018ea21d344e4486ba93e46ec43549ff85ee36824fdcd0f05ea36824c8d559132127e639095189393272498349e190da23e24eac83f11f1273e30286572372248a442c9a5110a43524e5c87b22b526fe2a7942e935707c4abc825290a318cc42889a48577384c15d89bf134620144fc882b13560bdc4ea90a911aa457c4e749ab87be32e44e589e111aa457c4d549f9900a0aec4d1882b196e07044fc88d710f64eac5f149f985ee57f470a49f38c16568a4f0c40d2bfa1a3417b8c6d0c122fe24d5c9ab17f1272e63c821117f10aee40289a3137e20ac4f0842f0576071c4f0818b29421d2c4e583df1bea3854206863b0f2620746448d47131e0e0c1fb884893972f9420689f3132e237c4e549f397ca24e45e849ef8c76322215dc9a3100a26fc41589f313c227bc17783df1ade2f8c1c482bb0c2628b40f88d4693df20144d1882b13de27ce20684071ae127be40289bf134620ac4f083df086e235c8b1887b11aa262c5a28e151ade37d45f1863b27da20743a88613145a)) (q (ReplayFast.packedGroup 6 0x52f44d24a7d8ad24332521ca430ddd29ce2a48d9094d31e644f28de52499297e2f193e893a3057c0ab832e930f01540738a38920715a42df807325a522b68a994688e5718bc26a85410a6917fe17a8ed4867732fc3958274839b17fc324818b17be57842b48cbf155221c419d81cc912315a4a2548718f9e2a923c6c26515a91ac602292928b1f1f9498644c19882304c0168c5086a311b426643498082480219ac18d2b19018603095d6865f29a40578026865b43bc1a89118853b1fec13288ac825f01ac8ec406180c2193c0978a030f96191c2b485bf00e606243fd86210bfa3d8c1fe8827065a1234197812b0152021c0f384e109c607349978595053a2242197c3fd14e6069a196c6470ad216fc03981890ff618842fe887126a204ac8cc948102c1087e3199420825f0184413864f039e01843e5864707fa5204241812f043e25a40ad93510b7e4c342f181b3130e069c0d9864f0ab64d2402585191b62384210fca990b8904be03087cb0906520421686470ff60ff40c4864f069225a40ae86b1025e0cbca6e81a70bca06cc4c3833526fa11bc25c821f0fde0cb43d3876f24a64c5a196d279076a4cc210fc6e307fa062419689e7262e087c3b1432d8dc649e41da832c866b0cd426091b0866b0204268432f80c21f2ca408647085a193c1a4812f0dc61ac40ad84830ff60ff40c4858f066a25cc90b804b269e1fbc1979662866b1f2c241842d0ff61c1c268803d010e04f419b83d5066a1fba2c7c64f00c20d24358815d12d21f2c2418191154653140d9803d0a5e0bbc7088549148a37f46c88d3f1bda0e2c4e8412f82ba25a424183fd031216fc98685e3034e06cc4c3812f0b1d1ac60ae89690f96120ca40842d0c8e1fec1fe81890ab21894a6e8aa3298a163c2da86e3155217f43b184fd13c5163ead08795062e297a1a4c7cb09065204216864707fa29f42e185c51d0a1b8c24781e7034e0d242ac858f2362012c38f86b08b1f079c1fe803d1206021c38f81f10b1d0d261fe8a7d034e170c2b785c5069229ac3c64a9b8a9e3b1a54cd481270e3a12543c39f0fdd27c61c989f094fb178c9744a7392d2073a535c73b0e6a0152534ca9b004d297ea8786fc946f07d417c80550e6a514a4d5c26529d10d26a6e8129298a0ff40c4806f0692021ca6146898f3246221a4d4c529ba02dc31283fd031201bc140808709c22734156873b0e6a015424680010ab60a4e28c8e930a39018603082930336193c0e7899f015602c4013834900c601b41cf89aa86930ff403086890526066c32781cf0c9206f41e081f106921fac1a04a318f76196250bc5490a9a374a358c47d26fa1ac435b94ba93f71f7c3f38344939b00acab5429380c21a2432781cf052620d2258c4e30b590a4e31396230e661ce42d69279142e286409787990ff2267c32481890526508c24986dd0502021c3f78a5f012d12ae7fb84b10956448a344c64f00c2073c4b4899f02b606d40d98688930f056c0608087012d1a26344883492d302ac54346898c4e588c39987390b5a49e450b87990ff2062450c812f0502021c04b8337261a1b743f740618c9e073c4b48061016e53743448a7d10691a26030864f0d1220d24b4cab100c124f62a785491b7d240e2f1857116ed1e5690b803d09991bf637e870300a91c7e21489868a230e241c58d2889e729cc6a0402d824600b2030c0610a150f0e2a48dfe853b0ab411d82aa852f2d0432c421f862e543a030c64f039e01841fe8627034e02ac05880c10c9228cc4818511052601bc10f924b03790a4e2e295a10fbe1f3c14b421f815602c406086270ff219240c4849300de06f41e1821f0fbe27342d9421fa8462a0c50b8aaf0e3e1e5449e41b98fca1712030c21f0336018432781cf0c920ff40c481b91476233c4818511053a0034024842904ca28dc14982ad037a0bbc47789e90e721ccc16880550b3e12341c18db109e636c447284389207189c3fc8649031200742b884830bfa1f7c2728733155d0a7632781cf0c92087c1fe81b9013a06f420283c300c237a42a680e7119e28ec5358559033614444ce8a9900920bbc156896923621ce439985ad0b8a47e43f78383053a13ce5348d9c853b10e446e8901087635046f889fb1b7d06e6ad981b9246d087e0cd821e8527189c3fc83fd0312255415683170e6615bc9cd421f8c9e073c0aa815b053a144454c81b30ab214bc00688cf036a057431387f900c219240c48de9236213ccad0831712aa0a4c10f8aae89e716d4029c0530bf90a7632781cf036606d40ad815502ba189c3fc80610c920ff40c485691ec617f404384d312aa0dbc18b876f0b7e1a1455785950e4228c422c804d269e14bc3f782ef070637a42a6860309e6240c47e88df125a10e421d8d94813b28eca9b829c80c3193c04e806110692ac60c4864f039e19243128569155202dc7b194dd02562a8c555d5b313661b9c5524aa9a88a28e2552c569039a16b423896529547056c0d980c11537021c8234061a9ba02dc0e780610d1229f23c6c6490f1929f68c4873d0c921f7c3c6c4830b86485ca8c4689a9ba073c0308a3b23121cf405b862507fa06240ae8155036a38ac28892172a1e2a6489494550f1a1e542668117891a0152030d1890ff253743128649031215a47b185fd09c2137c06080a900c2124c4d9409d8c9e) (q (ReplayFast.packedGroup 6 0x1c1c35c824f03e207d427680e52a6e192420f80870ed22af42e144c185fe0e841b7870725b2095412b806d03ea1ae43e9841b155a0c4c2ae87a68927038c383806105fe0e8441880df07e2193c260849300fe02043148fdd0456477435c87ef0d0a19e43418fe3065e54ec08582750f4d18a603080e30c9e037c249808100fe0bfc26087070742093c01581f103ea13b40e483f10c92107c0de81550ed2021c9c087ee8a7319e4869449385fe130438383a104aa471c24944c1a2360722249c707099a133c2ac8465092512f62fb8abc86df06cc0e4424d8792099caf240e380c2037c1f8864f05fe038c226841d06de093221fc3170f790dbe1329483039219240d98811098109360dd821704ca1bd41d0841d089a0bfc000883107e2520c0e4843f07aa2af4324836f02aa0c5c3b785bf0cfa1a2c3f791fb047208b43148ed681c7038c29c80e3049a018417f83f1097a1fa43f286ff048a19d405a868e8ceb0aa41528a6b07921dda25ec0e3049a018406f864f097a20c433a843f839210fcabd467585fe0e841f880652692020c0f99397049e0a9439d92a10776072432491df0cea15a44d240e3849a018406f864f100620b407187e50e0a1bfc4c3856f039206cc96140e381c607220c6c18d23ed200e126806101be193c17f855b0c5314bc25ec0b5015e072421f83a88927124c0e4424d80c20bfc41880df07e212f4382824d048a18a4ade9395055118a625e824d209a091437f87050fd20184327883101be0bfc1d0800107e2520c0e4843f0c92446c0de815b2692020c2cd8347007618a444282a90f9317f43b9c7170e7d1cd60f894cd22fd15760e481b32b650936327806101be20c41d0855d097a1fa438286ff049a1f940e481b326aa1712126c2ff00020fc42979483039210fc4ab8649223606f48ee824d03e207cc9028749110a02ec2cd809129dd12f6030864f01be12f235cd1c72546171225ec1c905fe0e8420f84bd0ad2512c35c81b3136656cc03791c724b2523412a46b98c9206f40ad867504aa523412746758c924a848ef85be897b12f4071853980c64d2a071c2ff07e20e8420f81b30c92062c96c825500da038c8ef8267098317044778abc897b107c32482ff074220c488d81bd02b6124c041803b03e60aa4aaa8a1b21a5124e20f8649037a446c17f83a110624b642f0825503ea471c95089a481bf018441880de88ab41cc879816f215904a68468ff502da42e206fc061105a193c06f844d24f20e7422a80e7097a06fc05b94dd298a28e407281290f920cbca6085ad00aa124c2ad84c10a5d124e24986fd2c5e1712260c49300ca171225eca1701be22d46ee8061089a20b40df8a63180e2ad455881410ce91156223806086570aac35c82a481bf0624030882d07e211540df80b70c4a537421f8447088a046406f82650d4e0a9439087350e76078c01582950b5a0c0c086899d0ad212f40af86f513d2504ca0c80c5123628dc3a581410bfa1b6431587ef0ef2164c28c853f065652a4af481ad0b9e181444593e11c010cae26085cf0c0a314461c8c11275a14e41d1890711720caa260c657125a22e48b1880318a2304491983a3065512f6562919f2ccd037e0308455088a111c21f94dd037e193c07284bd01be3d8c09589d1065e167c03a88ee81bf1f4c07294dd0982012401e80df0ab614263838256898304f44e8929a897b1154030882d01ce28e40df80e5088a111c21f94dd0c4a02dc0c483f10c9e12f47b1812b10e20cbc48185ed2a521cec3b9852f0ab6142465f848f0fd2133225fc5491bfa34fc0168dec897b018441680e7147212f43e787c50b5a29acaaf44bd94764764072864f284617148e384c10ab612f425f82548983146428e852f009612ec9ee445580c2115420e82fb04ca2aa40c4882d07e21114260862115021f4c4f4815f14f648ec0dd8353233a1ffc033415f8442057c2cf4a81942e2b143a58ab90c662a0420c9403246626543028603111a491c6b04a818c66285c560892b1502195a55ccc4f185e2ae2562c41d05f609940c483f10c9a0d3c15282ab034e08b414a8e2b28021fba260c64f0ab2285c03084c10fa6107417d826507e22afc911899d14f6553c0af83bc94f7099494682a505561ae439f8715282513066ee8a1700c220b453d874b098218cc32b892b1583457c92382128983377455c84c094f7107417d826507e248ec1a7889b244629ec4ce94ea957f099437a4abd8bea53f41ea4ab99e0a084a22ac4551ec60184554882d087e111450b80e514c6301c5598ab10fa62ad40a0837b0b3e508c2e283c90622477c2478ab7804e079c04b4ab58c66195c495915f2bd232d40698d06956718143018cf8956318cc32b892b22be491c66f87f119ad298e50b8a6110a218143018de694c330dc15c8c4e88ab01844168aa908aa34246ee8a6314c21fc4682802d1995298667d8d071a3a29846684a63981200b45ff48858ade53f4a8780548ee7005c03280690b8a1da62d687732a1d1a3e041806514c5115655484550a9a379c6168ddb110a34ea22acddd1552018441688511bba1a3c61684c108aa24b460787691899037e05880df0a5d2696ad287ee8d1f1a3c32b892b22be269461e4aa9837e0182552c3e507c62ef2551c305023a563a54cc40b1531213e0918653064a213c49b4a9985ea) (ReplayFast.packedGroup 6 0x175e31c8dba8aa718141ef898488bf0f7c1ee8bcc80af285c02b40298052210a22ec45f08ba275202bc057218102764e789230e52175c9cc4061aba236346d78bbd191a18c4760405d8712169a02cc11f190d015e02e805700b202740308cfb19f22acc20686310cae24dc46f868d114233244f88cd480c310240308dd71baa1b0c318860505de0bc432b8c99125a24dc8b188df2b4654e434687210ef23a8469b40618c5e01842a986570c0a327c3898dea8aa724ac49b898b11be3d640498ca0813b016402e8057013a33e45598cf30c5e195c49b88df114233544078cf5005a27c4664409d80b2017402b80611ba618bc2a9860507be02722a9c62f0812192464f83db05e2024c92088d50f96058c2e78ddd23821d2c2b493e70a650276204924105e2327202cc05d00ae018404e80590aa631746838d050c62273a2a9c6030c5e2fac49b88df0aa60f7c4e788a118ca3154206965b0d1a10d4212815d0f523b6c62945539a3a2694206868d13e2333a02cc6030aa602f44ba86570c62016205ece01017a32a204ec06100ae01744a1809d18ba531c682409d8c0618bc5f5892b126e470446f809d134a273c4b849a598c633744bfc3db2a7d250e030805700ba250c6fe865912eb24dc46f94689287180c317894317d60f7c1ed892b126e470446f809d05ea452c63f480387ee200a4b8c8a118a9250e20486030c5e2fac920892b126e0bc48e088df013a10d41c48c7c90230e2469246d19142291202ec05d0da233dc6f482b91ba51b46368860300c2017402b8d1b127e3182368c60300c2017402b85531bfe18c432b893711be024c65345538812180c317866317d624dc46f868d012631cc17a89f11021024e2048092817b0f6c178961881270bc4854405d8126575a02bc05700ba037c2a9405780ae018402e80bc80af18bc02e95d10cae24ac8e080571b160276324919922361d2c368405dabae0184049864f01ce15646c88ce50602250c02e910281271004324818b01be015c8cc880f2236447404992a5213a027450c49438eaa36b2467c3db12fd22961ef89a88e074eec7ac46d1818a1da2361c60514e1015e50b80568cdb339402ec2f31915015e06f805d00ae19b446786d105e6339205ec0bd0aa60ae4361466d81be193c180855921f9015e02e805701ca031406f882702c657443a58553087624ac8e087691b15154e6c9870319c5017606f8a1b0c9e037c02b805d018a193c1808559128642ac2a9866d0c0629b46f4466d8c5e10ec081893711be287a2a9cdff0aa6180c6e945538aa6329a02ec0e50b4220543e5953d0602156450d90e7220a1b544a190ab06be01743368975114a4cea361c6c319cd233eb108ce89023452c64046c399c6315c3618ce08e07361ca038c848da3321415c8c568d8718bc4e7469da4f21e7402a447d89c658aa05ecdaf19d2323ca038d8e80b3380465594c71bad015eaeb90c10c9e11f441a89a50e06241c31384010ff2039c324818b093e156406f8301142e272c05e8707012217f42b486c3098e471c02b90ef20ba450c4b8913e80af414488190e721ee43fc02c86d1057e1a7402b47038c9e20d4327855901be0c0429791b113a2233a23ec64903162694327855901be0c043fd842d1d0a058c38189cb034648d40d0803b219e066c2fe8707102215a42da84c72a5e11f24e5c0df0602193c2ac8a1714511c0e29786490316068c91a85fd0ad216d426784c90e0652e24d2c64f2bae073c6d8864f0ab2037c18089cb134a241c0418d171451286e17a82f718c127460cd8a32939736c4327855901be0c0441a89a51fd600ec51449a58c9e037c1808db10ab2402a4c3c15b26a1080e1408a18808b080c02480451431241e01d8a9291c3572c5528c66910b1f9c2e24869849e4b3c12a47d98fce170a170c64723321f641704811957a15f2407c15d0fb21602401d1632792272a3d3c1e703365012376c7cf0dd90a9e9028f6d054d1dde82980f31fc91da631793c086a748bcb0641bb85f606ec110835289e70bec13283f109e51cce407873327350b86170837c8e2b08840dd457d8ff615f237ac6ad18311ae60b890b88d63415487880f11fcd1a3e32c886901fd165e2b485970d1e020a357cdeb14fe35422cbc041007a165a347c06500d24f1233ac157157518a63ef859889834b244ab84c08abb07d412844f38d4e1ac415344ed803a003ca9b83a88983511c0b044bf8ffa29ac51f4493808258ca21fd3710b7d0c4ea4e880901c70f945d5406d80da018c12a40df81be193c07181c8839b00ac2f040e380c20c4c21f8493088a031406f883101c6073420e82fb089a099441683f10e0e130403b808103b6110c24186af0fbe1f3c5358cbf0d4e026425f80ff10ca24c432b843b0c6213ca260c8e104ca095412b82e1043207cc4718a390d5e0152249c313087e036c03082fb04ca20c406f83f10926528c353832b054a1cfc38a822b0c99124e21f831300c2038c13280dd01b6193c2ac8a17088a06cc20e83f10e0e46c42f0802b241a06341de443f8c92062c0308313083a113441683f1247606ec88d81bd0dca05548cf843f0ebd0dbe5308c06862701841d080e31062037c1f8864f09260dbc260807f09da1f4c20d81b7155a167c189855d0456291a276c64f00c220c4260808100fe0fc417f83a106de)))) (q (q (ReplayFast.packedGroup 6 0x180c328892d10f6028ca20886b1176065408c8d4d0cd63822155c2ab05520f2413381f303de0dea2a0c0091455149e63089231a3110d60f887351d920d1a1e9c3930f3253046f2812503de4da218fcc4f013a346a100cd910c061504381410188320a4204ec4150521015e0e583d3063d0026293800900ae027406f81010c8e209c6f987cb13a21d2c50b894704260e2420388a911ba240410085cf1bba10d42b493e6886b274421a88d511ba470448082010b9618142998dd48403195c3178dd28203037c04e85270012251c3ed810104021e5c1ed86c51bd11e5e06f8c9c8d8b18c406f8a8d11cd080620086270ff206242b488b50f2e28cc91b889d0b2a513c3a187170b22192448e82008203002406f809d13a2251c0808ddd0d89239e473923e8d8b1f6c3628ca11bae0bdc317923e8d8b24d41c48c751aba152449f41018d8a002404e894702021f6e20684071ac50406004809d128e149c45a810101be274421a88dd12021f6c6f58aef1bad1f6e04e80090a4e22d408080df13a210d446e890111ae458c46a898b00ae18c4b0f881d0f521d2c3ed877913ae0c346ea48e7930a0e24473494780ae0e3c3624935886a23744808992923b084c1088c2c840308046188d630c662472080c38b02010806206840b1861055e3e9842303120fe41c981fb061649e4558815f0f7a01540ab81e92b120804013834304d60cf2473c2f718e922761ed83d918d1219e205891c813b02740048d8a8fb7192421485690c4245942df85950906240c098934f08c6076c3f7826b28151b16327809d039d15d617b8c9c8a4f0274aeb4421a40634aa101cbb71b1e320c6c48631152504061c48d1e813b027400481bf01be32745e594311ba5027604e882d001237a204ec05700120ac406f8c2d193a2bec3188a17111e20c46f34061a26a327200fc3870ae900262a6806100ae0024413882d013a040410180c5071e149c05282f7003e219a101c09d07b6180c327911b03a2064417b94c7148a10846fe41019be61d2c413882d01be04040628ca70c5e29844d4410181be193c88d81d1194e18bc4d4893711be227204ec0df1916029404e8daa80c3153403080090c06080c0808a7b07b60bdc6bd8407248218bc6ff41018c06446c0628a7b05ee02940808dff10ca2a3a101c0610c0624fc36280610c0618c432b893711be23a4496887b2c1e1d2c06f800900ae548c5c8889d148a452c17794d918de0e7c3cc87db2a56036c101489d8426228466046c580c20024301805702ba22741ed86c4913b180c3188657126e237c47480df13e231ba362c6312cb6195c3d4893711be24d41c1941880c3285c004889d037e36b40048061113a25640528681125a23f400481bf0c06015c1c78d551e0a104c77087b30f5a2b2432785591b22030c3a692310d461c844738aaf128e1fa4362913e92b306fc06f8c8a913b018442ac64f1062074241cc97505b22272030c0610c9e20d40df800880c30184052809d17da50bc3188e1c80c3037c41c8061171221ac64748399502037c660886b17211f6e21482e928760f24aa183a88d0f527c554438f82ba1a1a13cc39504f1029e1ed9495075e029a01bc56f291100267238009156a002462780df0c0618c432b893711be0e3c610803717f50e3e06f86030c62195c49691631062298a004ca17071e015c06f86030c66002432b44f785fa20e21c7c0570c9e073c30186330cae037c827838e835b08541294147842a3b44173826d26c21f6c3af400985621534319893110ca24b447e892b2382457c3018dff16d6330c26a949101a64aa439580a5075e06b407f86cf09ee21540a3814300f63a044ac8008909b330c4e78e1c90730854a0c8379028220e44264ab7884649fa55ac541186d2ace4e78c8a95630e4c975431f87260c7a554d2031eea31c21c7c92b125a457c43d92471411041e1c78106954b0cd40134aa38e523872542c1bf18a1275674b8f751989029e7ba80a729ed214620b87f52b85015e02b89d510a220c4559485190a2275402b8a85105a33ea542c85113aa2a8c54280569547214406f89d518b62e64a188cf2950b06fc60187f119e527564ea860510a2015c5428605057220c46ea4a938dde46ec79249d590a2015c50b89d5105a37a24eac41713aa48ca542c82d106237aa4eac7551ba5214650b89d510a22a140528d19013b180c04e4a8590a2037c630485193aa015c428882d1502501c70e4a81905a29ee06f8cc290a3037c30186310cae24b48b1885114c629eca03942f037e2fb253dccc110d606fc5c84a71832a32c2536c62f0c6230ea533c755186d298e626892317f5298649591c10ed1291e68e892318c928ee3018a37aca2291250fcf3b1709286e6fe8923194d038e1f580e2941329147ba8c7c93ab20c402b45db8bb629824e9cbd517421d545f749d187b60f7c64f49cd871240524e5c087156d26c61fe8a088cc7180c33148138716204a293c2f70a4d07fe1cf81fe8bbf1fcc2ef49a98c062faa336ca1b0cd91da62a08768934b0f8c551433d867a27322f7c5ef1509268e40089a292eb106c4d8497181be28aa4a1c4bb25b9249e2118a66820f0bec08341fb884607ea2c4c6bb0b11148e31d852281171a8404541ab870a06aa147c3db051d238e1ee89d2901f102c49347138852238a18fc3f7063d) (ReplayFast.packedGroup 6 0x54044f382f903b6059a15bc19103761b42055c0b1015607bc38f4079904e0adc68c86030c5a19544978875125a23f449b892b03221b441268ccd071601e421c42b7904e102434694691a9a093417a914b042509363fd89b082f718b432a40798ff6237c17a91c10c5a180c6818a5309aa26c4666868d075e0ec41d988cb0ac6159420f817b00f603c407b80790ed21cac42c923101861c2c367883f0d4623e20b3c42d0ce63a12088c42f03f9040e204868c81ff02f430180090a9a040c07f81fd0c5a194c4969163104e322c4918daa8207193c05e82c112e218b4301854d0ca624ac8e080ff00121564aeb824d020604447c782b682231d2c1fe818b053a09944b8862d085a00246c892a9018a3a14088816700e20be417142b78c5a180ca40914308963e2c8998d9109aa14c4863905d083e06cc85c41038c5a54f467286030a9a194c49591c1086a1d2c5ed911921de0adc15f810320ba05c44a090b8849b180c4b8854d0c5a194c49591c12bae1f34a40874b086a0932279c62d0b463e2c8634435965a3642207c14f081d107e0a085a51d0a031439543d386160e4445943a7823204c4095817902821c7a160c0ff2181083623f85b0832b575c07fc82d017b03fc05e854d0cb224b449b887b11be08340ca837b07122822151c511074e10e445482f71901065610680ff085e153432c893711be06540c480bd0c9e0b0421183d306160fe43de81cf06f60e0c151826b156e00ac0f4834287a703fc05e843501fe02f42a68659126e237c106837b88720bdc66142c1841a03fc004842f03fa153432c893711be24b48b186030bae065405e82c106f60f4c31387f907f20c4a1e9ca4728d2024c662437b86f63344632838b2025083607f854d0cb224dc46f8195032202f420f83d30bb638a436884f307fa09940c48429298610e470e82ef13ce07c43fc91572a021ce40ed820c8bb7153432c893711be353c2e5ce7d04250f4e2a68659126e237c1e984f38712084a20fc0ff001210bc0fe854d0cb224ac8e086030bae065405e841f03762afca5080c50e961da461d441f832a0ff407f8009085e07f42a68659126e237c496890f0c0602f4327841f2b5a15cc27994691362099c3fc8e0c89e7099c686441f81fe02f420f84358716353a20fc0ff017a153432c893711be0f4e21c83bd85ea346a1d3c3db07b231ca1bdc40901261a3463942c197fa024c605426786160e440f883412a9247c2100c30b084a062c4aa826707ee543c1e940bd81fe10bc30180090a9a07f4b2d87b5032a084c00480ff04020654160842f03fa180c2a6893f017a180cb2d831f8f52249c63040bd87f21a0449b88df0c06153449f85d70cc651a405e87f90c4e0c4c5fd42c18c06153421781fd2cb61ed4109842f03fa180c2a685d705820c2c0c4965b0f520e4c0e594c1180e0c2cab283f903121094825950f2432054c0ac808713d2277a160c681126e237c49588b1085e180c2a6965b0f52103432785ff05ea0e9c21c8383039e0c2cab283f9084a412c90c815302b2081404382c1285603142fc89ca86271e64189962285ff07c44d542ab935e412a100c0ff0c061534340893f126e237c4748c6f01fe1a0449b88df11d2180c2a68009085e07f4b2d87b51a4a180c2a6960f0e965284340893711be23a46668681126e237c47486631a7d03fe07f8dad001203fc0fe820105560bfc340892b13163cb40ca8d550f322abc1fd87f921820c4ea1583930e324794a6642ff81fe142a155c201001203fc6d182ab2bae322c00481fd0d020294496890f11fa180c69684011b224fdc3908aaf246e1de4ace8d98855715345598daa85470c2c1c8954303de3cc2100c00901fe07f4340892b13163cb46aa80ff0012368c0ca90c10402093667281bb93ce110c55f418d831a04f20cac0ff2bad04163cc88cc81ff002407f8a2b020a20c4316854d109904160048105145606fc0ca81911476313a0cac1bf0c0618b432a892b22be313c90780c5157e0c7a082c0090a9a041415181bb17ca2e5431689cf032906ee5158efb125a21ec41889d4820b153430189710c5a194c496887b020a2fbca20949f023e20c41ce8e0d05fe1e7c21a4105925a21ec418810517dd06564188bf0820b527c35740ff820a20c407f41078f6a246207fc1bf01fe002451586030c62195449691630202298a07fc1bf001228ac30186310caa24ac4c58f2d020e084c2268603001228ac0808397189a15343018631001228ac32a893110ca24b48b1810104ca10741f981890012193c60783e510121c843538ebb0132066c0dd83d5018a0c4407f932300ee0aaa083c0091456180c0808c070c621954495915f0bb50416418854d0a8218c4082810717da273c5c841078c0618c432a892b13163cb4496887b01461a1ca20886b285e065408c8c7f0cd632c2082c8310a9a150431886030ca224ac4c58f2d020a29144358d78820b18c43018651125a0414083824d06f61c845f691630c060c4a1bdc4f3157d0aae2ac83bc849b21ac45d8d4c820b35941bd824d020a2fb2126c39707e2107c0c5830b2982543c092873f209605640a982ff147e50ac1269487010d04163018ba1072e18c4328893110ca24b48b1892b13160fc420f841729a6207407183130f52201c3908779155a0bfc1558bc3013201f4082437b8c62)) (q (ReplayFast.packedGroup 6 0x7f448086490dde2664684409381262374480842f04c207f477d8659148a152407f8dfe84c3188c0c5864913320982049d14b012631f2130c2611c16180421d8dfe84c318c415c86ef1bd907560558d791a320bd48a588dd120216746e581d31c3a075477d870d17da4efc70441d5885e07f40b1874b116e37f20e9c2b91bf904460ea86051002193c05581d3199a0e4c4f88261100a04444b187670c5a05ec630815300e224b4a19890f22c62e840b589d70ae60fe43128981027e1c843bc8d0905124f8a0e9c4090156139c30288010c9e0bd4a348a3d1512235446b88dd131622c4455890102f6074c402897113e2446c3248c6f1a9e03141e9874b2571098605584e70c0a20043278393061627c4402817b125a21ec487916302d6275c39087790d42030c130840d18ca4eac66c8ba50ae60fe4a6286250fae1a5468693e3027e0a262708561023233b428f42618c5a0f7c302923f2c3a0bdc77493cf14161ec43d581d78e1627220eac60503aa291466d946922a2237463e890102f625c20eac5750c0a2004217864f1142168c46e880512e22404180866d03aa2054a9e87cb03ae10ec6814209828258320ebc8a1080e0e24947860514421a842d188d707be1fcc1cf8f1d21ca43d435e820906b21dac42d8261136d075621788010a15074e35083df0c0a18c440e961f0cae1bbc3a9874f0ed61e2c4b08965106e254c0eb81d503a64c1ca0482f101de0a222bac6050aea331ca3488dd120210ec69045a3871218b420385528aeb101c1ef8605199a0bd41c4843311ba240421d8d3e8023191c6f987cb0eba240c00845658c2617c22b1c30507c2235c2b188b929ad158e3f988d511ae23248b18b5e8a9b1c84a8345418a36487423889da8a6321bc46b45278fca5202201c40307a91446b208ff489e7012c23c44cb821649f222fc00b026d10d62d4817880cf1c6c03340d78c7e035a218c3b100a91086324899886531bfc02a4197880e0f6c21888d70302047418281968517146c28e847309c2009a13dc125124d065e45c887b032e064c19283290ba20a1c13d828a87cf0e241f3441f91aa1764ae740458802189c9fe804487cf10348b543d3884e54b20ecc1d703b223221d9c63528350ec6211821507320494a6d43af8c2a1662191c3eb0ead0b06160849484170bc41c2830504150c4e88d815d24150bfe308889285831bec37191df05cd0afe0c483fd053908061fb82fe8157018441380791bce01e4055864f001220140828201042618140bd893711be22846c542978c9e20b40e842038d520c8a055c061104e0024082806104020afc05581fd0c5a0fe43fd942b0ae601e46ee82030f9a1d9c088948105b619b44e882c1247d080e0828202815701844138105057e0804030807900120aec14b892d126e458c46f8d8b0156379c0b5c6052b4502ae18980ab071606ec0b540ab8e4210e417785750c9606241fe829d231e0c4405543139a761a34160c40919ed0afe08290c0852f0b040bd4295823a047c69c4201820a575a088c7cd29021d9c372830b0316109c3fd9662820b20b4030c0791bd20a5c0308079001207f46af80ff8c62104c3da81070b9a3ba2030c29700c21fe407f862708020414088829504020c4a14ac29700f2080c69d88e911ba240450b8658840701e46c5411180f2362c08883d3185a2a34080411180f230b44cd8d3a820b0a5c00481fc81ff150414b80610ff201e407f818b084a04141fd830b28560e4c1008295040657d45348ae70fed041603c81050c0e2f2a082c17b125a24dc43d88df022223a469d40ff857e041408c80ff0c0e2df453c8bb681ff03fc080817b0df2307a15fc2bf0c0e2df45db899b174d0afe07f8101183e1b4c606429598f61e8c38c8343052a479214bc83100c301e4160864f106a01840df82be80c3002403c82bf057605ec495898b1e5a24b40308de71abe458c6c58bcb08be1e4c14b89d71a7632743bc80c280c3002403c82bb02f624ac4c58f2d1abe01e400482bb1bce01e40bd892d10f62f2c030920307e2220469d42bf80f20afc160c6051bcd0afe03c8541020230b2083cf2d029e041a155c56102f624b44878583125e21d449589151316534c7ac87a90f624da447c814111e21b5c9288176852f1034318923f1e2a00e4496887b07cd065619e826b004d04462108bb682130e4c42440ff979e04045be40c387ee062c212839306164f8c6f283432a1e530419e8125055502f6084891280f3180c00480ff085e01e446e890102f607f203cc009017a03fc0ca807905820444301817b125a21ec4138191057e0ebc0618cc112fe2822061ca170c9e15643e694810e96180c0bd892d22c623f449591c10c5a286c66084d50a660bdc052847f09020a5c0618dcb00ee116438384ca875f285c32785590c0605ec49691631256470431687f30da2568c3e68a1b290213543a585330732249c279816b0716447a15fc60302f624b48b18827057e180c0bd892d22c6149c0498cc0857f209ca348526856f1d2c410407981fe180c004807911ba24040bd811080f3002405e80ff032a0b0441383fd0312180c32781110c5a195449591c10ab2285c03c8265053a0adc0dd85cb057e0bbc0b380c501ba036c6fe87690e962f6ca4087df2232279c34a8810857f0ff40c4829d04ca10b43fd914b1a4e) (q (ReplayFast.packedGroup 6 0x1e743f4853710d2086434e82b505ae4dac19993510bc216fc041930b0082546206cc083010b00fc6b3405b8c9e0c6404e8a2b04c207441ce83ef0852062c383805b01b603740e6808103b614a424187bd0fbe549c2d6405b8e0e28ac3278319013a09840e8839d0c9210a40c5957b02aa016c3ef85bd0b6e021404083a9027209aca9a8346810b178426684cf0056141c27d405b94560c6404e84292af60554383849f04c2193c0e88831073a0fbc93c897129ce1fbc29b857d01020ea409c808504d6106ca1d82e3013208ac02d81ed055618c4126405b80ee1fbc3bc849f06320274130897109ce06a4158853f146a130c351850d0d1e016c06c8659125a458c5ef82d90d522e422bec429031617842be802b23de0b5a380c26d05d11be685c85a9226513aea6284ea8dcb08f4123955c8db714fc9248a9a89ff18944ad955b034e044c27f46d78722408a369c92d10f624ac4c58607226a3a5c63f8f2d1989059e1e4830b02cd0eee3868efb17b907de0fb8da707751b4689885a9216919ceaa38c768afb0864380825487370f2433941cd87360fbc0e6825686bb15a40c5861d0afa137c1ae46ab89c20ea2354d63f17d90b663178659125a21eca18964b14e1095e06e80db0852062c12b82d904a907b68a390df227e423436380350d3e07b2351d10721f243ec35590c48a1b449489c8e2321b50b6616c81f70a1914de29b8d528cd7533417145cd80821462225c0730895106e135904685572fbc66194311bfd0986214899f298a076c5cf83a883ab19f433c87dc836f2be47ec409d836e075401080931062098404e86050c020aac20d85cd105a19ac35442ab813a1814418882d1af203fc70e426183aa024c01081b70da220b41858831073a0fbc2d082610cd615cc33f86a30f5205ec62694d3143e24b2130c82d0616106c0558831073a0fbc2d0826102f631344968f3b05562e04185839d2982106c1f7818929ba543c092867e855730f4627817b125a458c4fb8bfb055658fa368c1d5012606dc362c82d183603fc62746af871247248a545cd8232105431685a1013a052c2e6876110760e0c3d493692c52486203cc4e700f106de51586af03aa008404988310c9e072441688b5036e38f2357c1d50042024c418882d0d5e313c53388228d5f098445a86a28d531aa46f741b78c0a18040db86a985363832351c6050c0e2e0a311c6050c023822130c6050c0230fa0dbc6050c0237ba010c021199904163ea91da8043024c0ea8831105a301c0108d190c0a18cc32a8623125a24ac1ce83ef08360c2c08493911749008608280210c0a594431986050caa24ac8af8d1b08323ba465a87a9028206dc66d40218c6620c41ce8d1d004224ac37782611a1622d46884021a2be283c66e841b0041188e302965119b5099e30286011a150756860809383aa333404981d50d5206fc41883ef0d5e037c4b886a3125624b44c5890f0d8a181c13381090c45099e68e80ff19ba030c3cf82671a151b165d28ba301fe18145cb80c30f3e099c5cd46af9742181c35786550c62346a357c92d10f650d463046a9905a024a351cba11df6343a049c1d501263392166c21d05991a2603e89c5050a1a3a343c0791a7507fe3ba831683ab07fc04981d50cc720b469645dd8e96058a2e5c4812b8907560ff81d48acf193c126862d1439112e225904529010c9e2408327141a1d2c2ee896b2901149e0fc95e284d33a5ca4e809913f107fe2b3882d03fd09361e594330b9507fe2b38093073e209c32781d11b221a1c12681112a7a07fc177826883ff07c41cf824f0a4e39ac0ff42698c5e57dc32a893110ca07c41fc864b085a198c43080770132094c29386db1cd609a43b146879b22193c0e8864b03160c0433686890cda0c041fc86870426087484e871d07a51a261a6953d0d0f152406a839f0c9e28c403b90d10ab643f2340c7551b2116ae3da8d548a47181c0c085610036148c2d5432d865a42e2329cf5917a9159e2b380930ca5198e2a480d50f7610ea329c6530cc636b2155c4170c0a4f3c3a794d30f561de43c093e302320aaa331c2b91b21194e0df865305722f52329c1bf17dd121e243865484e317e413845db90f6176c7068f251989176e5218e0a8acf024c2b380610bb626b415c86891062323a2edc607087624b48b1887b057226b4329456780c2024c2ed44dd91ee23442b384dd218d176e6ff85db0cc61a2465345db9bfe176c331c6312865176e6ff84170c0e4f3c6c88dfd194e0fbc06f85da8ca7330c70e83eb1d2e4a54403894910110d76239847106b9188e68d8f2d19b5054e0a990c28c071e7c2f8c56d025a4caa2edc6070eaa27040bd80ff125a04246b445d98a92340a2ebcba318c650c468245d18a9234fa2e5c54917a9169601d92b28aeb15246f6450b85de4eca1accbf115de2f62144c5491bf904463cf813310ed024e04980ab0222209c1448ccd03ab07546a742898c4610941c9830b07f61e64b1183430e6e1cc40929219045a1fba088c1110126193c6a68d1913e2102417a88050c5a0a245f6857307f2382430086ef247e24b41ed890f04ce3302144c607153d09862ce870d1df633c468593bf1745024e08880931a9a33340ea88271a9d075615c8d3e812707541fd842f031602ac3118689104e19b40498cdb1a36452c31880ff11ba) (ReplayFast.packedGroup 6 0x193c0e7804f0632113404e408ba6ee05f2027c0ab00b64304027816703ba016c0458a2b029607a43028101052205ecb2883a3125624b4109891522c615cc41688071c161de409941e9832207a43118573277e29146e58a0f23a616720f4c101105a3872099d2570f0a231a045c167009e06440ee8319013a22d40ab8623146d013e327805b039e059ca6281dd00b60c6404e8c4d17f618140278c4302f624ac48a81330d89013e1f4860500b627dc1ce84e706320274327882d116a055c6278c3d183618c43778039082624b43908725279e3ba48b1874b0d9a1ea4727808b0ef2227c027814106aa07a410b90e883d30c6404e864f03d1013e0ab82b105fa07a40278217041e0b9c44d90a683d30bf41ce87d724f21074a628625027e1a5413584e108fa0b9428e82190ab6539c02a41338c5a10741ce83f903120c2c2b987bd187a07a446381330fae19fc13580270f52552c9f841dd9062193c02d81ce839b4c3428c419f8cb61d7a0cac2d104421efa0b3c05b1ac903c681d80f120e104ce1858ab700560d0a02dc0ab06320274099844d00b6193c9e341338156077402d879f06320274327819507f206fc09994c502ce0e7c146819f068e0f2411e823f2686073441a41678c9e0c6404e805b03ba06541cf94c5116a06fc3cf87d71896076c0b38834832b193c0e884470c9e074402d879f063202741ce8603032a016c1f78319013a0e74301864f04c209b4515882d03ba09ec14083c90bda1c4c8ce91a72a52026431681ed1df6121a140c2610852076c13d839b0e3d09ee130879f0852062c29387bd068a0d0c3a0833d04d602e4013952929b217b43af871f2ab6094a136c79f0852062c324866f0be200040ed86ab1f8d09863cf8920832b0fbc214818b06160dfc46383431bca06520eec05b104e31ec418879f063202742148261073e04d40ee85212bae478ca3e813318964a941a383c91e01077602d883104c20e7c3cf813518f60fec4138319013a193c3d0873104ae09ec0fe885528fa04cc62593bf033e0774a558515068e0f241878a9b26861bfc11e83b50956356407f8dcc84c3016c4138c7b0f3e0c6404e885528fa0984290961523c60e7c09a81dd04da1c4a130c1331215095e30f818b0841094e10c86ff04a9016e02d80aa849b12a489b419f8fae25b434a4173a0023f642d48ff281b330043bb900a810b37b408f8bd480b70c6404e864f00b605cc042844701b207420b9c82d12c607440d994c513b1021604281bf01b325bc3cc8834810b0e4c185818b085207441f787bd03d2231c1a18de5249a00ac41c86d680b70c6404e864f00b6111c0e8826107f210a41cf80850c9603640de844b0dca067c2ad8a9b22323fd40b9908d033638420cfc39f0e0e0734a4084cd08ce52949d8819e839b10a40c582cf05a6530c12981f903c1021618c809d00b6193c22381d104c2189441a839f0f321f5ca6281db173e1a5410b96230e6e1cc41778429010a1e641cf864f0ab62a6c82e81cd07920c3c176805528ee271a0e6c799073e0fe44f28343033608f46fd40858c4a193c41a96230f320e7c51583f90e0e01fc3f794a509221f74042830f13f5021608c8213029e084c07f86af1b59016e18c809d0c9e016c41681d1010a0366a6283f90ff610a406d80dd050213ac29489fb05ba5202042c319013a193c02d882d03a253140428feb049902161308e85089610a41fc818b0ff6059c1ea87bd0c4a192c38380852ab6256c27f8113034e144c26340858e0e0e7c86893b705b61cba02dc319013a193c02d81bf298a20d43cc82ab0c9e016c0df88350c4a588c3988799298a0c6404e8429173e0e7c34a94d9042e02141a5831c810b095437f875e80b70734327805b03a220c45ef864f03a20e7418c809d089a095c0bd8099125a0a4c3bc808501ba06cc199855b223242e40b880d91fe902161ce83ef063202742148fcd06961fbc04280831c360b64aa7434b8472091433542ab81b603741cf8694839b0c6404e864f0556036c06e81cd037e531414088350a520e7c4f241cd8632027415580dd01b6016c316864f03a20eec22683ef073a20c4495892d125e245443a8707039a01dc040852905261de43f783450f5204640bb814f1af629146b485231ad90a4e3168292866716842b342ab8632027432782ab037e53145cf8835073e1e6434a821700fe4342155c05b06320274214818b0c9e074422683ef073a20c412b809908360aac3ef8fcd010201fc29480270f7a27ec1a1810b045606f41f682e685b30f244fd42ab8632027402d864f03a211344188bdf02f624b41ce862d0e0e1fbc3bc8293855603fc14942aba2c62f7c70e85db2c7e2e52149cbdf02f624b4487887b148a50d4339425797be05ec0f6c6d3148a03fc5f7405b8c9e0c6404e8a2b04c207441ce83ef0c92016c00081ed0f9e1f9414980dd03660d2c2ad85c104ae178c2f9808326161732149c05b03da1f943ef8319013a28ac130864f03a20e74214957b02b621a41498dd90bc10a4e327822b049b156c54d900a83db193c18c809d145609840e8839d03da03740d985c523be47e443441ed8002193c18c809d145609840e8839d24f219244b88429031655ec0ad81ed0fde1bfc38282b500aa0b8c17484df045a4d442ad83470b7e4b7c2f1829283db20c41ce83ef24f2))))) (q (q (q (ReplayFast.packedGroup 6 0x25c40df83ad06fe027432b892d1262458c432880710121de465f855b0416313c6ff8dcd01a61a22105c00700c232fc3128c97072e459403e815f026228ba082c605000e06fc62781051bfd066e03e8353064205da0a3c2d306fe001c0a388311afa2a14a148a0e828f001c030802110620e5c0cd8971145606fc3e9815f18a2082c70680070c9e0bf43498147233a469c48d928d2a51082e3198021083a1bbc495915f09ed066e00386591256457c0df8c5123b63802049c39908861dc4a0c408f88860b2a010c0070042024c047806104ce066c1388a05079e25c415d887b0bae24b4016859d15de087c1054271811e099c5d0419b9062066a133c021037e066a105c08f04ce10ec67e41d387b20b3a0cdc1d3011e008404985d9033619620e9c007011e346a0cdc93711be23a4672408f811e09c415c86310042024c10582f30dde37b441881d30c0a195c0cd8bd485e724ac496898b10f60f3c329420b804206fc047c2710572008404982f317aa008404982710c620ae41ac86ef1bda001c03087f50316195432c85d30c0a29cc6fe88e90ff2100414b88d7194e023c10584251ad10d6649b88df11d23642199c92d126e21ec46f83cf11d22ee40168bbc861b20c45e242f3882e181c1e78a2d10f21a040ce42af866628aa14bc0070c9e0aba138c0210126001c0308297100200b41f2830d075625c415d827105e60f3c19d887b125a16745778dbe85e71814400800700c20d645ec8b95125a24c406a82f322c621944e2880713862f1a138c00704e22f82186c021037e0c321d6c0071c150a5e14b830c8757001c5028bee86ff001c1e1436f8a923802199c40104ad0c360108093000e0b4c08188dd1bfe240418642d3800e36b20bdc12302f50a5e00388311c390a265c18a051889087e19d8cea8267001c6098061079e00b4502887b1882311c496833b0b3a30aa010c00706de013c099821f14a60a5c4b88c61004234642ec837e8043008468183ab05110a5e14b8d190c0a1fc468142978042266c144c83119c9087e09980071a3504ce0998e3d0c0a0ae40f08dfc8267001c6a781330c0a38741dd88311b5904ce20a8007026637fa0f0c64f134d001e027821f000e209c6a683df0c0a078414b8c6f05ee0a2460785d11a7e18bc21d9241125a24dc203916311be275c21c8779070611340c88a4507621f343ae875b08621c143f74289800e35343028288852f20b432781d112e218b400388271a9a181410f81e10ba2195c496916302d61a1c39089e2802337cc3ad81890ff63f1c27080108513572469f421f800e198a0f0c0070126391a003c007052d066e1998a9a82f7180438685610b09001e1698e470c96087c1ec8189105a1fec14480ab071600b41d6800701561814416864f02f6168c49689370426458c46f87cd0762201c40484390ef21c8433686a503c2066a1d6c491087223744808aef1bd9001e0fe85691f8e1384003428985a6209c10f838b19820bdc21c88dd12020a2432c42d392e2087c16983278c0a18b41ec80ab071605eca6e80b70aa624b449b8119075a22e48b188df064a202421c81e30e420bbc15442d385a6391c413864b043e0f64055838b29ba37f42a48659125e24dc43a88df074e17fc68c42d392e20c9c169862d1c8e087c2d183b5042606ec68443279c8e209c4b8862d043e0f641c58623130a10242038d190376084a16ec2f717f5087e0c487fb1c8e192c16e87cb02c6002410f8fc71406138498680eb130d087e413882d043d0b767238827105a193c0fe82dd01560c9c6c88dab0c0a0f94577892d1262458c47a88090e42066c22c84650b96360a193ce47104e20b40fe862d01560b7418c864f1b2236ac672860507ca2bbc495892d238224548b18327100e20246c187790e4211949b783ed016e25da0cdc1df07da066c586936f0be6156caf642dd905a07f441382dc843f36640168daa811f0f2c54d84650a7e1764204959b06060f5410f86db011e57b2248c2f7195d0d763778d98800f062c32387fb1f8e0d74b2b91cf02321de4003432781aa0c9a243cbed140a384a226c04f1a7e2eaca188c6e8897446c0ae844505c10e5617e839521e5109e9438dfc8843575464143ef81a624ec40c435386a60fba1fdcc29152a36f21f7c62d0a9e19421f6d6572a510eee1ec838b15310ed61c584090aa50b3e1c582ce8763192c1e943a38a021622130c7b504c10a2e30e828a820f18dc08342ab87320aaa1cdc60d2a8d0e0633e83b083ff062c3c640378f8a00da08ac11503fd0dfe31f888e86ab1804427434b8ff21cca1a2c99d0275080e3ca813c806b00d410142698a7e195c496887b22c609a419143338a7e175450b431d8e8e437a142cb7b2862308a074c0e920520a1480f40e9a1c603a488442d7862e0b5a187c57b114d0b7616e8d98859f18c416742dd85a636aa16dc70f0eb221b44ae42d9809e31ba169c7890e190b3e2068984855710ac3e6938e85270ee40d34291976a43545d7428da8061d2c1ab41ed83da54820b3c16716750a06213838083bf1f7c0ef948083c311c40f0427b8dce4cda138ccb3286237c2136c54917ad09864c88f2c847f1de4556421f8bf609c2107ca63185907b68b089dc83d304fc0d341dd8dfa1fba0b3c7f50d7904ce2a480d3043d02763198a6c80b756ec176404f80b6) (ReplayFast.packedGroup 6 0x2e1c17e80e8815b00b40148045001202a430286310caa24ac4c58f2d148902a6012801b176a03fc4b882bb17260f84054826d0cb102a600d8387060a104c00380610c6224ac496892f22be262c45c8875141e206c00f8b830f520c3410495b2801300b401480070152181c0578a05057600242b4833b0c3a0c8c496893d0cb101160568607008a00b401480ad0c0e02bc50282bb001215a430e944b064658c409940b3804225c417d83f110c63bea022c631008902be003836f10a502b60128029005a00840548631015a181432a892b072e02d416480b3015e224415d40b5804a0bf401040b3804a02b41f2802d015218143188655125a458c08080af000e018430e88070ef224ac48a898b0c62008400d8f0904f21ea40a085af0abe2172057c01b170102b600d80210c9e07241c780290036121a054c01b000e2fba04dc7f90e7a02a40e4402d805a18c4049801b00522f7c01686310caa24b48b1809b05222f7400d8bdf0c621954495898b1e5a02b44b884131dd20c144978875125a22e401088471726048c1c383e10116295c1928077178a078c17e83a10a1102b600d83328137006c0148bdf005a18c432a892d10f60f3c00d8bdd0052026c15d801b17be00b40e986310caa24b48b18021108e2ef4827838f12bd026e00d802917be00b40e9809b17b902a60c5842304ca0fc435383d5016a02bc18881db0e2a009a04dc5a100362f7c3188655125624544c5915f0042211c2b08bbd14ea0a2413c93f31e1100b6014802c8127181c022cb150ca900a64188025abae006e04d80ad00520114003806101520094157809b015a02a4012801b009e03fc0498d24804b006c02782d905ee00946a64093805201140038061004210043d092370e62049404940a9813602b42068029008a006c027897101fe34947b18021000e0184a6e812b03b6033405482650852006c02782210ba20bb432c874b033a24aa014c09b0036013c0568631081a00a449b88df005e02cc06f8c6e816702b4318809b081a00a4495898b103a1d2c49b88df005e24b48b1801b009e28ac07f8c6f0036013c003806100420ff41328579016e02cc012850b02d502cea508d26813701140df804f003634b2022c0450036013c0568c0f0c0a006c027809a815b006c027809d800e353a04dc7f11a7d011600d804f03c23532014c01b009e1bbc6a1401b808a00a400d800700c2008404d80df015a18c447488d511ba262c48093ed0f52027405980cd0b3a037454d8dcb231a1b0a06ec64901d64b4a066c0db173d02ce31883310cae181462640ad8136037c003801b0716027470e8cc31bfe0bdcb0b8aee813b026c022800700c2100412b809c8137006c515809b0c5a23a446a898b27da1ea452a8045000e0184010809d0126084a04ece290035026e316801b0716001c04e8e1d064e026c13f409d80360e2c022842f000e018414b837f0cb2026e49b88df06f501160228631003623a446e89010dde15d432c4045808a00b600383ad005a3872022c09d003600a4056802101be001c030804f008a0dfc472809a815b001c627409d80360e2c0038a2b0c5a0eb401681230dde05ec49789370ef221d446f8179028238740038061004215e4557809b0e621cdc0928e648137013c00382a2805329e400dc0dd07ca00b4302801b013a18c400380610c4a195401c892d125e458c43a88070ef21e0c3be8029013628ac0df8079187a306c65f8413184e3ba403e808b0232459203cc6310caa24ac4c5915f0fea01e40c18419250e2d5465a94031e82076406381430d9a1c2c26e409b816600a606e83e50c0a02743188655125a458c40387790042001c030801b00721c84312864f072e045c515815f0052041465f916508c6156c09580ad051500a600d800700c2045c515809d01ba00b401083e500720e5c30286310caa24b48b188071256262c8af83f3083a060c20c8b55196a500c7a08ad927220b2404d8167019a031c0a186cd0e160c440ca80290005045e00d809d01ba0084003806107ca00e439086050c6219544969163100e1de449788751256262c8af804f14ea04140df8145022e309a0a2c8410c4a11949b7965712ee147a08bc19b028209e2082c02d037e30f206ec01b013a06fc4188c4d0832109a04dc98b22be18945aa8cb528063d0406281410e961ea45cf89ff015219d40f4401f84ea564465f401b8c9e001c00d88011069006e00d801f1b56001c0308401218202cc12b8a2a803f006c06e89711456430404e8c8b07c218c41ae892f10ea24c4539802108522b246aa8d991b22104c1c38305003e18049e78ee906aa05040a681450ea21d343d6957b03ca031426d825d013620f206ec01b0167027452a82128037006c06e8daa8127108c3128215012655b405981310525037600380610042100449487a1218248dc39881250125006e027800700c20084860801b145636ac022d11b01ba0574312864f0fa6512c4778483284615bc09f8a19242e546428c87370e62045c2ad401ba182001c32788350042108c04e804f000e01842bc804514e636646c8817b00361de43d48aaf042a024c1cc8e652ada1cdc39889070366122c21886d9035902760a38605000e0b4c08281bf06fe027432b892b22be313c6bd88191bfd0416169814707ca00b4302800700c2008432781051346)) (q (ReplayFast.packedGroup 6 0x82e206951e835315a42b8813c82a71e7cb264135a7be0336066817b01c720c40f040cd906620bc6d540ad87220c2c212818b07ee030ca8794c10f2204941668554811332dc0448bfb019a05ac0d48c8b041607045c8882b198620bc66083df081a18dc0568caf2ac221e443d898b11ae4fb421b87a9124e19b2056c393061633640b5882f198207045c886130352322c4158cc3081a1e7c0a98135004e02b407193ed103a1ea43a5892708fa19b428740e382d606a4645882b19860f7c206898f132e21ec46f8e8f1d2e10dc64e80990cda110c20d40ad8f3e0e4c07187a9024a4fb4a7c80ac841705ac0e0816b0352322c059882b19862e443c9821e8353070c0b540cd81122fec0b5820b02d602245fd80cd0386322a066c0cd10f6235c2248c7c819b05ac10f9295019a047405940cda52a046463e8cb7293e327408f8caf0f3e4dbc649814f0712583443a88d90891022665b816b030618e40668b910442322c1ee840b029658b40d48887111a02cc43d9163132a20bcab08cc1195e1fcc30987c11d2e18543cf81190b32157c453808910ce31f2044c08902d620bc660840b0c72289c415830b0726330c18d881b103a45b4a4e8c610f561ec438786a109d20a6c4f04221906605aa066c16b019a071464540cd996e18e40b5840b1dda22344ca882b105e266c6618cc1019a054440d87b9063e084a105c1c1172106a65c881a9195e20bc9ef8cc083532e4408e81a9196e20ac66184190c7e082c3e0821f905e3302105c141029223b43e98c7c835306a44158cc28353052c31c81a91722047420c87c1149a3302104c1150bf906ae0a48897083e06aa0fbc679171d06de0db90b2833f478c0cf41f399862a8c6f44179879a00ac1a040e38fde1a94382832881bf07dc137802681bb18f40d740b382f202cc4178d4c816705e406f8c0f038634b40bc80df181e02cc69281c11756037445080e311ad02ce0bc882b1a9e07cc0598ccd1eb234fa0f9c17901be303c0e08bab038634b406e898f01c7199c0f940b382f220ac6a780df181e070c696840d03822eac309893318de02cc6a386372b02207206ec0b31a8e037c60781791a86182c06e8d4f0c6e070c0e082091a5a2eac0718d252ac2103443c887b1266262c46b8c6f103a17fc3a594a1199908260598d47029e037c6078179038607046968bab01c627320f9c1790c2a184c43d91630646581ca91949d0be602644c18d3a816705e4415817901be303c05981c1175502ce1f58d4f01be303c0bc81c31a5a10340598d25289615a46a1956110f6235c2ff838f199902ce0bc838908920a8405988d681bf037c0668668800f001c24241e9800e35da0f2c007237d078e0038b5283c3001c70b41d3800e355a0ddc0071b8506b60038e0e833b001c612419b800e31220cac0071b0105ee0038da482f3001c6a5416b800e32ea0afc007178105360038df8828f001c6894145800e378a0a1c00717cd04ce0038e04822f001c6b94105800e3862080c0071b8d03fe0038dc881d7001c69940df800e20cc6a540cd800e03746a784191a9603346a38eed111a265441788331e82353469687a901bd033600380dd1a9e352c0e28d2d105e35341ef82111a4a1f4c06680df81ba353c1ef82111a4a1ee4666915f111a23544ca95fd13ea500c1778383056d0376003882b1a950336a908d3e816706946a1406d8c7e102c1c481490422491c1d287c28037528417c80b3019a02bc1dc82f9157e08541cc870700da0dc4221801a819b02cca5082f9015e0ff41f883b904ca45fc55f821508464e1c2ab80cd01ba1bd4054847905520aacaca956d0fc209143a4859b08a6037c0758a5a81bb0be4066826501b903ae14a8bcf176e2f345d38aa11791037e5df8db51afe34c43c98db281bb108c06e954f0105037610a839904a9033655f94a101660be405783b903e60aa410a853923c60334a3b8280819b003400593028037085495884230036489205ac6650bf902ce05981bb07320be455f928d00d601b43f28e6481672afc059829f05f20854ade8a9680bf103402f40b385f2528455f821504ca02344ab94632526528c14c81f3269a1ab412840af84ca554c8c740ad8f4a0c2c1c881f90a4e0d1c1eb8450815717049ac85c281531ab49a6409d8ffa1ffc02a409baade32d2049c407070a00b2043c511010e44fc257912a810f12ccb0540799fc243c407c902480c31ac407a80fd1f91013e1fe808703ce0a92022c007229d00e617c90d080671f1c4f5402d87ca10cc4a685d30ac500a617b8729014a0a3c4914025800e00ca010c7551bf9006e3e9938e80131a046724007809e00240038021007218c400d80250d0e31bc4df802d1a69009600d802101660092010c00900523532003c01b000e00e431880091486350a00dc00900362eaa003c0450c0e00e4318800900360084003864f0caa24b44878061004a3534049897101fe01e2049c0090036113203cd18901361de41cd8d22808b002400d8029175900e6004809c805b1874303846504d21752004c0090c62024c0048631005a00a402285770036008401280a90c0a0f9401c86550e4224b4497916310ea201c3bc87830efa02b44b882bb015615a465f861d22ca594c42e81191f4a012c09b801d017201e40578413070e3ba40be87a900fa56cc1428b8a815f) (q (ReplayFast.packedGroup 6 0x1ec9b7960d020101ee41a864b008a045c071817b000e05ac17b8387032e050c001814703c2253c09984070d1a236443a83a6800f000c0a3818b02f6038c0228117080e1a3446c887511aa22fc8e083870632001c0d6814f14aa26e408287a90ff6192c4139481029a07843a586350efe253c0a1813307fa188415f811505d617f40d384d3023210d40ba853d01e614ca003c003028e011408b817b080e038c324800700f607843bf894f02c61f2c0a181330b020ff4008896905f202ba03dc827000f05340bd80e3008a045c203868d11ae22e4001814707b20e1c18c8105106a18ec0ff8c8904161d2c3d48007028615e403d8aaf09061dba03dc26508520ffc25e864903160d2c06d91d6800f101c1c388c1134a23ec0a2400381c605ec1ec8045022e0e1c158807b0336000c082814d000e27ba03dc0e3008a045c17a81aa800705ec17a817b00f6000c0a6842d03161fec15880e301aa13b408188d51162058c1588045022e101c07183190e964c5c163831704b225541ea81e107fa03c2001c27301c60f640228117080e0e1c18281e3035a053c081891f1446235446b88d911ba1ebc3db91c11172458c43a882703c2159478c814302660ff43108109028a183c10d8a210d421c8c001884502b2046408d8121034e26f404c825f09b2032442b4159864a145c0ba410981c63c6409987a929021d2c0228117029e0e1ca6e8119029a10d40ba863501aa14ec29e807d0a7e173c482810081e315940a1407b82f6011408b80e302d60bc40d5819b021210b432580f104b60ac41ec8407070e0c140f188cf11aa22c445f8159035a053c20783610f521edc1039481104e1d2c0f092b90fe6099c4a7802d018a4e9439281330ef2000c0de8185030e210c134830100f638ea0acc8d5116205ec022811701c605ac17881ab03360424203814d0bba035495c410982f6011408b80e305e2096c15883d9070e041446788d5000e0b0a078c16b028a03c4082817b05e2096cac2814c81e305140bd8045022e038c0b58387114a209c0f040e3804a02ca022c045039e20b40828045033603c44168105008a066c8278146808b05f4416817d104e05ec0718147004a02cc204817d03c20ec427c877f0e9604cc0a1839901c601140a380250166040c46a88b102fa1f341898a2b11b621948e0838b029a18d406a89c5165a25441628101021205ac1028f6306fa113c8fe8159065d038e1cc817d01c60574170911a81c70094059817d01c605ec1c5864b073206b441387cd07a607843ad84f9029a04cc0ef86a503ba04042ad93190a8e4452071c1bf0896038a0bec17d03920e3c07141c9828e05f40a18105084a00940598399023a038c88d84ed223a07440a680e7000e04dc2178f5920fe263c2f480cc82fb041401280b3037e05ec206868d11aa262c0be81bf03920e3c0fe41c98732009408281bf02f602cc1ec838b081a1a3446a898b0c6e32249f6874b0f520854212837d06f206cc24540f185360532071c1ad02860e6401280b3023a038c03e8101041a08fc07881d100fa040401280b3023a0f8c0d68279131e21ec65681932406078407b80f90b9e20a41ca8105029a3d1c0a340f1804a1d240e88447039206cc078423f828602cc08e834d071605c40bd80cd105a08fca7f86710bd204143d487830efa263c48b86371036205c2d88279082e1c2c367874906ea25ec837420d8392038c03e810100ee050c01280b3023a06b41cc8293028207442178295019a04d44168707047e17a409981050f520d4448b863704190a5603e810100ee0094059811d088e06cc078844700921422149c0e30286074403e8101004a02cc0d6842f04f2263c43d8cad019909e614987a9105a041431b82791036105c0a34293885e047411fc0cd047e53fa071c143004a02cc0d680e3071605ec06685e9131e21cc41681050c6e050c01280b3023a0a4c0a08176852709e40bec1471eb20532071c143004a02cc08e81d102fa21cc43d8cad01c507be0f78a8b004d0a4620594910299097626a854309e9019e135943b012e0b8c8ce919f00cd0936aee824d04ba3fca147c14b029e305a145c289149d09c63368270814b029421080a1176d0a26486804b2c99087e059811d043d0a1698592ca850342dc88b81711fe509fe1fe951084e30c04ae3408b80fa022a052c0a3014a2e42136c3dd11a617fa134caa71fd6256c9b742678812096c29888ce84ab1cec12a425d894e3fe212ac46725810936259824c801300246d642218d7618620a2c1091b1620cc0a24109844233dc0848bcb028a20bc6f382551bd21ee48e14221828a04245e591c304aa37a41108de11336054405986091abd09564158144844305141108109179605148e182550ad205143208109179622d441780b31bce0e2c3b689f484ab376c0a28109179609546f383df105613e46f480b304ba357c10891c284bb04245e589f102ae30b43dc8cf684ab20bc0a24109828a04244178de68213051408480b30f2608864158de88213064421781c7044221ec46b810913e211246af42218212051494a95610232054c6ed41099bc20514415882f1bd2379c20687930c260424059893305de0bd464e8cf707ee015c40f95711abd04263c980b3081a184c4998c9d07ee37841ee8437281a235c3da81091abd087e059812317b9) (ReplayFast.packedGroup 6 0x1e407b95f280c304140db4011a3be08a4375804d026604140084031a3be12dc11486bf0dd6013411380611f7e04d423293630242048c0184135a5a24d8c0904133811a1afc97c803108ca048e0f891fe820701040814121953a06da08dcfe502e242b208bc6b91fe9021e04384d100b90426610814b1b4104160b781711fa9040e900822108f10406240805c81ff047408f8c6a81ef03f407b902c805318ec01440338f1e00ca078c4cf049a0172071d60100b9035622d805c818f187430983eb10f6458c1918199293a17cc2a6405d812e01746c140bb82ba446c4d989fd2b65025e419800280f715a4997405d808a373404b805d00f63d04904899701a6237c4ee8c9080f701ec04b805d081a2fdc6118a25005d025e03d8c2700061ea406a80a100ba325420681830c7e1ee405d94c7104a07b446a88d719d6457c4c5809704222d5465a881d0c82356406280c702821d2c366904305b623b48ef8db70b92157c2b540bb81aa1ee4050805d192a324462c8a950422457c4468d5911aa2654afe82ef051901ee02e8c9300060354206802f11ae21ec9d580e280bb02846e5800300ba2f0c0e08c2707be01745e18189000201ec139863f0a5a219c05d8d5880bb03c46ac805d11ae000c21780f11ab223544c58f2d03fa069443d8f351b8103c603d80eb816603261c9872c80f70324050840d0d1a23548af83fb019213e4613840d0d1a23548af83d9000601ec54a8db68193032406ac0a11b950326001840d03821dfc5e1407b881a1a3446a898b071610bc31f899b1e8201ec40740bb992602cc8bb8cee816b11cc06040a1905e000a014c389081a0f7c3bf82a10672238c10580291911025e54a8a751b7101ee0a087a911da07f2038c4f109de4212036c1150805019e4568f58806f08d401b823706d201c406a91dd045e01b426880670bf20f4404e86b708ce11bc51f809702c2488c03d409782aa03040ed8097017e026e0e0800281171c5c19a406786d201c40338161000608dc11a806d099e00dc2de85bb09a20354045861708ce0cd426f80550fd60c52045c237046a01b4267803700ce0da403881612446476400185bb01aa08a411791dd0136523c00e861b2c9e0cd41db808a813713040d1961503420cd4360956680cf000c1b48237046a01b4267809b006e16d42dd84d10382028403385eb0176024405a4067806e01b411a823709a2133c2dd85b506d2026c00180a100e203548ee8225045e019c00681b3011602d2033c36900e20354117803723ba055411280450182076c03340a188d2185c289836724ea030204dc18b25924362045c4e50e361c0203dd6150a5d01b611a82370116477c1b48205028201b41d0807a80db00dc0368369008a0e0c3f386c903860282036c0c906d201c40228037040a050403687a901d6305404d8d5a81d70e0c1b288c51186223446c80eb082232d40d7863d1b7d03ae2228449183903261b48071008a00dc10280c90fce01b2064c369040a050406480e300f7009403d40e383822f0a064c1bf0191035611a8045006e08dc1b48071040a0e0c5f486eb0dd2093403686490b7e15a422280a08193070c0af40a1800607046c18bc301420a846e040a1880e10346ad406d82820e0c0b081130b7e18ac320819d01fe074c0f492471112230c1b0830501d60e7403681948117477c126407b83a6065451180ea806f4cb401b80459056000a01bc237046a133c01b8369040a05041c18045046e08d4267803706d208140a08383140e35641308dcc808b06ec0e9826101fd00de11b8235049900b60f58287112a254c52e40298ed61c2c3d989ec80234d8c0db40078f6a365c1d2820a8007000c21780cd0fe6038c008816b008a045c003819b0822060c0018305005a566c4439545005100b63f980e3002205ac1f08045022e001c0cd81490822060c0018387060a051c223841d105a041436f8cb50e96221c44488c306c24e8c42d401180060044014c82d020900460228117000e066c0a484110306000c21780e3070e0c143fa86df196a1d2c4438889019a230c1f2836110b6081415e864d028d001e003882d0005001e0228117020a038c00181bf028606040a68007028e3d644c7887b117221444d2816b0ef2038c656920303c218440084007820a038c0228117029a18ec2098003037e050c1f1811d000e1ea440d898f10f622e46568a7f032626940f0814501421de41fa81e51585001e0038104802346240a240078006038c022811714aa06b4223814d0c76192420987f5037e050c1f1811d030210bc1c38305019a04d465686130ce204cc43c880b0e42262c464827d1206120c40e825902d61d2c9d483f10531000e071817b008a045c203868d11aa457c00182910335000e022811701c605ec003816b05ee0e1c0cb81430022100431384070d1a236443a88d71172000c0a383d90632078c413810514aa06b4324814d0c763224105874d0f5200a409981230882022c3bc878702021bc4557870709061fbc01681a720ea52acaec8248805b1c1c557813d0406485c483848d2362156427e81688053100431387f90852062c91b8a3304ae15a4290944f148204ac01b82d68023011408b80e302f6001c0b582f7070e065c0a184070d1a236443a8003028e078441a8029005a253c32581450ef204cc00881ad029e)))) (q (q (ReplayFast.packedGroup 6 0x190405780a900260ff413281c1031205ec0978079270603841ea82d50216043c2b483448217000c320861b03120e340df85fc81c3000c00981c1015202bc01c817b025e190405082650c3606242fa85f90ffe00ac000838d0b8608c40dd95bb244609540ef813c8073000c0e0801302ca02bc05480e11fb200e403040e1802607140fe8191029e2912057c003015202bc33380e10fda021a070c00329ba0ff4b2782f904ca0a9c0588707099e000c1fe964f0c361fac2cc856d03ce01bc06c40af8006071417c83fd04ca07040579305054a090c00180a9010e03c417c826507fa07140e09305054a00ac4f3861b03120384911806f027a246c2c580e38cc217f2070c00301e20be41fe918f105623cc17340af800603843838551000602a417c8251005615744f380a1038a0ff40e0861b03124c1432f918f015e14e439f82e70e2e488c2fe813d0352162c99b805a81c3000c0e282f913ce02a41fe826503824c14152918f00563c7c121805b0aae07740d482c0816357649be956681530be400181c501c6004c05483fd04ca07040c889e701c2042ca29918f2ace4c1413b8241048a0b8c1e08131028e01fc05841478006020c0f393cd26fa1972098c0692089042e00180e101420ff413281c1021626ac05b827705c610acac1410b800603844f381c501c607f400980a902164d1c8ca947709ae199c07a410b80060914120802b01c2038c050861b031201fc82294770fde199c33093eb0746131a070c00313ce038c1fe826503820b9c1728277078e593c1528241048a1984001806301c2489c9a3891b0c3606242c885fd0b1a197413d87ee81c7000c00980a907fa09940e0861b03121904071803d035217042e1806928021e9c17c82a5231e00aca3b85fd12360b9a071c2f900060ff4b2781c104ee537400980a904ca064417183c10f4e01a42e2807f0fce02c6001866700ba0cb452240a980060ff413281c102ca0614abb82f90c82042c911964f05ce0b8c1e382ea812b171414081fd02e6051c0b04013800620bc00994dd0035016e26680e28093199c001401380060624132842307fa27a40e0861b002604c40588049007a012c15695b500b61fb403ac17d0005016e001804b007a002c211809508ae01d43f7866700b614e436e81cc80b70994535805a812b002c006842304ca0df42cf87d103a6002c0f0805b8152016a009c00307320624132842307fa27a40c692ab00362afc17c80b703c6004c03580950cce094c9249312831b0e640c4826508460ff44f4837d06ee1f441e6818d03c6006a0efc00307fa186c0c481df0559078e00180b714d6199c2a041e1a3ea126c07141df8cc24cba0eec0030c36062427e869083a7099453580e10dc20bb206fc0df0005074603480651109073e00592fe8393031c46b41c5838a000a0dfc06f123506ee04680e1087a29620dbc561129506b617a8d1881d303a42298708832f065c72641ab9c364c4a0b6c16d202d068e03281a281b7036ca6841218242006a0d3d0f30fce135a0d1c6150106165c55341a18c2e49d20b8c6d502e106768938ff5028e44ca02ec05d0289064e0998198802b19e40c9801523e5066e3f2807c833342440b690ba832f3e340998fa0832b3f6409990ba832719ec23884e481ff03fc5c8418d84ca108c8bb818c82430be41cc8abf02420854221939706e21bfc53541878ada16620c2c1132aed05f6333808681eb05f407a817f8df2451a0bed063208216a482d417b91360132076c0f501da40ca0bcc6411f8d05c6011835f12f105be005847a82d735540a48c2082d308d411b80f082c7185423041618da2449202ec54b00b9057e2a3805c82bb12bc02e4159895a01720a6c4a900b9052e253805c828f129402e41438946017209ac4a100b904ce259805c824b10940f7412380423872090c68b0701046e2db8232820b0efc0bc4025905e009207ec09d050501c68478071201d005e00b845e81ef36640598dab27be2eea061c117223101f69698569087d01e63e28a82806700cc08580df00e6199c268804b004e01f492692270c36070495780750c8201e43f7407d8066037c039810b0cce1344025802700fa164c06187ee81bf199c07840c3801a00543a481c100e901f6019921b0cce127407840339066042c01e8065004e063c4158033295e04dc1cf879f243601d432283730cce06cc03e895b121a49e43e7846b013a0154271859080fb01941cf921b00ea1e7c085803d004e063c4f8830b01860dd403e823d060253341a182ed077e46740c7812509c61644492407d86ea0e7c085836b03f20cf406f812480eb042c0b087d3255d00ce0858033073201d2019c10b006601d60e09576806700cc3e981c1212900ce0e087ef0c360194085803d004e063c957864100fa04f40d480330d921e6c246809d00ea015203ec065255e19043f7861b021600f4013883307f2055c19f8079261a17bc03e824f060203944e5407d831e08741b6826f0d3901e63ce818f091a16d434e809d00eb138c2fe406180fa0172026c061024100c6375807502fd004600880790132477c25b82290dd60134113911901ee00c47f040f781fa43ca008d1df096e1bac026822701b2004403cd1df096e08a4375804d044e01d42978079239603dc08b811b01f603f4375804d1f8503de9af889a80f3) (ReplayFast.packedGroup 6 0x154535966083a7013c0c741338266441a0e7c09d08ce00020e6c2a11a8904d6264813481f7571c09480fb02d9070e3658cff0eca25149eb869b0d3e1fac85141339fca04cc87e41c180e603c20dfc28f186506f6ad086ed00a90036043800d01e105663428a4900f1053628d8161029a558c9b881588377382c5f782a11b59017e5ea8dfd1bfe017c6c841a5a07a068e7e280f9200505b6808816d1f85040e08190328343013c2c840ab816202aa079c0ef01e63f0a0cdc0a102af025c0d081a3028a150c6fe8c37038a066c0d282bb298e329c0228dfd07be06446ff87b90422340c5228157002106960a28543034630dc0e2819b081637f41ef81912c5a457c02288d51bfe1a343dc82110166340c3048a448347026c04a81a1833605142a18bd52a4621ec46b8dfd0a8a531c2248d03194e006c6b4419f8b5636b2011c6c70de649cc011417f815206f20b8c71f01cd05be01886e3033d05663f29422829701847fd413d892e125433c816e822f07dc9ab411387ba322206fc5692c2501461b3800e807f41840ac9058807b1dac0b84035815e29f200ad1df26ae0942007c03501be1f9400785c50092043c915813500ca017404180970029003e01a8049007e04d490092fd27260174007803d1c2100fe01a80df0d5a1f94027805b00921c84000904d01421fa439f824b0d161c5c02885fd00ba28ac0bf93490226285201ac117009200fc01a880d0a724d5a01ac117009200d433c86b726ae021a081d02f02b240da01ac117009200d401fc00d010d00f69918128806b01749cf8117009201a409e873f0e860ffc0818083030e00fc01e803521bd04f63419356806b451c84691270ed615fc01a411780921fa43f6813d0932052c9b8805d022d04f635695db240204f4005898c81bf01240a1834901bd05760af8143026a025c08081fd02ba005609a8143007a00ec00a85e3028a114c3f285c50342071c13f8a190e89068609a8143049606cc514401580261f940a1400d801a073c8fc400d800a29440008569016202bc0cb85fd002a11e4279800b001900169158475000a11dc33c889901e1035606a9126833b02c4057859682030404899414d826a00ec0a6815d810601940dc414d826a00ec515813504964d1c04180650fca03d426b4135833a05347f781351fe505360ce814d02ba44920b1c32f05ce19b205fc0492231024605c80bf0122058205ec60d017a161a029d44508f900360578163032e0034029418f8062063c8c5419b828a06362a18d9080f702c403d41738ad205ca0c3d14522920564897418582f62684095414ba232444c0ae8fe880f702bc03d41438286449c892814b2255050e0c29133028644fa0c2c13502b244da001c1a1000505f60d1800282f759540014179871a000a0b1c163000505ce836800282d305e400141038206000a0a9c153000500ce019800282cb22f40014161a426000a0a7c3af0005051e1448002827b0a2c001412f834a000a095c8ed000504565258002821f1b24001410b921a000a07ed64d0005038eb27800281c34b0400140d9a38a000a058c641000502be30a80028153191400140958386000a045c5510005016e3328002809f198400140398c36000a018c617000500ae00186410335004e2dc80028023000c0098219042a0ff430d818900720044015805b0fba0754345804f01fa26ac018865f045a08ac078404f8006004c10c8215002200e4015805b0fba1a2c0ea882f038a0ff405b804f04563b5a02dc00307fa186c0c487fb0c86082414e404f8006085c0f381c1042a059410c83fd0c36013c11482370fc6559c0f095d90256061a015c0030382004c10a801102ca00e410c8217038a00ac0f3882b260a217a027d305009900ae00185f90be6004c41782f907fa09944d5918f065608b411587170e7e14040ee80868023000c01c8013043220bc10b82f913ce0ff413280450f8a013c015808b0022463c1958a6b0ee500460018013008a013c05b8667002100ae10c821705f20ff4015809d135628fc25f86b705660f343d385bd00b5022e001864107fa186c0c485fd066a06a40f3964e809f000c3208219042e0be44f383fd04ca070430d8189045626acab3804f0ae2478c3609645069d00e60018013043220bc10b82f9042a279c1fe81c10c36062401c8641012a022c11a823904561fbcab3804f0d6a15c404e87c8812b000c320861b0312537425f91d90352508c2fe408b80720124008c00305f2004c0e283fd0382022c38391b101e200444d58509260a02c401b88ae8117000c320861b002620bc10b82f913ce0ff413282a70002021c11687052ace013c045873e807302a400981c50072012404a4039800602a401c8013043220bc1fe861b031208e411587ef1356559c35a80b70e7e027438b80e2812b000c0e0821502ca085c17c83fd04ca025405b89ab265a08b40784095809a02bc04391b1131a0252057c2a712e648b2054c0030072004c41783fd0c36062411a8229046e26acab380b7015205a40438031265e02c2054c0a92bb24cb402d40a9800602dc30d81890cbe4cba01cc0030382004c10a8165042e279c1fe8265031217cc2fa811507aa0b7c4e5810f0ada593ca6e80b1007208d411b80748073000c0268239265a19740414013800602a4009866705f20362009c0030072)) (q (ReplayFast.packedGroup 6 0x3b40e280ef014236ac6458039184201146d682132a8a221c8b1816b0dbe1d2c0a881fd01e604641f480b7003e01dc030808b00da1c1c8d88d9917d2119c30582b500aa2024390936a803f364461080451b5a084caa2888722c605440fe80f3023205ac36f83e90c7e1fd40c18191003e22d408a8d990132182c1f7963f0a4a0c3a00fc04f1b2230840228dad2a8a22344ca8f410f52221c45c815103fa02cc01b894f060a366400f92d302be002c0be80491fcd02de02792792b4215bc0598159044629ba01cc1c5014236ac0e280451b5a30843048215073202cc56c897d21aa366401c81410b3e042201cc04f01ca0c441e48399042a18fc20c8189007206bc36f888d0e96265405b8f410f523994991806b002f15a400b40f3984201146d6821302d655144438889111a458c43a89951e821ea40bb807700c201b43838d990c164354b1f80b30ef22a1a077c1c5184201146d68083038a03b6672829b1b21035e0e28145031a035a06dc18901b5035e0668145038a30840228dad0c7e10643fa81830312183c6c880d301ae1354a48939d24123394443888b19161ea400888a71096072c2af8535033e11fc00981fc81d30b2c3598e6481cb0e6418d40b787320854245831a810702dc04140e39a0635a40e58ca681b7072c00840d5891a1b74046c19d03c5000e013832f011a000a063d5c1255a017a05ac44900920722058c15f00920402054c049018d021622c94a681070804008406380c601940bf40418bea0102039c0af0c5101c604585d480df02bc42e400f8ad2003a036c08b0789017e263814280bb10a406d40518062196a023c0af0b2901062fb806c807f013c2fa8363013900f68ca8ff48077066c094403781660e1c522402da6e247e4037817e80474e3437d817e802f108c1bc82ed079a246c2fe40159316103431d881d03b22802007c0a9031e02d2006c00b008a2214050800f02ae1f9c058848f012e4b4c3ec8571002a021c2348079091a119c02a8017004e09bc82381d50bee17d4011809b01ca003416882df01f60cdc0d4400d80162214050800f02ae123c05887d90ae200540438469004e01e4246846700aa09bc02280970fce4b4c00b904703aa008c04d80e505621fac006823b073e06a40b6802d007e03e48008fdf02623ffa016c00b1fb200b40e190a6805b06647ed400d80162214050800f02ae123c05887d90ae200540438469004e01e4246846700aa09bc02280970fce4b4c00b904703aa008c04d80e50062508c28e88f305ca0edc00680e28047071c93e871f04e1005e013826f027e57640e3817126d50056058800b110a028400781570fb215c43f3942325a6025c018848f091a01e402283830976297c28c816f0e4229ac04c803b048e04fc2d28235073e071c0bf816305ce1014885800913a60ce440981cc801f003c3f587e70b4208d485c90ef228a00f48a3400f81621f640438129009600361cf81a880171fb4005804901e20e8400681fd028601040418065268e091c1c187e701ea069a006c7ed00160124078814300820744041400b80921fb400a8087001a005c2808197001e4e3424b800b27ba000451587eb0342011499581290abe057c6ff8107073235a200bc04f001e003400a814b09ce1fb40cb808720921f9c000813d271a4c6424b86fb00461644281852f0476005c86f913f228600b481940178fda057c1cf8399002e026c0df8194804704a401f81930d32008a006c7ed001a00568ca800f8fda0e7c0248037002a091c4a1819d048201a4041930b262605943f5800f030e017414290df063a051403880d51e89005601b8049073e02c43f68087032e005402581a9096a00e4057813a802b005402487ed032e021c01b80b101420e7c1d080450706003401894dd0fce1fac00081e50bfa4de42da91df04a20be402380990252057c02f4047810e00c428e93dd223a04a40af80f3010a068a00ac0490fda003402487ed032e021c01b80b1073e00c43f387eb0002079419a85fd242e16d409487ed0092021c1cf80b100621f9c00087eb03ca00dc02887210a3a011c23d86790d2e065c2fe85b5066a485c7d28015026608bc01f819300473f7c7ec802320010056177801480a301243f68001073e021c3f387eb03ca02840a593dd03ee226201fc1991ff100de058804901420e641cf83a10fda0e0c2f985fb0bf21f9c3f587d9006e01cc01f80e900ea3e9412882ef01de03b4028814a81df17e42fd85f30a265854023852a81db01d47d28073028217e40508045001a07948f9867908f6012c964809b11c203b40af8dff043e36449f788d910ea01840ba40eda1be40cc14380ff00c23f4a074c073048e250c0ce824101064c2c964809b022e146c074403f816217cc02487d90bf217ec1cc87ed034a003c1b38505010e226c12380ed007e4172076c10301da03bc87e41a5816217cc02487d900e61fac3f38399073e1fb40d28247050a020a0d2c00d00ea01cc2f285f903ca140c44d91f30cf211ec025827f03ce087c0d241e781e638420f2c031016215a40958903031e118c42e41e38aae003206eccb501ba37fa03fc08100fe009a0f0c045189d05e62b08582824f35a40938dec81bf037c0bc41318d36008a05cc0870262131a021c0432c7a02e20efc9b5073507760588be9091e027455241d58062) (q (ReplayFast.packedGroup 6 0x560038011013602545dd80150336051426a8019014236aa00cc611014606043f9949f10f221fc44188cb11fe26242af84f522da11643bc8046802f07f40af8049002d0056008809b012a2eec03880cc800f004404d8095031600fc0508019008a00545f68bef0c76019c5d084290036022c0038a45004607f401284650e0e01b410a83990172018c040805d024900965f7807d0166072c5c882f7281a1ea44934023912227c403e80b2800f0f7c5f78389000e082c0fe87a900422f7403e860b016628843bc8707150d008665f827502561fac3f480328037026c00a80a117da01145f78067174210a4005806102be006c01080bb033a291402483891fcd0086005809b00fa02cc4f88a45071202fa00dc0950045005604d804509ce028404a8021005e009403e801b01660e2400a8d7b084a27c401140258136011404a80a1004200bc0128029084a22440114029816a35ea012c6130016103431d8793005224cc05987a927da263c012812f011100be00083dd0142025470e840d0c76020c70480290f524fb4105899707160e2446f80b31af200bc02b408380020a84306838b071224cc0598d7900af02b4660402980c200a43cf80b3023a0e2c20683dd15e900a60af800b0fde0124015801703f900861ee804500423874206863b0052044c2d3820b05421d2c09188d50f52382468c898b00da02040478d791e5a07f43378275090604da014c08b07060e2c1c480b31af21c1c4f8830b03fa00a47048465124a0c22014c3dd0c1a077c499877923e23302010c08b09ce184c038807d0166006c1c480151c1635ec08f870713e209b40fe8d1b036e07ec04240158c261fcc1ee8181081a019c4998021023e5584a7f867110f21e043bd8014804332bc6b681211a11006e03e80b30c260f740c087110036103431d81130bce169c10588e305421d4435088d70ed6059c0eb401b9986382c0dd8a11080e0bbc1de80571af50066008803f0142026c00c81450036531c5c88089144e011404b89f1198600a463e401b828a33045f682f7014e5254206804503e5006602280110142026c0a2801917de024c2a2801b1a3500660a28011007e028404d840d12120064010801b174100860c58a1327f202cc0e580c903590066008803f012a02840cd801903fa18d40038145121235e45228cdb11d61e4c39080b303e24562003c389000d0066008809b008a025c4f881450126103400c8bed010635e200cc011013601144f88145012618ec20680670042291466d88eb00324fe421482650e421d2c17794f505d10086008809b008a27c404980670c1e0f7c3f9863b081a135418c8273071254fc51088c1041627bc46a88d713762e843d486cd0f5a1d2c3a691c1117e23f48b188090e4e259c33b80210a6a11fc2f785c514ca05040d983031b52122a049cbef012635ea04bc045012e224404b81450166027c30780a917de35ec2038a12815302cc1c583d90ad218ec10587930f5229140958a210ef201ba04fc38b17da3874308811d1125025e10f814501660e2c03e8bed05fe387203ec4f917ba1e4c705403f8022026c5ea807d012e028401f8dfd0162235c054809e816311246b4409f881a049a01fc03f014201f46fe879301d5025e008807d081a00fc139818b012e0d340a285451426038c0594097881a05140418d688127101c041c389118100fe01f807d808a37fa01fc40d0142329c49986131bf900f622c8160804707f401180b0802f01842d0803d0161004e009803f0b5a137c00b40658116019404380f117d211a42da81cf03a6009a032c0650381013e02781bc80a7013c0294079809e01e203bc04f00f900e602787d8806f013c19a401f809e1c7a00bc04f0bf9004600f8011006e2fec01c802f11ae458c00b80a1041d005e008803717f600e401788d722c623544c582dd186e4ca45c080a1008a3134627863b27da20743d4874b002e30f427c860b13e602ccb1f8721298a1de4035c39f0fde012438395f90299005e61b8045189e45a4603818907b610bc00b821307ce07f445a810f0ad204ac05993b9029e1de40494017809e00c41658e65042a03a41cc806b26c2005a01cc40d03c100de993840b0142011401b8ca71bfe37f41ed89dd0c7e1ee410888d51a06084c8af898b03624fb440e80c50f521d2c165403781a654840f6915f1986330446a829b06b60f7cafe88a118c21d2c1778357042500462178011038d00964c789971006237c53b4019881a2074089898f132e4ed41c188df016629dc4014011803230dc0088c07008a313c03380a11899004600c82730562036c00881e10426009462688a111ae458c47e88d52382262c46f83df0fe6101c61b89f7085e54cc49c863b1e5a1ea436687ad0e9a07f445a8c3d0c1627cca9c86a103ae19dc26a8543004214d423f80130b8a157c44d8ecb00923a6a010c0cb04c60c1c06580cf08ba210c04f825c8033102c00c88d522be548402280dd1bfe05245aa821301b6034200cc40b0d1a02cc0128019042622848a58dfd05de06b4a90808303e208040889389110e05140cd80991c121c8447e84d528290066205868d0166009402280db06160e4c2b980d1004237fc1de8e1d0032346a010c35b16aa221c8f891630ef200dc3dc8020806f3464684860b2a71007e04b81c7038a30840228dad01ae) (ReplayFast.packedGroup 5 0xe004404a8d91000e004404d8015000a000400b80030012002c2338469011600c409d8025027249e424684b9003a015426f81dc80170044383800b090605543f3804c8017022c032800d009900260088007002a0014000800308ce11a422c80a1002e022c018801b008a026c04a818b098a250c009855f0ae20024073842903b6007c031911b065e0ea408d80c7083609ac04c804100d61de401394ff017a366a004c0310022062c0098571002e0254066807f004e19c4a7f87210ef211f42d6804f046a1fba001c011000e00540028001002e022c00d804500121c1c02f80190022002c33e808b00be123424780170136025404080cd001e038404881f500062a449ba400f8e4229aca4980590ce1002e045805f091a005c018809b012a0274040800b00f2003402a84df00a228e401b80d90086007cad3866d08a9002e2da81d30181002604591b0800300140c58001001206740b484df10e22aac03b800f00e90026024815f0016001404d8095014200840118029001212241a380f68013008c0508045012a00ac985851b02ca17cc05581b3036a00b40a1816f022e475c0049142805b00b42c7402b82b601a40dc81428053091411e822b26f2050c0348868804701847fa40218356386c01084cb24fa15c40554021826a47e404340058036026c04a819b004201240118027000a057484681ab1c3647e40f1402380560232010c19b013602540248023004204ec2b48029021601bc0c28039018500a63f587df0fd200cc09540218142062c07b856900f603f40b980730f361e3c23684830042043a013c11f1b31008e0c580490046066c04d8095004e00a49be8707073e0d1c24990e1007617ac0d98e108053025404d819b0092062c0118027005e1c1c014402f82aa15c48524029812a026c024818b0046016c014819b004e021c02f802f001a04143f783470b6607e4258807e805f017c24e8a868053066c013804503161fac3ef87e9020a120c043805f091a1a7403f802909c64b6a014c19b0102007c00480e72285009e0178027152200a2017c025099612e44a1800d018500a637b8027090604343f391f1014a40ca013d4af2361009645184cb0096037a011d279014201ec3cf803502a6051c235812d0042043c0bd87e70fca00ca010c569015e0354247805500a6009a00dc09b012a2eea00cd19d0b8e05ba00bc0210fbe32fa00ac011012a07f431a800701362eec0c08017002a366408f860d00320514022808b1b5a03343fa8f350ce221e443e872107662444269803d02f100662b08011013602545dd81810c6a3b0c44185df0199)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36785 : (runProg 6 (evenMask 217) (s36785,get4 s36785 0) p36785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h12 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R (R Z6867 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z929,Z4247,Z929,Z929⟩,⟨(R u93 Z1536 93),Z5224,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),(R Z5837 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3456,Z7245,(R u84 Z183 84)⟩,⟨Z1107,(R (R Z4455 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6106,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3677,Z7662,(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4608 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1956,(R Z5561 u103 103),Z1956,Z1956⟩,⟨(R u84 Z2664 84),Z6410,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3875,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R (R Z5069 u56 56) u120 120),Z1412,Z1412⟩,⟨(R Z2157 u44 44),Z5712,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2963,Z6584,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3243 128),Z6956,(R u65 Z30 65)⟩,⟨Z979,Z4344,Z979,Z979⟩,⟨(R u93 Z1583 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),Z5878,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3503,Z7315,(R u8 Z261 8)⟩,⟨Z1139,(R (R Z4497 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1819,Z5480,Z1819,Z1819⟩,⟨(R u49 Z2527 49),(R (R Z6142 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z473 12),Z3735,(R (R Z7716 u44 44) u108 108),(R u12 Z473 12)⟩,⟨Z1323,(R Z4644 u103 103),Z1323,Z1323⟩,⟨Z1976,(R Z5590 u103 103),Z1976,Z1976⟩,⟨Z2734,Z6451,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z711 80),Z4142,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5111 u56 56) u120 120),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2189,(R (R Z5739 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2989,(R (R Z6630 u44 44) u108 108),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R (R Z7061 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z1029 84),Z4379,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5297,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2409 109),Z5988,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3574,(R (R Z7494 u44 44) u108 108),Z298⟩,⟨Z1169,Z4531,Z1169,Z1169⟩,⟨Z1854,(R (R Z5504 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2574,Z6196,Z2574,Z2574⟩⟩,⟨⟨Z512,Z3773,(R (R Z7798 u44 44) u108 108),Z512⟩,⟨Z1354,Z4672,Z1354,Z1354⟩,⟨Z2032,(R Z5631 u103 103),Z2032,Z2032⟩,⟨(R Z2782 u120 120),Z6486,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4176 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1489 93),Z5152,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2237 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3024 u60 60),Z6723,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,(R (R Z7152 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),Z4422,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,(R (R Z5427 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6048,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3620,(R (R Z7546 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1193,(R (R Z4576 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z5533,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6354,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3842,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1381,Z4706,Z1381,Z1381⟩,⟨(R u45 Z2084 45),Z5678,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u120 120),(R (R Z6541 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4215,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5177,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),Z6818,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3182 u64 64),Z6893,(R u1 Z18 1)⟩,⟨Z954,Z4252,Z954,Z954⟩,⟨(R u29 Z1555 29),Z5233,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3463,Z7257,(R u1 Z201 1)⟩,⟨Z1116,Z4466,Z1116,Z1116⟩,⟨Z1788,Z5459,Z1788,Z1788⟩,⟨(R u113 Z2514 113),Z6120,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3684,(R (R Z7668 u44 44) u108 108),Z429⟩,⟨(R u29 Z1267 29),Z4620,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1962,(R (R Z5568 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2681,Z6418,Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3879,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1419 12),Z5091,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2170,Z5718,Z2170,Z2170⟩,⟨(R Z2968 u60 60),Z6596,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3294 128),(R (R Z6975 u44 44) u108 108),Z35⟩,⟨(R u84 Z1017 84),(R (R Z4354 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1593 93),Z5275,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2381,Z5902,Z2381,Z2381⟩⟩,⟨⟨Z272,Z3527,Z7332,Z272⟩,⟨Z1144,Z4506,Z1144,Z1144⟩,⟨Z1825,(R Z5486 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6152,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z491,Z3756,Z7742,Z491⟩,⟨Z1330,Z4654,Z1330,Z1330⟩,⟨Z1984,Z5597,Z1984,Z1984⟩,⟨Z2754,Z6458,Z2754,Z2754⟩⟩,⟨⟨Z724,Z4147,Z724,Z724⟩,⟨(R u29 Z1471 29),Z5121,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,Z5746,Z2209,Z2209⟩,⟨Z2999,(R (R Z6640 u44 44) u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,Z7086,(R u65 Z69 65)⟩,⟨(R u84 Z1033 84),Z4394,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5303 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6000,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3589,Z7507,(R u8 Z303 8)⟩,⟨Z1173,(R (R Z4537 u56 56) u120 120),Z1173,Z1173⟩,⟨(R Z1866 u108 108),Z5512,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2578 49),Z6248,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3797,(R (R Z7820 u44 44) u108 108),(R u12 Z518 12)⟩,⟨Z1358,(R (R Z4680 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u8 Z2039 8),Z5642,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2786 u120 120),Z6500,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4186,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5158,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z5782,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z6737,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R (R Z7181 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4427,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6068,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3641,(R (R Z7581 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1198,(R Z4591 u103 103),Z1198,Z1198⟩,⟨Z1934,Z5541,Z1934,Z1934⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3848,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1394,(R (R Z4716 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u109 Z2110 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z6548,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4223 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1509 29),Z5185,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z6832 u44 44) u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,(R (R Z6910 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R Z960 u20 20),Z4319,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1565 29),Z5245,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),Z5855,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3488,(R (R Z7272 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1121,Z4471,Z1121,Z1121⟩,⟨Z1801,(R Z5465 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2518 113),Z6128,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3710,Z7689,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z4628 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5575,Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6428,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨(R u84 Z1441 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2180,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2180,Z2180⟩,⟨(R u124 Z2976 124),(R (R Z6604 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u124 Z3303 124) 128),(R (R Z7002 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),Z4363,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1627 u16 16),Z5284,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2385 45),Z5956,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z290,Z3536,Z7345,Z290⟩,⟨Z1148,Z4511,Z1148,Z1148⟩,⟨Z1834,Z5492,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6164,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z503,Z3761,(R (R Z7752 u44 44) u108 108),Z503⟩,⟨Z1341,(R (R Z4659 u56 56) u120 120),Z1341,Z1341⟩,⟨Z1996,Z5608,Z1996,Z1996⟩,⟨Z2768,(R (R Z6466 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z748 u16 16),Z4162,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1475 29),Z5132,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2214 u44 44),(R (R Z5757 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3016,Z6668,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,Z7110,(R u1 Z89 1)⟩,⟨(R u84 Z1038 84),Z4404,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6004 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z3602,(R (R Z7515 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1180,Z4546,Z1180,Z1180⟩,⟨(R Z1870 u108 108),Z5520,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2588 49),(R (R Z6266 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z531,Z3811,Z531,Z531⟩,⟨Z1368,Z4691,Z1368,Z1368⟩,⟨Z2067,Z5652,Z2067,Z2067⟩,⟨Z2804,Z6516,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4200,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R Z5166 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R Z5789 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3034 124),Z6755,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,Z7227,(R u65 Z128 65)⟩,⟨Z1091,(R Z4439 u103 103),Z1091,Z1091⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R (R Z6074 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3649,Z7635,(R u8 Z359 8)⟩,⟨Z1203,Z4599,Z1203,Z1203⟩,⟨Z1943,Z5549,Z1943,Z1943⟩,⟨(R (R Z2649 u56 56) u60 60),Z6380,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z573 12),Z3854,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1403,(R (R Z4720 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u109 Z2122 109),Z5697,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4230,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),Z5192,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),(R Z5822 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,Z6848,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3233 u64 64),Z6946,(R u65 Z26 65)⟩,⟨(R u84 Z969 84),Z4334,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1569 29),Z5253,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z247,Z3495,Z7309,Z247⟩,⟨Z1133,Z4486,Z1133,Z1133⟩,⟨(R Z1814 u103 103),(R Z5473 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z6136,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3719,(R (R Z7705 u44 44) u108 108),Z459⟩,⟨Z1307,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1307,Z1307⟩,⟨Z1972,(R (R Z5582 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4123,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5106,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2185 u108 108),(R (R Z5734 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2985 124),Z6614,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R (R Z7017 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),Z4370,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5290 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),Z5980,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3564,(R (R Z7370 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1158,(R Z4523 u103 103),Z1158,Z1158⟩,⟨Z1847,Z5498,Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6186,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3765,(R (R Z7777 u44 44) u108 108),(R Z507 u76 76)⟩,⟨Z1347,Z4668,Z1347,Z1347⟩,⟨Z2001,Z5618,Z2001,Z2001⟩,⟨Z2778,Z6476,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z758 80),Z4172,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1485 93),Z5141,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,(R Z5762 u103 103),Z2232,Z2232⟩,⟨(R Z3020 u60 60),Z6696,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3368,(R (R Z7130 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1042,Z4414,Z1042,Z1042⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6020,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z326,Z3616,Z7525,Z326⟩,⟨Z1186,Z4554,Z1186,Z1186⟩,⟨(R u45 Z1880 45),Z5527,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2602 113),Z6280,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z555,Z3821,Z555,Z555⟩,⟨Z1375,(R (R Z4696 u56 56) u120 120),Z1375,Z1375⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5668 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2810 u56 56),Z6534,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4207,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5171 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2304 45),Z5797,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,(R (R Z6772 u44 44) u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3451,Z7235,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1099,Z4450,Z1099,Z1099⟩,⟨Z1761,Z5448,Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6088,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3668,(R (R Z7645 u44 44) u108 108),(R u8 Z366 8)⟩,⟨(R u84 Z1228 84),Z4604,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1949,Z5557,Z1949,Z1949⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6396,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3866,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1408,Z5060,Z1408,Z1408⟩,⟨Z2144,(R (R Z5703 u56 56) u120 120),Z2144,Z2144⟩,⟨Z2946,(R (R Z6573 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4238 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1532 93),Z5216,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6863 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3179 u64 64),Z6884,(R u1 Z7 1)⟩,⟨Z934,Z4248,Z934,Z934⟩,⟨Z1552,Z5226,Z1552,Z1552⟩,⟨(R u45 Z2331 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3458,Z7248,(R (R Z189 u72 72) u76 76)⟩,⟨Z1108,(R (R Z4456 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1782,Z5455,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6108,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3679,Z7663,(R (R u8 Z378 8) u16 16)⟩,⟨Z1254,Z4615,Z1254,Z1254⟩,⟨Z1957,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1957,Z1957⟩,⟨(R u124 Z2668 124),Z6412,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3876,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,Z5071,Z1413,Z1413⟩,⟨(R Z2158 u44 44),(R (R Z5713 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2964,Z6586,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3254,Z6960,(R u65 Z31 65)⟩,⟨Z980,Z4350,Z980,Z980⟩,⟨(R u93 Z1590 93),(R Z5269 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z5883,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3505,Z7317,(R u8 Z262 8)⟩,⟨Z1140,(R (R Z4498 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1821,(R Z5482 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R Z6144 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3737,Z7733,(R u12 Z475 12)⟩,⟨Z1327,(R Z4646 u103 103),Z1327,Z1327⟩,⟨Z1978,Z5591,Z1978,Z1978⟩,⟨Z2742,Z6452,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z712 80),Z4143,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),Z5113,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2203,Z5742,Z2203,Z2203⟩,⟨Z2991,(R (R Z6632 u44 44) u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7082,(R u65 Z66 65)⟩,⟨(R u84 Z1030 84),Z4384,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u128 Z1650 128),(R (R Z5299 u56 56) u120 120),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2411 109),Z5992,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3575,Z7503,(R Z299 u72 72)⟩,⟨Z1170,Z4534,Z1170,Z1170⟩,⟨Z1857,(R (R Z5505 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2575,Z6200,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z513 12),Z3774,(R (R Z7799 u44 44) u108 108),(R u12 Z513 12)⟩,⟨Z1355,Z4674,Z1355,Z1355⟩,⟨(R u8 Z2034 8),(R (R Z5634 u56 56) u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2783 u120 120),Z6488,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z813 80),Z4182,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1490 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2238 u108 108),Z5774,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z6724 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R (R Z7156 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1065,Z4423,Z1065,Z1065⟩,⟨Z1736,Z5429,Z1736,Z1736⟩,⟨(R u80 Z2476 80),Z6056,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3632,(R (R Z7547 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1195,Z4583,Z1195,Z1195⟩,⟨(R u109 Z1917 109),(R Z5534 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),Z6355,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3843,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1383,Z4707,Z1383,Z1383⟩,⟨(R u45 Z2095 45),Z5679,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6542 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z883,Z4219,Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3082 124),Z6821,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,(R (R Z6894 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z957 u20 20),Z4313,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1556 29),Z5234,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z218,Z3464,(R (R Z7258 u44 44) u108 108),Z218⟩,⟨Z1117,Z4467,Z1117,Z1117⟩,⟨Z1789,(R (R Z5460 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6122,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,(R (R Z7669 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R Z4623 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5570,Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z6420,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3880,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1425 12),Z5092,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2171,(R (R Z5721 u56 56) u120 120),Z2171,Z2171⟩,⟨(R Z2970 u60 60),(R (R Z6601 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u124 Z3296 124) 128),Z6979,(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),(R (R Z4355 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1594 93),Z5276,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z5907,Z2382,Z2382⟩⟩,⟨⟨Z281,Z3528,Z7335,Z281⟩,⟨Z1145,Z4507,Z1145,Z1145⟩,⟨Z1828,(R Z5487 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6154,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z492,Z3758,(R (R Z7748 u44 44) u108 108),Z492⟩,⟨Z1332,Z4655,Z1332,Z1332⟩,⟨Z1987,Z5599,Z1987,Z1987⟩,⟨(R Z2755 u56 56),Z6460,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z745 u16 16),Z4151,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2210 u44 44),(R (R Z5748 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3011,(R (R Z6644 u44 44) u108 108),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R (R Z7088 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z1034 84),Z4398,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5306,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z6001 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u8 Z304 8),Z3591,Z7509,(R u8 Z304 8)⟩,⟨Z1175,(R (R Z4538 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1867,(R Z5513 u103 103),Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6254,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3799,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1359,Z4686,Z1359,Z1359⟩,⟨(R u8 Z2043 8),(R (R Z5643 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2787,Z6504,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4187,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3031 124),Z6740,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3401,Z7203,(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z4431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨(R u49 Z2493 49),Z6070,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3642,(R (R Z7590 u44 44) u108 108),(R u8 Z354 8)⟩,⟨Z1199,(R Z4592 u103 103),Z1199,Z1199⟩,⟨Z1936,(R Z5543 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z6364,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z564,Z3850,Z564,Z564⟩,⟨Z1396,(R (R Z4717 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2115 109),(R Z5686 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4224 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1510 29),Z5186,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z5816,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6837,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,Z6918,(R u65 Z23 65)⟩,⟨Z962,Z4322,Z962,Z962⟩,⟨(R u29 Z1566 29),Z5246,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,(R (R Z7275 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1125,Z4475,Z1125,Z1125⟩,⟨Z1811,(R (R Z5469 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2519 113),Z6130,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,(R (R Z7690 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z4630 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,(R (R Z5577 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2705,Z6432,Z2705,Z2705⟩⟩,⟨⟨(R Z692 u16 16),Z3884,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1443 124),Z5100,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2182,(R Z5730 u103 103),Z2182,Z2182⟩,⟨Z2978,Z6606,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u124 Z3309 124) 128),(R (R Z7009 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1022 84),Z4364,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1628 u64 64),(R Z5286 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2386 45),Z5960,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z291,Z3540,(R (R Z7346 u44 44) u108 108),Z291⟩,⟨Z1149,Z4515,Z1149,Z1149⟩,⟨Z1837,Z5493,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6172,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z504,Z3762,(R (R Z7769 u44 44) u108 108),Z504⟩,⟨Z1342,(R (R Z4660 u56 56) u120 120),Z1342,Z1342⟩,⟨Z1998,Z5612,Z1998,Z1998⟩,⟨Z2769,(R (R Z6468 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z755 80),Z4164,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1476 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2229,Z5759,Z2229,Z2229⟩,⟨Z3017,Z6676,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3361,(R (R Z7111 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u84 Z1039 84),(R (R Z4405 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6008,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u8 Z309 8),Z3613,Z7520,(R u8 Z309 8)⟩,⟨Z1181,Z4547,Z1181,Z1181⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R u49 Z2589 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z550,Z3813,Z550,Z550⟩,⟨Z1369,(R (R Z4693 u56 56) u120 120),Z1369,Z1369⟩,⟨(R (R Z2077 u103 103) u120 120),Z5658,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2805,Z6520,Z2805,Z2805⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4202,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5167 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3035 124),Z6756,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,(R (R Z7231 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1095,Z4443,Z1095,Z1095⟩,⟨Z1756,Z5442,Z1756,Z1756⟩,⟨(R u49 Z2500 49),(R (R Z6076 u44 44) u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3651,(R (R Z7636 u44 44) u108 108),(R u8 Z360 8)⟩,⟨(R u8 Z1204 8),Z4600,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1945,(R Z5551 u103 103),Z1945,Z1945⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6384,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z3855,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1405,Z4730,Z1405,Z1405⟩,⟨(R u109 Z2128 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4235,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),Z5208,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R Z5823 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6849 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),Z6947,(R u65 Z27 65)⟩,⟨(R u84 Z970 84),(R Z4338 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1580 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z5868,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z250 8),Z3496,Z7310,(R u8 Z250 8)⟩,⟨Z1134,Z4487,Z1134,Z1134⟩,⟨Z1815,Z5474,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6137,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3722,Z7706,(R u12 Z462 12)⟩,⟨Z1316,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1316,Z1316⟩,⟨Z1973,(R (R Z5583 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6444,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4136,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u84 Z1450 84),Z5108,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2186 u108 108),Z5736,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2986 124),Z6616,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,Z7042,(R u65 Z62 65)⟩,⟨(R u84 Z1026 84),Z4371,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5291 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),Z5981,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3566,(R (R Z7377 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1160,Z4526,Z1160,Z1160⟩,⟨Z1848,(R (R Z5499 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6188,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3767,(R (R Z7779 u44 44) u108 108),(R Z508 u76 76)⟩,⟨Z1348,Z4669,Z1348,Z1348⟩,⟨Z2002,(R (R Z5621 u56 56) u120 120),Z2002,Z2002⟩,⟨Z2779,Z6478,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4173 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1486 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2233,Z2233⟩,⟨(R Z3021 u60 60),Z6713,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3370,(R (R Z7138 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4416,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6024,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z340,Z3617,(R (R Z7532 u44 44) u108 108),Z340⟩,⟨Z1187,(R Z4559 u103 103),Z1187,Z1187⟩,⟨(R u45 Z1886 45),(R (R Z5528 u56 56) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2603 113),Z6284,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,⟨Z1376,Z4702,Z1376,Z1376⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5671,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2828,Z6536,Z2828,Z2828⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5173,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),(R (R Z5798 u56 56) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3045,Z6773,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3452,Z7240,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1101,Z4451,Z1101,Z1101⟩,⟨Z1762,Z5449,Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6092,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3671,(R (R Z7653 u44 44) u108 108),(R u8 Z369 8)⟩,⟨Z1229,(R (R Z4605 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1951,Z5558,Z1951,Z1951⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6402,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3868,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1409,Z5063,Z1409,Z1409⟩,⟨Z2146,(R (R Z5704 u56 56) u120 120),Z2146,Z2146⟩,⟨Z2952,(R (R Z6574 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4239 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1533 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z5830 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6864 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3180 u64 64),Z6887,(R u1 Z11 1)⟩,⟨Z936,Z4250,Z936,Z936⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3460,Z7249,Z194⟩,⟨Z1111,Z4462,Z1111,Z1111⟩,⟨Z1783,(R Z5456 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2512 113),Z6114,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3680,Z7665,(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1255 29),Z4616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,(R Z5564 u103 103),Z1960,Z1960⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6414,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3877,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1414,Z5072,Z1414,Z1414⟩,⟨(R Z2159 u44 44),Z5716,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z6971,(R u65 Z32 65)⟩,⟨Z988,Z4352,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5272,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),Z5886,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3506,Z7318,(R u8 Z263 8)⟩,⟨Z1142,(R (R Z4499 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1822,(R Z5483 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6146,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3738,(R (R Z7734 u44 44) u108 108),Z478⟩,⟨Z1328,(R Z4647 u103 103),Z1328,Z1328⟩,⟨Z1980,(R (R Z5594 u56 56) u120 120),Z1980,Z1980⟩,⟨Z2743,Z6454,Z2743,Z2743⟩⟩,⟨⟨(R u80 Z713 80),Z4144,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1469 29),Z5114,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2204,(R (R Z5743 u56 56) u120 120),Z2204,Z2204⟩,⟨Z2992,(R (R Z6634 u44 44) u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z7083,(R u65 Z67 65)⟩,⟨(R u84 Z1031 84),(R Z4390 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5301,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2412 109),Z5996,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3578,(R (R Z7505 u44 44) u108 108),Z300⟩,⟨Z1171,Z4535,Z1171,Z1171⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨(R u49 Z2576 49),(R (R Z6208 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3793,(R (R Z7800 u44 44) u108 108),(R u12 Z515 12)⟩,⟨Z1356,(R (R Z4677 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2035,Z5636,Z2035,Z2035⟩,⟨(R Z2784 u120 120),Z6494,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z819 80),Z4183,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1491 93),Z5155,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2239 u108 108),(R (R Z5775 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3028 124),Z6731,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,Z7176,(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4424,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5430,Z1749,Z1749⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6060,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3633,Z7567,(R (R Z350 u72 72) u103 103)⟩,⟨Z1196,Z4587,Z1196,Z1196⟩,⟨(R Z1920 u103 103),(R (R Z5538 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),Z6356,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3845,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1384,(R (R Z4714 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u45 Z2096 45),(R Z5681 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6543 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z900,Z4220,Z900,Z900⟩,⟨(R u29 Z1507 29),Z5182,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5809,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6822 u44 44) u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3195 128),Z6905,(R u65 Z20 65)⟩,⟨(R Z958 u20 20),Z4314,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1557 29),Z5238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),Z5852,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3465,(R (R Z7265 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1118,Z4468,Z1118,Z1118⟩,⟨Z1799,Z5462,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6124,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3703,(R (R Z7671 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z4624 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1964,Z5571,Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R (R Z6421 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3881,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5093,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2172,Z5723,Z2172,Z2172⟩,⟨(R u124 Z2973 124),(R (R Z6602 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u124 Z3297 124) 128),Z6984,(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),(R (R Z4356 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1595 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z5938,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3531,(R (R Z7336 u44 44) u108 108),Z282⟩,⟨Z1146,Z4508,Z1146,Z1146⟩,⟨Z1830,Z5489,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6156,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3759,(R (R Z7749 u44 44) u108 108),Z495⟩,⟨Z1335,Z4656,Z1335,Z1335⟩,⟨Z1989,(R (R Z5604 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2756 u56 56),Z6462,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z746 u16 16),Z4154,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),Z5125,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2211 u44 44),(R (R Z5749 u56 56) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3012,(R (R Z6648 u44 44) u108 108),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,Z7089,(R u65 Z71 65)⟩,⟨(R u84 Z1036 84),Z4400,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5308 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2433 u103 103),(R (R Z6002 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u8 Z305 8),Z3594,Z7512,(R u8 Z305 8)⟩,⟨Z1177,(R (R Z4539 u56 56) u120 120),Z1177,Z1177⟩,⟨(R Z1868 u108 108),(R (R Z5517 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2586 49),Z6256,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z520 12),Z3800,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1360,Z4688,Z1360,Z1360⟩,⟨(R u8 Z2045 8),(R (R Z5648 u56 56) u120 120),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2801,(R (R Z6508 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4195,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1495 93),Z5163,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3032 124),(R (R Z6741 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3403,(R (R Z7208 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z4435,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1753,Z5437,Z1753,Z1753⟩,⟨(R u49 Z2496 49),Z6072,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3644,(R (R Z7598 u44 44) u108 108),(R u8 Z356 8)⟩,⟨Z1200,Z4595,Z1200,Z1200⟩,⟨Z1937,Z5546,Z1937,Z1937⟩,⟨Z2626,Z6366,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z567 12),Z3852,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1400,(R (R Z4718 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2116 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z6554,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4226,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1526,(R (R Z5188 u56 56) u120 120),Z1526,Z1526⟩,⟨(R u109 Z2319 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6840,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z6920,(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z4326,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),Z5248,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3491,Z7307,(R u65 Z233 65)⟩,⟨Z1128,Z4476,Z1128,Z1128⟩,⟨(R Z1812 u103 103),Z5471,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z6132,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3716,Z7697,(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R Z4632 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z693 u16 16),Z3885,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u84 Z1444 84),Z5101,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2183 u108 108),(R Z5731 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2983 124),Z6608,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R Z3314 u120 120) 128),Z7011,(R u1 Z43 1)⟩,⟨(R u84 Z1023 84),Z4366,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5287 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z5968,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z292,Z3542,(R (R Z7355 u44 44) u108 108),Z292⟩,⟨Z1154,Z4519,Z1154,Z1154⟩,⟨(R Z1840 u44 44),Z5494,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2553 113),Z6180,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z505,Z3763,Z7770,Z505⟩,⟨Z1343,Z4666,Z1343,Z1343⟩,⟨Z1999,(R (R Z5613 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2770,Z6470,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z756 80),Z4167,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1483 29),Z5136,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2230,Z5760,Z2230,Z2230⟩,⟨Z3018,Z6680,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3363,Z7120,(R u1 Z92 1)⟩,⟨(R u84 Z1040 84),(R (R Z4406 u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6012,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u8 Z310 8),Z3614,Z7522,(R u8 Z310 8)⟩,⟨Z1182,Z4550,Z1182,Z1182⟩,⟨(R u45 Z1873 45),Z5523,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2590 49),Z6272,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z551,Z3818,Z551,Z551⟩,⟨Z1370,(R (R Z4694 u56 56) u120 120),Z1370,Z1370⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5659 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2807,Z6524,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4203,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),(R Z5794 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,(R (R Z6757 u44 44) u108 108),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,Z7232,(R u65 Z130 65)⟩,⟨Z1096,Z4444,Z1096,Z1096⟩,⟨Z1759,Z5445,Z1759,Z1759⟩,⟨(R u49 Z2502 49),Z6080,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3656,Z7641,(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z4602,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1946,Z5552,Z1946,Z1946⟩,⟨(R (R Z2651 u20 20) u56 56),Z6388,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3857,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1406,Z4731,Z1406,Z1406⟩,⟨Z2133,Z5700,Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z6570,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4236,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1530 93),Z5211,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),Z6950,(R u65 Z28 65)⟩,⟨(R u84 Z971 84),Z4342,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1581 93),Z5258,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3498,Z7311,(R u8 Z251 8)⟩,⟨Z1137,Z4490,Z1137,Z1137⟩,⟨(R Z1817 u103 103),(R (R Z5477 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6138,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3724,Z7709,(R u12 Z471 12)⟩,⟨Z1321,(R Z4642 u103 103),Z1321,Z1321⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z6449,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4138,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u124 Z1452 124),Z5109,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,Z5737,Z2187,Z2187⟩,⟨(R u124 Z2987 124),Z6620,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,Z7045,(R u65 Z63 65)⟩,⟨(R u84 Z1027 84),Z4376,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1640 80),(R (R Z5294 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2397 45),Z5983,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3570,Z7489,(R Z296 u72 72)⟩,⟨Z1161,Z4527,Z1161,Z1161⟩,⟨Z1850,Z5501,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6192,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3769,(R (R Z7780 u44 44) u108 108),(R Z509 u76 76)⟩,⟨Z1350,Z4670,Z1350,Z1350⟩,⟨Z2003,Z5623,Z2003,Z2003⟩,⟨Z2780,Z6480,Z2780,Z2780⟩⟩,⟨⟨Z776,(R (R Z4174 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1487 93),Z5146,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,(R Z5766 u103 103),Z2235,Z2235⟩,⟨(R Z3022 u60 60),Z6719,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R (R Z7145 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),Z4418,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1729,(R Z5423 u103 103),Z1729,Z1729⟩,⟨(R u128 Z2469 128),Z6030,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z343,Z3618,Z7533,Z343⟩,⟨Z1190,Z4568,Z1190,Z1190⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨(R u113 Z2604 113),Z6352,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,⟨Z1378,Z4703,Z1378,Z1378⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5672 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2831,Z6538,Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4210,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z5800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,Z6807,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3454,(R (R Z7241 u44 44) u108 108),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1102,Z4452,Z1102,Z1102⟩,⟨Z1763,(R (R Z5450 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6102,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3672,(R (R Z7660 u44 44) u108 108),(R u8 Z372 8)⟩,⟨(R u84 Z1232 84),(R (R Z4606 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1953,(R Z5559 u103 103),Z1953,Z1953⟩,⟨(R u124 Z2662 124),Z6404,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3873,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1410,Z5064,Z1410,Z1410⟩,⟨Z2153,Z5707,Z2153,Z2153⟩,⟨Z2953,(R (R Z6576 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z926,(R (R Z4240 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1534 93),Z5221,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6865 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3181 u64 64),Z6889,(R u1 Z16 1)⟩,⟨Z953,Z4251,Z953,Z953⟩,⟨(R u29 Z1554 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z5845,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R (R Z7250 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1114,Z4463,Z1114,Z1114⟩,⟨Z1787,Z5457,Z1787,Z1787⟩,⟨(R u113 Z2513 113),Z6118,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z406,Z3682,(R (R Z7667 u44 44) u108 108),Z406⟩,⟨(R u29 Z1266 29),Z4619,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1961,(R Z5565 u103 103),Z1961,Z1961⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6416,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3878,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1416 12),Z5090,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2161,(R Z5717 u103 103),Z2161,Z2161⟩,⟨Z2966,Z6592,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u124 Z3291 124) 128),Z6974,(R u65 Z34 65)⟩,⟨(R u84 Z1016 84),(R (R Z4353 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1592 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),Z5890,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z267,Z3525,(R (R Z7325 u44 44) u108 108),Z267⟩,⟨Z1143,(R (R Z4500 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1824,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6148,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z484,Z3741,(R (R Z7741 u44 44) u108 108),Z484⟩,⟨Z1329,(R Z4648 u103 103),Z1329,Z1329⟩,⟨Z1983,Z5596,Z1983,Z1983⟩,⟨Z2751,Z6456,Z2751,Z2751⟩⟩,⟨⟨Z722,Z4146,Z722,Z722⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2206,Z5745,Z2206,Z2206⟩,⟨Z2997,(R (R Z6636 u44 44) u108 108),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,Z7085,(R u65 Z68 65)⟩,⟨(R u84 Z1032 84),(R Z4392 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5302,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2420 109),Z5998,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3585,Z7506,(R u8 Z302 8)⟩,⟨Z1172,Z4536,Z1172,Z1172⟩,⟨(R Z1865 u108 108),Z5509,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2577 49),Z6224,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z517 12),Z3794,(R (R Z7801 u44 44) u108 108),(R u12 Z517 12)⟩,⟨Z1357,(R (R Z4679 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u8 Z2037 8),(R (R Z5639 u56 56) u120 120),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2785,Z6496,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4184,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1492 93),Z5156,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2240 u108 108),(R (R Z5779 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3029 124),Z6736,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,Z7180,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4426,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5432,Z1750,Z1750⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6064,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3639,Z7570,(R (R Z351 u72 72) u103 103)⟩,⟨Z1197,Z4588,Z1197,Z1197⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6360,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3847,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1385,(R (R Z4715 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2107,(R Z5682 u103 103),Z2107,Z2107⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6544 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z901,(R Z4222 u103 103),Z901,Z901⟩,⟨(R u29 Z1508 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6831,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3198 128),Z6909,(R u65 Z21 65)⟩,⟨(R Z959 u20 20),Z4318,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3467,Z7267,(R u65 Z226 65)⟩,⟨Z1119,Z4470,Z1119,Z1119⟩,⟨Z1800,Z5463,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6126,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3708,Z7679,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z4627 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,(R (R Z5573 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u49 Z2693 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3882,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z5097,Z1440,Z1440⟩,⟨Z2179,Z5724,Z2179,Z2179⟩,⟨(R u124 Z2975 124),(R (R Z6603 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u124 Z3302 124) 128),(R (R Z6994 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z1020 84),Z4362,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1606,Z5283,Z1606,Z1606⟩,⟨(R u45 Z2384 45),Z5942,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z283,Z3533,Z7340,Z283⟩,⟨Z1147,Z4510,Z1147,Z1147⟩,⟨Z1831,(R (R Z5490 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6160,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z502,Z3760,(R (R Z7751 u44 44) u108 108),Z502⟩,⟨Z1336,(R (R Z4658 u56 56) u120 120),Z1336,Z1336⟩,⟨Z1994,Z5606,Z1994,Z1994⟩,⟨(R Z2757 u56 56),Z6464,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4159 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),Z5131,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2212 u44 44),Z5752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3015,Z6660,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7107,Z88⟩,⟨(R u84 Z1037 84),Z4402,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5309 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R (R Z6003 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z307 8),Z3595,Z7513,(R u8 Z307 8)⟩,⟨Z1178,(R (R Z4540 u56 56) u120 120),Z1178,Z1178⟩,⟨(R Z1869 u108 108),Z5519,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2587 49),Z6260,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3808,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1364,Z4690,Z1364,Z1364⟩,⟨(R u8 Z2048 8),(R (R Z5649 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2802,Z6512,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4198,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5164,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z5788,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3033 124),Z6754,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R (R Z7220 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R Z4438 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1754,(R (R Z5439 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2497 49),(R (R Z6073 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3645,(R (R Z7605 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1201,Z4596,Z1201,Z1201⟩,⟨Z1940,(R (R Z5547 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2628,(R (R Z6376 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z568 12),Z3853,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1402,(R (R Z4719 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,Z4227,Z908,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),(R Z5821 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6841 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),(R (R Z6925 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4327,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1568 29),(R Z5250 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3493,Z7308,Z244⟩,⟨Z1131,Z4479,Z1131,Z1131⟩,⟨(R Z1813 u103 103),Z5472,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6134,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3718,(R (R Z7698 u44 44) u108 108),Z455⟩,⟨Z1304,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1304,Z1304⟩,⟨Z1971,Z5580,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z694 u16 16),Z3886,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1446 124),Z5103,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2184 u108 108),Z5733,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2984 124),Z6612,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R (R Z7016 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1024 84),Z4367,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5288 u56 56) u103 103) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z5976,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3543,(R (R Z7363 u44 44) u108 108),Z293⟩,⟨Z1155,(R Z4522 u103 103),Z1155,Z1155⟩,⟨Z1845,(R (R Z5495 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2554 113),Z6184,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3764,(R (R Z7776 u44 44) u108 108),(R Z506 u76 76)⟩,⟨Z1345,Z4667,Z1345,Z1345⟩,⟨Z2000,(R Z5617 u103 103),Z2000,Z2000⟩,⟨Z2777,Z6472,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z757 80),Z4171,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1484 93),Z5139,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,(R Z5761 u103 103),Z2231,Z2231⟩,⟨Z3019,Z6692,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3366,(R (R Z7121 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u84 Z1041 84),(R (R Z4408 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6016,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z3615,(R (R Z7524 u44 44) u108 108),Z320⟩,⟨Z1184,Z4551,Z1184,Z1184⟩,⟨(R u45 Z1879 45),(R Z5524 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2591 49),Z6276,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z554,Z3820,Z554,Z554⟩,⟨Z1374,(R (R Z4695 u56 56) u120 120),Z1374,Z1374⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5667,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2809 u56 56),Z6528,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4206,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R Z5170 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R Z5795 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,Z6771,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z7233,Z141⟩,⟨Z1098,Z4446,Z1098,Z1098⟩,⟨Z1760,Z5447,Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6084,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3665,Z7644,(R u8 Z365 8)⟩,⟨(R u8 Z1215 8),Z4603,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1948,(R (R Z5555 u56 56) u120 120),Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),Z6392,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3861,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1407,Z4732,Z1407,Z1407⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨Z2942,Z6572,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4237 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1531 93),Z5212,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R Z5827 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6857,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3242 128),(R (R Z6952 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z972 84),Z4343,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1582 93),Z5259,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2361 109),Z5874,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z260 8),Z3500,Z7314,(R u8 Z260 8)⟩,⟨Z1138,Z4494,Z1138,Z1138⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6140,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3733,Z7710,(R u12 Z472 12)⟩,⟨Z1322,(R Z4643 u103 103),Z1322,Z1322⟩,⟨Z1975,Z5589,Z1975,Z1975⟩,⟨Z2731,Z6450,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z710 80),Z4139,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5110,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2188 u108 108),Z5738,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2988 124),Z6624,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R (R Z7046 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z1028 84),Z4378,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5296,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2398 45),Z5984,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3572,Z7492,(R Z297 u72 72)⟩,⟨Z1167,Z4530,Z1167,Z1167⟩,⟨Z1851,Z5502,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6194,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3771,(R (R Z7797 u44 44) u108 108),(R Z511 u76 76)⟩,⟨Z1353,Z4671,Z1353,Z1353⟩,⟨Z2030,(R (R (R Z5628 u56 56) u103 103) u120 120),Z2030,Z2030⟩,⟨(R Z2781 u120 120),Z6484,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4175 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1488 93),Z5148,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2236 u108 108),(R Z5767 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3023 u60 60),Z6720,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3385,Z7149,(R u1 Z103 1)⟩,⟨(R u29 Z1056 29),Z4420,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1730,Z5426,Z1730,Z1730⟩,⟨(R u80 Z2470 80),Z6040,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z347 u72 72),Z3619,(R (R Z7539 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1191,(R (R Z4575 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z5531,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6353,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z558,Z3830,Z558,Z558⟩,⟨Z1380,Z4704,Z1380,Z1380⟩,⟨Z2083,(R (R Z5676 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R Z2834 u103 103) u120 120),Z6540,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4211,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5176,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z5801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6811 u44 44) u108 108),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3455,Z7244,(R u84 Z177 84)⟩,⟨Z1105,(R (R Z4454 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6104,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3675,Z7661,(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1238 84),(R (R Z4607 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1954,(R Z5560 u103 103),Z1954,Z1954⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6408,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,⟨Z1411,Z5066,Z1411,Z1411⟩,⟨Z2156,Z5708,Z2156,Z2156⟩,⟨Z2956,Z6580,Z2956,Z2956⟩⟩,⟨⟨Z927,Z4246,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5222,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6866 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36785 ok36785)

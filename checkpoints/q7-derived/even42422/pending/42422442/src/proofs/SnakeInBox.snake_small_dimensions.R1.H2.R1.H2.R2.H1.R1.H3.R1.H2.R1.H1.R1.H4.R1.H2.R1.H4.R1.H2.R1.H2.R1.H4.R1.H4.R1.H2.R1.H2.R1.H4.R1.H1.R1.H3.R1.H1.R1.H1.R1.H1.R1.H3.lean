import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548160517701820) (lf 8707538819708075819020) (lf 57349)) (node (lf 11068532857727317475340) (lf 12080930868) (lf 114361557975096) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 98966515908636) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1130537656016338952) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899086345) (lf 3457325) (lf 135249460641806) (lf 4899086345)) (node (lf 8929043885775664726162) (lf 1135014320024813612) (lf 127557308317776) (lf 8929043885775664726162)) (node (lf 1071978771065159878) (lf 12080185396) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68726792429645) (lf 1130517866820010022) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339626117) (lf 3195235) (lf 828759098526203926) (lf 99516339626117)) (node (lf 136901614297269) (lf 1008918477656555596) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061472918) (lf 9371729710346070769708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191877809) (lf 13288824902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773348923200854310916) (lf 10939334672) (lf 936845490657034278) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 15033171984) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 864791188845625398) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 882802293115224072) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1597579) (lf 3293443) (lf 7674674273965792755724) (lf 1597579)) (node (lf 8707709976289488486564) (lf 13691805772) (lf 7969885260326791331908) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 8855211860285916020764) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130494775867523092) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3350935) (lf 9002758786880050085908) (lf 42334217805837)) (node (lf 103915996881045) (lf 1135006073083625524) (lf 130857722298476) (lf 103915996881045)) (node (lf 62128917192721) (lf 136351656640566) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057627309) (lf 127555160834075) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870385950048390) (lf 3375473) (lf 107762206408726) (lf 963870385950048390)) (node (lf 516123) (lf 131954482479188) (lf 516123) (lf 516123)) (node (lf 8120901717) (lf 1144008871808499756) (lf 8120901717) (lf 8120901717)) (node (lf 16309182643) (lf 1130533264412213352) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282355879) (lf 136347495456784) (lf 972878686393663544) (lf 12282355879)) (node (lf 12953559217) (lf 864786790262095888) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 112155823800392) (lf 1843297) (lf 1843297)) (node (lf 66528440393817) (lf 8560172030501967134728) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 8707800028486463782924) (lf 11074084997)) (node (lf 131403519221903) (lf 16643981347) (lf 118760409858116) (lf 131403519221903)) (node (lf 114912724082885) (lf 9371864809538799108124) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642343) (lf 9932333076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1215980696489771014) (lf 3293511) (lf 7305793440084505690132) (lf 1215980696489771014)) (node (lf 93696104730989123407855654) (lf 105557948653632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 16643981384) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 1130533261190987832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 237595) (lf 3506553) (lf 134150485868566) (lf 237595)) (node (lf 1400987) (lf 1117024662070427760) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 1135002771931168814) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 7674476113383164837896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416508041) (lf 819744752848519196) (lf 13288996934) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 1116992771199516688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1117004865827668044) (lf 942181) (lf 942181)) (node (lf 136905775554745) (lf 9076734907762302648328) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 8560027918612425900046) (lf 2617434119)) (node (lf 132504104607919) (lf 864785690951942188) (lf 8560262136579375169606) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 138550008840236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1130533258909286422) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3473749) (lf 127553281785876) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 10939433032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 123159664394326) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414155484147122316) (lf 3539327) (lf 9076626836764408348708) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 864776894657298448) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 1135006070465953844) (lf 2056403) (lf 2056403)) (node (lf 69827109511223) (lf 8781316786604770230280) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1044936279761125512) (lf 1080949679992627228) (lf 7305793459875714990136) (lf 1044936279761125512)) (node (lf 127008023044231) (lf 112155823800336) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 1130494775062216712) (lf 1925283) (lf 1925283)) (node (lf 1007731) (lf 78074720927756) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529086) (lf 6789140486433576091660) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 12214362166) (lf 9076770962947600744504) (lf 97318390292645)) (node (lf 57729796874249) (lf 112160655638556) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1130485979237498892) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3408175) (lf 7305586274501646270484) (lf 9597722763)) (node (lf 31339638464533) (lf 1135002774548742190) (lf 9003056061838852423768) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 123157382692916) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 110016382146554406048989228) (lf 1130537658029604902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 98966046916740) (lf 3342691) (lf 1044931880640380950) (lf 98966046916740)) (node (lf 12953526453) (lf 1080976068271767619) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 7527136367765052981292) (lf 48934106603593) (lf 48934106603593)) (node (lf 1085498367919587536) (lf 1130531063778312272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15369347237) (lf 112163272884240) (lf 101166210285606) (lf 15369347237)) (node (lf 17114325167) (lf 17046683664) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1080963973643829302) (lf 14832738461) (lf 14832738461)) (node (lf 140204310323415) (lf 1071953477465128968) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7305793435686459179020) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1597524) (lf 9076689904751377694788) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 810733699665920028) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 1130504671472320532) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3473729) (lf 936845489449074708) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 107214598111286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 112163071557696) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 138005085290612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877333) (lf 3482023) (lf 108861718052886) (lf 5972877333)) (node (lf 1564861) (lf 138549404860500) (lf 1564861) (lf 1564861)) (node (lf 8120901705) (lf 819750794525327406) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159669) (lf 1130537662727225452) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15503646887) (lf 139648916504592) (lf 1107986675215024184) (lf 15503646887)) (node (lf 581699) (lf 1116988373152940048) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 117653516222536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440164409) (lf 9076680864566774104072) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 129751768203276) (lf 13221601413)) (node (lf 131403384938639) (lf 16912769148) (lf 127556503011396) (lf 131403384938639)) (node (lf 130305886871693) (lf 9371909845535072895004) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 738675561106538518) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3424585) (lf 107762072190996) (lf 11745222791)) (node (lf 105015777091751) (lf 918841539252813888) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 117661435084876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194347) (lf 1130538758749208632) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269899) (lf 3375485) (lf 7305658340891777351716) (lf 1269899)) (node (lf 4362575925) (lf 1144046257687216240) (lf 4362575925) (lf 4362575925)) (node (lf 614427) (lf 9371954891426951331886) (lf 614427) (lf 614427)) (node (lf 139104664461493) (lf 7231763262812585050120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11879620745) (lf 864776894858919964) (lf 1071971072335528016) (lf 11879620745)) (node (lf 112163408068740) (lf 918839882200645648) (lf 112163408068740) (lf 112163408068740)) (node (lf 106994141370981130044981282) (lf 1080981565829988436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641238745) (lf 9076770936559321677832) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 828759097989333006) (lf 10134560903)) (node (lf 16174817457) (lf 918828892922937388) (lf 127556637229126) (lf 16174817457)) (node (lf 14027415695) (lf 105564793733166) (lf 14027415695) (lf 14027415695)) (node (lf 15906726059) (lf 10066550806) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 3490135) (lf 6125057705276382412822) (lf 14161207443)) (node (lf 35737953558581) (lf 117660831105096) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 139652339056726) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 13153894427) (lf 1974385) (lf 1974385))) (node (node (lf 15033958556) (lf 1335312) (lf 8560172045895129923620) (lf 15033958556)) (node (lf 16980091061) (lf 1116978477548142608) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 8265060178308352278580) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 7231799291609604079624) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3154485291) (lf 1134996726765027356) (lf 9076680890955053170744) (lf 3154485291)) (node (lf 57729259987013) (lf 1144026463994478608) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 6789068428839538032652) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 140204310388927) (lf 9076536751577721241612) (lf 1335429)) (node (lf 130303739125901) (lf 12885450816) (lf 127555697705016) (lf 130303739125901)) (node (lf 99135754491495030974873608) (lf 131951865233436) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15369543845) (lf 10403020812) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 9002686729286012026900) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 918833290969448500) (lf 129756868477016) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 139650057355316) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 101166881374235) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691175955) (lf 3309929) (lf 7674674279463350894614) (lf 3691175955)) (node (lf 1116998273120780468) (lf 1135019269370642508) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526963769431) (lf 1144008871808401452) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085497268139327664) (lf 16846028880) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 99517413499013) (lf 117660831105040) (lf 114360350015526) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 94562832187408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 9150503894947532996662) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363734) (lf 7674674271766769500168) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8707745985290935238668) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 15033172003) (lf 8707800059272789360708) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 7527136358968959959068) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 1130512368053829652) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 3178821) (lf 11812372500) (lf 774704907278172292)) (node (lf 1499191) (lf 1080963973643788342) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 136352327729216) (lf 7718215763) (lf 7718215763)) (node (lf 9298240007368015970476) (lf 2056368) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825377289) (lf 3211639) (lf 9076734915458884042774) (lf 3825377289)) (node (lf 2056381) (lf 139646433132611) (lf 2056381) (lf 2056381)) (node (lf 16644776150) (lf 9371765740242601426990) (lf 16644776150) (lf 16644776150)) (node (lf 66528306044981) (lf 1130538762775740532) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 8486322024707295297670) (lf 10469531676) (lf 972885283463430212) (lf 8486322024707295297670)) (node (lf 1630403) (lf 864790088797028368) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 1117010363385823304) (lf 15101321425) (lf 15101321425)) (node (lf 66527500640313) (lf 8560181037701221892104) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1105927) (lf 3408153) (lf 7305577264003856629774) (lf 1105927)) (node (lf 8781505959783715651726) (lf 17046683715) (lf 134153572876356) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 105564659515436) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 882787994900324374) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361898505) (lf 3391821) (lf 108861583835156) (lf 44531361898505)) (node (lf 100617327796375) (lf 1080969471201927232) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 138552156323916) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 891820488761327684) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020038606868) (lf 3473789) (lf 882802294994272292) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 1144050653250650179) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 9372080992216517935150) (lf 1810635) (lf 1810635)) (node (lf 1117027414004498612) (lf 6124985639985762959368) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15637717129) (lf 107212853280796) (lf 1062968271127281752) (lf 15637717129)) (node (lf 1630279) (lf 1135012667535654928) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1135043453861691476) (lf 1876163) (lf 1876163)) (node (lf 1121531563521933528) (lf 9076842994153359736840) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 7674674275065304383502) (lf 11208351879)) (node (lf 3557187603) (lf 94563637682220) (lf 8560262142076933308496) (lf 3557187603)) (node (lf 16040845521) (lf 117659421818926) (lf 16040845521) (lf 16040845521)) (node (lf 1941613) (lf 138000521789476) (lf 1941613) (lf 1941613))) (node (node (lf 1946329107) (lf 3375457) (lf 7305649325995941199894) (lf 1946329107)) (node (lf 66524816023607) (lf 136347495497795) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164759) (lf 139653010145376) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 1130517868967493702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 319523) (lf 94562496643088) (lf 108862657576996) (lf 319523)) (node (lf 1564735) (lf 11677319184) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1008905279020630068) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 8559964864919107715080) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15772000427) (lf 1144021518205829148) (lf 8560181064089500958776) (lf 15772000427)) (node (lf 44535120453641) (lf 1117015860944044048) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 1130517864806744072) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 7969660049559096819724) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335431) (lf 1148555359906676926) (lf 936845488912203788) (lf 1335431)) (node (lf 130304007577741) (lf 1597512) (lf 9076897063737167347768) (lf 130304007577741)) (node (lf 7181279307) (lf 6420241642551826022428) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 698140415546802196) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740152582149) (lf 3359035) (lf 7305649324896429572116) (lf 24740152582149)) (node (lf 134702591025331) (lf 1008905279020490804) (lf 135254426697816) (lf 134702591025331)) (node (lf 62127843418129) (lf 12214501430) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 138001998282822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145159) (lf 3244397) (lf 7305793441184017317910) (lf 118209782145159)) (node (lf 499739) (lf 117660831105108) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 9298077842039919706156) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443662547) (lf 1130538760896692312) (lf 16443662547) (lf 16443662547))) (node (node (lf 10847144912193109418018) (lf 131952334995472) (lf 135251071254566) (lf 10847144912193109418018)) (node (lf 175926223011896) (lf 1116987273641295888) (lf 175926223011896) (lf 175926223011896)) (node (lf 17114603743) (lf 9371954895824997842998) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 101164197019656) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 8707754992490189996044) (lf 4630683653)) (node (lf 97318524510351) (lf 16107044899) (lf 8560262135479863541828) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 918820091528314908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1044920335634071572) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 8560117993903508357140) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 1135007172595253302) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 688200) (lf 16309182611) (lf 16309182611)) (node (lf 62129856929839) (lf 1130517868027969592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261056275651919880) (lf 3375481) (lf 127553416003606) (lf 1261056275651919880)) (node (lf 2056383) (lf 1144031966183538774) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 1135002771931070510) (lf 761939) (lf 761939)) (node (lf 64328208916533) (lf 5460866824533992112136) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 15637733541) (lf 878297595318222876) (lf 13154779204) (lf 15637733541)) (node (lf 46734412161093) (lf 1116991671687872528) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 1144046255204073544) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543862660726840) (lf 7969930263337716285448) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 792723703900438542) (lf 4764803079)) (node (lf 106114751783085) (lf 810742495423397932) (lf 8707800060372300988486) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 117659287601196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145189) (lf 1130517865746268182) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023080250851336) (lf 3539277) (lf 8781623037976501747732) (lf 1225023080250851336)) (node (lf 135801968320663) (lf 1135012667535679552) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 16107044948) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114718443) (lf 972885277557686299) (lf 17114718443) (lf 17114718443))) (node (node (lf 12684861589) (lf 3383707) (lf 1098975077108449316) (lf 12684861589)) (node (lf 8389107757) (lf 10469212176) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 9150449850652492824628) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 7305577260705321746440) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15637880969) (lf 89620667334684) (lf 15839133804) (lf 15637880969)) (node (lf 12027736550504384708614) (lf 131948912115728) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 1130484879457419272) (lf 1892547) (lf 1892547)) (node (lf 1121531562716496056) (lf 134149546344456) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 114358739402766) (lf 13356032135)) (node (lf 16308936883) (lf 1080971124496269356) (lf 118761215164496) (lf 16308936883)) (node (lf 13624729743) (lf 138550143057966) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930661) (lf 138000521805862) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5704491029) (lf 3490145) (lf 9076536757075279380502) (lf 5704491029)) (node (lf 8120639541) (lf 139646433034307) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 138555109113976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792527921232) (lf 1130531063107223622) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1466531) (lf 107214463729680) (lf 129753378816036) (lf 1466531)) (node (lf 4228309039) (lf 589840) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 9371909858729212428340) (lf 6241820701) (lf 6241820701)) (node (lf 140204444672215) (lf 7305658325498614562824) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1417261) (lf 11678277678) (lf 8560226100085774745656) (lf 1417261)) (node (lf 48933703852101) (lf 1144050653250650128) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 1044920334828765192) (lf 7852564549) (lf 7852564549)) (node (lf 139104664527037) (lf 792716007184711692) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 548869) (lf 9335178535360133824700) (lf 82472767504396) (lf 548869)) (node (lf 11068532865973856059404) (lf 12080144436) (lf 8560262128882793775160) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 100066027552796) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1130538755527983112) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205138888510980100) (lf 3506477) (lf 792716007721582612) (lf 9740205138888510980100)) (node (lf 1482805) (lf 819750800632234030) (lf 129756331606096) (lf 1482805)) (node (lf 999913480043151502) (lf 112162266251316) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68726792429613) (lf 1130522264866586662) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733704834072708) (lf 3228003) (lf 882802294054748182) (lf 810733704834072708)) (node (lf 12953526455) (lf 1008918473160097859) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 7527082324569524437036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 16845946950) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10773348927598900822020) (lf 4832387088) (lf 1062946280223637542) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 16107044880) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 9150449851752004452406) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 891809492369981448) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7969822179145682452492) (lf 1335443)) (node (lf 8707655931444491223180) (lf 688163) (lf 8560181070686570725444) (lf 8707655931444491223180)) (node (lf 1925323) (lf 9150359765465805717532) (lf 1925323) (lf 1925323)) (node (lf 7986798663) (lf 96767426330644) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3375425) (lf 828759098391986196) (lf 95118293049483)) (node (lf 134702322458773) (lf 1135006070465912884) (lf 134156257230956) (lf 134702322458773)) (node (lf 15101206733) (lf 138550679928886) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590605) (lf 138004279984232) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117659959222406) (lf 3408241) (lf 7674737329858134196246) (lf 117659959222406)) (node (lf 1007679) (lf 136350381572180) (lf 1007679) (lf 1007679)) (node (lf 66526963769417) (lf 9372026947921477763116) (lf 66526963769417) (lf 66526963769417)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745419399) (lf 136352529055760) (lf 1044936280431722552) (lf 11745419399)) (node (lf 12953526449) (lf 95662343831568) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 1080976068271767624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393785) (lf 8707745983091911983112) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 114358605185036) (lf 13221568645)) (node (lf 96218744414351) (lf 16644333688) (lf 8707908145663846449220) (lf 96218744414351)) (node (lf 130306155323595) (lf 963856087936303132) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642313) (lf 10403086356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 7674728321559367811092) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 107215269199936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 16912449608) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 1071957873766367259) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221203) (lf 3539321) (lf 135249997512726) (lf 221203)) (node (lf 2056363) (lf 1135039058432458864) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 1144009971320127534) (lf 778315) (lf 778315)) (node (lf 139104933028069) (lf 76974940848136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15637880999) (lf 819740898585133084) (lf 972891880533196880) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 1135007169977434128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1135019264605585484) (lf 876647) (lf 876647)) (node (lf 136905775456473) (lf 114358336749576) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 8781388847497343172622) (lf 4764917767)) (node (lf 12953460909) (lf 94568939323436) (lf 9002983994349209714758) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 139649520484396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261412394) (lf 1130534358420930582) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013707411) (lf 3490133) (lf 130851816718356) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 5637734467) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 131955757547606) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040911023) (lf 1130534361507938372) (lf 16040911023) (lf 16040911023))) (node (node (lf 15101075613) (lf 89620666875920) (lf 101166076067876) (lf 15101075613)) (node (lf 16980123837) (lf 85766739034128) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1144013269854912564) (lf 1728667) (lf 1728667)) (node (lf 66528440279095) (lf 81372987424776) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1044936280432230536) (lf 1116982328255512604) (lf 7674728341350577111096) (lf 1044936280432230536)) (node (lf 1035945575395639430) (lf 1080976068271767568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 138000521560072) (lf 1990851) (lf 1990851)) (node (lf 1007723) (lf 6051198665889813790732) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1106053) (lf 14093884496544902398014) (lf 7231862344203410636812) (lf 1106053)) (node (lf 130304007577771) (lf 13087719478) (lf 118759604551736) (lf 130304007577771)) (node (lf 57730333745161) (lf 10469670940) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 1130504670935449612) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3375413) (lf 7674521155976508391444) (lf 11476770955)) (node (lf 64325255864357) (lf 1144009973803499566) (lf 9076843038133824847960) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 131953475846196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091627) (lf 1130538757541249062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 810733704834072708) (lf 3178857) (lf 11812388886) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1080976073842098252) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 918828887084433452) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367919587504) (lf 1130533262801600592) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12148056197) (lf 10939432976) (lf 7674728331454972461094) (lf 12148056197)) (node (lf 1144019871287656622) (lf 783720896249823248) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16980353181) (lf 1116992771199664182) (lf 16980353181) (lf 16980353181)) (node (lf 140204310323383) (lf 11812274184) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7674728317161321299980) (lf 872488965)) (node (lf 1433647) (lf 14362632278) (lf 108864805060676) (lf 1433647)) (node (lf 42336231399437) (lf 7527082315773431414812) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 882786895388696596) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 3506497) (lf 972874286468104212) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 963877534855512118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430988) (lf 12885590080) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368016167116) (lf 138005219508342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825393673) (lf 3391859) (lf 8560226081394077073430) (lf 3825393673)) (node (lf 1548467) (lf 138546787287107) (lf 1548467) (lf 1548467)) (node (lf 136904298930391) (lf 7896026214343152943150) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329415253) (lf 15838961772) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15503515783) (lf 139646432993296) (lf 12349472824) (lf 15503515783)) (node (lf 614467) (lf 1135002771930857488) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 131948912214088) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077785) (lf 107761266884616) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 6051198666989325418510) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 16912449603) (lf 9003074065242245660740) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 95669054717996) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196222757368004680) (lf 1130494776001740822) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95667109314694) (lf 3457353) (lf 7674737328758622568468) (lf 95667109314694)) (node (lf 101717107859607) (lf 105564055699520) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 123158993305676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192090799) (lf 12349300792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286173) (lf 3391869) (lf 8560036937906308562980) (lf 1286173)) (node (lf 4362575917) (lf 1144046255204073539) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 9298239972726016966702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982863588) (lf 78074452492296) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15637815461) (lf 878307490923020316) (lf 1098992670099800144) (lf 15637815461)) (node (lf 1026932878448541828) (lf 105558753935376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 1117010363385823316) (lf 1892581) (lf 1892581)) (node (lf 136905641238713) (lf 118756383326216) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 882802293517877262) (lf 11208302727)) (node (lf 1080969475564880044) (lf 918828887084392492) (lf 9003074066341757288518) (lf 1080969475564880044)) (node (lf 14966988999) (lf 11677532206) (lf 14966988999) (lf 14966988999)) (node (lf 16040943819) (lf 10403102742) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 3359067) (lf 792723704437309462) (lf 14161436819)) (node (lf 3825655861) (lf 131952334995528) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 131956428636256) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 13154607172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1835200) (lf 548880) (lf 107763145932836) (lf 1835200)) (node (lf 12684992669) (lf 1134992876326060048) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 8855355988668131672116) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 7305586267904576503816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7181033515) (lf 1134992876326379548) (lf 107764488110136) (lf 7181033515)) (node (lf 40136939708425) (lf 136347495596048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 891797947497889800) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 7231790286609372577804) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 1148555360443678942) (lf 90169349013516) (lf 1597573)) (node (lf 103915728511141) (lf 589859) (lf 9003074058645175894072) (lf 103915728511141)) (node (lf 99135754527523827993837576) (lf 136349911810076) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3506485) (lf 82473304375316) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 918841538447507508) (lf 130856380121176) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 105565330604086) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 101166881923128) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838921751) (lf 3342697) (lf 7969822184643240591382) (lf 5838921751)) (node (lf 516157) (lf 1144026466477916236) (lf 516157) (lf 516157)) (node (lf 6510288983) (lf 918828887621337132) (lf 6510288983) (lf 6510288983)) (node (lf 7986913395) (lf 1044953871208480856) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229502117) (lf 123156241842192) (lf 118758396592166) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 918828887084204048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 8855401025763917086774) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 7969822176946659196936) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 107761535320076) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 15033720928) (lf 9002947964452679057476) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 918820090991411228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 936833944576983060) (lf 16040911047) (lf 16040911047))) (node (node (lf 918820095354028164) (lf 3195205) (lf 7231952420594004721684) (lf 918820095354028164)) (node (lf 31339772796951) (lf 1116992774085738550) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704933395) (lf 138551351017536) (lf 5704933395) (lf 5704933395)) (node (lf 9298226494919463764140) (lf 1130511270958104632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972860937) (lf 3252619) (lf 114359276273686) (lf 5972860937)) (node (lf 1564851) (lf 139651063988308) (lf 1564851) (lf 1564851)) (node (lf 136354476007638) (lf 9371810776238875213870) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528305913909) (lf 16375832692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11879637157) (lf 13087506460) (lf 1044942877501489220) (lf 11879637157)) (node (lf 1663171) (lf 98960878764048) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 1135024762163740744) (lf 123709890961617) (lf 123709890961617)) (node (lf 13872496543863466164280) (lf 8707754990291166740488) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 6051207674188580175886) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 17047249022) (lf 135253084520516) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 11543314476) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145191) (lf 1130511268676403222) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361882121) (lf 3440973) (lf 8560226080294565445652) (lf 44531361882121)) (node (lf 135801968418983) (lf 1116998271643877440) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 139651667968076) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 1130512371275055172) (lf 17114734831) (lf 17114734831))) (node (node (lf 10478164998020038606860) (lf 3506557) (lf 891809494249029668) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 1144052854756982908) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 7084369478396991160372) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980596) (lf 792714907404632072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416589961) (lf 918823944650850332) (lf 14496956504) (lf 12416589961)) (node (lf 12027736550504451858498) (lf 112155286896656) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876131) (lf 9372062999808240975958) (lf 1876131) (lf 1876131)) (node (lf 1121531563521933496) (lf 127552476479496) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 7969822180245194080270) (lf 13355835527)) (node (lf 3691405331) (lf 107213927120940) (lf 8707836094666878156880) (lf 3691405331)) (node (lf 14966988943) (lf 123156980039726) (lf 14966988943) (lf 14966988943)) (node (lf 68727060930667) (lf 1130504672546062372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5704425491) (lf 3408225) (lf 8560027923010472411158) (lf 5704425491)) (node (lf 8120639543) (lf 136352529055816) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 136355548954736) (lf 135804653068487) (lf 135804653068487)) (node (lf 1657386792662171752) (lf 972886377069330459) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1351843) (lf 107213926793232) (lf 114360215797796) (lf 1351843)) (node (lf 4362592311) (lf 12080021520) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1080962874132299828) (lf 6510321693) (lf 6510321693)) (node (lf 136905775538391) (lf 82472499068936) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745452171) (lf 11544059948) (lf 9076689898154307928120) (lf 11745452171)) (node (lf 57730333745223) (lf 1135039055815114768) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 972852292208517128) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 8559955859918876213260) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 972874285931233292) (lf 1597575)) (node (lf 130304812884133) (lf 13690830883) (lf 134152767569976) (lf 130304812884133)) (node (lf 5167996939) (lf 7084324429206577840156) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 1130485979774369812) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 3391803) (lf 8560027921910960783380) (lf 24740957921293)) (node (lf 99517816152213) (lf 1008913530995081268) (lf 9076897090125446414440) (lf 99517816152213)) (node (lf 62128917192777) (lf 117659958689846) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 114361021718608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100065692762246) (lf 3244399) (lf 7674728322658879438870) (lf 100065692762246)) (node (lf 1007677) (lf 123151745450051) (lf 1007677) (lf 1007677)) (node (lf 66526963769429) (lf 9371864818334892130348) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443662515) (lf 14496784472) (lf 16443662515) (lf 16443662515))) (node (node (lf 10847144907794593103878) (lf 131948912074768) (lf 882806693846089784) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 1135001672419213328) (lf 12953575609) (lf 12953575609)) (node (lf 1827031) (lf 1116998268757803072) (lf 1827031) (lf 1827031)) (node (lf 9372058511608756486326) (lf 7305793433487435923464) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 108861046964236) (lf 4630814725)) (node (lf 131403519221927) (lf 16107462768) (lf 8707836088069808390212) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 7896125283639350624284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707908) (lf 3342661) (lf 8781478922788425629716) (lf 918828892453707908)) (node (lf 65424767508503) (lf 1144014371850010678) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771729391762) (lf 14362001480) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826572574823) (lf 972878684984377400) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261056277933637652) (lf 3408249) (lf 9003074039953478221846) (lf 1261056277933637652)) (node (lf 1466539) (lf 1135030264486920288) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 1144009971320029230) (lf 761931) (lf 761931)) (node (lf 112434528969722038816768052) (lf 792710509358055432) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416589991) (lf 810737553593761820) (lf 936857585956028486) (lf 12416589991)) (node (lf 55530505183301) (lf 1135006070465789968) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764496) (lf 1144052852273938504) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 13872496542763149099064) (lf 8560226073697495678984) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 6789140487533087719438) (lf 1543626759)) (node (lf 132503030849709) (lf 819749701120606252) (lf 9002947965552190685254) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 123156845821996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016101) (lf 1130522263792844822) (lf 16712016101) (lf 16712016101))) (node (node (lf 1225023080250834952) (lf 3375445) (lf 118757188632596) (lf 1225023080250834952)) (node (lf 7010591510958326464662) (lf 1144019869408149568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 16643981396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 1130522266879852612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832345237) (lf 3408255) (lf 11812503588) (lf 14832345237)) (node (lf 8389107741) (lf 774704900767711248) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 98961684234292) (lf 2056415) (lf 2056415)) (node (lf 66528440377431) (lf 7674512142180183867400) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 828759099600830600) (lf 85767544659996) (lf 15973351534) (lf 828759099600830600)) (node (lf 15503909063) (lf 136347495497744) (lf 15503909063) (lf 15503909063)) (node (lf 1892515) (lf 698140414741495816) (lf 1892515) (lf 1892515)) (node (lf 1121530463204868280) (lf 135249057988616) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1122313) (lf 3375405) (lf 118756785979406) (lf 1122313)) (node (lf 12282388627) (lf 1116987276527599660) (lf 8707908152260916215888) (lf 12282388627)) (node (lf 16040681615) (lf 139649654702126) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930637) (lf 1130504672680280102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5704687637) (lf 3514795) (lf 90170020102166) (lf 5704687637)) (node (lf 8120705081) (lf 139651063988296) (lf 8120705081) (lf 8120705081)) (node (lf 8191327264458147414166) (lf 139654620758136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107241) (lf 1130533262130511942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351717) (lf 100060054863888) (lf 134151425392676) (lf 1351717)) (node (lf 8523341879) (lf 13690830864) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9150593965840568942644) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672183) (lf 7674593206973476683784) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 24741897609229) (lf 11677491246) (lf 8781587028970692018232) (lf 24741897609229)) (node (lf 57729796874309) (lf 1144052852273938448) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1130531058946473992) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703836) (lf 7231799293808627335180) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 548871) (lf 2089087) (lf 6125057699778824273932) (lf 548871)) (node (lf 90673421238057828838834188) (lf 13087703092) (lf 8781623057767711047736) (lf 90673421238057828838834188)) (node (lf 57730333810761) (lf 105563585773596) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 10402988040) (lf 15638241445) (lf 15638241445))) (node (node (lf 9195012228) (lf 3522861) (lf 6789077440436839301140) (lf 9195012228)) (node (lf 31339638579237) (lf 864786796906020910) (lf 135253889826896) (lf 31339638579237)) (node (lf 1071971074081079438) (lf 12080283700) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68726792233005) (lf 1130533259983028262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85771907383428) (lf 3260771) (lf 891809493309505558) (lf 85771907383428)) (node (lf 136902151184567) (lf 1008918479804039244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 8855247897879028072492) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 972891879123910736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12148121765) (lf 13086818320) (lf 11812519974) (lf 12148121765)) (node (lf 12819292335) (lf 16643981328) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 9371810780636921724982) (lf 15101304989) (lf 15101304989)) (node (lf 140204310421687) (lf 936845488643768328) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597587) (lf 3326211) (lf 8707691942095406694412) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1335380) (lf 8707755023276515573828) (lf 8707709976289488486540)) (node (lf 1663115) (lf 9371720694350722990108) (lf 1663115) (lf 1663115)) (node (lf 7986798631) (lf 138000521658388) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3408193) (lf 882802293920530452) (lf 112710479093899)) (node (lf 6936804533563976614036) (lf 1144013272338382900) (lf 135255768875116) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 139650191573046) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590573) (lf 138004548419692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675913) (lf 3441009) (lf 7969885235038023893014) (lf 1543675913)) (node (lf 417835) (lf 136347495596099) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 9372080991117006307372) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 15570526312) (lf 2007157) (lf 2007157))) (node (node (lf 15503581351) (lf 138546787147792) (lf 1071957878195994680) (lf 15503581351)) (node (lf 869299194305118384) (lf 918829986595848208) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 1135019264605519944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 8781532959386884407304) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 8560262104693537964044) (lf 10000375941)) (node (lf 105015105872015) (lf 16643981379) (lf 9003056050843736145988) (lf 105015105872015)) (node (lf 130305886871749) (lf 1080949679992766492) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820872) (lf 9933119508) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1215997189164187654) (lf 3375433) (lf 8560172037099036901396) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 918839888039215168) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 17046683720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143666995246) (lf 1130534360702631992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1286299) (lf 3187075) (lf 6789149506826970382372) (lf 1286299)) (node (lf 2056347) (lf 1135039055815114819) (lf 2056347) (lf 2056347)) (node (lf 778267) (lf 9371909855430677545006) (lf 778267) (lf 778267)) (node (lf 139104933028021) (lf 792711608869699592) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15637733513) (lf 878301993364799516) (lf 1044949474571255888) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 1144014369366392848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 9298122895628379537484) (lf 843843) (lf 843843)) (node (lf 136905775456441) (lf 8560262102494514708488) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 9002749776382260445198) (lf 4765048839)) (node (lf 16174686381) (lf 94562832375852) (lf 118760544075846) (lf 16174686381)) (node (lf 14027415751) (lf 98967723868206) (lf 14027415751) (lf 14027415751)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3539285) (lf 9076897043945958047764) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 13086916680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 136353804124246) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114718383) (lf 1130537660042870852) (lf 17114718383) (lf 17114718383))) (node (node (lf 1573020) (lf 85766403489808) (lf 7305793448880598712356) (lf 1573020)) (node (lf 12685058221) (lf 85767544340496) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 918833285667848244) (lf 2056395) (lf 2056395)) (node (lf 66528440148023) (lf 6124994647185017716744) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1044936280432214152) (lf 1116978477548462108) (lf 7969876246530466807864) (lf 1044936280432214152)) (node (lf 44535120453701) (lf 1117004865827602448) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 1130504670667014152) (lf 1990819) (lf 1990819)) (node (lf 2072827) (lf 6124985642184786214924) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 7305649320498383061004) (lf 1138821)) (node (lf 95119232770189) (lf 12885426211) (lf 9003056044246666379320) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 117658213859356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1130512367516958732) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3391797) (lf 7969669061156398088212) (lf 11476787339)) (node (lf 64325255864341) (lf 864790095440904244) (lf 127557845188696) (lf 64325255864341)) (node (lf 1712209) (lf 136351522422836) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 11141341222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966516703364) (lf 3211625) (lf 7231952421693516349462) (lf 98966516703364)) (node (lf 16711622837) (lf 1117004868713644108) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 963864884029227052) (lf 5973401685) (lf 5973401685)) (node (lf 1085498367919390896) (lf 13959299099) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15369412773) (lf 5637693456) (lf 107763280150566) (lf 15369412773)) (node (lf 1581121) (lf 810742494416699408) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1135007169977581622) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 7231952413996934955016) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7969876222341210996748) (lf 2483101701)) (node (lf 61026049810471) (lf 14362001475) (lf 7969930296323065118788) (lf 61026049810471)) (node (lf 59928820162629) (lf 7896017197248293535772) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 1130511268542185492) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3522881) (lf 1044931880506163220) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 1008906383028650038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1441819) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972877321) (lf 3277173) (lf 8707800033984021921814) (lf 5972877321)) (node (lf 1548459) (lf 138551552344148) (lf 1548459) (lf 1548459)) (node (lf 15034163414) (lf 8264961095818015064110) (lf 15034163414) (lf 15034163414)) (node (lf 68727597867093) (lf 16846258284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100617059360903) (lf 139651063988240) (lf 891820490170613828) (lf 100617059360903)) (node (lf 680003) (lf 1144009971319816208) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 138546787287112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077753) (lf 7674737322161552801800) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 3391763) (lf 792714907807285262) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 16913031292) (lf 129755526299716) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 98967589650476) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196226605860044872) (lf 138000521674774) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9346855575561) (lf 3490121) (lf 7969885233938512265236) (lf 9346855575561)) (node (lf 135802102669479) (lf 105558753960000) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 131955086458956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203907735783) (lf 16845832248) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10478020865789331144716) (lf 3416479) (lf 91270471270436) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1135043456478969976) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 9298276001523035996206) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 5534689829625983565832) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416491657) (lf 89620667236380) (lf 13960085584) (lf 12416491657)) (node (lf 125357547602052) (lf 1008911876090232848) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 1135030259721961556) (lf 1925349) (lf 1925349)) (node (lf 136905641107641) (lf 8707908112678497615880) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 936845489046421518) (lf 13355786375)) (node (lf 1466419) (lf 918841537910636588) (lf 129755660517446) (lf 1466419)) (node (lf 16040730823) (lf 112161863598126) (lf 16040730823) (lf 16040730823)) (node (lf 16040943787) (lf 16845553686) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 6789140491931134230550) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 131948912115779) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 136354475212896) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856946257) (lf 13154345028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15033958556) (lf 1597456) (lf 7969885242734605287460) (lf 15033958556)) (node (lf 16980091053) (lf 1144000075715018768) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 9298077846437966217268) (lf 6510321749) (lf 6510321749)) (node (lf 113038991888536552793096246) (lf 7674521149379438624776) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745468587) (lf 1135014318951071772) (lf 7674737348549831868472) (lf 11745468587)) (node (lf 48933703852103) (lf 138546787287056) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 1130512367248523272) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 7305577262904345001996) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 1148555360443678910) (lf 828759097855115276) (lf 1138823)) (node (lf 97318390243469) (lf 1335368) (lf 129754720993336) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 138548935098396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 138000521609230) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3359031) (lf 6125057704176870785044) (lf 15944059559947)) (node (lf 93091568025198314593337364) (lf 98966985932852) (lf 9076897081329353392216) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 12214403126) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 138001058758712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256777044238822162438) (lf 3359083) (lf 9076626829067826954262) (lf 10256777044238822162438)) (node (lf 499763) (lf 1144026463994478659) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 7896125292435443646508) (lf 5973401673) (lf 5973401673)) (node (lf 111830139851395719213236274) (lf 1130531064315183192) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8412526040113556504708) (lf 123151745310736) (lf 129753513033766) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 94563637493776) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321431) (lf 9371909859828724056118) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968232630) (lf 8560117987306438590472) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 7674737324360576057356) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 15033172035) (lf 9076734940747651481668) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 85767544700956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130517865612050452) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3227973) (lf 7674674278363839266836) (lf 918828891447050372)) (node (lf 65424767508531) (lf 1116992771199623222) (lf 65424767508531) (lf 65424767508531)) (node (lf 16309215443) (lf 139650862661696) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 1130512370469748792) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5973155861) (lf 3277175) (lf 118757322850326) (lf 5973155861)) (node (lf 1564843) (lf 1080981571400237142) (lf 1564843) (lf 1564843)) (node (lf 16644833497) (lf 95663149350958) (lf 16644833497) (lf 16644833497)) (node (lf 68727329300565) (lf 16846323828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12416508069) (lf 774708756574732316) (lf 1062957276011003972) (lf 12416508069)) (node (lf 1728707) (lf 918833285130780688) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 1117024657037197384) (lf 15101305049) (lf 15101305049)) (node (lf 13872496543863466033208) (lf 9076689871766028861448) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 82472901722126) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 878297596391964716) (lf 7969930297422576746566) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 112161729380396) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016103) (lf 1130512368188047382) (lf 16712016103) (lf 16712016103))) (node (node (lf 1224988445433233416) (lf 3457357) (lf 8707800032884510294036) (lf 1224988445433233416)) (node (lf 135802505322663) (lf 1116998268757762112) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 14362001492) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 936856485035114564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663780156267462668) (lf 3539325) (lf 972874287541846052) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 1144052852273938499) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 9150404814656219037748) (lf 1810587) (lf 1810587)) (node (lf 1135043461982748852) (lf 6789068426640514777096) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15637881009) (lf 918820090991370268) (lf 1062977067220303976) (lf 15637881009)) (node (lf 12027736542807803314182) (lf 5637734416) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 9372063005305799114848) (lf 1925351) (lf 1925351)) (node (lf 1121531563521802424) (lf 129751499767816) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 101164599672846) (lf 11208417415)) (node (lf 12282405043) (lf 1080958479508570156) (lf 8781623070961850581072) (lf 12282405043)) (node (lf 16040730767) (lf 131953073193006) (lf 16040730767) (lf 16040730767)) (node (lf 62129722712141) (lf 1130537657895387172) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1946329093) (lf 3440993) (lf 8781388851895389683734) (lf 1946329093)) (node (lf 4362543157) (lf 138546787188803) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068439) (lf 138554572243056) (lf 135804653068439) (lf 135804653068439)) (node (lf 1657386792662171728) (lf 1130522267014070342) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1368227) (lf 98966985670672) (lf 8560262117887677497380) (lf 1368227)) (node (lf 4362592303) (lf 12214255632) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 1116991671688134708) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538359) (lf 90169080578056) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15772016811) (lf 11543273516) (lf 108863999754296) (lf 15772016811)) (node (lf 48933166964745) (lf 1144046255204073488) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 972862740790706184) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 9002677717688710758412) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1098975075497836556) (lf 1204363)) (node (lf 130303739076749) (lf 13691543628) (lf 135252279214136) (lf 130303739076749)) (node (lf 1679563) (lf 774704902646890524) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 1130493676355878932) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143965709) (lf 3506491) (lf 90169885884436) (lf 42333143965709)) (node (lf 134702322573461) (lf 1080962877555081268) (lf 134155988795496) (lf 134702322573461)) (node (lf 53331750363153) (lf 123157516910646) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091597) (lf 138002669371472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117657878806662) (lf 3285391) (lf 7969876227838769135638) (lf 117657878806662)) (node (lf 516147) (lf 123158389325908) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 1080958476085788716) (lf 6510288981) (lf 6510288981)) (node (lf 16577880275) (lf 14496522328) (lf 16577880275) (lf 16577880275))) (node (node (lf 10847144912192639614982) (lf 131954482479120) (lf 891813893100847160) (lf 10847144912192639614982)) (node (lf 12953575601) (lf 1144008871808172048) (lf 12953575601) (lf 12953575601)) (node (lf 17114587351) (lf 9150593972437638709312) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 7969930265536739541004) (lf 9463472261)) (node (lf 105015240155279) (lf 16107044931) (lf 9002983993249698086980) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 9150503880653881835548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 1130537656821645332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3162439) (lf 9002839851673342902292) (lf 1171471)) (node (lf 65424633258023) (lf 1144021519950659638) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133264076869) (lf 15033172040) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856897071) (lf 1130522266074546232) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1261056277933637640) (lf 3424633) (lf 129752439291926) (lf 1261056277933637640)) (node (lf 1466523) (lf 1117024659922944112) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 9150503890549486485550) (lf 1007709) (lf 1007709)) (node (lf 139104933028083) (lf 6789032397843495747592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11879637129) (lf 810733699330375708) (lf 972886382975057990) (lf 11879637129)) (node (lf 55531042054213) (lf 100060390408208) (lf 55531042054213) (lf 55531042054213)) (node (lf 843877) (lf 963882476215369804) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 8707800026287440527368) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 7231862345302922264590) (lf 2617368583)) (node (lf 12953460911) (lf 819749694678155308) (lf 9076734941847163109446) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 131952938975276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712081641) (lf 1044920335768289302) (lf 16712081641) (lf 16712081641))) (node (node (lf 1543675923) (lf 3391829) (lf 8707908119275567382548) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 112155286896707) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 16912449620) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040943791) (lf 1044942876092203076) (lf 16040943791) (lf 16040943791))) (node (node (lf 12684861581) (lf 3441023) (lf 7305739405685070168100) (lf 12684861581)) (node (lf 12953559221) (lf 783712100156669968) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 963869282075738164) (lf 1826971) (lf 1826971)) (node (lf 66528440377399) (lf 7969660047360073564168) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1044936280432230564) (lf 107212853379100) (lf 16376004724) (lf 1044936280432230564)) (node (lf 14430036103) (lf 138546787188752) (lf 14430036103) (lf 14430036103)) (node (lf 1990891) (lf 1130485978969063432) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 792711609138135052) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1140924423) (lf 3391789) (lf 129751902421006) (lf 1140924423)) (node (lf 16308953267) (lf 1135001675037114412) (lf 9003056057440805912656) (lf 16308953267)) (node (lf 14966907023) (lf 100067638165556) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930605) (lf 1130511269750145062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 3539297) (lf 7305658333195195957270) (lf 46732801187861)) (node (lf 106115288719541) (lf 112155823800387) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 139654889193596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107185) (lf 1130537660177088582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29140078338053) (lf 105564055535632) (lf 828759099599945766) (lf 29140078338053)) (node (lf 8523341871) (lf 688144) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 9298167918430513791028) (lf 6241755165) (lf 6241755165)) (node (lf 136905775440087) (lf 91268592222216) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 59926403915789) (lf 13087653934) (lf 9002947957855609290808) (lf 59926403915789)) (node (lf 44535120437257) (lf 94568469331996) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1130533257969762312) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703804) (lf 7305586270103599759372) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 548883) (lf 14093884496544902529118) (lf 792723703766220812) (lf 548883)) (node (lf 11068532865973856010252) (lf 12215148598) (lf 9002983986652628320312) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 10469572636) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 16845438984) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3359023) (lf 7231799298206673846292) (lf 1006739467)) (node (lf 64324987412517) (lf 878307492130979886) (lf 8707908156658962727000) (lf 64324987412517)) (node (lf 1071978771065159822) (lf 117659824472116) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110016824881924623630630988) (lf 1130534359494672422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 98966516703378) (lf 3309923) (lf 972874286602321942) (lf 98966516703378)) (node (lf 16711622839) (lf 1080976071694614604) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 9297969755648862617644) (lf 53332287348821) (lf 53332287348821)) (node (lf 132506789224625) (lf 1044949473161969744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11611185285) (lf 112155286855696) (lf 7674674288259443916838) (lf 11611185285)) (node (lf 17114325175) (lf 16912449552) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 963870381587365942) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 972874285662797832) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 101164465455116) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 688195) (lf 9002902928456405270596) (lf 8707709974640019669132)) (node (lf 1679437) (lf 7527055294175667142684) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 828743699054944276) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3440961) (lf 891809493175287828) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 864791194952532022) (lf 135256305746036) (lf 9002857885867424759972)) (node (lf 16175079633) (lf 12885491776) (lf 16175079633) (lf 16175079633)) (node (lf 130307497500845) (lf 138004682637422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825393685) (lf 3457393) (lf 8560181045397803286550) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 136352529055828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120967257) (lf 7084369475098456277038) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867123) (lf 16846225512) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282290311) (lf 138551552344080) (lf 1098979475960266808) (lf 12282290311)) (node (lf 565315) (lf 1008901980485435408) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1144026463994478664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440295481) (lf 9002893888271801679880) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 8707836057283482812428) (lf 11074117765)) (node (lf 131404458746023) (lf 16644595832) (lf 9076843027138708570180) (lf 131404458746023)) (node (lf 112713566560397) (lf 1134992876326518812) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860044900) (lf 16845537300) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222795) (lf 3408201) (lf 9076680871163843870740) (lf 11745222795)) (node (lf 101717107957911) (lf 918839882200670272) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 13690896460) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735787) (lf 1130537659237564472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 3219847) (lf 7231871364596804927524) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1135039060579942512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 9150593962542034059310) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 6789041405042750504968) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416589989) (lf 864780749122306076) (lf 1062963873080770640) (lf 12416589989)) (node (lf 125358017388738) (lf 105557948629008) (lf 125358017388738) (lf 125358017388738)) (node (lf 942147) (lf 9371909871923351961676) (lf 942147) (lf 942147)) (node (lf 136905775325369) (lf 8781623031379431981064) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9076536752677232869390) (lf 9597689991)) (node (lf 132504104607917) (lf 107213927022636) (lf 9003056051943247773766) (lf 132504104607917)) (node (lf 16040730827) (lf 100067235512366) (lf 16040730827) (lf 16040730827)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3359063) (lf 134150351650836) (lf 12013723795)) (node (lf 1515577) (lf 117658683621448) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 138552827412566) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 1130538759554515012) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1835164) (lf 107212852920336) (lf 7969876235535350530084) (lf 1835164)) (node (lf 12685058205) (lf 1080949679992307728) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 7896125296833490157620) (lf 1663131) (lf 1663131)) (node (lf 69826975260759) (lf 6789077433839769534472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400875) (lf 1116999920441557020) (lf 8560172056890246201400) (lf 1400875)) (node (lf 48933166964805) (lf 1135019264605519888) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 882790748243132424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 792714907673067532) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 8560027917512914272268) (lf 1204357)) (node (lf 130303739125925) (lf 12886237248) (lf 9076843020541638803512) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 123155772080156) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1130533258238197772) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3424565) (lf 8559964871516177481748) (lf 13624270987)) (node (lf 64324987297813) (lf 98966985834548) (lf 9003074076237361938520) (lf 64324987297813)) (node (lf 53331750395977) (lf 138550545711156) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 16845684774) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3260777) (lf 7305739397988488773654) (lf 1237015)) (node (lf 16711688377) (lf 1135019264605519939) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 1080958476085690412) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367650955440) (lf 13959913552) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15369281669) (lf 13086916624) (lf 108862791794726) (lf 15369281669)) (node (lf 1441187619047702584) (lf 864785690750451728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 1144014369366540342) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 7305739390291907379208) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8560172032700990390284) (lf 4630585349)) (node (lf 61026049777679) (lf 14362894422) (lf 8560226106682844512324) (lf 61026049777679)) (node (lf 44535388872717) (lf 9297969746852769595420) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 891797948303196180) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3547567) (lf 1062946279015677972) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 1080963977066709046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 131954281152576) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 1441947) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5973155863) (lf 3309941) (lf 9002947939163911618582) (lf 5973155863)) (node (lf 1548443) (lf 139648916504660) (lf 1548443) (lf 1548443)) (node (lf 136354476007638) (lf 9150404811357684154414) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727597867061) (lf 16846274670) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127005875364007) (lf 10940022812) (lf 936856486444400708) (lf 127005875364007)) (node (lf 1614019) (lf 819754091852234768) (lf 1614019) (lf 1614019)) (node (lf 15101321433) (lf 139646433132616) (lf 15101321433) (lf 15101321433)) (node (lf 66528305946681) (lf 7969885227341442498568) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 6789068429939049660430) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 17046986878) (lf 130855037943876) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 100067101294636) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282196226605860028488) (lf 1130504671606538262) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 44531361898509) (lf 3539273) (lf 8560181044298291658772) (lf 44531361898509)) (node (lf 135802102669463) (lf 1080969474624847936) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 136353133035596) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 891820483057057819) (lf 16175194343) (lf 16175194343))) (node (node (lf 10478164980977407000588) (lf 3441021) (lf 828759099465728036) (lf 10478164980977407000588)) (node (lf 8389140541) (lf 1135043453861691459) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 9372062977818008420398) (lf 1810643) (lf 1810643)) (node (lf 1135043461982863540) (lf 6051198663690790535176) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15637880997) (lf 85766739353628) (lf 1044953872617767000) (lf 15637880997)) (node (lf 1026932878448541828) (lf 1116998268757737488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 1117024657037197396) (lf 1990885) (lf 1990885)) (node (lf 136904835801273) (lf 9003056017858387312648) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 11812323342) (lf 10134610055)) (node (lf 3691421747) (lf 94568939421740) (lf 135253218738246) (lf 3691421747)) (node (lf 14027382927) (lf 11677630510) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023324234301610) (lf 747687708499165220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3318163) (lf 7231862349700968775702) (lf 1220629)) (node (lf 4362543159) (lf 131954482479176) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 138553498501216) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 16845930564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 303139) (lf 94568939094032) (lf 8560181053094384680996) (lf 303139)) (node (lf 16980091037) (lf 11543085072) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 963869282075836468) (lf 6510321741) (lf 6510321741)) (node (lf 113039213249465437307715638) (lf 7969669054559328321544) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 11611234443) (lf 1144000075715338268) (lf 7969885253729721565240) (lf 11611234443)) (node (lf 57729796874311) (lf 139646433132560) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 936833943771676680) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 7674512144379207122956) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 1148555360443547838) (lf 882802293383659532) (lf 1204359)) (node (lf 130304007577765) (lf 589891) (lf 130854232637496) (lf 130304007577765)) (node (lf 1663051) (lf 139648446742556) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 16845488142) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740152582155) (lf 3424567) (lf 7231862348601457147924) (lf 24740152582155)) (node (lf 93091568025198314593222676) (lf 107214463991860) (lf 134154915053656) (lf 93091568025198314593222676)) (node (lf 53331750395921) (lf 112162400469046) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 138001864065092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145171) (lf 3195245) (lf 101165136543766) (lf 118209782145171)) (node (lf 499755) (lf 117653516222531) (lf 499755) (lf 499755)) (node (lf 8120901719) (lf 9150503889449974857772) (lf 8120901719) (lf 8120901719)) (node (lf 16577896691) (lf 1130537661385048152) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 123158389325840) (lf 134151559610406) (lf 1368103)) (node (lf 175926223028280) (lf 1080958476085461008) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 9150593966940080570422) (lf 1843423) (lf 1843423)) (node (lf 9150697582724241866934) (lf 8781478916191355863048) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 7969885229540465754124) (lf 2483200005)) (node (lf 97318524510375) (lf 15033983072) (lf 114362363281476) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 963856087936204828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1130522263658627092) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707914) (lf 3260741) (lf 7969822183543728963604) (lf 918828892453707914)) (node (lf 31339772698647) (lf 1116999922186387510) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 13690830920) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 936849887965347896) (lf 1957999) (lf 1957999))) (node (node (lf 5973155849) (lf 3342711) (lf 8707908120375079010326) (lf 5973155849)) (node (lf 1564827) (lf 1117010368419266646) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1080959575597318190) (lf 778333) (lf 778333)) (node (lf 68727329169461) (lf 16846340214) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11208532105) (lf 774704902311346204) (lf 1071964475265761348) (lf 11208532105)) (node (lf 1613893) (lf 98961684070416) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1135039055815114824) (lf 15101305041) (lf 15101305041)) (node (lf 113643491687329514818043960) (lf 108860778528776) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 6125057700878335901710) (lf 2617319431)) (node (lf 11879702701) (lf 810742501865848876) (lf 8560226107782356140102) (lf 11879702701)) (node (lf 130305886822541) (lf 11543412780) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 936833944711200790) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225023080250851340) (lf 3490125) (lf 114359142055956) (lf 1225023080250851340)) (node (lf 135802505322647) (lf 1135012670153392192) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 15033172052) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194287) (lf 1130517868833275972) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312397) (lf 3359103) (lf 1044931881579905060) (lf 10537312397)) (node (lf 4094009373) (lf 1144052856904466556) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 8265006135112823734324) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 15637815433) (lf 918841536836894748) (lf 15570698344) (lf 15637815433)) (node (lf 98531217821732469624815622) (lf 117653516124176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 9372081028500401651824) (lf 1990887) (lf 1990887)) (node (lf 9187586568371679461560) (lf 130851011411976) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13355901063) (lf 3309863) (lf 108861181181966) (lf 13355901063)) (node (lf 12148170899) (lf 1080958476085649452) (lf 9002983999846767853648) (lf 12148170899)) (node (lf 16040681671) (lf 136351119769646) (lf 16040681671) (lf 16040681671)) (node (lf 68726792478765) (lf 16845668388) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3557007381) (lf 3473761) (lf 9002749780780306956310) (lf 3557007381)) (node (lf 66524816023605) (lf 138551552344136) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 139654083887216) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662138960) (lf 1044943975603830854) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1400995) (lf 98960543219728) (lf 118758262374436) (lf 1400995)) (node (lf 8523358271) (lf 12885426192) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 1135006070466052148) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672231) (lf 7231871349203642138632) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8633859947400709554314) (lf 13087637548) (lf 7969930289725995352120) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1135043453861691408) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1130522262853320712) (lf 7315693605) (lf 7315693605)) (node (lf 114852565098911132447113276) (lf 81373255860236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335435) (lf 3227907) (lf 11812306956) (lf 1335435)) (node (lf 6936768500368374268044) (lf 13690830915) (lf 7674737355146901635140) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 7895981168451274506268) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 747682760227078164) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217707533) (lf 3522875) (lf 8560036929110215540756) (lf 42334217707533)) (node (lf 134702591025301) (lf 1116991674574110772) (lf 135255500439656) (lf 134702591025301)) (node (lf 62127843385361) (lf 131953610063926) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 138003206242392) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117659959222418) (lf 3342703) (lf 8560172038198548529174) (lf 117659959222418)) (node (lf 516139) (lf 131948912214083) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 1135001672419541036) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 16846094424) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952352403462) (lf 136350381572112) (lf 936849889374634040) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 810743593928343568) (lf 12953559225) (lf 12953559225)) (node (lf 2089183) (lf 9372081002112122585152) (lf 2089183) (lf 2089183)) (node (lf 66528440393833) (lf 7969876220142187741192) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 8560226075896518934540) (lf 10000343173)) (node (lf 131404458762415) (lf 16107724912) (lf 9076770969544670511172) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 9298077833243826683932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1130538756333289492) (lf 1908841) (lf 1908841))) (node (node (lf 25839664226311) (lf 3211591) (lf 101165002326036) (lf 25839664226311)) (node (lf 65424633159703) (lf 105564055601216) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 16107044936) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 1130531062167699512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933621256) (lf 3449251) (lf 130851950936086) (lf 1261056277933621256)) (node (lf 2056371) (lf 1117024657037197379) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 1008901980485746734) (lf 761883) (lf 761883)) (node (lf 136905641320629) (lf 7231754255613330292744) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15637815463) (lf 878300893853155356) (lf 1044943977013116998) (lf 15637815463)) (node (lf 55531042086981) (lf 100061195714576) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 1080976068271833164) (lf 876645) (lf 876645)) (node (lf 136905775554777) (lf 9002947931467330224136) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 7305649321597894688782) (lf 4764852231)) (node (lf 16174686383) (lf 864785697394393132) (lf 114362497499206) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 136350985551916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465828) (lf 1130531059885998102) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 82814444134824463330082835) (lf 3424597) (lf 9003056024455457079316) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 112163272884296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 17046683732) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114718439) (lf 1130531062973005892) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832345229) (lf 3506559) (lf 8560118002699601379364) (lf 14832345229)) (node (lf 12953559213) (lf 810733698323546128) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1116991671688036404) (lf 1728715) (lf 1728715)) (node (lf 69827109511255) (lf 8559955857719852957704) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1044931881714614408) (lf 1008892084880957468) (lf 16510222454) (lf 1044931881714614408)) (node (lf 15503777927) (lf 139646433034256) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 1130493675550572552) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 6789041407241773760524) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1140924421) (lf 3440941) (lf 130851414065166) (lf 1140924421)) (node (lf 16308920467) (lf 1135001672419401772) (lf 9076843033735778336848) (lf 16308920467)) (node (lf 16040648847) (lf 105565196386356) (lf 16040648847) (lf 16040648847)) (node (lf 62129722466349) (lf 1130512369261789222) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 3162467) (lf 91269531746326) (lf 99516339626131)) (node (lf 12416639157) (lf 112163272949836) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 9150368781461153497132) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192074417) (lf 1130538759688732742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10773348927599370608674) (lf 105557613084688) (lf 882802295128490022) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 14362001424) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 9298239976024551850036) (lf 8389369885) (lf 8389369885)) (node (lf 136905775440055) (lf 828759097586679816) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11068532865973856059428) (lf 12080021539) (lf 9076734934150581715000) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 95667980976156) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1130534357481406472) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054572732) (lf 7674521151578461880332) (lf 1139548161054572732) (lf 1139548161054572732)))))))
set_option maxRecDepth 524288 in
private def p37244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50564778876a827177437354118bd6192a272c4e509c215a2a07d4090c955036325940b87aa50269c8890aa80f055c082539f874e17e425f83c28a030ec49cf44ff89fe155c28054058e2e18342f3540389820f0aa00c60d27414ffe1d792c0a7fb01140ab93c4a7f70afc9f453f99142244c32353f78c46135c1eb483991de20e2171c63700da0f8a170c2e106660b8a9c0c16f27014fd63a582790d694fa60b893e8a7e704840078084a7e305c415c819d275a19329f7c875107f24cc41f53378bc6175c99b53ed801e002c08d53eb801604729f4c61b00c20672157c7790ef6047a155c2af06560aaa9f3c59f0da6204a98ec3892639048e301865e823f048c00b811e8eab1dec9a9474f883a120a35ac7550b9e1d3a358c6b50b9a1ac29f2c7dd0af6027c9ba868504064f8e4a8888192522202047c4890902023c0654885915e22129f0c6190c954f7e3088194a7bb022405853db8e2e1d329ecc60d0e99410604f9040a7af0e1416d53d581c204729e9c5cb0b9a1b9a93ad27524e21bac93953d18c124c020c0c16f006607f40c053cf81c204229e6c08901951e6604480b48f2b1e542eb8798836305d431c81b0887f0e0421f489f864e22bc44f53cb8586257444bc93f112d0f3e1d785cf079d4f263f392eca78f1e4c3c882d909f54f1604480b2a78705dc0f78026a75701649d553c1857206729dfc0190bcd4a5631383d587520f5290cd2190f5a1eac9045219a4321ec494a53bd875201941eb486b90d624b648e892ca77709d41a347a18f461e8490153b9809a04129dbc1750c6a179a9dac8ff10694ece07484e109754ec69d88bbb0e5a2eda9d8c72f0e662fb29d7c947106d4eb647f890aa7570ea41ea8083117a251441a495792ae256446d53a983da092a71ecec7051238f29d3c4c5274b253c46fc93f11bd4af63ee92bca7471b940658482a7430ebc9cfc04307994e762f387e927371c742b44d8185e60bec6c05399864e228c4ac889892970dd41c84829929620a447985a6927b253c3da882b905624f29cbc34f0fe14e562b887ee87830e9c1e0539390ca4e464a288bca71f05bc0c047f18fba1fc29c6c06901091fbe3ee87eea7171f741aa87f0a7071fa49c1538985320d1a9c3c3a70bde0fec1e0538584160d1a9c1c7190ad14e0614485f1006e060a9bfc5ef07fe192a9bec1ed011a032a05dc0e1020902de05b800d01754dc69b885a6a6f71f9c2ce878d102d4de61c187e70ee2205a9a4c37526914dde3ef875f100d4dd61ac86850fe94dce2d49371872a4dbe47c88fb115520063f383830b32205c31883630b062004332810c8a7716649b5443f83da09641284439887214ec21f536d8af619ec95e536b8fce0e0c40c53698b0e20029b3c4230fd6167c36c8819066a19ba086c7e50ffe200438b86070bcd041e083800f02194d9602683c8a6c713c42b453618fce1dc440b85570e454d7e2d4880d26bb4adc4784853927e214a9adc38910354d6630183c6a6af17c40c0535587624cda9a9c38710294d4627383e28487023412180ca8b831db42e0864aa69f05ac2c28164a69b09f41a3534b84ea0b729a2d34501954d261a78394a68f01340845345803a047261ec9451215308e1cc8c3d013e308a9a1c0e10241206e3f3881aa6830ebc1e6492f8c12114c1e34823904624ba235c46508d613bc2b4533f90ce243299ec611009e0f2a99dc11b003a032a433c94710cd4ce638b8796a66f13a41f1533581c60d1a999c0e110df012c1518108904f209c437409182920242610c09d013e3082998c6330c760932997c581083a128c22d532d830e009a995c46f08da0942994c17503614c9e073811aa64b038408d532383da095c12853218bba1d3298fd3110b514c763f3859f0dca206298dc1750c7606c248cc93312314c6638b874aa62f1f944005315928e22ca473c95911cd4c4e42d88f290fb253443e5311a57223ca987c8e712b22522474c8fb11d14c3612e83a490db22e4477886ca617161c230530986be4baa983c88f127e217240ac7e710294c16459894712194c0e39783550fe54c0633286aca5e34bc437a52ff911e24fc4a752fd83da093297dc62b0cbd4be60f686a70312088297bc5cb0f254bd69568952a5e718c43c952f192ae256449049278dea20b64168926a5ab0d5c96a52efa56e2522972c35325c94bb60bb8179068d4bae0f68224a5d310842b452e78fca0db43548802a5871f7496148339066225416152e58fba15fc39787f2a5c7229442dc94d10b521269648390905f20bc42452e1830a0d9410f52df914a22364a6888ca5bb0ecc1da8568a5b709bc14a52d9895e136a95dd2bb0df14b5e33e8202a5ab15fc33e87f4a5a309d496852d39296253442852d183da0d941a352cf828215fc0a852cd81de04ea965c7dd05ee1cbc1c887f125934ae445252c79066239c26d52c586ea0dcc69452c38afe1fca960c60d0799258643288ff928a21c2456c961072220c641888ac903b207447f85c8910f256444352bf81c2009a95ec6f50fea4aee49192b9929a252a95bc95912ad4ad619582dca5670d9411052b192ae256445152af869a05041ca809b1156054c956c82f10c116b642d894d10850e661cc8d17013a2e621ccc09b01422f921cbc39906260e5a2d5c5ad0a6e16aa955c2ef06e60e5a954c4230901) (ReplayFast.packedGroup 6 0x40160679007037a40128b7c069271a003c08e5165a81e45bc1fd9164a94f403c1fd900aa2d310141fc9168a94b528c2f78039121a4c541e154a38bde1922a50c63307c5457e8af83ef22b9527e83083ef20bd52768a983ef22ad526683083fb20b9451e8a583fb228d522e8ab83fb22a151c694a9415a82a4eaaa2bc42f270d503e1f783e522d14fc69f89294a80b18241e553f78cb61f0c3e487230bcd4fce2ab855f09054fbe3019340a6eb030c9f7819aa2db4dd48b683ef22e94fc6461887903354f969f2916d07ca459a9f2c3f907da45929a2c54d26894f1e2cb874ea6ef426c1f79098a6eb10141f6916ea6db18ec1f153578c5a0f8a9a2c55109051fe630387f8a67718e49e3530380de4fca97cc61b27e14b5e3ee936ca5ab0114a4c49598c36522a4a6c35927c90f3e00783ce927f01bc99d493580de4d12495c35925ad24a61d7940e923b0fcca3849018572240248ac3af2809242603293f6920f0194a2b47a18f3e1e82482c16f26ad240e3ee93749003200429d48fb8b264dda0a8c14102a11fde3ee87f682ff05bc0bf418382de060a0a9c14102a505560a08154829b05040a6414f8282053a1e2c3a70789067e0b8819e87af0ea41eb419b82e2066a0ccc171033120263ef8808901f1f7c407480b8fbe202a403c7df100d23e612b92f891df1f7496a48af8fba4c0a3f9c7dd0fe50f661d483d88feb1f743fa480d8fbe2032431c8af10c5215e4578856909722bc42548e391f623e246bc8fb11c5233647d88d6914323ec466485591f62152412c8a11049210645088409077228441d482191de2082460c8ef1181235649488d4919724a446548479252211a464c93f1191223e49f888e8e2b253438a481f929a207a193c94d064d037e4a680de91a32534468466392b2198a2a5c9590a9522564ac889491db247449a471592561c52331c9150cc5172648485c891d7241c2e4489b920a1722426c9030b91152e475854a903f23b42a5432791360c9a06fc84d01bd002640f8008904320840044825904a0022a44c5dd0d59187e02f861ea66f01dc99b53ab80ca4eaa171c3b105c54f7e0b993de830317dc0c053b3876a4eca9f3c7e727cd4a560329294a6d31f949b45365875e4d92497c3af125d4d661d79358a6ab01dc9aa424380e2090a076c14701d91c8e3f4872283ef05dc0fb48138fce204a40bc7e7102d20663f3881882c305140b0419582e606521e4c3af079119be3f5866e8fff1f943ff47fd8fca1ff23fdc7e50ff50f8e1d883e2850305e414044bb876a12ea401c7e510054b0e1ad92c287970ebc1e543c7875e0f1aa1dc59f28754d7e31b935ea86705dca19537b870e4dea98dc07926354cf61d7933ca5cf161c973540f889a0f2aa01c33b066a0b721e9c6190752503c1e9483d907a22c2114c3ff2805067630d817129120672111c223065a08a2a4dc6d70e1d52660ab8103003a02c2a14c61729124fea968c3b109ce0b8a61ec6650d550b5e16b811a90e318644388c3d27c111563048454913b0e14968486190c20c9c47d889c917b0a0c0844879914221e2438c171075221c445e819d28520f5aa4bc4cf0241525601f938c858b0b141a35493883a117aa48c0670109523e33292a8a91b18c433285e6a80700e49bf93052805522e3d393c129134eb43255487a812192299cc7bf2671521620e8480a90723cc46ec94d11b9500e1d385ef28055206971838ea8db0ea4a36547f88461aaaa3ec0e50ad151ee0b8822f03350f0e1d383c2a8f31f34298547782e20672a26c1710c365132a19c669286551d61b48346a8e7033404145c18c3605c40ce88791142244c49b85c08b7f16fc32454718bda1eac9f0546f818e009aa36c4d307ad5086a1088dca8d71864a05546984220d1aa1dc6e526b513ce279943aa87f01dca1f447d88fa15a29afc3b100ee13dc1f1490180ae18943d18900928f16449af4945871a059248bc947122d122620e8568890b12142ac8488926717e4261873a907b251441e491b9266246a48fc6c510f2228448f546780860212a32c59f25b922664ac8899064d518e3168122a8c30d94156545f8b2e16eaa2ec0af0209516e38b8790909f228442754598bfe199437d86aea8af0adc9d55455807e0212480d3c10e261db44808878a8a71e0427f54318abe156427c48b39166251c0329430a8a30cb4125544f807a0212a26c2b70339512e2af84f888ab0ebc0248454a89313ac167811ea88f107424353c182e24f02a22c6610d11510e0ab80b2a883055c0b2543f8c5a4d52a1ec5b50a690b1e1638346a7ef0ea415f93f727565056a0a88c088ab115c1e5444788aa111c2b4543b89da15a2a1cc59b0ad150de2d78532a6a30ec431593508c3f187c1ea543582ae011405954338472082c04681f6a70b1dc42f342d58e360d1a169c2d305aa0d1a480c8a1126d22e64a389010b911fe635586af0ff24e12411c823117150c645f9294a85f180c1e6542d82e2015c9e0c625278150ae33286aea853133c1588120879b0ebc1e6542783ea0d1a9d7d3af11655096017939ea84705c431282bf03390f3602683cca75705c4313819c8c47188c9d55421929a23cc2d2541f8562133c3cb541d8752188c26883d6a7f34fe443c52c18016006c960541b8016005c0825419a62a22faa0bc29f0211501e0058017280d)) (q (ReplayFast.packedGroup 6 0x2032a93c275055154962ac845eaa4718249a0552190921fcaa6bc5770f6a535c3f9551f8722547696487f4aa370db4a8cc5830ffd5346a688434a9db0d54a7687f2aa03160ca8055178c620432a8ad2b71019544e43188e4928720c44a155118ebe202a95dd2bb0fdd543e0c282a6aa1b0f6c2f3550b8e4a0aa2a84c071004d541e35f94f6aa0b19ec3f754c78b9e531aa81c49925ad540634f9316a9ff254c47185a2a9fb1d84a6e872d0a425392a7dc29f0d6953e603b9324a9ef4bc440654f591a210eaa79c37d18d553c69c18750a9df03dc0a854eda5fe0a52a75c335044153a62bb872d0fe5539e39692c2a9cb1ed4a71c82b12b953863b5880aa9bf044c16154dd86f6536e3b0880aa9b309bc44c4205850e0812a6ad4d5086d05561a88575014203f40aa54d79056253aa6ac8d510bd534e474895ea9a323344a954cf929e20ac3dd54cd92a2235421d54cb90b62142a64c21f03e21aaaa63c5dd0d5543f6087875705bd3de60d0824a9ecb43f47bc806500c63d927bcd0fd1ef201847b550fd80aa015c02c90fca4971804301924aa57f01bc95f54c58c4e066aa3ac7510e9609d4a3a54c381c60a02459c499116553062cc881690eb130c43a54bf8506060aa5ec61b0f624dfaa5dc5dd0ea152e644c887b040522ce45983c088c717f423154b7868e52d638d8280a96720e4a3954b180920f22a53c387102d17362ee85cd0ea151ce015805328e5527e274936ca93b18440279340a9331194a45c4e309ba15a25ebc61517ad521e2dc852ca8db180c4945457809a4ffa494c049125111f623c847ca89b1f3c2dc8534a8530a2ca1454438bfa0f029dac621005603349da54298bf6060a1eac3eb07a9503e20f866e977b09d416f4835977a20d2a06c04927dd4ed61178083276a066a9f4c4cf0b7214ca9f2c3c1260a19229c3c06b289d4dde03082b728ed4ce645e890ca2cf22ec4138182a2cb055c0b3515f80ce513a8aec0410109455e18382e0a2a70cd4112514f8b36511a8a6c59b09f122f6433818288c700ec45e818288bb11742a88462a29745a420e854d090145263cd914789721c7c076514580c651b287bc63921ed43e639e85e6a1ef0b6499c48b791da22da87ac21121e719a482c50f186fe0e9240fc5a7103e23ca877c2750549243e3b688ed121d43b60fa85e6a1d7155c2af8486a1d30e340b55095883a1094a2150678f361c5c3ed5065a60a1932831c16b269e517a830c55d0ace120a82fc6190bde503282ec5d50d55416e3369059811607da322d3050c89415e2169386a0a7107422c504b870e0d1a808c5a102cd403e2c187faa01b16840b5500b8c121aaa804d34528bd0306030944c806b033c04380c10069401e2f79428a00b055c0834bd787aa1bbca434bbda7224a524bdc71d0975246e0af85689083160422c40c38bde1ec40ce40298186503c06181c522e645bc01480c31082016c035936d038206f48a99157229e1864a2783d5200e22fc9c89315121600d48a8940122b2244e2f687ad0c9500d601a9456908306f4875483d874a0cac16d40c3818600a48b7883d108121d62fc83c29083076442090eb229a50648a74841a952454a41ec1d7018516fe65d81131929030e06185bf20b1193e08983d68b7f030c830916f005245cc82990570b7e417c0e9941920b516fe030806d05c6528483390630dde4be40e9905a8187456c2df916f21f6074c014917316f2193c01e8085002a32ec089883d02ae2104a3880c3228921064bd915c907b059413180b08c9f033c802900d283240222dfc02922de45cc32785be8d8b210448945bf80da52841f186130b7e016c17182e1289e021402186c5019e4014807900b2022459c80446c597ae044c5de464f83a601b4042803d107a2de22dfd0f321d243d402e822f0dde066c43a88ff1236242c2df86c4805345cc014864f20ae01ac9b681c5293d193e8b7802920a645cc32794a920ba50bc82581d9024e416a327d49f20c2526403682e32942186ca00906720c6419415f879f0dde17b49fc93e8805300a40e2864e92f7049c84c464f805201ac9b6864f22e64594021852d12f60f220cfc32905c9030e09390948013002406141718086037630183ca805300a40eb915a805300a48b9817101ba074ca4e4171a2920fbc8a540dda2e600a48b29401008645bc0428171033e03724bdc5af0e9d067e8af90f1280e067a0b8d15f21e20adc067897b02e22dd24bdd15f033f049c9bb4171802e506c084815904ea0a9a06ed00f07de4032014d17322de01b49ab83e30052172c0e993a1291500a6171806d26ae52841f18613033e0b84a27808528aa00a40219147294e033c043817101ba426c1fd9096833f43b487790f321d243e487a897b280201743d386ef045e067c87b88ff0bda45b648586468c9f45cc327916d03ae4f92327c64f295f010ca56c06d0109506615b9470a7cb45541f69152907f18ac3de945a801320fc00450efa1e60fec8775175a8320f5a8b4c41d08b5459e2f789588c9f4f94036935722d2459c1fd91748c9b193c2de864ca9571824a4952f98f4e4be2a54c06d26ad45862108090a1e343cc1f790f082e30174a54817121da0afc8b054a980ba05c44bdc2b7057243e20b8c17112f651dc4108876a0bb417c1f2905c907b033c80340c1907a0302a07c1bd20b1) (q (ReplayFast.packedGroup 6 0x1c5206fc14301bd59961ab95c8a9c30deca7056518b2e5992b23c5972ca159061b49646ac7f0d6cb20563d8b3e58faaa3c5812c79510e01d9442a98b0194a62524b8bfe492aa98c5772a615096200942490eb00e443a549f86b2551a87bc4eb21ed4b2e03b949ea4330d3c9655207a4321e7c3d387a5240d589e3059626ac470a74b1156218c1a5882ab7c3632add563e2c5958ea6db01e49b653df809e4f7aa46c38326d6523440b56718ade12542d455c98afa5722b37c57d07264b8cae4566da67a115410f550b86b615fc42d92b902a2542c961566b8aee03e41ad8150a7af06849eb54e18b265382b34c7750efe1a32b33c59306ee1d7c9589652a94f1664a535665883a128c24356638b0212a42dd566186960e3ab2fc3c72b4f1624ad3565d8af25682b16c57d2c59596e31b84ed07c559662c885a6a95752ac22d550984ee5422b2bc1a50da24bf2b2ac58f0ae6169ab29c2fb072d59462c084a30b750af695b880d1012151415e8898ac9f129cb26c4870aa216eab25c5130b5559262d3935d10153de61c28f78ac8f1d143fe564586760cac0c28220aa13093412880892a11590e1a794e8ac8315fc0a9563f8dbe1ddc409563d883a128c22f563b82a6218c4aa87f4ac73129c2dd5637815e0592b15d62b090d58d60269522ac671aa49b456318db2179ab17c4a5292558b604e8152ac574f340398480ac530e2436a8814a70b1ddc9c25627808e08740ca4453888a114c2b456258c0e579a8bac619005e17bcb1293e10a42145c8ba83c2ac4b00bc486890b262a4e441e1850d2bd1588e07194b48c8b17bca1287ab0c89118e4338462ac4301341e5561f8c061402b0ec113194158160a381492c09586e2738794ac33185c3cf864aac2f0a3c0c14bd780ca2f5aaf1c0772bc5585615b819cac27112c355486d8bfa21b2b07c5fd0076583ab08c2df26354fc603293f090db00ec436560f90ea0a3c8b3560d807617f49c7560b8d4202ca9dfc01b277d21b61e0886d271d4fc631393f0ac131aac05686acac0f03ec07c8b5eac0b05cc0238026abc317bc1e0531fa63e1fd277bc44b267924ce02695e09047208c4994edd9dee0fac76e56038a36304a5dacb8d01422ed2b00c60d078d57fe4b0938eabfb159c2ae81490196090424055fb8ace05142aa8149016e02c40248458a6eb08bc3109374abf315fc1ad87f4abef2204454439987322da2afac14502c910ae215854a9bcf379c6fc55f3828a059aaf8c77909f157be31383d8abbb182402195dcab2703ecac94b6397a62d8c0508b90abdb010ca9155d9824a39720b4c14502d1395e0928e56a6434c8435655c1865e1554aec4ed1809657026f5c46d1bce100c1fb8ed09bcf37ac1f48de69dab57b420184091da957b66f783fb1bcd57ae0508b8a9da311b476855e980b20f5aaf3c665276d579630b87a50c95578e0a384e9023957860a381450209577e30495dd88960f2aaedc6ad2bb3574c3ff55d78baa1acaaeac87711820f6260ecb91183a027468555d38c021f2432f55d18866100c1e055cf85964fb248fc91f033557361d8848aab97052406555c98142054a5edc5190a362f6a346c68d0d32179aae3c3b5076213eaa8fc5712a3d57161b7858b2b1e4c5c39e95bc8cd71fac3358568ab8715cca7755c18546561aadfc3af07661162adec6970d16179aaddc7410e92179aadcc59129b64d742d355b78bae172c3a855b58d3a1182ad9c5732b41536e1bd94daab631074ad38458ab5f15ccad093130b4d56b62b995a1262616a2ad5c5ab01ae56a642588fcab4f1834a2b93412b4b02ac0b042078abe156427e4201840e0c5c100559584be5652ad1c4a5288d56861ab809b02a5567e20e8460ab3b48bc7dd83eb24ad566e1f283fd1f1d56661fe83fb1fa5565e91b8fab08124922acac1a1049d564e2bb87370fee4e94ac65591a916120aac7c36f0ffd5636257850d099155162c59544a7eb4fd4152558b86965522ac4c5dd0ea5561e3078194ab0b166c1ee848a84a71de42ce8816849f094c19a824eab071de49f3558180e60f8a481c56f29fe240aabfc69d08b155f60d082e0aaeb1b54aba557b8342500c12655798ebe54eaabbc5992aeb0e2440c557387224ac6958880aaae3024c21d556f8b064c5aab6c6b7032e0e04126556b8ae222baab4c1e91299559e25b80ecaacb0d8c98b5563a6be4db416e5535aa6a253aab0c4250121542e077950aa9771ffc98b860729761abaa09c5d72825557e2bd87f4aabb522c29854e38f6a538c405555b913221ec0ff55598b3e4daa97fc77b102d0a4e97f8292aaaf10ec2a185a2aaab1afc4045553910e08d2aa8c56d0a36168aaa7c60f0c16200aaa6c0ef0991536e2c894daaa97146c264554983d2080aaa3c6850af61fdaaa2c36f262d550e2bd8902aa830d2ca9c88a507220c7c18e8203052a223c43f553990fa2234a9c553f8e6e53b2a9ec65d03c90f7e1ef8484aa7712bc28584daaa73080c1928294aa6f1d143ff542b8c0e50aaa9ac8df09911a3e34d868f0bcd54462c99510aa670ddc40554e792aa539aa98c3550e6e1fcaa69d4d309b553d6a7b86f50a8653d4491552f91c6250296bc6bf25ad255e257850b0ebe13244ab880aaa2f160c1b68599070e4c5c40b88190d26545aa80c36d2a0154b60c282a4aa5718bc32f55298d7e) (ReplayFast.packedGroup 6 0x1524466843aaf63161c34e8802af5f007408257ad8afa0274a7a57abad8a080abd4c18d054d0af61be888705795e9e1bb8394af4b01bc08d57a38ec2485c979921c845b0de495b8895045a2262336c7e7054e0d1c0c6866d27095e86a4984592f3f01249ee579d8ef60b7abcdd3cd00164f72bccc65d0e115e562bc9794af2f0df435f8234af2b03e429084ccaf27127c06d579180f604e2bc7c6430df1539e07c94e6a93f033c37a53e386b2527c9f19678af1b18dc3c94d9986f20df46cc5559aeb2556280ac39d20295e2e31c8792ad935b24b43578987060e92bc3c65d0e215d064319740ae63026cb98578586fa33c2bc1c3832da521860a08860af03129424386cf0bce1a3430684589e8f034c7a356cb81460864b658026aeff150446e84c8aefb1a7caa2577b8c721f4abbcc1ed04ae0882a7ac49906fa1afca7a57598db25d62bbbc63f03c116b62d680daa997532c09f57718af25dc2bbad3cd00164f12bb9c579069a5dc607c8150aedf019c035824aaedb45940b54927924e22a2bb5c7610f695da61b282a3043a0582bb3c381074945961b2826306120e940c2830904c60d948b257658d3e53aea7583a4a8d30de4b8242998fca0d942c5958f2a8a0a7c14c946902c15d8e07c958caec30f2c99e8049043d5c8e1c08259074906461b281912e455d7e1b296330fca05142c5958f2a8a1a4c10c87f9053a0582baec6350dcd5d6e2cf8819102e1b642b357598dbe56eababc3650e921a943fe5755813a053aba9c5770fdd5d461ad962ca59f0d6c967574f896a1dcc39f96b0aaa71a3caa985e6ae9b0fa47d6574b84ea0b6aba4c1251c8d5d1e7c590b1024a442aba2c129221558ee1ad857f2c755d0e0948f62ae8325543fb570bae163e2ab05d60b043d3f7695b94e09e8b3d147ee80d320d95cfe2a6855109153cee7a28f3b019e3e12b9ec41d09155cee3a582acae7304141525703ae06409ab9bc62b0f25539e1ad92cf10c6539ab9ac00d01955cce35b9558ae6358fc2d680d4ac63167cb1e963110315cbe1be951085370a6c1a3572d92a64ab4b35572b86ca064408082a4ae53482c89a812b1f955c9e35b8818ae4b01a40905723807a087a8b2c333066a0a948b292e0836307940ee806b03615c86b488954ae3f164ca9452d98a3e04fa368c69b0da10446054821e81e7143496c40df822203cc06f571d815e5c0240dc59b070e1e3440d571b870e5b4ab8cc1eb0d8208c2b8bc0af0b12524ab2fc3732cbd21ae435873aae2b09dc07082a4ae2709dc1535711869e1fca40dc6d310355c3e3a2958eae1b09540d98250ae17407c066906eae13024c0a65707a9020532b82c7612aa908b61168808ae0703347cc5701830a099411156ff8e8e063415556fd84ca0614b7dc6a104455be620e949d08c1562eac5834b10fa5b921efc6e3004e51bc1ef41f583ea554ab7bc6430f755af6b5e962cadeb4b7408647b38e4a1ecab79c18b05495bc6a40962cada71b4cb6956ef8b3e568ab76c69d26d15bae1a6962cadd3167c369962aaa130ccc19d9508adcf197438556e5914a0e52b71c17926b554962a69524adc30ccc15256df8fd607c41a356dd86ca064c3a382a6adb7166cad142bd857a08c2210c42101b15b663bd96b4adaf33ac4958c5aadab19f40f481fe8f0b02bc3c256d38b3e2062b68c65d04ca06140ee422d864a08b416056cfa5721fd2a37c0c928dd5b362bf835b2d920542a6bc72d0a42535aad2c1012b495b2e0ee806b03c95b2697a92c2ad8f562cb62c88110bd5b0e9e6800b0f315b063a582a8905f07a44179686ad7f03fc080802689db05142cf841d0b1213b424056bda5c60e52a52c4c329495aee3328220ad73065c9a556b7822604eaa2ec6ab008a5172b5ac59f102d0d0619d832d068243b2b59c33b065a0a9aae6c3b32b995ac613c87229047208c43a56af905a22a2afdc85511554d8613c873f26c1554e211866ea6b709dc013482faaa621623c5c72d0a421ed23c2c58902c1159e3c58784884320bc455441f883e10840fb44ed8fce4d6c2b486370e3a13b43cb45558aaa159cafd845ea1db4bb48768346ad5b4b8c1cb56ab8e4a1fc2b54c279068d5a9e2e785cb0f2d59feb3f82acad4b246443456a38326088ab50c71d0bcd5a7e2cf8812ad3b033c80f408d811a07da370c6e10bcd1e163c285e6acf31a14b3c569b82ae1182b4cc37310915a5e42d962cad2b1adc37a569386d602bc112494d869e550c4a68955063e5a464188394ad1f2294b29568d86ca0614132964505595a2e4aa88312ca5557e33d955ead1306340f256878afe5682b42c25f0d961c2ab41c8ef0afe4bd4ad056818bce59ec0d782dcacff0cec113567d8e5622e2b3dc7750efe179ab3cc09f040559de36486cf0bcd59d60c281e4ace7166c24346d186ca096c0c981ed04411b2e36586d10bcd597e177838eaa0f0df4a8348b3893e22cab27c3e528d5251e3ef8946aa3f165cb27517587d245d2322c40b0c892f5e1f78bd6a6eb01749ba4ed5869e547a6f5cdeb1da9552e2b6954aa76b01749da40c387fe030a82fc3e920bd595e306965eaa530df4a9454ab883a52aab0cc25b2cad585e2f69618ab6b17ecb0b43d580b20f52ac9c3552b25543e2c395b4a9df0d4ca77509586ca543a3f1c04521291f86037811c8cc71f8c33147158fc2)))) (q (q (ReplayFast.packedGroup 6 0x5f1e1ad97c6b06702b410f583187065fb2c17c721096e0a02c16c2e912b960ae13e82dcb053095c0d0838525f95bce1bb96f2b04f12e439153cb86f65aac3b58113279560967c5901f01a64732833d0670fb1608e04281dab0431fa413f8346b03f178c0128280b03b007400780b2b0371cdc2bb80fb29d9606635b8806b02f0d24bfe56ab8b265aaa116c26f04595af61a696bcb02b1c4423a870ab0270d54aaf5811af924bd4a98580f85ea5204a77580d82e605d40ee580b8f021f62c04c3050749065e192826d032d5f0e07e97c2b00f061c0568222b00b0d7c13197e8b00700f405958018b961b9abedc1132fb55ffe35f91da845b1f7c3b0822caffb0ddc17b8392aff71a743fd57f991464adca88577780f605ecbbb57f7afd64e12a87c3af07665ea4a8757eb8b0e5faaac3c1dd2b0e078abfac6b704995fce38b8792afe3097412757ef87020974bf6c30f07495fae35193698e861fea87cc58726d21ffc34886a321f15fa61bf873186060e92394c7290e621722bf3c73305295f9631685e6afc7161c34e962eaf43161c34e841d2f415f863389798ae0b12bc26355c9aa925b14ae44d998e2e56dc3c94d49912e5c12696cd991a5a0dec6a457df85f2351abeecf7906764f5ab6cc3872db141fe83f885cab0f0104ac3419785ba065c11857cfaf9e5f2abedc37b0ed64f2ca704d9785d60be46cb57d992aa1fc2b9ec3a32e7a4772990c60726415f5e39287d2846f08dca0157d58b26203abe9c6bf242d5f463028222af9f218c4aa92e4af9b18043a957cb8afe53babe4c3530af203f40a8553f8afe03f4a9f495d86e60e4a44bc26f12b62574446889710560a5416181290f695f1eba892f52abd5d9e1309766af8b18043a657c3a60e0a52ba0c57f06b65d04b1f57c1803e00440595071808e011415246e1a0423e4406690708db71b6c37057bf8be2060abdec34b04055eee333848aaf730aa402582a6af67005400580b4af53008400980b0af4710749a0930aaf0357ec09e56a9a7da4e32276c6e509d9568e36b95a2806b05ac01a825d2d5205aabbdc11319c15aa618496a8aedb17742ea8796ae7b51948ef57198ca25deab79c8ad10195aa6b54816aadaf182c75256c38c161ab2b5cc1a5049d5aae3b5880ead5300d4b18c35d2ecd569613a87470e7e5a02a13c7eb284d568636e86e30bcd556e2ea86acaab31fa4b544f4586d254da79dcf3b1e8a03340689018aa1b18fc37c54df8b120d9cad24035806a0c240b5549f90b65682a32c71725ee1d2a9f1c67114614e6e3b294dea6f312dc2b4410186ce0404b7952ff86960e528b6c59b2e7941fe429813aa0d31c94077958c960b121c24284232a192c065808b05004d4056252874e9d430e1c97f4935854a183c15448cdabee080a364c077024119b629a920a8567183c3a54233883a129424386c92f0100d60b5816706ce051401a87e50b16563c119838325da1f94a329558846700d40b3958f0e821d14aa286070b161f941b381452eda31cc1198a3319d633c451b8ced0d7e19b4466827528ea43cc33481f702c2179c00a82b2919b33b46788c9d05e65e8a336c37f193a0bccbdc42b383525d2c16e878f27a908ce0b3836718e600d4ac787410e8a5db4b768c5b046609a41d24233aa8a0dfc5198cf1146e33b46658c9d0ec256f404f82f3202a5b0c1ce91a920d24bcc8d291a9045e18e48be403599de5eccbb682b302ce08cc01a8367070605143f392ed146e19b449a8c9c8cdb0d9c0a283830fce4bb451b859f26d6335c40b875719d619f41ac88cd26f2094c3369631055e338413b96ff022612ec0ad81570ad210743588ccb013e4002466c8cd19d928c6153834702f6079c0ff493584ea5ea4bad48cd85e6535a119ccef2eda059c1b382b318b600d41ac8c7303d233ac678867d0d7e08cc466894914621fd2466d7850fba4adc44382bd101208c464e87572d7108ce35f81e906b21f74199837f054e32740bd82bd10f65b5201accef02ce0d9c15988cd07065ecc0a287e725da1c94bb6835918e607a49f18ceb2e66332c33e8589006a3a84444823504660de40cb8c9d26f65d2c49a907d20fe181c9804ea1a5721fdc518c57719ad00d651b973319d60e0c39280bf0b3e10749b5881727061fc431886d912a2179c48a8881105a181c92696d70de600d437a48cd85665db462d8c7319de33ac67881e92f0a0d6433e86bf2d5625244a88887110220b411a949f2dad0acebc197b302ce23343748367273619c46398cef19e228d451881e92f0a1f741ac8269074a0ccc1bf82a70552327466b817b01de15dc0ff888112a21fdc39687350e5633b432e87db0a0a0acc0408cbc856707a40ff887f10a621ec443813f02720adc15982312e32556c361881d22da3a829cdc167119a0d9c0a28a33146e09a41d291ab06660ce41bf82a7055232740c6815b05e633b432e87d30e161c44b3b847108ce4e6abdcc39d2355569e1ac94e8919b2334338816718e61c941b397b303d233bc1ac93e319961624b5589511102080c04984a52b4e45a2bdbc1dd03ca01ac99457b5883e0d1abd9d76d18b52336bb6816718e61c9446685891996316cbd98cee919b1c94bb68c5b03d233bc9f188cd19955ece0f493e2ab630bcc8d554b9894a1c42466c367094a56c2441c0e50209152610194b91106) (ReplayFast.packedGroup 6 0x6212c48cb592cca2deac47c09d17f962362928c52b117316467386851991575e2e595d6b113010c1e558878ae215cc2b78c3e801b003400580cab10b05d40ed588390b65992c40d25524e20fdc7dc587f8c120f1a9fac36527e9342e2198d0ab0fb027c04d8c08a0971f9c13a904ab0f7008c0088104b0f30f8c2eb84bab0ef01bc038974a9837027460d587586960d3c53e58738ae25c429adc367028a4bb49ad8346b0e3238c2d4586fa5920e5a5edcbdb17d6148c5ea586d8bae172c3a5586b8d421294b8b58698aa21202b90c34f2e425c42c33c5270a3a336ac32d643069e2122c31d2b92a8545568e8901b03fa4552c30c3e30901617e51089f72a862932c2ed543170d370e2b8856f0ada370abfbc55f09155b061548717126941ce47185aa9b97144c293851d1b95408e2928081093a103a210c421072d24d649a96c0819b41cc7c980cd204515260f48548af1f1244bc752e3acca4b8c97f57c38bc617443a85367ac7a167cbe1869126cd5f0e87c97f70652205aae4c0a10cfe5722a15d58f28565512bbdc6070d5d5ad60d786e3049d562639997c2a91b0a145c04ceb8c0e5624355473186c21cc2142c16b050a0e0cb5a816706c20a141c187e7028a4bb4675858b2b1e551438b8607291933ae67582850706059c1b083a506125dec6becced0d6a35f48ee53018bfe4c02675c16b19d60a141c196b5050a059c0a2858b2a8a563c30387e706de0e0c9768717291b167c3f392dd291960de1c196b49b9b183c3a64d7db06e37346be58378e5e60dac2dc24305a533ae0b583a3006a5dec6768cef19121cbc17c8ceab0b30c0c1848280a77f1af49df85e6ae6b019cb9a8084b0af182c0ca58538caa1f62c00c0cd20855cf61b5858b2e7a5512bbdc16b050a0e0c1878253006a600408f8c9d2ef6614c88b5855aef63272c29c2eb19115bfe18696fe8223061c08858518a5e474ac27c6f123995c0eb819074b09b00f49e2584b803a005c06556a1a5ba5a842b453bfa77e008406558498d4a60263a187fcb0035b6414257df8c0e1d4a456c8ad29c158b61a782e92a624b244a5478586d61e122d6c09d0b5a58b2993c075264d5aae1bd96aaafb356dc3ff57d38f020472bc2c3632ec30dfcc04573d84320582b12c22f23094f2e1a48294a73b19f490c52f18096087a8d2c6210c4a20228d1c21904d543ce1a483949d87589c0f24e27869e1fd2116d2b7045a1514a6e4dd5896a15a26cbc7730efa1a3a6a4c0fb052934febd9944e9a5b18dc9ce4ceb8d6a486a59dc49301b5222607d958c832f203c3ab81968e3714a409f46f38d425a4a29fc3550fed0efe2e5860b2f6d0a1eac486b2850b0a140b581672a8a19c4ac7836f0fca1fb401a828704c658cc34997e9077e14fc1318607028a0e040f692ed16760d1c38d85e7034a568497e453f99e232746758c730d7e33b4665946909324bc21dfc16706de0a1c13197e92a8a1a4cb19958f0c0e162cbf7981f2fda0cd4bb08ceb19e200d4644830f11121e745198a3718e632746658cd70bce1afc17586552336468c9e58dd507b60efc1dc83d323390a1eac7853f0de60a1c12e8cf1006a327467687611b32477a143c6f30a7e563c3928cf1193a34b4675828718e6365c62d8ced06a21d846a446f38a7e5514ac7836f0b161f9401a837f2fd2097430381450ea2177413e8d3e8a7f5514ac7836f0b161f94bf7873d0de614fa445c4ab2ce514fe6788d2d061e1c940a280350fbe33ac143888918e61afc29f8c5b19ae32741a881e901f60bac14a888b1132389c76196230cca34fe69f83468a7f33ac143830f0d7e28dc1ce853e9d5b0bac14a453f99ae327407d82eb0a7d37566708c9d05d64f2a69fd0f303ee058444fc00d003a0422444c26f19391bce678836f06fe1f940a2958f061e5fbcaa286710c0e162c37986af0cd20d1c1368ceb050e31cc3ef978511121264665488998b6335c665835103d215d404f85488de7181c3488a370fca4bb4b3d90f90caa06a43ec82e10a5a107427245c18152058229fd1a521461994b128ed10dce19540ee428582d6059c1428cef04c60d84bf48287193a14fc1738287193a09bcc0d8cd68a7f0bac8d5428599de059c1b08035050a0e0412e97ef074a5fa46448c5b19d600d433e91d9264247743978dd519da327439787612e790a1614382851a5a327429f826f05d6606c69f453f850e09bc62d87dd06b233ac33e81e90a7e0e8c1878ead19da227c39797d88a7f0a1c17597d2850b0a1c62d8ceb0cfa00d418182850a7e351cbef872f242a4c8490d453f850e5f4c17c8cec850f00d46444285860633ac1428c7283ff21f4193828703fd0a163ce82b118b619f40f497852fa60a144ad8889124633c435f971f101208c411a86f50de602fc24f85c0850b19f41ac92b9050a14fc3fa57d398b619f490a96d52fa633c2b6ad3010cca6002142c1e906b21f7443e8327050a5b52c23d3830ea558ce1b69632b08b0bd4b5694eeb067061cc19581f86da1cf43ff4b3b9676607cc21c36d068d610623a9492b07f06240ee583d843e199430586aaaf870d4cbe197c88d7b007c00c80ca8c831af432086f6b0771b94c1442c385d60b0ac1cc671044553661bc94d8b06f1cb46b856b78a2e5adac1ac3530282222c4498899255a14f4a775307a60e53ba6e6c7331b99)) (q (ReplayFast.packedGroup 6 0x1f0cae340018392000494a8e791de24c0c31b99371d3e0ffc74b53039de23a641f98e9e9de34b44a4e8e9907d23a5a73cd303252a00042ad85611cf2140c98c949d290e3bc298cd49d26314dd60439374b2733b34c90c7a71e6d52f62368ed69de33bc41f783fb1da53bc677883e91dad4c6698c83e907e63b6a98ccef507fe3b4a981c04127194a560e881c91d4539e6036915c800307240e88ea3263207340e481b700013856126893e800323fc19c833f1cf23a5430d80c11c9a52f44869315252a0b7475582b927824eac02e8e991c2a0004274930280033a5475587a71d3e000474b86110a010006000804104524e7c7128ea905464f3a94ac8ff1d2a03047269391252a4d7c74c54bd8182393430d87e702e664e44898eab1d5252f474f92d10f7e13ac74c99210f294c660e681c9036e07443f2817312163a8c73c8e950c36244c754860f32723aaca5e8e9f0f7e4c62a5ec61b12263aa43f594bd0f623a5c3269411122a3a9431895dd1d4e1bbc74e59398c36244c75487a70c9617bca008e96b26f1fac3f48173075e18442f359358c32186c73f4ef99df23b7c1f58dfab2670d8c3ff45b38b66522ac98c30b2ecd64be24a867b263d2fcec978bf30d0a2f8ac97c67f0cfa2f9ac96c5ef07d24f82c95c6290c6a077ac94c61b0c950f6603184d707b1208e1468822b24f1bb433081fd0d11649607c907f2ee1647e35f8946b2330d6433e931eaa6f0da42c19536b22b0bc44ae565581f24b3c9899654b21b0e0c40b48c3918664547db48358f8620d4c8f990d323264944618fab24564d7c0959120b24b04bc09a9121292a4322c8cc7c3106a647cc86840107ce64949af8fb703ae6462c92c7c3106a647cc868401025e3dccc91c1d722156436920990d03ae474a19ec33d066e0b6ac8fd91f03ae010c41a87c323a604bc9c6910ab23f1f0c32d991f1069648615893aab23f0f34c8dd91b1f9604d47b1591b826e04c486d48b19162497c91583f924c964668e991c107ce46e2c8ad22b08024992a39c12f1ee5230e4618fcb07d64902461c3e707ea3eaa458c8b124820f9493c48b187a20fb4c8a48358f8a1f0c905883532320fd48fa935f323520d645887c50cb620d49d08f98906b1f0c3e2920b32361f1441a935f23e920d63e288c3106a4622461c7c5037e46aa41ac8b10f8a1f0c905883528e6230c94a547380b2647c83a91ab28e6480406899210396458ac90c02d010551cea369473204d647e037887902664eac85f991d85624c92458c7c5116246aac8bc133217d22c63e287c32416645c7cc88b1323704b488b48b18f8a47ac3e1920b0f7a486cc8b8f99284a22c49c8991b26be47d40df991cb22f1f14c8b53bd8c4e4ef2c8ed2952311646e3e291eb0f86482c20099199f32645e0eb91aab22b48dc1f3925eb22700eca1456558a0e5952958c3770b264ac4c54590db21a3f2aa99c59130e254ca6dfc32906564d7c9b682da9a3b34743428dbe8aaf155c2dd4da39b462f642478be29b47127424b8da2b1970d74c6583a4b223126c2508bd2a9d70d7ca75590f866a0e92c86c3eb025649949af9134b2170d8c3fe59098a4e16aaa10c56d0b1e5084ac659078b0a0582b3fc365030a59fabedc57f0b464c44961571184de5f6aaa8c93d2e2110a628d872d0af61f74257858f2aa223c447988dd257213143f987ef063210a42a5550984f25684a845905869e19f4a8e92feb2071bd441688f692830d8cb76481587122052474c8e9128164062c785110b4d54d6a9887372a69634ec698484b0930df4b2457558afa5d52b68c30d2da145d602c9174b04f0db4c2455b5806e56d2ae1c3532b851b7613f982683eb1b740fa58ff805a45ca438c06510e152ee2c194baab23166cac849578b26255aa9cc3512a714fde32a93f6a63f15c498f556380ee558a693c37b1a4d63961a698e4b043051cc1058fda9ce337ac7dc37d13f954562c895150b4d63e61bb837506e634c2c7bcf9f07f63f12c7ac52718bd63ce1539457054963c61ac87f2b1df15c42b989ec82a70d5c0a958ed86520b7ac75cae90a0e2b92c74c34f2d9d639e31b879aac07580c60558e5a902054a4f3c9dd13da1cb44f358e38b22163c67458e18b222e22c6fc07527a963761c58346b1b7166c27d57f78aae5fdac6cc07707c5635e00a800b0161635631d85e6b1a759cc1f158d1a8120f62aa9c5e703e2554ac57d8ad1f3e62bc7e258cf8b960f8ac38d87112bd5456a8a88f0b19b1644a9958cb86660ca4153544ba896122ac64c59106ee0d2c9b958c78b220ddc9b958c58b564dbc1cb58c3803a003c05a58b182e662c2c60c58b100562fe1bb8946b17b0ec4c5dc55b0aca1202c5cc081027962de201922cb16b01249a058b3876a178c2ec87930a0562b6c56923907d64982c58c177044162be1f48faeb15b0fdc2019220b15715c42b68b2cb1530d3cbd355e1a9464c14af058a78ade15b45f0585db0ba2dbac52d33d078e4d9430682aab14701c40f158a18c021814153589f869e0d2c630589d86ee5c8246bc4c511ae22aac4dd50b170d62662b9856f0ada30e257fc56f0ada2bfab37c3572cdd3d067a08fbd08663e72c34c54d30d1625e28e8b7cac931644b2456e38b0e1162b5fc3672dc60aa415381732d7d62562c48458b12705cc0ba81e0b12362445b7588582e6) (q (ReplayFast.packedGroup 6 0x186432786c90c99193e1fb805928d51856159949d000218fc0f18ecd009e185473e8ed300ae186c327942d11fe242c43b84091dae11b47718ab71dc21c1455e48778c364be4364d4110dd22af4770464f9da64d7c77346158566000431f81e30bde100c3279315121a193432599290dd21854c9a8abd1d0e3a1423686f11d01193e0278ecd0566193c43b84030d9224044848e8910ea3882484c4030bde1fa43f38057033a0ac409887011c6213acc7346c98bde00bc20183c1084e013c76682b30c9e21dc3f587e502e6012c070890900ae04dc0ce82b1021204140c681850d661b2477d815700563832364c7eb0aca0d142ad855307621b2469684e91e312426070804b0fd615941a2855b0aa605cc73f8e8b076234b40c6810890ef100c2f78339067e1d5c30b82dd0c962434485931511fe50b473f8e8900ee509443a8e831c4213a49a1464f880617bc3f487e50c1e193c30b864b121623fca168753054621da327c60f0fd615943f483450ab6154c3f281730c9e0ec4696890105461d4a327c7e90fca3bfc09b864f1de90ace76687e90fca1e743d682b31e6924060988e3e90ef04c47104701826e04c471b464f8f7e1d2a2f5c0011c0d0f6609b8e82809f00043f483390fce0cfc16d83d903961c046f28e7b1d7e393c30d88771d9224040278eb30bd6193c75a8637025a1e6c2738ebc8bd717bc3f487e72946192c374879d157a4bcc2f58ec08c9f186c02b890b11fe4e4432793aa809f00046f281cb1d7e240402b87eb0aca0d142ad855302e60ebc3088d2d1d6a51acc9b86311d8a156c0b983af0aa61fac2b283450c2234b475a804f000237940e58ebf1202186c3f487e512b23b1c4848185042e3734760879d2821256630d85ed17ae192475c86eb2bbe3b02484d3df06621f9419f8ed1025a3af43df96c09203100c1fb8eb31d6a18dcc9b487780021c046f28e7b1c9e0f640e58ebf27f623fc48589011212100c43b4909ac2e3b1c76881251c5124061ec81cb0e023afc73d8e4f27f621cc98a80011bca085c10a8ec11c1600ac43bd49d1d6517ae3758ec4805700ac2f595d08e030f640e588771202364c1ec887712021c046948909157a1e9c30b8901285a23fc4858ab712b124263d389010dd22424326840315d352747774909921623fca168d288e0321dc1ec89011d1e2424574805725f210240958e630e023962484cae9157a24242f5895982563982484c7a70c2e191c48588ff12b21024a1689091d0d2566694805712b12ba65748d289213100c1fb89091cfd2ba63748abd0f4e185c02b93c111fe242c0958e631cc25044378840307ee242472a4abd8fd61f9469749098c6664dca5e4901839600046fd8de11bba1e9c4808abd1b1237fc3198ded15d2242255ed3fb11fe242c3d3861b0002191c2f78abc9b131fac3f286e90dd637f4697c2172d8524069fd88ff1216186c00087eb0fd205ccc9b8de90bde401cc96864707f637b46f883b10bce182c6fe86eb08da37fa43bc3d903960cfc19c82db00021fa43f38877120237ec6f08ddd1c06186c060863711fe64dc3cd8793121637a4273879d26fe37da480cd291a5e18dc4804d2f80ae0ec43f587e90fce05ccc9b85e70bd2183c6978d931b2a1e6c2738d889b2b399c79887ad2c29362630d80570fd2156c3f3856109fa1e4c3ce96150c96394c7328e5b1b1224326c9c12b1cbd362698a94249a5f1fa43f38d2f1e463b7c3cd840109ce3c52697c7e90fce102c2018ee71db634ae273879a90ef0f640e5833f06720b6c0008877326e34ac77c8d2f1a630fdc2018ed29a5f00045748dec9a573d943f487e71a5634bc6fd8de11c0637a415b87930bde1e740ce4d2f825634ae3f487e71cbe399c72a8e53326a1e6c3c984cf0f3a0f5ca04992c90ef000443b8de11a5304ac7254877800221dc3188e03120304ac733487780023d941ec81cb067e0ce416d863d10ee0adc73648778c26072c000947710ee230448084cf1a5239540958dec9a5300041eb8ae907ee527477c4ae9800237ec1f48abda93a37a2480c61328ee23fc48585cb039600043f587e50fce1e543ce8f031cda240412b825f0d5a04ac6fd8dff1bfa2ade2f586eb0c8d24063f387950f3a184ca3b88ff1216072c0008e6d12021ba455b812b1bf664b41f786471bd237c42f5804f2bbe37f255bc0010c9a04ac6fd4901956e24040958dfe92031f9c55e89011b1d2af635f89011b112ade69489019e4e0fdc70343d9867e0ce416d80010ab615840b981e30c0a39e448086130caa194c314862d0a063cdc7b28339067e0b6c74a8e9906860ce412687e707b2392c74382bb09ae2adc6ca86bf1b250f669e0887711820f647264ab79a5e34ac3af8d3095573bbc1f58e06920305cc19f833905b600040f186051cf21fac3f4855b0ac264dc2f383b10a063a7c55b87c915d22af47788f0315560fac7298eb31dca135c4804aab9bca377415c84d715552ade2ad85610762140c19f833905b62ba455e8ab71de3380c77f83eb1dcd2ade3f38ab705720afc7274abd9bc239fc1f58e7c956f2af4555875f156d3a7e1d88e9f15d3156c2b083b10a060cfc19c82db0fce2aa45748afb0ed63b2474582b71ccd3a7e74f8df71dea0fac76d4e9f9d3e37a41fa8ed29d3f0f9c2008dec9cf31fac3f4855b0fce18ac3cd87930bce) (ReplayFast.packedGroup 6 0x37364618a189b372bdc6cac03113a129e66ca8b0b0d0a29e26cac67b0cfa29b26c9c59509f52cde1c093a89187004c00d808511852cd683989529667520c2634a2f822628ba593d8ad07ea102c2009222963b16742b44b1987ce0fcc7d048c3875e0ec44614a9787620ed48a649bf87fe3ec245dc37f074a5e141ae89ed2a6226fa458c3b1075e2c622d8c5812b7d00c650c8031078b0f141d883b3076a16c469485af0b6a0f947808f030ad116c61e283b1116216c478d83e71e0122c61e283b11e3e0f9c78145b187620ecc1d783b5116216dc287c5b10ad10f161d883af078a123445883af0b5e16d47778eeb25b90b264b09428806328641d883af0a1e00c428288b0806328641d88a9700620ff41f289911f6d00c654b850f0062143c50c801b0592513c45d8a9387d63f0a45dc50f0762497a413c4032e990b262878a19004a006c00983af00422c741dc8b0108ba19c4b9695f880630ebc2d588f310b64ae459a92cf2c7e4b0cafc8031012617e4338845d059222ec413818122e65f2c549818514da5a1c4c44a978a1e0ebc91b83b1075e48ac50c83af07e226447d54a7387ca3eda28cc3fd07e248aa287c5190a1e2c7245ac8b5259d263e13a83652a59143e28c848d0a1e23cc42d92b9259e58fc96195f901de024c3928671131e5a1c539967f2b862a5a58cd1f523d60fa4908452386be098cc18450f943215fc2d585a90a0a148c287858d0b222c9c58c8b371665362655497509323006c00980848a33123450c89910a3216ac698c8f310b659aa697c35d326134ae2bf94d12bf12646c0889909a5316e42d785b51e1e3c4496e4b3787620ed4af842c384de0b0a59ac85b257258fc21995f895d30ec41da8a2f2be2294a55ec5430b512aa604e94d4878b2aa42db83c495530ebc91b4a9b90ba237c263495992b2169a4cbc377072526464cb8035153525662c8858f0b1a12341d883b3167212043698b350942264248bc5270a262cda480c96d092e288245ad2f52bf121d639280ef2d9921263f3859925b90f161d78eeb1dde16c496e42c989860f12029c4090bde00bc1e093af00a50b1616482c49047172c2ea86ae8e035ebca1a405380a6034420480828de317c4324468986b219f42b887f4878700ec1e146878b0664ca326c4d31cd919161ad88492bf1184e2368f2e838f4e7c98281c68c231fa43f38639059a1e4a2f5c163016d170e793879f1e6911666988ded07d237a202cc6610dd61a22027c4e9290d00ae3f487e70c6e34aa000c34306720cfc000804f037206cc0da802b116a18ec9b6993708b2170c6fd83fd08023c2402c8f148b874db431d834306720cfc20183ff07f637dc02c8df088b34db431d834306720cfc6f48edf0812102c76b8edb00b34cac9aa84e72c2100ae02c868702e6013c2de818d031e183c305863b15d211642f581b5036606e47518e951d523a9474e861100564d542e146118dd611b4753402b8f5a1934486931510ea00ac0958e1b200a38222e1c02f0b863b1c75e87ab20ca4e7a2e1d3cf0e0111662f5804f00b205cc22c860f0b7a06d475a812b1caa04c49998e3088b317ac02781b5036606e40b984590b8622d431d85bd326e17a40c7818d0c223a8c3788649121a4c543098eb30256394a308d3cf0c8a18444118ebf1d663b1c71486f12949208e7518e971d563aa471287a70e26208a322d3cf0e023afc7598ec71d7a1bc432248b580b21a1e02781b31d31184e01790568b87013c0d996d700b2013c0d981731d3216f63f587e90762635222cc04f037206cc0da80590bd6184cc9b800102e6116402c804f03661fac2b283450ab6154c0b985bd0c2e3a647558ea50762182c69645bd809e06cc0dc8ea288b311643788ea288b3159424685530ce2116430987eb0fd2170c21685bd2d122b7c2f345c39d663b7c76986171dce04ac72984f712b116f62b2848d0aa619c422c85bd0b8600bc21683c1116a4c5448c890d0d0e3a8c30b864d0f3a245c77e8ec71e6224043d884e71e2d245e396872f1ac9242648b967d0d0d016602781b3000201646f1461189d6256202cc04f036606e4751804f03661fac3f4861907ee01641d78611326e4edc31c89090c9e6484a08864d0dd22aa43f587e51d4a584c74e4aa98dde3a9a484c04f036a06cc74a4059809e06d40d98e95121201640278aa922ea2af478b812b1cca417c3ce87a71e6213ac4804abd809e2af4151917500b204c40958e371c3643dc71f87a720bd2af630787e90fca1d4a554c9091dca04c40958e2d2666394a4acc7e90fce18e416c879a9213013c0da83f70c320164a05890892031fa43f38900921318644898ecc920318e43c844bf8fd21f9c3e384be8d931fa43f3978c897f18dc2738790838f1eac9bf404f809e071c75843d9824a38ea159c7e90fce1e443c984cf056221da027c2b31e4e3b34000833106720cfc0e5804f0caa18ac16e83d9074a36046c582ef1b350f660b986050c2a52745558f02809f05cc302861503961b24766804f0fd61fa4c9b85e71d320ce419f8eef07d60f6416e8eab15520ae474743d99dde0fac1ec87bd0f862b9478f84bf1e690f6677783eb0fd21f9c3c88793099e13ac15883d910ef50549de46c9856600046fd81cb1bc518563f587e907625f92159c5eb293a000431f81e30566185402c905f07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x56e1248ec702b516c62d88623253e1e8c90846238f3e1eb490e45b1a4364a9c3d3929c89370fa47e944838bbe174476486ae88e329e45a38a810cfe2c420adcdcd049211c42cf8483028a1f9c96e8849146e396c1c1815f0a0a205c3ab852f09d6293451485d10bc61d2c2d588f502b620ac523872d0f6a439c093914089070924238884902d511c66e68d2902cd092651f82490bb2177c37384710ba20ec41d9849b0b2e16042d8848304823abc96e87e50d5a3b9c311449b92da09242388dcd0a0a1adc1d983af146e12844c4849b312a19c44ced9030b5526262508591133a0ebc1d9858908b6024cc4a86711dce26244fb892310fa53dc585c31f0626080a4cec3b3075e3b8c772862293130ecc1d798950ce21bd224dc3b3075e3b8c77289f0849317642ef86e708e237341d883b30936165c24182490482379c00d8013010a26244ce8aef15be1264694499d9d7a124c24f8b0a931326144ce898909223af26f3ceaf0bb2174400d80130cbe1f3c04281db0002379a716c0010441379e2da92dc893728dc716849b0bbe1764373847104560ec492f8de727e246426f3c23b2399126e51b84710936379c6f5c3b1075e48dc92f83e92501379e23883b1075e48dc92f83eb1f86075c8e6449b8936123c5854ac3ab32565a238cdcd0b7211c45618a19132212ac6f388b10c45379e6e685d907620ebc2c392dd2b8237ac76e8de69b3719ec37a4ac3946e11c42ec85df0dce1adc6cd8e3702da2b0c2554d9b9b3628da77cc99108b1366e3f28ef91c6e366a77cc48d1df238dc5614ef98fca177c2e886ab1dfd116622c8ef882fb05f43f289789e2b0d5cae44b578b56146c52349f193e22d5a77fc9791dfa3bfc2d48f098b22294a77fc8f32572617a77ec00106860cc412c82209587396c24688b115de2bdc57d8331068600042b88591128e64641bb8a6715863bd612c80af043d3bc61b183a49dcf0ecc1d78589015e116a59bc259166d3b9635496e29dc7177c2e883b3075e5ea422d845d1d93161c35642d385a616444a385a9062623cc4b689b32d2e2882716ce2d1d913b6e098908c9c5b12547164ed7869e557a769c34f26e128be289937090df0d74437417d8ad60b4c0a292dc82bf16840b585a102ce0d841c182531346009400d811d2db2282c51781450fce16842ef85d1075e5fbc0be859f25ba22c40af8a210d56400c890843322793b26585849713393b1e2468ec492b325642d54ec58b3e0ec400d83b300424e8c2404ec19d82267424e8aee9d83128424d89849b47368c24a99109d7b0ec41d78ebd2b3a0fa475fc3f71f393af61d883af243e209c92b4eb5aee203e4a654eb3a6de0e4a755d6332a1d275e1b693168c47188c4d949a38762006c1d980210b3e1b4c245931d019525e62b8856f1621259e0188966916305142c492dc90df0c2c1d2462380622932169c5730ade275a0bec9fd10de58cc0be80210bbe07dc1b781450fca174401280130bc60b4cb87819505020d1c187839d1d690b4e73e886f2c6628dc0be8a3f0042177c0fb95450ce2396c2c6836f028a1f94012801b0bc625b45058a470942541c529811b0706167451782f3068e616488b417dab1e39f4aa28a3710de0dbc181837f0fca051472d87252c6605f400980210bbe07dc1a38275132217440ca862303c20b4c3ec859b0a59188e3e48dcc82fb00842ef81f7068e09d400d80131d56021400985d10042177c0fb834704ea065400d80cb03c20b4c51f80130ba206541d88eb312f225cc4d182f922c6487445891f51f3205f43114eb3948e128475982f914093ace90084512e053aae51f863f140a25b452382f90942149cc84952f0f7521be73e95452b1e162c1b781450fca177c2e880250bc61abc755886f02c243d410e8eb32f865d84140834707363ad600d85d92652004cc114eb3aa8a0dbc2c58161043a05146f6839b053137b6b7083a490df39f4aa285df0ba21abc755958f06de055c0128013021221bc14f8dec9d570094009973d073a5d7c0844e7d86de162c73e8161004a004c50c88c30a6a5c3c0844e9f8d3a55123fec36d0d3e1ff26fbc5871bed3a56be4951309913a2e29a88c29d1304fc42988a707253a1e08481609c1b0ecc1d786a11c193a1633884609d071a7cab24e8183ce60d273fc9430f75398e1bb8e629cfb004c01089412efa02d273dc36f02c139e617e90f09ca70d747294e6784ea0e1cbce4e65aba60782731c3492ff25ff2730c34f2a41396e3f281450b164b7272ad2370866410a729c27505fa0aa2727c34f2cbd393613a82fd06fe0b6a725c30d030a0aaa71fd3130b5538c64e88adf0142299a716c4a113112cb601880f916590f0e1be9514820b009400983af07864b740a2832f1dd61ffc0828e4309862cb401889dc87870f0c0128013075e3bbc2618e47021238c471683c29c770ddcb244e2d8fca38dc57b872d15e50f0e1d78eef0bf238b471b83af1dde000473b803b22ce0f0a71bc3b11e060ebc00d8013010a2aaa718c00106620cfc18682a69c5b000473b802500260a0c1478e218212391a70dc3b3076a3ccc79a85689c1b162405784609c1723cc704d2b92a612ba62c685910b1e2ba26ffc4970b5137f69ae85a29bef0ecc1d7957e93e300c44f84dedb21e087a6f2c5830b3216ea424c1450b0a21226f1c2592611) (ReplayFast.packedGroup 6 0x2bc77384730491004e00d801302b6177c2ec85d10762178c9df973f090a123451f8a5313fa0f1451b8f0900620ecc1d780252a0e02bc742401b80360f140098a4702b6177c2ec85d10762178c48093bf09561212010c15f004100961e28a37094226cc529857313cd0086523801b8e0e1e7401883c5146e0ecc1d780250ad615c42b7801b0b36288405784610a661aa44618af6803715ac0a2803106be0f1451b815b0762006c1d9802109164b740be80cb26fa000477a40258e0e00c41e28a3702b617d40128a530a4e56e4c148a0a804b056c01888b103da10fc12c8381028a004c1af80250bc61f9c762859f28760d1c96e8e5b30b60a0422796448beb1e741e28a3702b6177c2ec85d107620ecc2f193bf091616342cf859b122e256447892b70026294c2fa89fc889f177c2e8844f0d5504161bf810493ef0bf49a549f18b2254a24f6c4a113cf0df4c8f49a387063bc24bcd06f2c4a476a458c38104b24bf2009c01b0bb200c41af88b104ce5d84480932900260c3c32e808503c52406018835f2fdd22c61e281671346294c01883c5146e22c44bc8e0d13463c2448088f1256e23cc95c8267149a291ca6e88af141622ec5024901920216a24bcc031078a28dc4bc8e0d31dd27462c88dfe939737f4a6d48b1878a39f40b344f584d25fa2238d5a90b4900c61e2803102cd11661ab9770820b0bf45de40318062396c1e2859b0a5a3732018c10530be254c4718459078a28dcc558031091a16a42d5850515d104164e5810488b30f1451b8031091a3a2c23888f32572299c57b8af32b4e2b92082c3c5020a3a2c53383c5146e00c4246810508e23a2c22c447196ae28a222cc8f325722bdc3448359164253a45a04105878a28dc018810502be11c44588a3708b2166c29688c288e30f1451b815f315600c4246815b0bbe17642e883b30bc611c44e893bf1452222c28e84f50b56293452988f111e64adc95c85f50fea0d6452a49d188e2177c2e886ad04ba47624e5c4a5006126e6134830f2a79269e2b898f09323020406d498984ba5fa24c2c671261525cea4f88f28beb54a451f44f58b22163c59c448386c65fb21dad4ff0d1100c60188a1881730684bf84031876a230c01880b9078a28dc2ef85d90ba20ecc1d78ee31d8216241b098952bb63af21dac0b900620ed400d944e876b0ecc1d7845b09061172018c0310172056c1d88013075e0084058914a806302e408288b10b1a0ecc1d798950ce200c4461850512820f1451b83b5093a26221dac9731396269a018c3c5146e268c05c8941020a0ecc1d78a6715f62bdc2c8857106b200c44e89895116219c43fa895311c615c41d883b50b4e1414c758a9709ea636a05cc3c5146e24044c880b90bea26140eb91c6930b0ebc4c880b924620ec492c8fbd07d6261205cc3c50bbe174435786b30bea197473e8e8b0026008405c8e31208517d62ef85d113721abc13485f4937326441d883af24b248c493d83e9130b2b7c5338013004202d482089849323056c33889910e1237ac4f349918ce2056c4dc870d0ce2056c1d8899108e126e6338826908e2072c4dc917293cf299c56f867f15dd27760fe91c69373004c1d780212a8a4a0c05c8e551372410a4d6c38126192646c3495648e0f0f140b345f582b61c3a082c15b076262ec3f287e7078a17d408288c3146e11662468a6715ee116457d45f5894a041446187e515ee299c2ef85d10d662b7c3428f2c88b31644c8c8aee820b156c2a985d9135a277422c87072ba6041222cc9e7135a1f942ef85d108b21294356445988b2279c1d883af1d4a3be421383af1d2e0ec47518e990bea00040ad86191ce23a9c01d86eb27c911664f389dd017a26b424685050aa61f941e28a3707620ecc1d784591322118477d8ee11e42024c1f489ec9323177c2e887050d5911664c883b3075e279c2a9867108c2024c4ee89ad017a123428283c5146e0ec422c89edab5626124f3c9e704d226b44f3815b0bbe1f942e886b313ba1c2c383c3430662156c19c87e7078a056c1d88707074a1f3c29997e903863854c5949e78bbe1f942e886b308e23cb24eec55b02b657324e5c57106b2271641487f4937307f453649ad82b662f24adc3431c5921261f784091f35056e0ad8623946e0f161e28a1885a715dc25780fb2a6904160828e1a84933abc96e83310686000410f415b82b6188c124856f138a2b22124c24902b726b44ad85910c4616840ad86b710920b4c73e897913710b4e4d6895b0c461adc1694249935a256c2c882490b5127164d6895b0c461adc57f98be937361c4c7d880c935b188c480498993220ec41d78967a46e2a4c92f495b82b6268c529424982b61adc47892b7049122ee1ae8e78900f164440348498dae056a311c62302b60ecc1d788bb1092625437e91cc9177056c755862302b6268c35b89f10b2222ec2b989470b520c4c479885b165a054245dc15b134627c42c886230d6e27b42b889470b520c4c1bb837d06f623cc4e589b9138a4ae413087f313ba279c18288ba909312940ad449b9f56126c7db462382b60ecc1d7848d1bee188cc4a884912ce12746ca4849934e127457b462382b61a84338848d1bee268c31189ad093a2bea311ca4d0c46256c95c85710fea0d644fb46238b22056c35b880d06fa1b5c4fe4249901a0ddc1be86d7150d)) (q (ReplayFast.packedGroup 6 0x71c78f87eb0fca17d42168f2d0432575c35993550c0e39b42e190068beb000473b85fd00761f944368da527ca07e4374867d0d623cb22eccf111dde15942a9809301a610bc22d8bd288c7118c01544619dde00ac2308f27080612fe703846383a63ac2230ceef038e3c7c01584611c0e0ff4a268f1088c3076401541c7834e3cdc2ad8339067e158428284bf1dde071c73684fd09aa4db474782e5057e361c1ff84011e4e52a470341c7834e3cdc25f81c7068b0d1479341c7800239dc777803b00561fa43f286170f4a0ffc0e3822926fe3cd4723890d053e038423180452fbe11822e8c043271912fe28281a71e6e000473b855b0ac20d1479385f1097e579448588ff0ba239b427e93fb26da3a3a2e8c1a7068a12fc01580770ba2381c2ec8e8f0bc706ec75845d9800239dc79b8f270be2579448588ff0c2e015c0999477323a391a2e8c07728cd12fe0d38f37068a3c9c3d286170056102c2028e071e2211b4aee846f1e5e3cb470b8ab70382242c74788ff045e01740cd4345805608ee0ea8eb0834f00ac25f935f1cda069c7938f1f005607640968e06834f4d7c736802b097e3c7c0d38e0703823a3c30d8061047610141ff8f111dde11b4aee846f1e5e3cb470b86610dd608bc48f423ba6be39b401581a71c0e07047478061000239dc03685f1047664a40ce890d0562219c36487c11e6a56d42ec423b80564d7c73684bf1e3e1f943ce87ab1e6a04a4a7d8e46834f4d7c736802b097e04b478f402b9d9a174470381a7068a17d4793802b04763c0c9af88348477000473b85f1005a0fdc9f08137121a3c7c43385e28057000473b85f51e4e17c40d3834500563b342e88e071e6e185c311823b1e060fdc9f0812b0262242c7368e4727220384a4b95e88c4717d400085d103c108ee2fa8f3704761f640d3833126da4c6c29589ad02d508ee2fa8f27034e0d142e88e071d9a000473b86230f463c0c3d681750e0e16f498d8f1f0c0e079411d825f08163cb479786eb1b691eb600081e08f4717c401683f727c2362c17593388e0f05d431185f51e4e069c1a285d11c0e3b3431d85bd26aa18347368eef0576100c6c546238bea3c9c0d383451d9a000473b85d11c0e0cc419f8f35054e0a2c6af8d5507ee102c15d81e11e063c7c9658e6c8beb3b342e88e070bea04dc78f45f5834e188c79b87c30be9188e0098ecd000239dc2e88e07005a1fac19f85610c461f2479a942910ca23fca168e8f02ea4fda311c0131d9a1c1c0d383450ba200043f587e906620cfc31182a71abe355454f82b905763a3c736862f26aa179c781860315550d16766879d068a17d479b87a30c463cd21a2c79d1d9a1f943f38f270f5a64e4a328f34834f069c1a28f030c7617447038ecd025604dc73693551e3d0d160d383451e4e06fc75843459d9a174470383451069178e2f18182868b18640008e770be2174470383f7034e00ac76682d932724f84098890b1c8e4e4407095e9099e04720d3c2b11d9a000473b85d11c0e00b419c87e7067e3a3c16e82db26be3c0c9d5887310ce50a409b8f351e3e178c2758183107e17c4793402b9d9a000473b85d11c0e00b419c87e7067e00ac1588345034e3a3c16d811900ee3c0c9d5887310ce50a409b8f351e3e20fc2f197bf1e4d069e0d3802a868b0ce419f82dd018701d416f402b9d9a1744703802b00ea20d2015c01300a2006476687eb0aca0d142ad85531d1e1ec479b88c31e0601dc01586c91a5a39b478f865b0fb6183415b8f2701863bba461ce8f0c4e1ec479b8ecd000239dc2e88e07005a1fa43f381371e3e230c79a942910ca23fca6293771cda01bc2758e170f3608bc3188f2e91871f943f387bf28c91ec674780511d9a000473b85d11c0e00b415c93c110e6219ca148f35118601dc78187b128e1230e76685d11c0e20d60958e6c8f634b0455545d18ba23ac2311c7e90fca188a383c0011cee1fa43f2828305163cd43e497c48c4718043a545f58fd21f9cb9b45e3800239dc3f2828305163cd43df86b48bb3515472343d78c621fa43f392f30f36133c1eb83f3106a3c9a2e8c5d103ae3c9c2ec85e31e3e0ffca338eee8bc717640eb8f27037a3a3c2e88ecd000239dc19c833f28aa391c9c0886511fe0304736938d001e010c77783e91e064b4427482dd024117660eb8f27037a3a3c2e88ecd000239dc198833f002e002c03680691e0639b41f489071dde21cc9608867054e4e0471045d18ba217640eb8f268bb33b340008e770be2186c2ec8f1f0f62192c486890b10ce23fc9c080c11c8e525473645d98c36000473b85f11d9a1fa419887e50fce0cfc2ec8e47054a4e04432886711fe24340608913325239b479a879d327213ac9ed85df8b961e422eccecd007e51549c6806d1cda506478145d1837a3a3a230ceef1e5a000473b83430aca0cc42a98e13044e11840fe8d0a8a6703e40a744738026089411080892659113e19d832d05490f16009860b2bcd0ece00793ea87630ec41d9903d085a40b21d9c431086648b21d8d273208e10bc91d43af8a3a3482124c37725fd05f646f88d282bf1cb42bb89568027004c311415b89426312009c5a1002605aa018c3770b2215c4769402585f615ccb2c936f003500862cc881280370d344cb401392da0f1451b802100360f14018815b0026096421f81670b12) (q (ReplayFast.packedGroup 6 0x217446a88df086e151c2634a21893a16aa50cc3b9092648da505d5a901b1281628985a6917322e440b49fd877248c24e2c58f10e126ce39984c8932f007400b87ac8f131e243c183d692db4dbc2d349598b2e13fc27e846d0a9e16ea494c34f2a3a0e5248fc41d06de1aa497380af2cae4c2a489c7790e7a1b7c489491d86ee43ca1e2c1ed04964bac1e2821e818f07b405180c72ac1245e2cc990c9227167440949118b165514ac788bf2ef524361b487fe920f16642c1881711722062482d4812ee124062bc80fd1d291b7e36f86d907ad015e01680572bfe51da10dc20f04360d1a469c2851325230eafe9060917f0db4c0f9827262e1a4c1eb48b98c624c5c332810c8ef71deca5348778cca18cc1eb48718ada169a434c65d0e1d20fe42c8949107358fcafc80930ce2551a41bc0bd0d6e594241ac34f29d24b247274801895e163c26c4797867e1f941988001054a1d4a3c8c79720961e423e0c04908aa0f2c30688028027004c95f47b1802654223d6c0132d7d1eae00995528f47004c9ad475d80264d9a3adc0131b2d1c1e00990f88de3004cad246ef8026568236dc0130db51b2e00997588467004c11946c980262c12347c0132ced1a3600996ca8c9f004cbad464d802651ba1efc01307bd188e00990ec8683004c1a045678026159a30fc0132709184e00996688c23004cb0245f58026579a2f3c0130d1d178e00996808bb3004c36545c380265a122dec0132cf5156e00995c48aa7004cade44c180261a3225fc0132b7512f6009951688c7004c9fb446180264f0a226c013276d112e0098800821b004c08643d78026179a013c013004d0f4e1ae8dec878308643cc439186024d2a1a2c62700ca22ccb2786f0859f15c42c889c4859b15dca9a42b380860f2211dc953255a570a0e3c1c70476340c33d8d0484771a1433e8d6a838f35b4683867f1afd06ee3f587e50bfe1aaa0d3c001034e39cc73a828d1c39069e71e828b051e38a20ceccd106b2315202cd3990721014ec3188a4809f52443a7402b868a013c78180011cee17c40298f1f07e600ac79b84d10f4a0f4a015c19d1e5e013c78180531e3e0fcc01587e7034e184474782b30b9601643ca82b1059e193443b4059809e3c0c0ce8f2f00a63c7c1f980011cee3ac430c802b099e4ef40e98059005a381a0d3c3f30c32000473b85f10f3a1f043258f35121a242c43393912b6a451430f8e471cda385c07082cf00de21c40908e8f099e0704af48e06833b013c78180531e3e0fcc30c802b0fd2156c3f38561033a3a3c31a81a726760b340e087c10f36381c79a84cf2bd2502448e41a780261fa43f5804f1e06014c78f819d1d1e4edc1f9863f00560b9c2ad87e50ac23cdc27c84d10f4a36cc6d887d10e8e1c943068d5d1b523bbc25e84c129da09bc1838d86833b0fcc0008e770be201940ce8f372bca5024a0e419d80ca000473b83f30c3217c431882b30f3a64a40ce890b05624e441eb405380a6118c70340538056014c3e386111d1e013c7818619000239dc2f8802d07ee0acc2e586311e5e2f5c788805927d257a202cc0011cee1fac3f288bf1182219c48889050de207e437486eb0d5a3cb2029c04f1e06118c70383f7000239dc0168f370c3217c431f83a902de1f943f380531d1e193c9f0879d0b86069c1588059275621dc796887310f21d7c3ad88670b9236ec33b8904834f013c78183f7000239dc01686190be21f9c0d381c70eca06ecaf49393271d071e43b875f1b1d06ee0fc863f0b861e741fb80011cee00b430c85f1075205bc3f287650eba57a445f88c110ce22e448881830cee1bc41418f2d0dd24c820d3c7e50fce36ec3b08d8c80b31fa43f286070e95014e2f1802a809f00ac0e38f1f009e014c793943f285e39b472381d9024a381a029c02b00a601647888409097d016601581c71e3e013c0008e770be208ec72381bb10ce24344348919034e3cdc2368f2f0782113402c8e128783185c0008e770be218fc3f587e52c02170c3238ab70dd2402c7964059800239dc2f8842708963cb40fe80588477000473b85f1009e15942a983cd0c124d9479684270476384c22f81fd030221a448c80590c2508ee027936500a6113478884091c0e0156036944e80a7000473b85f1009e071c78f81a71e6e00ac2b2855300a60154736823b0376391c1e6860926ca117ca03944f02ae381c083802d297d08ee432886711fe24349fd96171d1e3cd40ba860d0b7906ee0008e77006e1fa43f281832b6a0a0c79a87cd27b101560e38f1f009e069c79b802b000239dc9aa84e90b9651e41e68f351c8e585c99f95b480a7118c70380531cda5d2402781a71e6e515c79a93652c2e11bc22689111c2e52cc7094053809e071c78f9355259611b42e58e8f08de3cbc4948e17276a384a027c1c71e3e069c79b802b1dde11842318e0700a608ec7938055009e39b202ac1bb0c2e000473b85fd007601542dc8083024a391c29a879d0c96243498a8867078258340c1809f03f20a0c96a8e128377185c0008e770bfa00ec3f288371072219c48881832c2e192c1418f350f3a1ad2029ceb11e22118c70384610bb2384c2318e0708c2000473b8eef0bfa00ec0d38f37005606ec0ea8e8f1e4e18942fa842700a64f9470b86ef08fe3cba2fac1a71e6e00ac0dd8e8f0c4a075479384611dde) (ReplayFast.packedGroup 6 0x42e3fd8c25262d03f64a28a0f01fa2b7c59c8bd70bb6174c00880190cbe0214c4940fd95be03f41348b9281fb540456f8d071a0a26d44a28bd70ba6004401185e5138e2b4c546875102162b2c07e87331fe9341e56f817902e60da4c3d82a502ca2ce61d18b92936b2ce44da4d0597ae160c2e985e50d3a1d443fd4c2586d21d425f9c37706ea2a2a5ebd53700fd2a060ba817715012e4e0bb817306c6087c0aa4b578942647a5a6c17506be0e747478e8d25d929d612f937312de128453a4b4782f205cc1b282a495570d941808aaa95670bec5594b4181264cba59cc09b013a29a2596c17902e65182594c7c70f7e0aaa480c4af120129b617f8a6c964705e40b98875854e21d41524ab385de2aca590c5992cc52c462cc9574961b0d3cb4c87f2960f4c44c804b0587820c74c0d4aa18ba6179417f83070e9929f629395b894f7145c3b287b4920b0d344824a6f9f9644d409290da94b7161cbfd49e98a3621c24f1c373140d1d2e3a58968930300440bb8019003e61941b8831d0f46606c5004861954203ec59447bd845e46023a5c98101960554186807f02d5032e4c080cb10c21ef43a5815502ca0b9c521829f140e563c512837330ca29224ecc09b0299270628e88708e971d2c43083690022007c4e0858b02c202d4b768afa92871ed44a18396938305540b2474b8f7a260443080cb05ce174c2f2817902e61d2c1568367138229ec52d8a7d106a29ba4e0d6ad13b259744e089e313d20dccc3249d993b25a1c5944aff8b0616ea57dc5db0ba605d4008801902e6021432f81de95e70d9cc834861819626040aa831081971ef44c082ff148605540b28eaf05ce174c2f280cb152e1d3454b817702f205cc4f98a0114921cbc1cb8ea9114a0d1c95c815d153e4e2a065c15502ca05ac173837113e6598445292b90696006400f838501960e1c1948011004621845248af3016a2bde084990695e717842ed85d30bca594437387512f612186a748a248f7b0554507439f8b1639ea0aac155061226020aac39f02aa28041bf80230032046c1bf8a0705d60e0c0ba839b22fa176cc069101234e0afc8d487bd2fe505560aa886114912b9e35b897890c3280439b8a2482ab1c94ac7839f06521ffc2c3838106fe0e0c1b889f3149e28043ef8351143a289450389f9135e055413781e910c12a465738a90873f3ac41cf4aef8ba617943a84ae9901a1bb42d44ae78e5e2c3254fd01d03fa456254aca95169a2a843998b28952b2b9c54a872d153d2b9e397873716450e7e75792ed157e0e7cc424abf802200640424a9d82ee05e41af8a8f9d5e0d1a543ca9d167a1cbc5a146a98d520db4c584a638bc2174c0bb81732f821aac11349cd86be00440bb8173003e099cb0598b093770064011811c932311aca25483994ea550c5834345914a069e42d92b91071040e0a5816480ff01fc2e9801102ee008c2f28179068a058c081875313220e8c1d0839d150e0d1c0d38a0093230d14187898182ea004400c8173304522ce3928294868b0d1451247398b2e58e22fec377149d0d161a28011004604242e985e500fe1d4c5008a0f14921cdc2fe8a4f06ee0f022fec17521420064011877b0236281c8488113057e28ac3bc90e487832adca98434581f6280203fc9910b72004400c8085144a176c29583e30ba64d04011810900fe2a3c4e980f9157e26ea03fc5b90022006404285db0a560f8c2e9934102ea05cc07d89d3130201fc7ac8f571e9e3d447ad803b0bfa22cc57583450cba3d7a03fc52b0ba600449a080190bb60f8c04285b901f6274c57384af130216bc2f28023097614142c1807f07822afc4e68adf12021c9439c951b14c62ba404d8fee95d305d40b980d31fd63f8c7f2828b068a3fa43e78ff2957f004400c80850b06176c0ba817306de563c0b08ae50f9a39921e0c7e5002238bc865856901a603447f690a720a22b7caa284490781274e4e98abf21960ff48604abf87d60fc486149d39eb23d5c1f28f5a9323274c54b83712a8a563c1b78a010b060044011810902c60584049899115d203ec4be80110032007cb2380b5010a2afc10c80811ea52ba604986710e4a0dc41a480fb05ea0e3c452953913e608648584ae181024b624c8c98b15960bd41a4838f1152211c2cb85bb15c212344c84ae58022007ca8096ed0169274e01180110206280457289d901f62ba486d49b5936a027c4e94ae98a3e2732572c969004600440818a012c8e2b9404e8a1c95cb2b7c07b80110032021479c808114292b7e008801f016258ccbe04ac986a6603a55bc955106243ca543c011004605145558103156e28040118019150e046c765817502e62b241448e49056e39ba564ce1f056e386255bca07150f0cdc0ba8019004605e45434aab8022008c0bc81732e712a5e0a287e506de4bb24b6c96d072d1c6e040871a952712a422e4a8785b65f4c16e4a81870a09522a8c68b0aa220642a68559262e0cb4337455186520cd498b85510cdd29e62b39352878b0e140f68251028a0dac1a3827b04fa0f1405180a9004d29b60d0934a94cf027c04e8c2494ab2fcc5c98b970cf62e6a529ca531eda4444098908a94a7294c7ad812b2169294e09381251f21293606c95a90b51291e58c8f9a947f005400580b2946f15f404e98e494531aa4b4945478afa03e429983b910be)))) (q (q (ReplayFast.packedGroup 6 0x557c589899902d926be1a785710b2200c4c6694db318e203428287570dda1f4459e499f92de0adc56d899f159e25f454289a986fa15c45ab486195122d4c4f88b428743032c4b7805705d2260450742b790c2015c4b782e90196260415b805705d2098c55342b781960ba44b7805710c22604507801900460e8c1d08a9d169a046c76582b71cd5267e17480cb04c62b5a4c0ca4913c626042bb8a24933302bc6ef4981869e0e5445292b9128a24a4b9086710e4a377c0ab80af165a01fc543955f152121860b5826305d1015e430805702cd21861748861005625d2430c9b500af0ac417481f9019605d40b9898110c2074c55082ff03aa2a548cb8fd9253a45ec2f8861b00ad264e3f3838725d921860ba8019004605e4430838705b60b743c6811c90c317942e985e10bb64efc4c0896f05d2032c373899302c6283cb2886ab1bbe055c5a38a43143a0bec51d9215217e19ec43049938bc2176c4b786e70bca174c9df82e90196251450783a12ca2298a4c0c96f05d201fc1808b470bc2176c3bd86e70196174c2f28aab02ae4efc6ef96510d5525d60a2836b25d925be13282e8907302bc3508dde8d7b19c438442e992d20ba41ce83a10d7a00ac97646bd93e6004400f8145016226bc04d8e1085d340344b489f31466283c065826b107216142f285d30bc2176c9df817530ea1af42fe839511464adc17484a70b7627e40f48a4f149255a450e96510e9e1adc40482bd0eae281c015935522ae260235ec0cb04d617942e985e10bb64efc00c823f0d661af241cc945141d1af62cf86d3094e547c04793e726a21c2211fc6d32ddd05a60b486bd047e25a235ec389149d08fe065826b0d7a20e452786bd0da608fc52489f3129a287241ccad714be2b6c54286d32ad208fc562416982d2283a174c59702d505a60b486bd04d6032cc3a8371072a229495c88a3256e174c52489f32a86287420e84a5047e1adc37e86ff101a6254c49858d0a021d3a11fd65102d505a60658a49047e08f412f80cb30ea0dc41ca88a525720ca4174883912de05a44cc867d132520e64ba9651133d0ba641c82e92abe19f4534499f84be0a124bac25f019661d42b8859114ea25d44c5c4a13231260652182fb130228924bac571318e1274575496386ee24a20b4c17902e60a9c591872512c605144c5857702d262741b893c9135105a61a78395114a4ae40bc81730aee54c4b21972112ea267c392830d02d20a9a6efc17702e60dac113499392ea48644cf807f132637362b889288197032c4b44db583125de26d9c1a30192093a6d8c3630e0d36962c388029b2f1c3c3328710810f5a4c338931e80b7078c02081dc8013016c04380089b2b09ecab347758eea09f416f4d8fa69e1ce26c6c25b25d5362e2b8872f127a22ba6c3cd8707ee0fc42dc92809b0f49a42048d7f8b72497a6b6c36f318117de30085ff0ff50486007800b024110c621885f703025a94c934d6b86b261bc3fa4a97a16e04947c949dd93ba4062378c3010de115662ac8a968f2f1fa43cb48018a0e200210dc001043514ce2bc853296330fd458c482787f6209a6afc2eb2e2134b637d93009a530d7cb914997801e265a4fbc37f13ed34861808e6686830cd41a0495b8662256a685c0011bbd07fe1a881fe912f0bb444b468d81521a32683c7e52de90af63ef82bc8bc70e142f14d0586c652ea378c3850de11b262cd86c8984b0dd4ac547ab8d1e1eaa1dfc5ff077d2f5e179939a97270bccb5b4299828a0a621efc5db07bd2ce61ac96788e630dfc398464f84d25fb21a1c3870c9d0d061a1834096031674577c363070622e2572c27d0e4522e645c936a95bf0e0c1294ad383da1bca565ceb30b4d2a760bb81790fce0e0c1a34a158fca610a3f8ca49143a281c727857b31d22292354c389068d0ba60088019004605e40b9801f0fe2389c39285710af60a9c580807f152105a61b3894482ab0c3403f40fd85d209bc9e540cb81961f940aa836d01fa4bb40b48263153903f650a815506da17842ed81750032008c0b9801f01fa0e6c1ce838106fe5d945c986a90d7a1b9ca1a811b15962b9c569913f024e438a565c38113f12ace2c89506942b032c07e838314292a5e2af847709f10556008801f156602c454b80fd073a0552559c0fd01962e4c1ce8a15952e059a4dac39d02d503f60b580cb81fa0dbc4da85832a025514ac78ae502c22f5c0ba8011004605cc0658703157e505c0f049b581fa2a5c5eb89b5137728ec1c283891376293c5218761140d26ee1c48385003217942ed87930ba60044521865f010a285432180811fa126d651d80fd1376551433889b517ae2a5c1c38ab30d7a0e34565837106de160c1cb88a9105a2b7c35b86f5093227e457780cf143a562cb1989f295df0044011906f20ea468ca0b816095bf2acc35e838d02ea2b4c188829f02c2468c4bc89f895a705d48c4921720ea08bc4fc49bb936a03f454b837117ae290c17d8a3b072e228c95b89bb0eae27e4aaa8a4e937726d45eb838d01fa2a5c52182fb14760e5c4538853071617842ed86e715960dbc0a285830fca174c0ba85e502f205cc56982e1021e26ec56f85050ea24b341524adf949e165435e89f90d7e59444c88a1d093247ea569c0fd152e26d41c6838b05fe2f5c5778acbab1e03f2546c29f062126d607e8163141d) (q (ReplayFast.packedGroup 6 0x25de28f89da92e3124424c898288230e9c1d58a170922104453c8a4a882325c44d8836f0822294454a95450ce227cc504958f0c0e161450b86e9071a0e9c4bb8a452c7a1ab4b2b86cb145a047c1358113220525debc796af2555104650b8491074e0ea41bb896b010225dc52286432ca622842084977942e54dc5018a2706920bd428f80fb1d1125c65458a5912e1228645088aa92e325c450e8aa5151615f44bb89a1130614a45424977aa6e26ac4bb8377159125c6545897114b312444c14971869a15f41d383ab143a25c419483711496160c98b8a9d072925c650e8a8b0afa0e9c1d58aa50d1e2a841b6836914b2236421b80a112e129661a6883110c6599452e982d14b128761d383ab14392a86545857d070e1a3c1b48aa0954b2a2c4d24aa1b08a25da54ec8a5147719c451d4a9587121a3a548c9eb15062caa53cc34f0af629e2545c49914912a265418b24950f289c541c3a7075a2a0a542c3a7075a2634541c57901f22a6cbb94a81944e283c5224a798cf65344aaf4a758afe0e9c1d680f9153659aa534d5132ee1298e1d383ad140d297e0b189b094af25045a54a4f86de1a3a524c3a707565bac2be8aa894875bb41b781649477234421a4a3385f6006a515c2fb30c928963729576943b19ec6954a0f874e0eb43968577274e590a503c0f9098d28060b189da93f31cb42bb84c493e70e1c34749e386ba4eea265c4cb0a7213324e6c15725e204224e3c035179901661bb87df03d20d2c02c49bb83da0cac13d82211b1a011c01349b5936a49241f59268936b100c1fb922a88831104a3e9346935f09940c281b0933f15ec4e8499986be193a4c9c4a3278d26061a480f72e0d25f61ad931e92eb1a4403f42cd8a3a54c416689530a82238c4e0496f8b061f343e387ff065253024b4c2eb05de356248ac07326ad244e2c188029223010c9f74701808a1c02483c2571ef1234e1c2825d060655ea45fc37f04ba4f5cabe81a106761d5cc0c824c917316ac2d485910a3733ec28d8cde90ef15bc4e8486b87060d8c2c3875a89ab128c3a744d189aa134488748619156238c45192b706ee16442b88ae91b99015e33d80569073165c25194848fe31284ad647b1a21e445426891128f571eac07b80fb18691eae61480f91ab51e2633297ba83070a3c43581828ebb181c333807e802300446d8475b802222e23a5c01115dd1c1e0088b008de3004453c46ef802221da36fc0110dbd1b6e00887888d97004445f46c980222442356c01112251a3e0088906878b00441e24473802211ca009c01100251a3600887b08c2b004430a464d80221eaa30fc0112d41184e008875c8bfb00443ad45e780221c1a2f2c0110de1178e00886ee8bc3004436d45db80221b2a119c0110465176600886c88ba7004434745c380221a321a1c011068516f6008864c8acf00442b3455b8022341a2a9c0110c3d13060088612897f00442f344bd8022178a231c0110bb1112e00885c287af00442de42e98022156a16ac0110aa505e600884c082ef004425f4175802212f20b9c01108c505560088914821b004422540cb8022043203fc01107ad009e008802680c30184a11402385aa1ffa00fc5850e71006609481352201004600f8167002205cc0bb874b06d6087c0ab801f0032008c0b597e91d6242c408d897522160e6c09391aa803f032c008874b02aa007c0b189cc803f283c00f807f02aa00443a5894506d620e4c58867102ea29240bc92c905d105e671393970af62a4200fc15500221d2c0bb8173256619c4350801f05fe1fc41848a0e803f05dc008874b25c2007ca1a8b4682ab05540088afa82ab00443a585e10ba605dc011817300fe05549598b4728ba4b820baca0f00221d2c0bb8173128a05141b5821f02ae2afc4c980110ba605d42f2817902e6076cb9d83108abb149c9b842b783d25e5a11ec3370aba20620b4c0a12d8e59920aed59715864a042018fc280af15ec494401180ae05a41308a0f056e015c0b486ad04b605740088a4e82bb0d3c2fe8395114a4ae450e954313e5004635698a911464adc0b480570dae12944a28861047a16240a285db0ba600442f281790056188c0ae934122d1218620e9651150259cc5198a0714561dacc66474d8b2a14acb31416982d21ab60658a4882d325a40b486ad056e1d34356805704ba2b3a3a6c05704ae097452f8adb0b22262a356c1690743168487442e9872e62a417a8aa482d305a415bd31d00ad05a6469805704ae032c15b805702d2055401582e9137625a2174c2e9002205dc00c801f0f4627cc5248a0f1476290c50085fd273905a606582b705d205142e985e10d5a015c2ed801102ee00642f2817902e6007c0b4802b0c461e8c0ac815d00fe1d341d090bf2436458c8139215051e07f452b43a1941e0bec52142e9928a271c52f8acf12fa5a0c56b42b784ba015e1748263056e015c4b782e901960e845538abb15722a0c55793491302228c55692b713e10e86065896f056e17842ed86e705d20e84469899f10c226645448b5316861afc177921693332fcc0bc8571069e3734b9083950e4a228c84a92b71332164401898cd29b6631c40685050eae1bb43ea8b3c93332a2c552962d165d218615b896f0742032c469899f17e60ba417381d5072e228c45292b7257221841a78ed530e619c439289af1692) (ReplayFast.packedGroup 6 0x563caa287250c0e131446d88e709b2044c1a18a08881b007c51a43c181f60f0200fc8a1081a007c52f440d93de289a00fc40d14a2289c2bc8141003e0e9c1d683ab0fbe152c46d8a06803f103400f8a2d0b262942206c8a1021a007c5168a1714be292c4b585150afe5e0c51e849f13ea103c50f81a7118d05f617c87b4803f25ac00f884b0a0a10340be8971087a2bf420788c711ba25dc4e4443d92e205f400f884b0a0a10f420788c711a2280421bc3a7075602742be8436887b05f400f884b0a56141421e89a511c2058c4bb89eb12ca27924d2c97102fa212c28288cb081d25c60be840d003e212c2828add15c610f44e78af4887b15d400f884b0a0a0e9c1d683ab2ade1a1c3388725130505f6206817d087a2b744b88aec887b124c24f8b0882fb10344d2801f0dd227e40be8493161e058ca8089d514d625dca89845882fb103400f884b0a0a0e9c1d683ab15ba2bd452c85752ade1a1c04f86710e4a05f421e49f9909610344d2801f0a0a27e44e7ca7502c6273a4fcc84b081a269400f8505092629d44e4c16313a926964d28afc881b103451347fb8d42551a206c84b0a0a1fec53a87fb12ee239443188e11196212c282840d15ea103c24f97c908b214cc5a28aa314fe024cb7e440d91ca218c47088cb0ff6007c4258505128258cc22c8a65081a103a4bbc579109614145314965874e0eb44fc47fb9362058c00f440d94ee127c532401f909614ac282801f074e0eb45608ad5159a10343fd8ad90aee1cb426288df129e2594568897f092629d456389c930d663c45304965803e259456047fb881a007c4bf801f1582124c24f8ac70ff62b42206ca3b0016007c4258acd0a562b545608505074e16e44bb8ad9081a2724ac7836f12fe595c0408f9d1487513ca2a839e9477007c4258acd0a562b545608505074e0ea42dc897715b210344e4954512fe548c040921f1f3a28761ee8084881b007c56083a7075a0ea42bc80f9098e238447288cb10c6103422c864314c254045684977803e2b041d383ad0aee1cb426288e11196103c4bf4965893e25fa425c84b1143007c508484b82c6287442588a1147625aa450c9cf12ca02044bb88a0943b212c50e896a947702745138a1713de151a4fac3a7075636224c3c1e10746077a425d64715ba261c0408a4911410f0639984ca803f285c540801f07821e741c6884b02ca05144fa853090972a0400f83c10f3a212c51e401f8782007cb2389870a5228ea4fac5972cc610742518581074e0ea4015948b0ad2564441c922b096a1b5c2e997350c06361c7db48c9883a128c2c0931d047e5ba4006932f29564d02425c64310960e9c1d4883924d248ac3148122909710742dc85b5074e212c82992490bfe18b432f484b8b6a00aca318f252ab90f0600f8a1f11920f042958a448783212c1c68a431496291442584a90b020e340b288cf14ba19c4aa390530156055c9a086570e121b5c4fa96ff144e0f045014a5d94a2289c1bb89258aee24a2467c6d3047e58f4ac088388ff7107425485810d3a5f8cb7187fb00924ffa464c84b071a363a425c96b1096007cb238a5c9097285c4b58505147a127c040840f108a233c46480931096249406c80bd1502551cb2886712d292a0600f8a1e94bb2b7451d8a498a3e2bf251dc01f15ba0204450c3a707522282507c02b0ad127eeb2884d5a94213524edd3652962641a4d0c5990da64f9c253964d0b7661a431b9580918b15f456448a19f964904a57926488230e9c1d695310e6e4e9a00fc8c513de26345718411163e22844d0801f13b527be28f8a16918b104451e89ef003e228646288a114a127d61ba89fa9143228428289ef950e26c24d0c4931491228645089a113de14c4525958f05d21efc366802093df166445085050a623a842cc9575142e25ac4fd849306ea0d3c4f7838f05de28224f7c8a91196285c207c3a70752020420749b78092641a4d0c4111479228629588c50a0a0e9c1d483ab11422be45a88b311356020424985751506283c20789ef16aa231c4cdca3b2a8922864cd852b0a0a228454089f51342292454189a589262b8a4d0c9db139e283c2498a91108a540404f89b69143266c9bd852b0a0a0e9c1d489e1134226945788b4f156a0204249834f06e60bbc20788a1071d2696282852b084e266c4f089a114ba4dec2ca838d074e0ea417d89a50102124c20788cf10ae1c6c0778af3320e16e4188832923da139c40b49a595ea283c57149a19342263450789a494bb52c43698585028a1654aba87e7074e0ea401084eb09ce137c88c8569094e1f8c24290c12e6a04947cd49e1ab1e5514303868b0db64f9a4cdc52b0a0a10441d383ad07522bb458f8a791336278404085752b1e124c392840f098a237446349f5951227924f0ca5d13c1235e1e483c70016633a462c377118a235ca9b8505142e289c501834905ea03ec4b580811d11235e52288c506ee141420883a7075a28f4513950115060bec2ba89f513620d2cac783930e4a235a542c3c730fe18343fd4a81950a2592462c8c5149614145404a79967e2c7c5078b44918b14ac3ef8505074e0eb41d483ab12d6287450b8a4b145a15ec0408593081e23142a585b91e1929765418b1e94b32bb457a950114c928762498a16908b02041d383a901b6103c4648844930710d40bec17d0989))) (q (ReplayFast.packedGroup 6 0x1c940ab98390fdd0aee043978319d1021e67082bb02ce2dfc309886119ce07b412c859119c621ac25088f111e64adc95c808706260d544058c872c620c2c17e8874810f557c0438cc890c3339c2b8886090d715c42c885a9138212846e4486198e227b467146138576059c1b08b7f04ce21ac5698ce707021644664899f11e24adc3098c9b29ba2664672461384ce5d84309886090d7059c15d8ce70ae2099c2c88b7f18e20df4c358cc910ee125c47888f3128e4adc95c86b710161d5c43588750e170c3c32e870b0fa619c4392939490d7099c1b0976110d521c60c292e102ae0f4a15dcce105762dfc2c88ce7109f31644c58ce2857709a40b3884f05760b9c1b0976685770d844389761023e339c2b88c711936442c09782bb309121c62c88ce519ce31641ac83ad19a9213e4278871100a1e548ef887599ca1d8464d4871909e1644435c8bb10c333946738c870a4e15c4206484f861e46aa425c10531be27da422c2f329f920ee25f89ba9053162c741481faa8a0ba437e87f78eee0082190c4a706411a3e1b6868e8f7319744d787d88f1b5f5c3fb474b801e12ea363c0fb136510de1b2818504ea21d20c9c35f20960bf42b381932d65103641488ae875b53a498889e887570c2cb1843a7922a1c22190d3e70da61dc4b1e84bf0c9a195c384431983da095c514414f87c6045600b84ba803f2184c54400784ce5d82001c9c90642007c20680030ae60eb41d5800714961f740a0881f0b1e289c51694e70631007e00180071496045453a8b30800f001c190814f000e0c84001840d0ae6050400f83ad0756207c78e853515be14b20a7c38d081a000c2c7814f0b5623cc46888dd074e270c21b898c874f10343638002829f1634435884b143d001e1908115000610342b98b3101f2001c47288dd10c623cc0a785ab135602742508a5716290c8608a840d06420e9a08ac40d000615cc1d683ab0fbe05042c88115103d1b1e07c80068d5b1df43b9807e8c270bf4b18455b896a5ac211ec7e7103208f4194855b0ad2199c98b45c784de0bb4ac445c58d8e15422d1c3752d79000e001840c8a970bd458244498b265bca208cab71c4d00161b780052cae1d2c1cf440f814a02ac01343a98c0217fc6b6401d8b3e162c3f281450c26563caa2963d0d961cf43a1875d0d5a15a425d801d001e039405a839e874f14742938b24864314742898b3115be2c5a18dc67d1ad50c6656f8a448007000c08ac51d144d000e190840d000616442b885a711ee232c1d383a912d6408c50b4003881e000c5164083928205aa001c321081a26c40018a4b144e0e342c883a7075a15b4ac78725098a237447985a512e2125c4b54003864210340018ad906ee16443ef8b2b075a0eac2b689c1103e23f418c969080070c8420685911362103c20880ef0892000c3c6898d123e1ee2003c3a7075a15b42634005809a515ca918d6c800703bc2c883a70756000c002856f0b46266c479400381de164400180058f1a2bf2001c56f092e123c2c885c7000e001400185c50b4e38ec18d88f505f60bbc429876d126e20ec4278083022a04e2224c41101de0c8420685910f1a2b32208c9b1081a0e7c049887108222b444bf84a1108a2b02208c9b1081a0c84208878506ee0e7c2c587e50b221f7c0a283a7075a0eac2a585a7103e23cc47e88dd106211246b68725098a236a224c3a70752115c2248ed929163b3a208c321081a26c42c887df074e0eb41d483ab08221f0440f831b1db23b3c71584e9024e3942438c9b1064221c4206454b8ada152a438c5911d3e10443e089768a9726342a587850f7329c41a58377072a22ac47185ab093a2b8a3c6c3a7075a15b459988708e9711546b64321881a273c522840f139e0c84525874b1362162c3c6870714a11e3650889b114a20bec3c68a3d02b625aa3c6d3e72b1e1d5c39289428e97103c516443d8b161d2a190ca2d14a225ac190878d148a284421e84a1144e26f44b2478d948a0c8417d85710fda056c3c688a5114e22ac95c882b11c6389c2d58671091a29e49f386d30eae1c2431f87b88f1b0d3c2ce991507260dc440b878d2da62ac2190c01f064226524e7c40f14a2273c5168adf1421273e1c689c9803e05aa190c03515320c8458d49c395fa2c5c566859d10d526f6a4185aa8a97007c2088b1b0aea2c0a208c56d0ade2bf2190c57708210c6e1d683ab0b4e0c84478831b0632152a4d2c571160e22ba4bbc3a7075a0eac7768ee9103d103e2078a2686471c949734321875a0eac56583210646207a0bec75f02f925c650f8a11128225ac2508a3c91b74bfc53848c78b3e21aa3a5c59f0e95103e00f840f14692286392958e8f830dbc2c587c1073e0134b1083cb0c1235b2280c34901f60bd474444d98f9a1ffa207c40f099e007c1d388a109b214b476c44d9881e22842b68593099e007c1d4852d1de614046f985a7074e0eb41d488f111e6239c46e84d9024a131a280c06d319e1402450c56d0b261f7c1d683ab103d212e00f8a35092a10f6bc18a3c881f007c1d383ad0752103c4ef858f0ada271447888f311ce237426c84c7098a044c07780fb0e4a270c4de8e5302d9103e2078a4b14a215dc00f83ad075228d42c78411138a280c47888f311ce237426c8965021e044c5228d211411103e2068a510ada163c1d383ad0752) (q (ReplayFast.packedGroup 6 0x1aec14e46238aa204545bf858b0c46058c67095650ce21aec14e8ce08d771284671429db1c6338c638950719d1082e2c5814506c61f94ab2958f0c0e1a4c10587f900460a743a8462386c6167c3ad4553af3e414a2a8c55302d6154408a8597094e160c29885ba8aa72dfc08a816b0aa232b4a9b85530eed15466718165195a05ac08a85510c4633945bf96531152211c65d8005168225c2311c1450b2e04542c187e5083a15a448f84a32a6e563caa296470e4a1cf43e480050ce212ec997800f002e024c042815d1b5235743118d0c8aa3338c08a816b0aa24c746568b7f0f1a1aec61d834d1b8e0ddc36246bb8daa2dfc08a816b195a15443c6875506ee1aea3aad31d1892374cb75885b2d1d1b565bf811502d632b42a8878d263a1d546e383770da91d56a9b881506ee5af46168c370eaa310a40acc491af215f4c22478d99921e3467282fb072e22a442388cb105a32ec24c86430a525e3c0408971086610523c6c36f152a54dc3bbc96b190e335465d875586920bd407d838f2bf62b822a8c55119c51b56a9b8d6718762b242bc8dbc8d8b1e341ca45519992154465688ab16fe1aeeb5e8c0c8aa32dfc24c8cad022a05ac2c1836f262e19c42a886bb19ca31c435f89272ca51aee2c1836f262e19c424c953706ee31c464386bf124e43ca2a8c11502d632b42a88ce919ca0dbc4f98583262e19c464d82f1072e22a4416978f1975154600e8ce884e32074485414384320e7a02cc14304e20162119c41d270608ca2a6c6d50aa255d42a696290eee1dc435d82d526d1154e36996d327ce58f42a883290ee2154c16a98088d77154c40a464b869614749b840258a4e0092311c0fb05ea5502054c0a9004d178635d838906de05143f2970f0c96563caa2873d0e86208c2f086230eaa588c14098c3073d192e1b7958f2fd6179c39e864a8d77609c365981f0c9717843bb8814818b031435d86c50c951dbea2188b70edd1b1e29086c691b31dc42f04885869612842b7809f0cfe2794b38854308762364418888513bd27961a588f311fa21f441889df93920c7c97f49cf8e6603ecaa549c9813e19fc101471d8e3a03a425d49bd8d4a1a4c03f49b39b9661424d8c73301f64f2a4cfc4a72f0d25de2e79488909b1b0c360884d2889208641088ea842715c42d493112a8508261048213068d246648c809f013a307a48ccd15013630ea44dc2f32229151e36b84a710d1135612c86d7094e26c43874115822a339a1d3c65d0fa5045604384d5022a151c44d931d18b225ac97f88a52572246467189770946165cad186d7074e20e248cc96b123124b62bb8e2691372dfc26a854718b225346644547810e135408a8547144a267c4a2473b8e7624b444d49ab8fd24d324cfc96b069e267c1ca454789aa045498e838d0a8e059498e8b7f199225ac1a783951152211c1b5857b125219c46c6809312fe32ea2a3ccc90a8e25ae1bb8ce88a8f0d3c1ca88a52572557c671411589aa021c2a389ab12d631c49a480091146221c62c81e9083a165c1ba84a90b0226f40158c0d13860514049962b0ad2309435b8671046a414c05e93410e9e173c08a94a092d726ac26a88ab19c6316448cc96b3209213648c884c8e971d2c9a049ab98e2021c2a384d5071a05949a4899f914a4ae4251971712ef19c4713896b8aee3352004c3452691000e00180089213000c484472980061ca2412c00310492136001884c91d7000c47545c98006172244dc00311352076001881c9043000c4104547810e13542a3896b199215ec455988b125125ae1c6810319922dfc2538c0d12d60dac4ed496b99aa286465d454789aa151c04348ab86ea31c23c6c8a510b65dcc6de454796fe338c2cb834f0a8e22ac45292b92abe33222a3ccc9069e15ec33d950312521adc1b8881889ab25ac4bb89b3010e1354130899f0a8d1306388867109821e324cfc4a90b2e26aa26ac547010e26cc60689c90952165c20e899f137a270c26a962a9367021c2a38c0d139e26ca4eac3032fd20cac9eb49cf96fe069c4288ce319aa32ecb4180f915c231641738d289367021c2a389b31819272667294e719a926ce5bf89bd1386024cb1f885f108e26ca4e1d5472a464cba4dec597001600344fd44d5af36635c26a49b399c625c465d49b19a52070c4584547981a33242a38b7e800f0d7c003454799aa151c65d49af81ee03e46b749ab8dae568c387891510712596aa38965265d267e254858104ce1a84aa3871120a602b432b93409337099cbc44999805611f24cac1e91671263639f87470ba5151e04e84930a3e151a4bfc081167525de4b5816492e30204bc9496b810e058c6564965801a548a49bc5b91f9523b62dc924091b7096c56948aba69262a46a244b38d0a027c4a8895311aa238c55e843a85870de416140df80061c4c39a872d113623ac47688210eda12cc06f4875815e5bea1d5c259075521ae988990890c30be46c54791aab21e42427c355325d184e13194ea8b1b099c4374087810e05aa15dc2752a1509de0578de2810f021c5bf82bb0509021e15d808702ce57cc5bf8ce719c633a413b826319c612842b8884f18b216341ac867d26d61adc95e427789420e0c3f3857106c260c4672990911e623dc95c882d0d1222bc62c8c87030a0c2430992e1068e088413b86712a1a170a309d6b3089e) (ReplayFast.packedGroup 6 0xd7c131830f074a0cd42d0816710e22b12576c5a100c62bb45ed8aef9b4612ac29a927895db40340318adf1b46629c5724aeb8152055cab34ae597062dc44f38b888f0f1e1cc154a8fa67a59b411046358752197a21fd61903da06d40d1881d2ef202a4c1084be814f60cc05381670f0a02bc51a800110ae16f2053c35f04b207b4c1988f9070210fc59b80a70c6a06d4c108ae500fd018e2d0900d04c6018c54746e78cb201fa332c6650c521bec3734ae9a1ae44cc0928fc295cf149c28e8dc095cb07c4b5d4ae386fe26aa56ec5a1151f14d4547491b896a246a516ca2d20dd2a3ec3391d2940f13fc27c93ed140d29462cd847b156509f60d6827d151d0f1612c8b37035a0f1241dc25903da0d7c52840a7966e068c053427d84fa06bc41d4adb8e66337256cc7e716392b5e2ff97d095ab5be4b594ad38b9e4bda568c185089e4b82567d40528ae200a545c4b515152b0e0548157022e3652545c78715c929466f18a8b044128763f4869512b527aec8d8f99322e482a362c6c5222d01c6038806703c5018e03190109157172c82e45638ac6287242bc14726691fe6a6482228bb351fc2b4449b830a5acc9704441947e513a031d00d00c62b0c2c586cb2b1e1cf45289545304e58ccb87977d15be0d7c2d084ab08821f343e48d29074a0cd4349858b0fca0514088849b30965cd4c5189b28937166cac883db0bb2157cbae88570a05110680680630b161b2c52883c9861e614a031d00d0882099c031830b0b1a0cd4438406388824034133800715be0d7c2678acf2ece0e9419a837130d61ba44f583c92e6a02140358ad100c622ac6374063893a370c0318ae7128d0f26c35865d13d6078c1e4931b09362b42031c49d0f3a337c64887f900c6334a568cc8119720b346614acf861e4032566c51d0a4a32e2565d0ab2342049c8834ac5883a166c3c2858906be0c3c1d2833506720444541810888832b0c806844110de0cd456280af25c12b262b8856d19b92b1e29f8c6e94b304ac8994441a01a0d7cbf78ac50f0a1624057900d028a0d7c2cd841d0eaa2b1c0158a590ad2110425a8a072b3e012c34a826328aa0f6cc95848a958f612c006810893d3403412c85a113d10896112860b043d2b162d08ac313d312ac4f44ac384c64032560d3832f992a264d58694943b1584c1783468123009c054809092d331ec63c8c6518ea25a463649d1943a636a455cc79059a319242bd38d03c51a066e1853f154e2a244e889e711e6322c7048cf48a7f337c4f38cd885270a4c29f461984de03dc75640638a3a03ec39b83b900c6132c34088df129e14fa031c51d01f60ee404084cb11c2239446588571156105409c861900c663443234abf88160ffc7ce47b9861a1ee255ec75526492aee24a89e6957334c44e04ab78b3a55d255ac70f0e1a194425f4ab3950616f2558c59b27ce1b4c2738a98955f174c1ed8a98955b0994bc34aaba7da02ea554c37706e63292553cccd18da27b46694aa58d2a5a8a551c4a115652a8617c8d48953b196cc1f490b86da153c25a87ff12164c5a54cc41d094a1202548d1cd20de03447c54a8b808e4f12522d3b114892a2666f8c91059a33f2522ca4517d52a1e23b948a9507051c9bc4a818ea21c6427c4a7f883a1204a5586de94f3147466c49ef8e32140a053c9ef014e009a53bd60716ca03dc5db4a75a93a548c11346a98fce07b43544a7194b21e12535cbf717d60b345dc4a65824e482a531c83516e9298611282230096118252fc5a10956368c93c4a598b1202bc20e8a2694af237436346a794b21a9c52b8d828f1b1e3466d4a598d4e296252ec119022e009a52cc2fb05ea355252bc2f91aa529462c5877d0d95292e5be953116e529269d89296948b2fdc39b8bb88cdf19bc03f4a3d8d6e54524b4c591109d1a9e17989688d2b1a9c34a807e93df27bc0134a3b8ae215b45f64a3583da095c10f4a2dad3a4732514c74525cd289e22d963508bd28968e98a1fae8a42c2505ca0b0b55286639684c8942f435c899812724010a6e000829a942356744138ebf243d28261bb837d1a4d1c1638284aa940f153c25b8e869407149428e8dae9403482c88b812d1f310b3607d82cc936b16acad480da893726d424d486d90da458a4fdc28b22ed27e62eb85cb0ea527d67e1980120f127be230916093d7099408849e99b4647324f2c1ed04ae04424efc03f073d0f861f081ab0c7926ce084802701460e7a4b5c4b50e4504461b581108153028c054492786d605140f683851356563caa2890b8d4a1d4245bc27b142922ae1dc9022903b07b412d821e902b15b42b78cc68ff333f4bbe8cf68f1b1cdc3968c8c8c9b12fc6da864c8eef1ccca6d876105da53923adc5a1053a059a36ac9f109424d74c8442c5858a26ac231824c853b04542a8829d06c61b5413081632fde1dda36ac115053a15440b186d50f1a1d6a36ac1150aa20a74134858b2b1e3a0c0b1839f1da21b543adc52f04d21d6a3c6c58b2aca5c3cb1382690da91dde297875b99c2339429391d28eab005c00581088dab0d8cbf4830f0cba06c429687d88d8b049485f46bb824e44d214ec551053a1aec0b18b7f13660a1214ec55104ba0a72071c14503da27340718a148d77154414e81150c470d8cbf745e18b16178214ec55102c604545bf862307060a142c595650ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eea4f4c417061227a259acb5901422dba45ccb3531c2125c45c4b358ade169c2d4849717b5297e2b78a5f1172164424a8cf6963b313c1098ca2960b0bbc6504b0186ee33ea48ec91d18992bd62c5954510462c3a071c0e3073d2bbe000827c954f03bca934a5f8ade59c455d85a694372c1caa198f4936b14742938d749087536c66d482585fa2c92395d4cf115d1c1e9898b1c8d93599405097aa840b0d6434287dd2cca028442c885f2e822264440820488e3620c42142738a4a11c44bf420b8b161c1a0cec20b18da2054105900d033a404413986c915be334a364cae716f61b24669843d19a11b260538c55199a17ce2508b350d1109ce0ce820b100a09cc28e8aa717c109ce1be88052a2a2a9c577419d84164034bc18cd3041609cc0ce8a5f2022082c3648cd0833b297c105819d04e71474663419d96f61e7437480a7099e16442d388f325720df4a8a86c30d8261243f68c551436331c0ce8cb7134e1cac167849d010217cc48485c9136a29344988097013202fc3b680df81be09cc4124a5f84162b9c80685a10a6a09a48e94a038b22333c1d68cc6875f0b9c3dd420b875e125424b8b83075e125c806820b0f4f5e0c5c4420b8f4e0ebc24b820b170e0d643429897059d1e9e1d78497014e2dba324c2cd191512cec7e8c16875f082c1d784b30c921e9c04f89471a9619fc57a8d38928f15bc58247a78c9212cc053820b201a2eac3d38adf1405192625980a7189512ce1d7820b201a12cc4a3864915be2d0456f80a718c51926806820b075e251c3249569160e16ac47b8847167919260538c6131ea297a138c2710c91297e2d588f32572317462f867b272a29563968c56928f12cc0538a55128e2b7c5fa8bfb173a6384c8c4947814e251c5018bf716766422501d54312a6238c5ed85aa928f029c5cd8b99321223cc95c93950e5a2e52259c0a70ade16444f385a911e64ae459743af814e082c2b7900d075e2c044a38adf1406354452f84b31a01280e806820b014e0ebc580887711e64ae4625954318f1251e1d780a7041640344a3978314062cd452f4b01af061e9a4a3c3af014e082c2b785910b5223cc95c89470a4e082c05383af0b22312c4818c78928f3534aa18cfe8f4f2c045d543af814e082c80687a715be251cc4b8b3f075e2d06ab48cfc967f082c4a39897014e21dc47b8847167a62324a3c5ab11ee211c47992b9201a1e9c56f80a7041615bc59f8b3706fa61244a387570d6e2cf463082690e152cfe10580a70b562cee47992b930b91e9ec33900d2f06029c105856f0b5623cc47b88f52572211c465885316762cdcc248b3d0f4e272a59ed569013e25fc66147a78eae317c6308c532ad63134082810f18ae0204c5c83b90f4e105259dc0a7041663845b78903170d272e62f89cb189d2ce604f988e966f33f4aa18c62965f33d4aa18c5c9577149c6794a5f9aa2550c6804a038a4e353a4d8ccfd1922604c67b47bd859a3362247c35b091d1c168e487bd20d9123e1aa8c0087c319ec33f8c608417123c806820b014e4044b87954505d21a5c52886cf07c11b26806970f014e551434b8a5106fa545435b83e185d21df432889b907c2290a247d8670d92123c24b8b788d934044aa285a10a6a49e438291d2841726c42b7820b14f2280c55d85250a3a34d2105cda3041626c42d085ab11e6216c05384ab14be3c3c364856f016e2cdc8218b2f13ce299a597cc21165d1b262cd87e50b165514ac788230e7a1d74364948b291d2cde05b8acf2085082ec33820a966714fc6a14b31892a125c5c14b2f96ce59945cb4b0b8cfe027c5854b2d98ba59946084acf959e027404f8c18959f57ac5ae4a6794ce2db40508b9c93634034383858b202126060268ace81231184048487185f626c230cc2f513011786a09887085430d4c30c429b85420a6a2a6c54d0bc1151e12f8546938b141c4e243c18a420f024f1c37f13c50b4e28682d285a30b449934b2b814e1d6a483c1ed120d29b61c28a6c964b0964b1849918b362642591c60d308d24262f98908963f144ca1045c3843a170a53dc2f314f51b2617486c8963b15cc2d24025999e30240128cd29637330cc328cb8962f0dd463b4b1586ea0ddc63d4b1386ea31d22aec34b0ab92c3e1b481770ffd2c2617592da96032e2c5d28b0117592c1e28e85271ba12c1610995430d0a150ca66401b85de006a581c0a1171d2c062c8821295fb0dd497f4afb8e261cea57cc67f0de9252e1a5894a939716444e54af58a4a25fc2b78843108e234447b955695e3348c33d8d2495df2f8c5f486bf17492b164ef94ac94a306540258047073d277e01e89de93d3166ca784871a7a61bba21fc1dd22ba078a053c5a1201a21c412c835f07020e9421f838104b207b41af80a6887f21c44f4900d0b4209641af8381074a1b5c458843f02cd27a64f4887084fb07b413e4a4b94a260a251dcb8516e655ac5c3487190e240342d0916490e316840b3806310e240344148a3b158a638457785a711e64ae45254aef80c6625a576cb852b722dd2525ca4b170d06460c296750322077403587ad0146126a227d2072511064601f844f03212b16806978310e1082e2d08aee828758cc1ce95450416050a535d54502cd292635f83c290e32bb4b19806310e240342d0916517b6168429a8a6b0d6a2922438caed201a) (ReplayFast.packedGroup 6 0xc1457198290bc6068454e468184fa27f424b819d053a15bc2c885130b4e23c495b94e10d02327c4f38c668d03067414e89fd04fa218424b856f0b22144c2d388f325720d840a2837f060a1a0463a8c7912d219ec13a87ef2dbe5b7439283d7132e04144fb807502391a061828591033a0a7428985a711e2239c95b8361028a0df44f69849101a1d5c35b868104ea04144fb8cd92dba043c03a8801023a4f541e8984b132e5c543cb973f13c608340b048618ade164428985a711e24adca7088f325721c2c43089bb193e328c4f48ca093770964398486191e64ae447892b718ea31e44f48c768e1727b4b978cf284fb27f40ce829d0ade164428985a711e24adca70826704fa001c651870b07561fd663e82d319311c2e2c885a711e64ae447892b718ce0df4c24880d0eae1adc385427d892e0a742b785910a26169c47892b729c2218413e8ca3194210a464c427d83da0e0413388f1256e0d840a28ae30fea23ec35b88b1035e12fc6f18efd014609f23fac82503da0e0413388f325720d840a2856f19f232341aa87f50ce2378c77e80a3078a0d1c06489ba90c315bc14e85130b22169c47892b7128e099c45d85130b22169c47892b710c127f60ce829d0ade164428985a711e64ae450d985d092a0a7428989fd1705286e2b78591033a0a7428985a711e64ae4c2e819d053a15bc2c885130b4e23c495b94e116ea067414e851313fa16442b78b8717062b94427882516e527f614e856f0b22169c47892b729c22dd42b785910b4e001c47992b911e24adc5c28a3b2e5e20945b849e9aabe0c4ca8849899fba23c24b9c7652285251ea708c672e5e3282430c86119f25cbc63c48618a26251c3af972f10c231924a3ccdb05a63232469c1132c3a1d7c65248bf8cba1f62445d4e11941188eb978c4a88f7145c3af984887530d2c1a48d02833b16840ce816a804b0094654419d833a0ea456f88be833b0ea4053888b033a03142c88ccd18aa2dec4c5862319a10ea61d480a7111603146668cd3199e31545bd8527094216ac479885b257256cc3448c09041633421d4c0a7111606741c080c50b2240440a28ccd199e31545bd85271316128466885ab0fca162c47892b704ba536c64b83030342105c3c3846923860ea427584e508f6234a48ecc5508b2331a445c88b033a2adc45fc0c519a5222e8088361033a5fbc50d8815018a22166678a7d192d201e60494ef190516a64b985aa864f097cb73431f8cfe0c7a15ac2b5064d1576179835104de03ecbf3441b96b653bc5c64417860622fa18fc34b25c60c7c36443af861226b20fac1f500fd03162d080c502d5063e62e868519e903161d78497033a03141c4859d014e168456f9575082e063c1f0841b013e251c58397271339106e2d080a7018a0ebc0c7819d0b3a55d420b8adf092e15bc62f990911e64ae462f83e118c229543f7441795be125c55d8c5d0b56027c479894710b633d41058b2c875f03140ce85a102d616740538adf2aea2e145c18495321223cc42d92b93122082cc2e418f8416059a08bcadf02d503161d78b31022e0ebc053819d018a318c5c48cf7013e251c4428cfd0c4632d2062c0a70ade06742c885a911ee211c12480c5031e027c4bf98c9194d063e2c885a911fa20c462888072a661d5c9558a6d189d03160ce80a7049215bc2c885a911ee20b442388f32572234443e885b0f3a08ac0c78417013e19fc10080db12fe10ec06b86f50df217c403e841b0189105e0ce80a70ade16442d488f310b64ae40c783810b42097418784830d620f84630884f189a315c2558c53314a27f20c7cb2f031e2cb2124c56f0b2216a447e883111e64ae442d989116de61740c7824916ed063e1b797ee822f0ebc52f83af014e15bc2d088f311ee2344423882d031e125c806811718c6105c67b4117831e125c47b882d108e23cc46883af0ade168408b8417033a029c0c7901106c2125c2b789891395045e0ce80a7075e23cc80883810b224ae447892b70ade2cbc55d8cf32b72045c64f418f91e64ae442d88f1256e029c2b7819d31c262445ed8b890aba61745768381022f097418181a1117e1e1c08b83a90b7a277c0ed818f031629421d4c1a12d6a27a41d444698b360c0c12e888b08d211d42b484f111a5222e0d08f79123a500a20bc09f0cfe10ec06b86f5082e02f435b888a93d3068412797dd28b2046421f491d8342166c12797dd08ce4d8a1d4cd6d03ea05dc03f83a92b0d02e605e86b70171240e57882130cfe375a45cc9c116f90ebe1d79011033a16840b5838106c2193a1d7c56f117216841d7816a900f2474628455d96ee63845b78b89170a0ddc2ae43af91ea20ac47992b92022029c0ce826106c2201c246849717b62e14c2e86d70e1e563cbb3863f0e4a0eba403d01106c2067413088f510a623cc95c88d111e24adc0a280a70ade201c2c595652b1e5d9c33886971206286c59f89e918c52cfeac7858b2aca1a5c33883612ece0514053856f139627a604f89e90875272ec7a89ca943740440ce82610e61240e5ed8b890e622bb2403c0a70ade2cdcc2e8a1b0b22201c58e89cb2b72240c67c48078b2209841c08b3f05fa09d445f81a114da040408b81190eae009c40381f32fe92cfe2c8856f167e240c67c8c8f05f20c0c45f810f3172330a59fcc5f18c222bc6264b3d870a)) (q (ReplayFast.packedGroup 6 0xaee18082ba8c4703dc83f45e58226324a2d2c1130ed603ca2b7c7452c820c0434b868b07ae0e9a29fc32d0749125e39b88888853163c50240138742004a1a1c2ff2e950b0e0ce81148357044c161419385fa43ba009c1930b4205ac00985a1068606aa128c19d0eb506ae0d584970ade06742d081150b1e144c2d288f3257209443588b2f07c212ac94141ab802606ac1d5c5a1068710f40b341ab8026148c0d5819d0ade2cac28984970b1e169447988dd06be0eac1318343035a33721d5c0132f062cac2898497075619ecb99899c87572cac24b8cf3085233620d5d01100260674bc18b2b0356098c3988343823e328c089910a835715bc5958513092e163c2d288f7105a23cc95c81ab302619ec646978f190106ae645956b19e5064e80680130686064c0ce85a10356144c1d590112e1e14bc20d811f226a10ae0898b748837563c3a49545028a0d7482588bb0cd22bd437e86f08687064c1a1900d002606745bf843d075715bc2c785131676169a1a1c1930ade06745bf80b70b1e144c2d388f111e6216c46e841b2cca041c53b8b651c8a3fdc72084af0856131a0f7c9af185a03ec6214193832607bc5bb8013033a15bc5bf834316e20c2459243438a26163c2d388f51056214c478889506ca2dd41bc8523170a2e4c53d8bd701de1c94136818505590946bc1801283df2ddc009819d202210f45bf856f0a26163c2d388f32572148c51d419396ee09441b2801305fa06ac4cd834300ea1c9421e856f0a26163c2d388f325722e0ca828b8680eb0e1c3f3836504ea05141a381ef2dbe0bf4b9581930f5a041403a934a8687004c12881ab07565d5c1a143ab86ca0bf42b785130b1e169c479827531362d62128c19d20222dfc1288b7684e72ec417c8bce84a3004cb6c80130ade144c2c785a711e64ae421e8a3a849318c43c841f383e62cf2100cb1521e506b613a82ff030a0a94834909483231c940c841ab833a2dfa071c185146902e604f867f0df20804bbb80da802740340ce801320220a7405c8b89035a06ac2b785130b1e125c2d288f311ba0d84071970f2b1e324439297ef11122cca0d5c1ad0ade0674808829d0a26163c5c484970b4a23cc95c80b9166e5c3c80881ad033a0a7405c8b89092e15bc289858f0b4a23cc95c8b372b1e0ba432885cb14a20c3c1349587137206ac52141ad835a09240ce9011053a2e2405c8251061209cc3ca811f19f632940898765113509ce18487e50ade144c2c784970b4a23cc46e887d06c2051413a89e318c633dc66f809f0cfe08040bd96b320d20a92128c5130b1e125c0ce85a10d62240c3404249833a404414e8b89017206b42b78513092e163c2d288f51056214c47988d110fa324467d824919ee318c652809f0cfe29ec5c98439040209ccb07424986fe15bc28984970b1e1694479887d19ee318c04f83510cfe27244ce95492b56079c35b8c7b017a097412841ada022067414e851306c2168427a811f0a5e44d40898ca481c715bc289858f092e169447992b9166d02e60ce9011053a144c2c7856f0b4e23cc47b92b9105a02e45c480e3035a0c2cb8784970ade33dc67e82630cf61fbc37c87250c7e06420d6c5130ade163c2d3849711e64ae418789b12b1e34a43928c7b0a7e09f464840e3853a1684003811f22ca001c1878c91194a044c175911681730674808829d19f6188c3ca811f194a044c4b94013a02209240718497035a15bc0ce829d06c21794009970f2b1e1c9405c97ef18ca09f463740b993da14fc13e8c8a8027067414e887711e24adca7088f310fa125c2b780131396327c3d18ca08027067414e856f10ee23c495b88f310fa1c2c1d588f7105a144c2c8837f017223ec35b841703420ecc12e824d049e07cc3cc8013073d02e624b8cf318be027c33f95ab01721bd21d5c3ab18ee31d43d1cb0b2a211796124819d053a038c43b88f1256e538424b81ad0b1615bc3d1970f2aca563c392884f2f0a1792427c25904320e7c0778b1f158d1e8e14e887711e24adca7087e506c20514311894719420e040f6825911f6285435b80c713ca4c8c4588db30b7a06943d1827f137a35b46da87508f2f09ec3f084168c47098c3984249833a0a74071887711e24adca708497035a144c1b085a12b1e1c94124970f09ea179663e8495993209f607d8b1e84930a7495b836104920984c28424989ea251a071c19d0ade0a7428981ad01c616442d3827d11e24adca708b8316ea12545728249170a23ec35b825d082e06846d983b3049e4f543cc839e84fb0a7447892b729c20d8427a8b7481c7067414e85910ade169c47892b729c220a43f28361028a15bc5c18b75092a0dfc57281ed04b220941e28a15019209ec05480e284271daca6941ad84fa27f424b819d053a15bc2c885130b4e23c495b94e111e64ae41b081450b422c741bf86230d622cbc4f383e10d020c143cb821304ea509c2f295272f720a9c14d81f30f5a06b416e818d07ad084e24b856f0b4e23cc43e821318c2323c04f83512b56272405e825d03ce3de2109c213109e31323cbcc4b042631e2340c52f2521188e0ce829d13fa09f42b785910a26169c47892b729c2125c58e836109e90eae3118c5e84fb27f40ce829d0ade164428985a711e24adca70827d10c21a041d58797193e328c4278c7c8f2f09640f68361028a) (q (ReplayFast.packedGroup 6 0xc240a288f7105a23cc43e88f111ce1f941ae8c4b118e31ecadc8c6706fe09d4107831301be0a74abc810f020a39340d4945b27c635b206fc313028a0d741bf82750aca1f944f18c7529be161c06f8da50e92166cbd18a8320b6103cc3b958481bf312c3f286710d2228c437a8177011a1adc06f420f8fca051463d95b918ce278c5b884a10b5623c495b85872a2a5924a8886b70eae0a74082841d0b3627dc2b4824309de5fda106c20f041a1172140c721050123ae04e809b1a0523a629385f28d8b1b14098812b2125016e0ee805b30ad23067b98f99024e3d8a45bc4af09b7044c3b284da90c3044c3b292c711e11d9e3b28bc48a23144443047358b220eb206fc3db22d90266179976a812f024c04c809722c2009c02880de82730df428985712a2a1b04c2487670e4a1cd4a9380ef027122b633e8aa28ed71d7c3b58bc08acb1594bda489b894238fcad94897954a01fa442c56d1a8121dec35802490c31d7cb24484f86d25bb2419c03d27b920960778784902b1a84b8e48078b0e3d12292c5251441200e4bb84ba90030edc8b447a38fee1e8a0cfc32b033d1fde3fb8abf07a91fde1fc8405080e3e823d6cfbb31020fcc7d647a3b1ee3ee23cbc07702391e4609290d4850f181c143478b8f161e4409a81371ec11e4686c81311f8d1e2e90290bb02663e5a113d87f044d16962c985a48d930d5c3644155aa4a11740aa88168a7b225c4054291862a20ca0ffc8d12ae20e7a0a6c37306960e3c0a688a483f715a425a85e2829b050407b826f111a216c0a8814d05220a5429e81fd03f607fa35cc50d3249176e17785da889b0d2c226467586de162caa78a508cc743d4a5b45db86ee22b22adc65b0312079220cc6d90bb61b7c36d855a83d7106435c867503d6198a3b4c5930ebe54ec98794e88e8b12bc50c4539893214e2226c44d2a9118e63148634889b57dc4a543c9922a121a16ad56f0d0e1cf416a86510d161a5ca9b830f04d2561c226863910d216e41e4470b8cae1a6c38846f18ba62ad2366d87f26b21c42352c6cd0fed1a0628597048c771c041e946238d0e55bc30383630b061f941c0825903da3abc01189bd0bc606944584539aa0e14dca7a443d88ca13ca113d33d044d106e1b686a50c02200a1ead22f24e210047dd43c58dc618ec1d4c46f049d0b0e0f68385116d0946c578b27148d084e8f59027085e48020bec52b0ef22564010c7790041038e1b280e2810f0bac31194ee804b021c0be8025002606742d090112e1e2b9c297811f053a050c89a40878b4205ac0be835d003e16840ce8087004a004c1098cd10706163c291864f16f631544c58ccc8427163c0a18c9719a2333c663876505e603cc474878a82fb007c2d0817d042610f40b54213a01a06740be829d0a26009400f8013023e050c6418213226a325c17591170f8e60da0bec025033a047c0098cc90286041c0be9092830717ec0c141438226325a012c14304a24044009819d05865c3c6648ca9102a333c2c780248287094417e9011003e0ea4b6c82c30836050c4d142c3803e0944808836707525b6400982c3199e33446668dc3320223cc46e92b90d1231540d68cc684a3094480643a9ae36007a128c251202210f400f4251833a004c00f81152db2084e3788c8282fb05f461580fb187105f607b80f91ac900c6bc1801e804b149c17d896c803f004c669801f00620674012855082b7144c2c8837b0ed605f429c9648806300c400f82130a26004c654837702b6333440a8e3b2a2a1d5c35f8a6d18d9056e0098ccd1906144c17a815b16f5084e00f819d0aa1007e009819d003e3324012c0130a261644012853902fa325a012c4291312325a00fc01f006200940098ccd102a0d8c2c88013085223c495b89f118da331c10997ef199d084e47888e7256e1d7c079810f082d00963b48031002609446669899181210a447888f3256e216c4f8880718da209448e401f9b86004c01880250426333466883a9003e32a21d4c013085223c495b89f118da334447992b90d1231540f6836b29c2325c1c281450b2206744128b7b190612841aa931f0ce23bf41e28797068d084e0ce829d004b621c0188013042630242148ccd19a223c447992b710b64ae4a7089f1100e23bc64b8c6d18aa20941b282bb0049084e2c88013033a30ec3408dc480632054018417da9c2044c10940318e164044018836f002605f41d4970f04a2144c2148e3b11e623f43ab875f0ed623744188d911b8229b40d68d3d15fa345a1d4c17d06ee1644009977d075228bc3b4417d86de004c0ce817d2e1e0a7421488f1256e32a44428ccf05fa5cbcbb38c6c82fb004c0ce836f0b160a742898429190623d46af882b0ffe325c392874502fa333a018c01319a60f54009819d1992144c0188cd08ed3067414e43d587aa1c2e0098cd287ab40443858013033a1e4414e8513085223c447992b7257253843d141398a2612bc21488f311ba131c47a885311e2239cc2487570ed22ef4475810f118220041ea81388f4706746548cd1192e34bc0038c6d18aa6124c7887570e4a04144fb98df1ca51e468088013033a0a7421488f1256e334466795110626280a385c013033a0a74385842911e24adca708c970e8b32a41b0837f0c9d1c2e0098c830026067414e86f199a22694667440d8a4e1032340cab91b79) (ReplayFast.packedGroup 6 0x3fe21488f3257223c495b971f1472317409c98f081e7009480680c3007201d4403830b0b4203fc0d6818d01e6099c2c683350de6059a079c571085223cc95c84cf023e144c2d080f3189e3294c7898490e4a1d5c06240f38ae210a447888e711e61f742c7837902b6044c66f8c6301e639a488b81e906b20ad20d6cca302b633f20c6c18d0a262b242148301149223cc66f88dd257259543448c1718c61e1405780ef2b1a1c94131849a81ff5e0c2d08167004a01d4403838326c2133c0a28589041606b43c280ff0976090e3f3859f091106b60128807159210a447992b9099e047c28985a1035a090a14dccd90d12315a121cc9f0d12313a105c4cf023e144c2d08ca3035b044c442418d993e056c67b4105a2160e8c88b4075804a144c1ae807512822b2421488f111e64adc46e92b9020a06341bf827505fa06b4a85820b1826290466d8cfb027263c4c358c5e8417163cb9784b319be0eb43a2835901de1e1463141ad99fa11ec67c4105af0601d62d085130b1e01d4082857108520a6c47888f3256e4ae4b97820b22ca318a082c075004a144c0d6820f08521b54082829b11e223cc95b885b11ba5cbc66f84592ec60c8c63141ad80ea06340128513048615b4292829b2c6606b214dccf3149233ea0d6c14506fe09d4012835d0aca271447b882d108e23c495b972f19ee2e24250829a831b063466f815b19310636289858f138a12bc47892b711ce251c67d84db194901d6012851306ba163c0c687ed0ae210a447988dd2572082c296827505fa542c2978075035a302a03ac27507060d7426781450f0a02bc03a96df109661b438b8263112d14be13a87ed18ae317c5fe8745028a16240778721209514b62b8842911e2239c26785a10a5e0094289811f0a5a159c64c81132269159e289858f095e595460984db180514b62c785130ae210a447888e711e64ae4105852d11ea214c46e878501de159c66d8b931931159e2b885130e8a587489a452d98ae317c45b8c4e84171a241ac820a831b00941ae852d118e2b2466e842911e623740d68ac9085223cc46e885b19ba12bc67c82fd04ea0e0c012835d099e318422c8c15028a162482585650e4203bcaa586810e4a0edc153818d1096159c334969a8e43058449a85dd20b114b601285130b1e231c5648cf919ba328c21484af10c1031629687d48027109c00940398eb600e421380c48dab305c6089603149119b620e84a50b362a64b1583db0c3b05e4b17419da81e01fa04bccf5170e318444d8c14807340340618039033a025a2b9c65d0fb50f0e386870f0ca205e20cec5a102ce2b340ce85890ae6201c564835d07861adc2cd84a5083a58ac51381608ae716840b38adf171206740a2858919be1474252841d198a1274040826923863a747c297352b21025e0ce880715be0c2c56485250b42025c0b343a78b2229245c18c5d2b5e304204bc0a70f3a06742c494df074e025c53c988d115a625a04bc591014e067452498490786169c51c8b8318ba336430e86c111e623dc1ac92b9108e0b3c2cd841d0fe619c4341802b197e1c9438989090b922a0c24e80811262036c526876d012602f456a8096874f33dc66f8c630a3a0e9a292ccf5170e27b467e4039a01a030c01c826915b905de1ae8176820b33e429383008073404408280a70072149462e8c6116de26a463145259592619c121830106b20e9c679873519ed0e9e52485f317110c0667a8a4919f900e608280a726f600e462e8c6118be2dbc62784a10a4e0bcc2d588f51056315c629872d2ded00e60ce937b020a16240a2841d15b212b41808ac906b2619c1d38cf31706336464f94e90e5a0bcc4a7895329ae237c41588e30ec6131426487bb0a4a00e4af043a786b2619c0f4867d0d1217cc4a7895112a62e145be88df1102238c396820332121314049848d10010c06c3385a119f2328c17983090cd9082e67983ad19b1041610582430ada0412121ccd919b6337c36a8b7c820b619c3f2819d0b1205142d0859b083a15a4180837d14925924a8a8cf30eae1d8435b8c9f13c604144fb8535023213bc1218991011d0c060ce841d041633dc5c48cfb0942642447b8847105a0a6e0028cc512e2190c04989850df1086e180980a841f15cc2b68c0a84135dcc5ac40df85f633e2018c9410061030e63280df201a0094061820918f6201c63c835d041e31c40ad84f518cd083e2c8857106160d740538c6f189614744e088f32572269c392820f06fe09d43c0934b054e06e43e9420f8616319c1bd96490eae0e9a104c35d0706193a061c72118f61644012880718f2030c5ff8ab918dd030e2c8880718f231d4185835d028a2dc4107898b18962cac3c280af02b631bc07780ff18ce2c7c1bf82750e4a5b7415396df0002086c104829b07ae29840619402910b14b489a4721804a201c56f8c7518f231c42b8842911e64ae434485231895083e5b884a118e9037e80680df0b4231dc0188167128231e4107986b1895083e1ac978318f616441d68c6e82ef0c24134978881bf009480880df18ee05dc59587850a4e163c10780ef0b4e23cc46e8c790e8a31ba107c571110905de63c8b7118ea23a462540df98ee2dc463a8527094216ac479885b01be2ffcad996331895037e2d0916501be16444638c7a81bf31bc2b68c770a4e31d45b884a10b56)))) (q (q (ReplayFast.packedGroup 6 0x1d617c871a80732a642c4841d00562a0c1ed8569081e12d430e40258b9221e4a3b40138026030c01c8c79059a31ba009d011028a02fc1be80f1004a162403a8013053903162b885910819004e2b8801301062b3451e4075817e0df407885710a22133c009887700ea16840ad85130852592447988fd0eae4ae4418934901ea0d840a881ab189a31f4c7883050e4a03120d5c0130e4213d464c41518e2e0b3464640f598fe1c8465540f1802602fc012858906fa0514078829d159a40344a08ac92a2a1adc04140f1802602fc012900d06c225040ad84f5194502fe03e8075192200e467e82cd19bd020e20e859b005637543364039804a020c009c03919b2004c67a80750c91004e01c8cd90ada004c03e8cf718ea0df405f8c1101e229e41d340f199b215b403e8cf716564b9c288872519e628a426d40bf8026161c3f2803919b215b403e8cf7017e31d420e837d0b22051448f848918ba19d46458a7906a203ec4e0937111e623d465788dd10a603d4671859b0ad21d8c2568ae1139e0bac07840f580fa33dc2888d5f01e333cc16f8c9e8027004c01cc025017e12840788039165603d42c881ab018631bc625856d0a3a27043bb98c901f623cc47a8c69111a214c415820118ee05441668c7882a3312c1a8867505be563c0a88c66840303ec1a887330aba0be414a8c6702761ed4136837f060643f20d5c4a113e2257c4718acd0b5503d60788b2b0072009421380bf094201f463d8cdf1922318c2b6851d059a0d442d480fb0b5633f460b88f311fa19d44468831040232d407a8cfb05be563c65281518e4a2c2207ac4a10a3a16ac47a882b10a623dc41688f311ba223407d83510e66273c1e0855d05f2190438d829709621dbc3da40f1891202fc07880f5159227b40618c790e4231ba07ac0bf004a03c42c784a101ea05440618c6f1896357c442856d0eee63246338c770cea0b7c6344151894227c44af88e32c9503d625092e70e4a03d40618c6f0bce2c7c4128bfe81eb27b448f820e81e3163c250807d19be324428387210e0e33f460b88a104f902fe03e98e117062dc45c4952912be238c45c40a78bca154203ec07d2019025e12e873080fb4c7403e409583da09641af8de31d5e2a2203ec3ab00ea5e0c04b807d15be04542898b73191e322c2f98523189901f604b80c300ea0094bc18c8f16e632346458527094217cc2d58c4d11e623dc59588dd105a163c320807d012a1e1407787451909025629384a10b5623cc42d89ff0ae23004247897d2fb60544b1f86790ce61c9c07a80f1012a208203ec07d017e282a04bc0970a46025c053811503560b4c4d28cda8357029c4458114812f0e0c04b8adf022a163c289823b0ae20b4c5be842911e2225434483b51896167cb6c88170356313a344c42911e22254bc1838318ea167cb6c88170356327a11dc09715be0454289838304762e1c25085ab11e2225463c859f2db2205c65181ab8eae06aa11dd78319e9025ebc1809704761ef446784a1059a1a2466d48cf804a16240a288cf059a2faa467d56b129e237c12184ad10d7273c5be423b812e5e0c67a8b8719f21284c8488f311ba00942c48145048612b44e78cdc812f5e0c4678097047612843448c5f2d06304a344c86b2ad508ee4748b9916d208ec34448e9af9e2d6204bccf90a4e025a467d78319ea3044be78cf28ee3129436993e72c7a5e643b881788e0f1c1cbe442df80221954187837f0efe06a416f8987118f277c9c648c198363422340c46f0c7908ce3408232836306c4bdb89f90fa522dec6b944e8ecf1d9c5fc48ad84d25b9a44dc0690239225e12d92fc8bcf141c48044db899e336426d890119150efe19598ec85bf0b7c170832b0352179a0cad7b700b60efc0ca800b2651021e08980868027004c666488b99f23374442c58f138215b43999483111121866598e6319f1212e5048d3306f23612266c5770999089ea5882268e8b15dc3a248438af25d8a3fbc5050fed0b56a8082d4892f15dc24b4807ab06233a161c147058501d6141807480730a0c01c428181d60a02162c385058920064e68106847b167c53f4183847a204a011c7e9004500de01b81828fe327748b9477796e21fc45ff476d998617cc65f476398d633144f68cbe8937126c64c475b99f6222c672473599fa337467c877719451c8670589c48e2f336c4d28c848dab25ec9f346c5991e53a464644cd8e6e54c49d284cc8d031294bd0458da1d617849f9439998460e622c5ca6717d108160f4814104090ed625083b48acf24f4c7841fb8b3607ecac245659d5e114a297c5e30b7a5c32296c58b2a8a1a2c587452584ea4f5a26dccd90a0e338a259cb3930fa315224dc84319bd07ce0a481f28107168404144898b4205ac141813900e911ee20e85bd07b6166c2f1848a82a70d5cbd58152875f33dc64f95b919e50eb62cd841d15650946c578251164e2c644df432387e24982180cfc91ede135c7d742b5a53e49a426b913884171b1446041ad8bc609520c6d23f09ae447209cc35d075d03fe2e785cb0f3503ce76d8f6e80eb4034061803900ea0d7407984f52db209d41bf8025100e0c2c289835d099e2b24214830111e223cca8592b701fe04e460b971f182104e613a830b2dba0dfc1ae81450f0a5b7c1eb884a81ff10a447992b9053603fc67b868918c5) (q (ReplayFast.packedGroup 6 0x15a4b15979b31ae4fccac894a08a4f1fb4293932f27a22594b284527812658ec5ff451db1ae52844c9451b8cfa1fb435880b720922b3c5d29683184d14662e5955a8a271604829451184d2097463a4507a1c244e426dc1272421133e2dc80f3899e03cc09b81351e99133e7b391130266421225ec237035912b603d85b90a32259a250d18f21fe135c8cc449d94ce026c62043e187c2315433e8cd0831f063c666447984ba3aba214c113193d0f5672b8e32878312a438843af867e00041524097875e0bec17c809707a90ebe21482f5078200d41d782fb08f1126e30186090e21125633d88b4891f15d44c1401180226152244c0112919120e0088ba688f70044639447980222f3223ac01119ad11ce0088cbc88d3004460744638022332a230c0111939113e0088cec889300445c044298022367220bc0111ad110360088d7087ab00446ab43c1802235ea1dac01118b50ebe0088bf0875700446a343a7802233ba1d0c01119e10e261ab89d885bf1214110c0671485077e7e19201030f074c8e6411d8a56591a05fc6170f3e1c4c4879616808f011cc148257030e0b4c1b58220808f095c4838089008e05141b5811d03be36d405f411d808e60ec1c2836b03da05144d582573052068408e8307153a178a08ec385008e0dac0f681451356241cc1481a105620b7c1c4806f023a09ec23a847f0bc60d1c6da86091e223c0c7778e8f07ca51c21c4c1a1070a0d0c12b80470e620b7c08a98290d6e0e241d083a706920bd42248cd319fa540c67b43a7996a60a435b8861195e32c4654981325de23ea1d0cc7f19220ddc6458c8f00ae320a1c4cb7716e62e147318b8885bf011c48380c91585011e023822186be05920c3c6d73051011e483808904ae07b40c381df0442011c05941df8d363abc05f418784ae60a448381a103da022451f981d278a600c2398187187a17fc0ef42d383da60f497542cfa6ca01344e142cd8bfe30f214dc7e90fd601fa13ec27d05090a5e2c186ca850b0e24a60427d91b255da13bc32922a5096e03683e2847711e4a4542398022322211bc237190a1cb464742378e5e2b6a116c22d089e481c90687a9253508b639287a1240e4a2c3d7920e841f1e8c3fb820f07aa0ff491c420f881262da100cf7f23360ff48cf41af86d61184054821e835b1e3467c415b802235f20a8c011050903d612d86d71b6503c62bb9904818b165c2b44035802200d204bc011138d01f668e867d0cf6344a031c2ed045900c63b58766803f1c6425d4013a9866372008d011002601f400f801111b6018c244803119223214626859106ee15b43254031802601f400f801111b6018c2448c7f19223214626838106c200c42c889c1191e23cc1ac92b90c9e1b12008c5a121d2004c2448063002203c404b859100fa007c6458c7f13163134595815b01ea31f2008c5a121d20042061c41d287100460318489191e01f400f80f1018a122400985a1063219d4061816b02a20b7c00841518b22018c24489b502a223c495b87e500fa007c20e859100c6162424481450026322c64684a129b606bc63e40c3802601f400f83190b220a7428980c302a3018c24489c10b5612846b940c382b6122433a859100c6004c47892b718fe030c63e40f180c612245b940c580c6122404bc07d192100e601c8cd480c70e840a88097018a0b34806801300c60d841c0864f19b5025e009806300fa007c01c900d00c600c40a8829d1abe328c806801300c609841b09761053a00c44454039828a1b5c01c406382a216440d68063059a025c2898b2b14f2262c62b4097a01a0544031801300fa007c1aa82cf0ce209dc2b885910b4e23cc95c82cd0535018e56681ad002640341c081510b22122403e80f100c6025c67a8cd90cea15b407d89c104ba080424183ae812f06b40788097041e12842d588f510a6018c806848900fa007c009801119ba328c63080fb05d62b843b640118b3610741b083810b1205143f280112fd615a454185d70efa1b8c1ed847b0ac645b40558239140e13641d2420f80fa1cd425085ab11e24adc11b807d003e10742cd820e846f01f424d420f80fa007c2c481450fca15a425685ab11e623742b680fb11421322100c8f510a623c495b825d0606105c0d0810f2f22076a0d7c25d082e11a427291c281e340340a8829d1abe06bc14e807d003e004c67a8cd9193e03c44428cf2835f054414e8d5f035a128404b84951142328a078c30500225facbc285d70baa1dfc0d784bd046e03c204bc097201906b6c4b81ad201a0d84bf78012835b2e140d6856d16f906b603e801f0b12051420e802b02a206b414e859b0ad212b42c885a711e6237443541ad910a2df20d5c4d905c105460a882cd00fa337a0a8c07d02a206ac0188cfc835701f40a8801f1d3e367a0a8c15100fa40340d584a1093a36e20d5c07d035633f41b080132fde004c03e801f0632146c6528cfb18c616ac479888d0aba337a0d5c07d19fa122403e801f00260c6433a82df002601f42d08cfb0a360be412e83030a6a4682078c27b01e1025e04b801282a301f45c440f5870a0dac0a281ed13561e140578259043e0894000804b10ae14ba078c2e1070a1f840d640c384ba105c18181a122de076a05fc1ed070a26ac231825b03da0e144d58897035e2bbc25f82208073166cb6d80c90071) (ReplayFast.packedGroup 6 0xbcc3b0809929c624ec29b977e8cc714c4590456f95622c822b5c3770aaf0d340a58395114a216c60382cbadd632da07ec56f0cc60ddc2ab834905ea0e4c454882d114a2374446856b2b1e1c94aa28671196e32e46298b790aea03ec444829709321be407e8cbb0efa0f6c37a863f192a14aca2986b70fb20b2c31e4663802632fa2d4d5370f56041c65c8c070b52155c0b297c910ba237c1a985790d0e0434392839b111232546628b79060a0434ab78013197e32dc65d8c6b08e214ac3c086bf00f61e2c33287d88b5305b43118ca68adf301c1bb8557118a0bd44828da08ad75514ac78725003a33142ab8671196e0ddc1a482f50726229465c80fb2a72027c5bc4557aa6e32022a7c1630f5512ce08982ef0d710f5e4598686865b153c2ab42e996be2ce461542d591d62ed20fbc3c730fe15aa0d5c583201e4c5c39e832d0cdd06a62598b3516f506762d4819d21861024862419d88060ff4869416d816e1c647fb401380261fb4374816d0eed004e3b7865d0e121fb4374816d00ea21a412f82d5033a059434587ed0dd205b403a95012a6e1f940a2836f2b1e207c39e838b03520e7c44f81f7002506a6c618662833b1dbc34e819d0e11067e0cf81aa82db05b434f878d0ede1a5c34583d70ade19d41748651060e06a431e8ac503c11e363c682d502c905a66038bc717222f4c0b48ba28f1b05ac134978482db05b498b858314d505b63b7865d0e1255141b184a702d9067632886570ede296cb76873d065a06723b7c76f14d61fb4374876f00ea1bf4bc2816a8edf1dbcac7868702c91dde25380748edf1cf43a185d28e331c6460e476daa8a642c807816c8d4b14ac6c745bf85f661946d5413b8b721fb43b386a50b3255d4295829d0ef616fc2828585069e32541778373196e2de465c8c6b071e2294453887d11ba214c4ca84970276314c64080ef155a392cbb4865d061a0994bdb454d8ef6325417783730eda1414295829d02261dbc2a68e4f114e214c09d80ef0f0a03c665c80f118a515363b786e90ef632543b6852b053a044c177838d023e330c2a6896f2c6609ac880476f900e32fa3b6cb210ed91d9e3bd8c9506e6330c3b38cbe8edb007465f96470ef632541b9876b99861d9e02b8cb68c1b04340b245c9a93a63ca2d6ca2b197115ae3a1900e8a23199c541405386ee014a234c14b0f564b3c6b0439d998659ac65c40c1a7f20302160c60d00e9018e3b0837b0fbe0bb413792b7112a018c44c8809058211ec28881e72ad9064e1ae819280eb05ac1d384830b5601d441487fd1d061c942b5846108d208e41cdd307054101d61da8461047216ac224894100ea0a5604f846280eb16b41a882eb0b5611244a083630fca11a40a295452b1e19c43458075318652d414a847b20b207a4aa4834710f60e6c1ce8e911d26536214ac4692b1e1c940a2835105d609bc1b187e507020d1c0f385c910fe223c14a80fb08e9172623495450ce20d44101407588d2563c39295450ce20d44175826f06c60e7c07782951122224c44088552a9211ecbf7844f00ea11ca2d6c14b02cd16ae0a88b8284e317bc13843238b5616b419185c91f5d1d8e0f2952b03b5177e2e785de818b160420e80c48b170d844d6449d83f212742c5471983f21c645b1809b18651cd6310947a8e4f2b2c00cc019210604bc8514721a0363f9c0948ff88e372ce4460809b1861164664580f70b211c6659c8b62895b12b44b38a731f551c5e59c8fe68dcf194c373470b8d6a041c53b8a4521cd1c1e89a8a6521b51bc6378912523de04ac7d746f18de2443c0968f8e8de304bc09b8f6a8d97478c8f683eb1f211b16861812722351aee36286bb025e04d484946bb8d76436a362d20b217e1a6e09491168d23160cbec45c186d61702344c39725be21c233cc4990d7e366a336c699155e05e2325c5210e660be41bd87610132538c49d853714ad1926b7582ef2901014e1a580530725190635189748b1b10742c696e28c3b1c2c378460d8dd205422f9c6710dd61ecc6b645eb85fe263a2f3c5970a562bfa2f0d1391fa6049487045c98b5a0fbc7e245ad8b560c8c20283ed1f610c8e2048407064516ae3d6988108160fd492b44d189a247ca2cfc59f1422209c42445a99eae3d6c1fd8f5e8b4f522cc3c4143828633222d0c60d1225167e508859f07fa0f947d8459f9f420fc491142918a420a422c8cc8b01f631122c7c3772ae5162625b81088b0f160c48645718a565d3c01087790fb21f5430086de8adb4764c2791d68ac70c343ec429185e60a422aed5370211154e39685772aa114d61bb8a2a85231d841bd872d0132535c14889388a4b0a042b4451b85fe149203ec07d1a3d144623d82610911120e01a844888e312642d6408d84ba09a404681510905023612e853516e2058c5ff808d0136128c636847118d5023629a825d0a362dc42a9816317fe026c086956f0fca144413182690746157463b8e11204e410c17c82f3093231946338c6d13c61a44046852e8abb54dc6328c6f020e03ec7fb455384ba146cab7810d04c609a42f5852f02c65e6a28dc51b04ba31e2238c47112fd14be20e84a30b2e14ba29ac26304ba312a297c9930bc2121a28dc26304ba146c6254527894616042a995468a37058c2cb85110cfa098c134825d0a361604b2384a3083a149c79595471e5a))) (q (ReplayFast.packedGroup 6 0x4ee66182830036041c239854f2a0225040b640fd81fa04ec0098cc2827703f464a826f0036301c1a9828310ba223c2398cc105da171c2a783d71b5903f600d8c07192a09bc175953f197102fe14591aa8173107425185970dca50ec41c84870192596a00dc01b014b0024653401b82c611ca004c01b198a251405280090dd243a405c876721d2153405cccc1014a02e41ba8168814b002405286e921d20e342c180bf01fa07e41b681752c664c5ca8c8c95128a16e4177801d0276468c10b839f13022a348f5821310d903f61c6816521d2002405286e9071a09ac05f80fd0a9a04ee8748a4f017e141409d881123be0e1c64a95452b1e181c1c68cc11b021d948d5855108320c4209dd0e92b1e1c9452783870b320e3400e881319821d5c6c0894281fb5514ac78607149e0e1c2c185990d5e208ca158183003a204c26f976c817f43a42cc8009014a1ba41c68de5091a02fc6608945149e563caa283870e4a181c3388d81072e22a4453882d10561bd435b88130eae1ed407e826b23560c445468af308a234fcc6197b305ae5d1a07ec6930db6145c2a840bfa1d2007430640b9814a31aa004c0a518d643a405c80fd119202fc660800906ea16fa004ccbf001203f474f8cc2801302e405f8cc1071a301c09d800903220dd40d3937b02aa36b20d3c19106ea02fc66085bf001202e407e856f21d106460048c07017202fc66080a5071a4dec69a92c502ab36044824009801203f487480b9014a055469b4009817243a400488c901f905a62d68cc2801304ec60380fd21d200246db413b827632fc07e90e90172055605f8662827702fc66080b926f6325417880a5258a301c1a6838f114a216c09d8bd901fa58cc687885b2cba36aa09dd0e90172301c1a680fd017e12a4b76884f0d3a296c2e283290f5656dcb848154817303f405f80a5003643a469d8db917be0dd409d8c0701725404688884f013618646b140b98172330209dc0fd003636e405f8cc11d3e02e207eccbf017e330407e8c0716f20bec0528c6b196e0dd458d80a518d643a4a80954518a619c41a581e9013e23344a540fd81fa04ec5ee80a5174602fc660837514562f5209dc0a501fa2e8c1ba90e917062f4c0a580bf19820e342c19501172205a4b37867105ee4c5c1b48bb281fb03f464a80a5027606442d1971b1a6d0646052801b0b4634ea09dc0fd192a006c6d3971b199903f61a68373017e3304178838f114a216c16540bf814a43a41c680bf0ef6325496280fd180e0d3409d82ef032214ac2a884b317aa5bc46d04191a1d202fc0c895831341064609d80fd180e0d3405290e9017e1dec9628c9517b21924666413b81fa301c1a690e9017e1dec64a838d0ee2591c2958dab0966154207ec0bf21d2153405f90e90b0a32fc00e87390276330a05fc01b198902e6052801b1a7636ec6d783751455029600d931d1989006e1c690e9017202941bb801b25fe228c95b8cbf094e02fc66086a50aa232e42c98577101a24a435b97e0817f1a2c05c401b8036314a05cc0b91985006e05c8cc321d2006c60380fd015e02fca6f89c281fb0ddc05f80fd192a09d417f90950e4a5c842bb857b1b4103f605f801b180e0294177868b197e32dc66082650af619741868191161902fe05f8c80803703f464a801b16f215ac45281a721d103f65bc90e9040608cc1b2827501fa330451988a510b64ae4b1f92cf2bf24b0c04980ef0ce21c94156856b293a2a4a07ec0fd04670d3c05f80b906ee0e54452885b08d1080e05f80a5191607ee17f843681fb0d941a7837705765b92078c4a90d422ab205fc0b91986152c65c40b981720d2c0528cbf21d2540462940b9814a32fc87480b901fa33042c187e506ee540439c850516f232dc629809f25fe5af445288a7180e21f4446882b028a0dbcac795450e4a19c404c8203184a32540f3832518d632e44388b3d190102e687480b9017e5404254869d0aaa296c2c18597046502fe0528cbe8173029474f8cbe8157128c29394930a3a5942052c0b9014a301c05588a510b602fc5bc8c532cba32e205fcc07015622948749633034e330a055c34d2f4d029605c80bf2c66314c1bb92ff114a21f44518887256e0d2c37490e9028a16040158805071a165c25180c5014a31ac15b80bd000a1632052c41d06de05140158005312a116c33886a3012602ac052820303ce03c464a94e10aa20eb454181fb081d03c61c28347135609ec1ef8640817f330c8748377094629c407840b986ee1dac05c80bf0aae301a05fcc9521d203f4660876105e20ddc5bc8cb70932594c45188a5114e4adc468882b28d2202c4048c6b0a8614dc2a085f30876024c04f8c5304ae07b49708c810c9632e205cd0e901fa33042c1802b071a02fc1c281a10aae301c0a2836f16f232dc17d83972cce2294454855110fa211c416826d058e314c1a580b8858f27945258906817312644e480b903ce0b1a136c38516f20bec1cb88a710562294468888d11464adc24c81a106ee0d0c640834904da1d5c2c788090a8614dc35b85f3305210ec04f8c5284db0b9465c826d10e1155e1bb855716f102fe5bc837721d203f4660965311464adc454882d114a2374b3382b1196e31ac24c86bf2a522be437b88090a6e150462980bf0f4a1ae464086c719711ae62f5954d19711a2e1bb85ac8cdf) (q (ReplayFast.packedGroup 6 0xe41bb8053198e594c45192b70146315c23a8e9f19ba0d3c0a288872cce33542c08a2318de055c0f48093184a020c34186770d6e08c411a8809057a469402e8759004900e60298cc72cce00e20abc475028a16542c0841d2c5e020c3678178814702bc1ca405396fa0ddc17d8a371816109cb2988a52572055c66e80530af624a44578c571cc219c464287252e025a34051943482af594c453882b114a21f45be837705f628dc6058145084e11d43f2950106de315caa2958f013e19c434b8725089a5ef463781e704be407c8d581572f66630c1628c990236287cbb5440980420f7c66a4407813a14e463743ff82c65a0c605434582c6302a06bcb7d19b20ddc1a28c5725fe22a442388a3256e11d418f8cc7255e026c29b880d0d6e594405e83e901ad0d160a58377068a58cc1ff43958ff611d21a2ccdd069e0ddc23a8b7d2d7a0e541a28cc6880708cc20144058c666362201c2f10df1065e95b8887032e2262200c6fd27a10ffe6058b7d2d7a331a124c24910310ff61cd836d24650fee92282df25110fe68d991bf069a473a1fbd1b1075e46b20c6c18d24410026209800887eb105400443f3880200221f8c40300110fbe1ff8008877b0ef400443ed892600221f5c52900110fa624f800887cf0ff400443e587f600221ddc3bb00110f86203800887bf145400443d78a1200221e5c3f700110ee61fa8008875f0fcc004439d87e200221cdc3ef00110e4e1f68008871f0fac004436d87d200221a6c3e700110d2e1f28008864b102c00443238812002217bc40500110bc6321800882bf142c0af42c794ce0b1a060c61b018102561c0809482ab0c240aa42ed8b3619b2174c8c31d5d0b9602e8734859b1bec16642d7b1f2212a16ac4f10e390a4e19883ae84e3161c2414253aa6e120a128c35505250536177814c82fb0a6c30f4117869e19141c98c27114a15ecb67402185aa007400481170b3a14ac16a85850b76094c19b80210ef609c43bc817d0ab20b5c23693ed16462b049c6825085bf0fe400442d7822e094c19980210a561de43e8896b0cb61b7a16acadf02c909c61388482859752740b44271861a15c2114d0af254a47448c191d5236a189411440fd8a3e0022031c0fd0a6e15143f980631291080e0f6835f07020d1a040c0810011057e0af87450e5a15dc18988df129e1fca0c7c3e1031d03ce138820301e50b1e24e8d1a84e716d411d422f8c5a080611d83e283070b5417440598dc2060c7a38fde8007160c2fb85b90fca058caa2958f0ce21c943e487c1059618b45628531058e197c34f870313c214b433a80030126055c11d8a910012141431f827300b208045d88bc917960ee407d90c884030804117844d171a0b945ce422f975a0b945cf4201975211345cc4059a87e093c0e1820a800714c400485050c7e08ec79d8273000601640e1820080b309cc12782df00b20bb45c4405997522ee45fc80591731000e79d8273001250fc282863f05ae08040e182df045e0bb45f58be50772000a176c2e512f22e7a117c22f00074544001901685cb39fcc0b422f97d20ee45f74003806605bc8db906b220645fc117800285bf25e45d0427384e60bd417d8bb885af18b432f8009049e56540e186a704010b2eaa2958f0f920b1c2dc82df05750b1e37d8638857716e400487c109590ade03295d48323010c0c842ad801213e497d825084e303cc54b8129025a3d520bbc1770011083e107800884db15f41cd401f88fa08ec00f423389220022101c127025e04ac7ae41a792c201820aec15d00110676004819d26ae274a0c8d4050b420f2a018c03116fd05e634c8179053637520c1c0d1019e3cf20bbc6cb2b363e341f891e082db0c8c00441698b3e002209dc251001104761dc800881fb0dec29e40a586f619ba004c0090149006e25384848013002400d8c07073a002400d8c07197203e422c8c532c6632dcbaa8b7880130024640847301fa04346628a130d0e1c942c1836310ba20ac46f8859256e006c6038f45198232e407c85790a421324bca8541096204e463594f3023a325427a9529197d04763b0946905e6203c3db86c30d8209c207ec0fd1982006c6038cc329ce32e207ec0091902216408e885d11be239c1ae8cc301fa32e40b48c53027231ac09d8cbf02ee13d466285a5192905a6185815584c60614c65413b8036301c1ad885f110219f4aa4809b16f103f600d8c070e4a03f208ec115023a0024640411d88e614ac42f88812e9e330c08e874d1a5e32dc6358b79132a314c13384a70c39047600d8c0719860d6c43189552c8e04ea004c85d11be0474661800902aa32ea08ec00910ba237c239801b180e1a1c3928cbb01fb210c65c400988e6006c603885d111e002464a80fd1982171c6608c950036301c15087250e5e1a1c6d640fd8012325423980fd0036301c1a9886312aa2174447811d05421c94343813b997e32dcaaf8cc2823b0474239400988e604ec2959647060a0dfc141801b180e03dc004852b060a1e043ec801b037e0714bf4835f0e3202dc0838fe902d23fc2004c52b0f021f643ea86010f0e006c00485a90ea504ee141801b020e11cc2a78cc105f20c0c85f40fd81fa04ec3f681150276217446f8155892e32e207ec47301fa0554182852b0f0222fa0b4c1371e71055600d8c070276218c4aa92e51981) (ReplayFast.packedGroup 6 0x49841f98fb088133f54936838f2499101e203923b064a490a203c3f107e64a1a085c5d70b96208c0854403a2e663fc01d8f9c8493092440b43ff81f203ec60040f7988e03dc1fccd7701f230ba1fbd27324b24d5489643c1a51a0c8c93c4395872a490493c83e71f950e561ca923707c23eaa1cac2df07e63f0a1c8c3eb01fa2faa1c4c2fd06ba09d4c50826925f606fc4fb43798f020e421bace4d26be27da09ec08102790d4e8fc91e306da47b2160c449089e1184241823907420b04031c7610e5e0d5403143518a4202920a8c26902a10d3e8dc91c1071e3e2a117c267045e0ee41e5928c84c33f0c1c7925e845f3edc92f92690b720c9493240c98946165c2c084d52b461b5c1308739019211e4293870f15321a6430a822e86933e1c1c791b0868b0ee41a68f8086430fe41fb836d07de46f2180c1fd04510bd6194945085971cc40b342c5870a07b4bb7423b8476245215eca7102c90ade7e983ef1f550abe7cd83ef1f610a8608e90c884cf3f2c7e983af1f6d08fe815903f07de40f211acfa906963ed20f4d23524ba0e3c7e041e783ca4db41654157a6da05a2078d2d101e1054e0ab81531f160fcc236846f03ce59449ac91b883cf46e4a36970b0891065e0cb83e105be3e020cbcf8507e646ba0abd1c107723e2a0a9cf8b07c247320a6c16f0c420b94330887310f21ca445e41418c4e0ada078d36d05c10366b6a949281af1ec406b91ef09ae482206bc4d309a1028e1ef8300813b160425387030dfe149c8a780aa811b3cfc9b28f38810f0fb48214083811a0aa202ec30b04ce21bc19996dd06be120c0b1805d0b6a16e42e48083010e027438781550e7e17d4b68409d8f921f0c32882a92f7212fc046c8832d61021e19982770e221c043e482a881071a84829405d9a5e001c3dc402380a6337423a801d1956058c605802318ae098c01c8cdb2f9e321418481fb2b623262029c475003a32ac0b18c0b0046315c5be810d2ade5404b19862319be19c466c8407198d008e0298cdd004607a45be81f9003a32ac23a8163181615fc04d81530ce219f43428cd9198e09a42c084a90782155432c865301020a6cb9880bd13261ce420e948b0155014e01181e916fa00746558475021a55bc66f867102c6302c1ab809b0d9255240a98cc710f614dc4a092b72a523362011c039003a32ac23a8c6f011a0e040298cdd0b060d8c08686872ade5fa466f87250c0e04e40b18c991d5e1d446428c0b06f609bc1508e810045014e00e8cab18de00e45be84750fda058c09c8c0b097a5b2201cc01d195611d4187803919be16640868163122e3a840108cdd1816326466a857f055e014c637808d027232140838019010d014e00e8cab08ea00e466f81631816043466e8b7d0a46315cb43885f1102026c2cc8ea1193214ec35b837903d220bc4ca892b017a331c11f8cd8807311d400e8cab007233741b1956f04a65fbc3388c8518de014c62b8351003a32ac5be847502c6302c04d80f72a925b141c44053803a32ac23a816300ba302a01cc0530072336400e8cab16fa020c62b826307d24732041c03919b211d400e8cab07fe2df2029c03919b21f7c00e8cab061e11d45be805319ba0d8cab782532fde19c46428c6f06fa1afc0b18c0b02820d4c02e8c57013655240f4887b29b2054c64c853706fe065a02ec253190a11d400e8cab0d0e1c9413196332f0a331c1368c9880a700746558475068a00e466c847516fa5f1c2518cc6807311d4253801d19562df40098cdd08ea058c6058039198e5d4442c92b7013a09a432e830f2f0e1c3c33886b72e821c943ed87d30a8e14ac3ab8c6f19aa0df4bea40398026337423a801d1956058c605835b0afe09a432e830f16fa12a43a680f10e1e335462b86b72d0e216443192b712aa5aac2608c98803b11d40298cdb003a3364009865d19ba0d3c01c8cc709521d3466a805d19be0ddcc5485db2562164c45188a519321d5c95b92b9060e1f4c40687250d6e1af49cb405d80a6336c00e8cd908ea00e44038cc68073014c66d801d19b2004c66e8b7d0072253462b403980a6336c00e8cd9002633742bd8475007201741908cde80bb19c40298cdb003a3364009896319b900e600e8cd904ca014c66d899f08e9007623a801d0ce200e466380830cfe160c4eb8c568073007433886e900a6336c23a803904a658ccaa28c8518ae302c06b814d19be1dec64c403996fa33741a7803919be02040514039803a1ba406b805c803b2df423a808107d2007401c8cdd069e028c66f8377315224a445188a90a6e4adc423880d106e0362051c05319b611d43bd80210812326466a82ef12ba044cbc0403980a6336c1298c8505ea11d400e803916f900765be83e90102014c66d8475198e020c2c18253190a0d2417a847118160dbc00e8cdf06ee43cc21088a9017a211c41680db0dea024c04f86bf02c2315c637875528aa095cb85401d80a6007466d4083998e2df466e8057129a0dcc1ba8c571932011c637405396fa009466c82fb072e22a441688a52572216c0298cc72dd63b5c6058cdd2a8a19c4201405d981611d425186710cfa5c5c62b405388ea009466c8b7d05f600e6251808107d2077a012c475004a337c5888945028a161401c8cc7164208fcc258ab10daa090a01cc47505f62df4253808107da077a012c38d02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3faa0e3d41b0cba09a4a2a843f13724ca4768971882ab0104129813916e20c2c1ae814b16f62e0c0e3815504c606143a3863b0ff1071e78a8b6e8083071c5b9804104da2dea0e3c14b020e581c2248b7b030307dc15040418e6e2e1a00ad1f5002a3edc04081370262112493290d10b724d94207925e802b47d40e39265002a43440939129271a01048b88289008648ac0c085b924be0f9411441818906105c08e840c802b47d40e39265007e51549b29491002a48ac83b9435207607f4067925f238216e42558151030107f60fe8229a4d2075c8e041fd83fa11241f28d7e83fb47d41db92650966071e09a812f21a252548944199a8365152050cbe716d602845cd4181894e05aa0a6c2671f964d6425940bfa42247ac1b691f4816b17c40bf407d80fa05c48e980b503b2127c09a812f017e5254881834d220902fe853834d214901f62c2814523a60fac07e83df053a0acc190806d158a5154042944f0b820104c83915b066202fc253846b08ca1ac400c872109e60704180807d045102fe05f82df07de471205fd1af05ee46ca05ac06d29525154042944f03b20714c83872706560ca49f684f705b9016e32e83c30e221a642fa805a812f130c1fa406580e605a202fd36d06e901160eb81c5049900ee8009047025e4092017c3e907da3332016c5ff0c0a053401686130bfe00ec795802f008a19640a6802d0912128c301865b0b9616e42db8163016e485402f83991c1e40c4823834d025e40e4285900080bf1ebc948403b805e011432c86010c0a05340168489094617fcc85865b00761224c8598cb29d616e40b181c7016e017c1f58399017e404a02fc9fb241500be02286590c0218140a6802d0912128c2ff990b005e017ca7585b902c602dc54f84d3252d017e32c802d0c0217fcc8580450912128c017803b84c6063a017c6590c02053402284890bfe172c909924b1e523cac2db8403069a04bc935850b227500b605a80450c0a180c2ff8601005a49349519179007650a443288ff005e41f4237840903ae4762017d1d903ae06fc204919508da0b94950402d816a011430286030c02196c2e5802d0302066404b802f23820d3c432805f038a23fc9c89185278201948ef40978332011432d80b5012e128c2e586010c06181401681810c0a180c8ad906f069e457c56b81fd203d0666301802d23710606237846d030207148dc8f8b07e6474c9aa812b221506064bc91b9230a0b248ed862105ca06040cc935f05724202164c87310ce00be8ad991323b900b605a8045029a181430186010cb2196c0eb81bf005e3eac928918d22d600b4a14886511fe4e44a16925300ca48ac237846d26be060492740658b96173c9d5941f00c900be24486030992122430086050c0611bc2368249005e0fcc16485b925250b26237860109121814301833b0592134219dc5b920f50b2617282c90b7245da164c87310ce50a42dc929684933d2c1648f7c83031884172937720a902d632c8045029a180c8f591ab03ae12247cc83f30981011623985ff0cb24a0c24485ff0c06144c2cb8601201e18142399173029a196c2f485151d6e47f48f184f1233e00ec0eb81bf0a123e448c3943f2222049485a804510ca23fc03091ff09ce177cb5383871b7e0b6c19d82490979011675b8eb903024e3c81081f9008a02dcbd98799016a16149ab84252b21145623991cd03ae11cc3018fc3072a0984a1f8a588a1711acc6c41fd886607f462a4509a3c647dc1f98f9089e3467c8f191ed03ae13c2249c493235d0986130923689e30e3c7c844e3a37247041a691d289a703f403e44b1896612c2264c4b3099113467be918d07e616e48c944c98b7212c2260c5b924150b267cc8fd71fb23eac7ba82e500760b22259c4b307720fcc91544b39f6e0d347d544b1926e23b4254c38f24c9127e8cd919d069a468224ed455289e641a17ac2f51359100e2dc928e87ef11b4949406580ca57ba1d5c79107ed08ee11d922d1f3a0ee490f423b84760fcc1c7925484773eb41a68fb8832f138ca1b414d83aa076423986030cb6127c8d781971d36470c74e8493287a12b424f81d508e6180c0ec819723863a6c8d784930cb618148ad8601239617a42ff81c3230250f474e84a9047641b48e384030e0a4724127814d0756127469e44ad950e14c2254c60303aa076424f819708e6470c32d85ff287a414a1a4c3492379127e32c84890b7207540ec815382a6474a24ec49d0bfe1804807449d8cb211cc0ec81d5093a02047c2449d970604742ff8bed0cf6471a249cf85071e46ea23ac72f0e5511ce239865908ea124666683ed170511d62ff8603091a196423985130b5511ce11983e916f60fa4224848d0c0617fc289447188e21bb48db83e71f1111c6238834b073a3e8a238d22507ce3eca234c11d246d116623f816888a30c1c08f431b8aee0c6a226cf0506463c4a21dd5d91c7110de91b8fc307e24a02210cf5f07363d6220cc42108320f9c1f28f948843478c7c883f123f110667c6832323cd10567cc91eb07ce4802209d12b07ce447a200d5470802594206cc58101b2551c4e1851900160f8c41c440f881e0d2c1ce8faa881f3edc1f3922a88170f941f88fbe855f0abc91c840f24410abe205840f07e20aba205c40b069a0e3c7e242af855e3eba207c3af07960db47cf440ba446) (ReplayFast.packedGroup 6 0x2af40b580b5002a087eb948a01026e51ca0edcca90cf632ba0bdc0070b0a051421e416b800e02d400a816b06d605ecc83878503b6087c115423994de08e4ba18f72847304cc09690928457095c1b581ed151e04ec110c46d0751087e003825706d6073ca36865d005a5de461e824f08de12c20edc0070b0a517a0bdc11104ae02d400a836b03da05eca20821f044a073c1e6820e82f7001c0888257016a00540b5836b03da510410f92eb1dee073c09d81db094605ea0edcd8f000d06c62c484fc82f70b4c1d440b5800e16e400a804702220dac0f68257016a1a9c18881b10f0a05ea0d8c007008e044405a83110d4e095c00a836b03da16140d880af2d26289c2228414836307b40bdca8f082902d605a817b00a3001c0f68051015e4cba0bdc00703da02d402887550a56044412b801502d60dac0fe935707c6526c455944125d502d600380470a56047c12b80152e8d01461b58227009a02bc53a4015800e095c4f2817b02d6011c088836b03da07e41159491010a4e34127805100da076c3c28a8f036216e400a83110f8e1f340e6852b005202d42a8419ba236448c1b6912a816b0ad4250861b033621cc433960d016a43241479250802b001c2dc87850a0e005410ec39b142d07d635380be83b7005c4f28108836307441669778833f115499e977882f72794a56817a832b36d40fa417b93ca095ca488007132601f206bc6a701ad05ae0bd8047063205ac0888311033e231c0ca419f800e277c1b58145010a005c3aa99070006170caa24195800e0654562890b1b250656003811106221a9c1b58a950aa2095c0c6c7952352047c469910082f70c640bd818d0576001a0c6c00702f6011c088816b06221a9c18c836b152a161406b818d0836279412b81db032a001c2ca836b279e641c10e8d6d1b322a020cac00705ba042407940d78aa2047c3ca80d6831b1f0409d417b800e011c088816b06221a9c18c95010f8205ec31a841908de11b412b824e82f70dac348800682d705ac562800706320a5c3e0816b02f616141b584d90c5a095c0f141898b72001a0bdc62d041e095c1e2416b800e0a5c18c87c10b0a546c3f28047022205ac0bd813b0f9618a431580a3023e1654a188a832f4a122a051c4ff0de215441ef80a3071e06320bdc00704420a5c17280070dc60a5a0b5c007052e546c3df87c90dc618f2023c00706d607b42c28385008e0c64161816b052e1f040bd89df0b8220040c482550c5218cc0b485b90275062600382972a360b0c12081890fc214ac2f383db0961062600385970efe067c1708aff0f961a020bdc00702d6011c14b877f06321f04aa282c3070a0dac0f685850aba26ccc838219049a092c99882c50c5201bc0cf813a82d7249c023402f805e0b245bd416787c604ea0b1c0070b0a0514221850e808f05140f6838506d626ac023982911f2178a0b0d32f000d056e003816d091a08ba088c163000f001c22440dd870621ba03ad9050aee008a038c02d0cbd018e1a48063068a46b2031c349068a0fcc7c14039883a166c0bc4035a6ae002c06e40119faa4a0c1ce926c800f001c01a848902d609a4008803905961974187870f0e221b5c36781948023059c0b58489094a118c01c830f0022001c1da86850af60a541ac803504721f74246826906c21cc42c5864f08c211ec1b8826f0a9100e60b584892f0609a40b38731058100461d3816b0616059a003c16b09120044003803502ce0c2c134815a8023122437480750fda05ac1af803504d2018c187865d02ce5fbc008893f302a01c43388111053a12243748075006a08e4ac98038822319742cd85fd087e1f4c98d89ef2fbd0046244806302d6059c134835f0c9e0cd437983392fde197418786e900ea1fb4af980350222118411c846305d609bc2bd80110b3606c40bd818902c222b413b84671236174a0b0c6710bfa5f5c1284011891205ac1348011023e4402088c06302d612240b3826906be193c19a81112fde1974187861d0e22175cbdb821d1e760214244816b04d2018c32e8711061e0d7cbf7861d0bae5edc10e8f3b02ce193c19a8035002e01b49a2880102c1018e0b584892f0600d411c846109121ba403a816b089e018c1d0432181020fa406d415182c60542185c3610fda058c24484f509121ba403a430593ca068c0134301819e4dd2172c2572d710b7625b8d92859308cc24842b9828e009a15bd27d24660fbc93b42b1a2aa0ec462a42a184da0a1c47683f125190a1e19283f3249109b615b8fca84c30f841c982df1f3508a601692fa840b08141148f07064a37ba114c3e105ee37e2102c44d1be907f6207826082ab05540fe8b83092a2dea0fec7a70297052c1ad81fd16ea1d8417994d7004507f60208b84829707f45c182690082052c45d870a83fb2dec0c0c67b116a055607c8022808311245bd8041170607f40a58a7702aa041c0c0802283fb01045c18b7b04a6008c07c81548083010413481fd11762dd20fec0130082052c5bd8a7703fa2efc5d78bc301fa047439b84cb11ca218cbe541fd889209a44cf844904d22dec00383050ef6004c14381fd0b7219746cb86b30c1607740d08b71170e2dcc5c48b6f06fa08120fec30f0ae50106020803882ab12545c3404181f20104185835d0562052c5bd813902aa017432780b70666172408e81c70352)) (q (ReplayFast.packedGroup 6 0x5260ab81490572030a162c34d24ad0b0e16083af07de487a0a4c0b502924ba215bc2b707f60bdc1f2923c818317e406042c1858248b4910839b24710b06160925506da49c2160c34b07ca4982003c513000d01f603e80068577100400342b58982001a064c0c9000d027604e8006845f08bc00342ad926e001a150d009000d02e605c800684e709cc00341918322001a001c003000d0a5e4208006852b5464003428f865a001a062c0c5000d06ae0d5800683ef07dc00342858a4e001a140c4cf000d09fe527800684fb14bc003427795fe001a137c297000d09461678006849f1a3c003424d8c46001a125c4d5000d091e4768006848b270c00342419192001a115c9f3000d089e54a8006844b276c00342079072001a0fac993000d07b6579800683832c4400341bb8e72001a0dcc83f000d06d63438006836316cc00341afb20e001a0d2d651000d068eb318006833f591c0034195aa8e001a0c6d56f000d05eea8d800682eb5404003416782ea001a0b1cd05000d0436086800682af1654003413b8a56001a08dc597000d0426253800681ff128c00340f38b76001a076c5b7000d03662da800681af161400340c78b06001a05ac581000d02be1508006815716bc00340a987c24a1a051c0a301523f041f28fd081530fc41f3927e8147491c7d48323246900f60039491007a52bc9974091800e107425185810b2e036405598d72daa1464c304047800e50bc4db93ee80370fb47a04015800e00541b581ed028a06840238b110122028c057978b0fd21c7c1a38247048a02a4b0d801a8153001c00a81a30342011c04880a316220dac057978b015227940848007002a068c0d080470122028c588836b015e5e2c0549325096a236c4f28111079e129c4e89441041e06e440e40a9800e0dac0f699070152451cc1084f7048e091400d40af8cba17f43b980ae8147001c04880472a0200540d181a113ca044405180b501ae1a9406340d7834a0dac32640c7800e0dacc8380a90d6a1b7205ac0070b2a4c940d840a3800e02440239501002a068c4f2836b0a5602d435a86dd01522bda048c007008e2c4400a81a504ae0684088836b012220740dc81b5014616e4a4d40a3a0ce4db406b4091802a011c04881a1023e236c0d281a304ae04441b581ed0152028c06380f303862a3c0b340c78342047c0d281b72ef212fc25c827f288203b2051c0072a02068c12b81ed016a12e413f80a328aa03b205ac1a5097e5de40dc80af9b6a112a051c4b904fe1c8cc1082470d6a0c9c32e87cd1d8502460038b110342151c3ca4047800e00540d281a10b0a051404880a3008e02bc3cd80ff0bba165c0be40af800e0dac2c281450fce166429286a8808f001c00a81a10146047c04881a5008e0a5c0d1811106d602d405780a9018e36d413e9441229103cea2080f2818f199c98e80ff0d5502d60038015034a011c14b825706d607b497582250cce014435540a3800e024400a81a5008e0a5c0d1825713ca0dac0f6852b0ee602d408d80c701464bac112869528fd028e00389e5002a068c04880470a56069405a811b018e1dcc1b580af01460654003852b0cce05ec35684550cb604ea08dc1a50346095c1b58001053628d44ad8a1d0c1206ec19f8aeb09ee04ea063c0070b2a0dac2c281450ad22a0c2c480a9320d02d60d189e5010902460038015034a011c14b81a304ae06844f2836b0b0a051404885950a56031c05a81c1038a06dc3eb9779035e181c25b829b0bb1031e00385950b0a05143c28a1d264a16241038568816b001c02380910a56165400a81a304ae27940f68585028a028c0638027096e13f427c846b06724caa051c007008e14ac2ca8585002a069414b81a304ae27941b581ed151e00ac10781b9005a5de40d785110d55024602380150346095c4f280b501224db4042855b268206240fe405180a21e12048c007016a024400a81a1023e011c14281a50346095c088836b03da055c2ad811b0536028c0b1969281472a3c051906682af001c05a8047050a00540d281a1038a419a08dc0070342047c0d281a304ae0dac0f681450ab60a6c0628a8f041e028e9ab80a2816b00541b581ed038206d40e18a352ef202bc05a845526da04ea05ac007044e046a048c007002a068408f8047034a0a5c0d189e506d607b40a2855f0ac20a041a382450122039425c99070f0a067c05a81c1036a070cbbc97df0fa2046e2dc8156816b02141054047802a068c12b81a113ca04441b581ed028a1a9c188931d016a046c2af8561068e091404884b7008d046e0888257263a00540d08311034a068c4f2818d15a6046cb0d934100e207d208dc007002a0dac98e81a10222279412b81a3034a0634bc587950b2a2b4c11584fb264a046c3c283cf093a0ab2115d31d002a06843ca81110622279427b94ad043d063600383110d4e0dac0c6811f264a1654c838785045613e4a5689ea8457001c9c684e90b7252c40388168831b001c2c28145008e165427e8503010a00ac038856903ca1074a4c933d083102d698e80150342044418886a7034a068c1b581ed06660cfc14082d1016a215c0638304816b001c12b89e506d6641c3c280a904fe1e4c023859509fa16e40cf808500e21062023c18d0aa10056023811102d60c4405a801513d62af410f416b816a00540b589eb008e) (q (ReplayFast.packedGroup 6 0x19740da811500ba00dc08987f4806f060c0cd912f2116446c8b991310e26130c01b419b83160d2c8434183a246062c84440f7868e44a2035c13b00f20244088819901ba06240c1806b03ba527407b4183810a010c07bc30b06a6049c195819b07ca4422048c06d29524db421f407981ba062409d826904c609740eb97350122044445b818301ee4b4412d87d3023605842eb85cb00f21d4a0c1c3af05650246088813b04a6037412e81890392098c1348199165260dc04840f1805e285a02dc0dd03125bfc9d0830b06a6049c195819b07ca0d2c893402981ba0dfc014974b037a22ea014c111300a22dc1bf80dd0eea04ec0788189020e071c41e89d5036e0714035973500520214021830b06a603dc093828900b6060c19341c782220374c0288b7027603c40c48269037a075c12e82e12e6a1efc0da80f705760aca0c5c59107d229da07bc10706160d4c2c88a77024e0fa40cd40dd827645bc09d81890106047c1bf840703f9020e09d83b327de0b6203cc13b036a06343a188230d5e096c3c4405d82760624041865d00ba037407b807903ca07749b6830b09364e8203cc08300ba037407b81891d5e21a432e80d90002527403c82c5061503de07b83f881bb0624434835d10de0ccc4c682a880bb041c45d813900ba071a041c1890276020c06e941b28aa079c21f40dd827606240c5827d117603741e98139023e0614048ca17012200ba13ecc8b07f22eec1f490d683170a0c0838cf501ee435c1f48b8681071f2467a80830506041c07b90bf04fa439a07bc28301f603da041c655005a0a6c3e187c901b202ac0c4813b0516323c1ae98cb10de062c0e88333066e020c154807f2836220c1f185690cd6199c196428b83124e84a4e93ef285e632c1d98bbb07d2294a13ec28305160a34083827d293a427213ec189027601e40e894a9212e45cc1a5909880f3062409d819d002e07f403c879700e6078c52982f50f861974017983704fa001a041d7b901050cae18586c5024e0caa1dcc3b907850b66a4e81e10766047c16c93ff0fa50ee61dc8a53024a04c41ce910e879f3dc41cd8f6c87730f0c1dc8a53024e3dc41cd8f6a87870f3c1e190cf073a434a1e1c3cf07860c8c865441384d252e2206c44530fd0feec6c840511ae172c0d29341001e1f821edc3db06960f94934436da46e0db4940430b87f60c2a205c40b1bf60f946f4440b86460f9c76f4409805e3f0a203c797023e09ecab14403818a00ba18cc31908260fc4191911a88030e741e5912a876b100c1da8401073a3f4a201d28124be0f2c7e1440187360ed21dccf911f1e0e6c7ca435387720d4a1edd23724560e6c92443d789ae3eb21b6c36d24bd0ee61dc834b07ca47c21dcd1e7073647821d5d4a10e1d0b160368a87294106b617d81ac802302a40d8801082972e245c3814b16b106c60548fd5031249b41dc929081533f5405481b107e6062494841f9885e0b120d8cfd501520f9c9414133816a03fc82940a99e5607e41d581b1026603fc0ca800700920f1c9f780a8878f03fc003841d016a522c0a7413383f204cc0d8cf211dc2180c30a4133875607e41e3924d11ae3cac23281b126ca4d64943813321b906ae2fb81aa878f493446b83ab03f20f6c1e3935526ca4d6486e8125226d0f1e9ac80a9815249ea1d5c1f91f463f3430183c70c0662d40ca41f99faa0c8c0fc84010756235c79583d687570c8c19283d11e5613741d581891e1603121d5d365078e172c0c483aa88030c9494843fd89ba03121ebc1891e16053e0ca80c500924d042e785cb029d07e6191863f080e0624918417fa95e01b4a2790a91c4a388c85690a51fce52a416f842f02c242ac5bd80cf04e64132019c3d1006642a4856891107ad00ce1e881d7037a07240e9909b21a6427c85c83fb0c4e5004021938d21be524484785fb05164ddc4398867285205fc01981f91fe607d469f43fb87f60e6c1f290c087f7433c1a590c487af42941a590a6879f10847ad43c5878a08d494c43c583124a7c937839b250908d607e802283d307a411a83e7073a48a21e1c3cb07363d6a1dad26906463eda1d7c04304890ea61d483af1f6e0e4c7e143af87c20ee492f43a9a4f23f2c1ce9264874f40f4816834b206d0e8601c8006871f40d41a6902a870f4a3492083e524f10dd68ec91d70dd6476a065c0c701950d863148070850f0c1c090426d84da0a1c94683f124810d3e1a7926924560fc47db434f869e0db41e58faa869f3f4c1c79248869312cc92084a91f950d1e890834b22650d161198468867701ec57483230bc10cc686283231ead0cb6238849285cb0b9419683e50696499a196d22707364912185c30b21a50cae88c839b223d0c9e7fd8fff06963ff218ccf6d1ed20f947b843119f9e102c7d342e5a4fa0ff492d420180e60802167c2cf05c90c2e865836d21850bae81683e520890b0eaeb86b30cce634a160c2c305810986a4881f4847708ec130823b05d63e7c1a58fae860b0f5c91090cd0986498a175c23b073a0f9c91042cf859e480c1a691e6859f0f441b682ce85cb47c48f083ef23dd0b76076843c85a700bc93a8ccc8563088c15842c5819e2dea161c2c505ee0b0a162c2c507260b7c91142c5858a48ba168c3ef24d10b3e8f283af23c10b2e1b6834d25190b261d7924885732e1460996bd1961) (ReplayFast.packedGroup 6 0x3600087cd0012563c02d876d02f6094c0c487cf0276003403b807903160c2a03cc25b007a208a03bc077031601e203bc07b07ce062c198400d800200243e6805b03121f3c006807b00ee024418c400d8002062417381de8013002403f80dd0002062409d800d2a4602a43e7843681bb04ec004807f001a548c05480010f9e03741f3802881bb037409d800900fe02a400087cf1fa5037609d800900fe0034a9180a900021f3c060c3e5005102a612d803d11550246000813b08a1003609d936d0312002c1f194a10b96175428c88ab034a582405a916904a217040b288b1001901fe03f808d831200043e783b480d701ac06e407f8012062400087cf2bda009a03bc12521a60fc4861404b9266578c1ea401791ae37c46f7814e8013062400087cf027600ac004801700964a047878fc307e248dc0a788d6809700ac01b802911ae053c70283231e4900de1f3807e80533eac1919248802f062400087cf0276074c036856d007a513c0e6822318ba00bc3f84009831200043e783b503a615b400081890f9e0ed40e9802b027602ac01380050566010c2e780851706524400b830f145a12ecafa8446800b0ed49d080268003062401480010f920014ac78164800b00040048005026604ec01b8161005258dc6964037883a046c1e48206800300240028029027600dc0b4841926da000418c8127009604ac04895f502c20314a0380e530f10006af193372766078400080c4807b01b4a50803d034900de004803700da019c0fa4037a89e001400480b522d1009e1ed836c8037513c0b0400981b2062403b801b0012009c0028037083204ac20440098012009c03b806d005e515450b40778dd2006c0158027006e04ec004936d000a00a43ce80770f7e0b8c31b811b08320f8c0958127002e01cc188897b2bea15a423b8091280e02347ce8f7b01823eea046c027006e049c095813b00124db4002807f1f4a02347a483011eed01fe1f28fd280ef4db417081430aa210ac011805d87da11a200dc027006e04ec004936d000a1f243e194a9122a18b49ab811b00360f24875842300ba01fcb5887550415017630284150256092200dc7c900ba04ec004936d004e1f0c1709357295200dc0028029003501760bd94590ed9006e0a182cd04161054a03812b0aa2006c215404b8832102c0958df0804f002409d80d9004e0ce420340278012046c99b93b32bc611f42b48425004e04ec8b7402780120624a1f93550b9604ec202807726da001420c81e303c2009c0ce81311f8600bc009870904ca0b0a013c0e10096009a01bc009027600dc07494a926ae0364054805d028a376ca0d83e70502294a054c1891cb20f9c6ee405d81d2062409d8009295202a402e8a52815304ec0748009023606249ab80170c5a2454a5487c30f9200dc02d941b280e1d540ac80a9097615a4211807f0cae00bc89940a984f25ac415390eb03960b3479d80a916f610b42198ffe81d3062401b80e7a266020e1f29138806f00148904009800a00dc0c480f7000a06240fe80830012062401b865d033203c2004c0830f86062401b80050276008c004811d02860b840e281fc8013020c0c4813b0052154401187c92b1e039c3e18037000a03a40a18cd10aee0022074c0050f8604ec014855101d203bc01184af02261f24ac785050aea002465184c711be253c76b865d193d03a607484d723c2049c86040e9a3d2049c8634009895e18fc28282e1077e03a426388e1119607140bb81e90256135c00440e981de049c0d7938702ed039e04187c30f9218fc01b802902761414073958f0aa217940118ca919660efc257811d0aea03a44708497098e2a9c63f40e991962ddc1f6808107e9039e04187c30f9200dc014850501d217940118c05077e03e414a80e7196503a6014813b0aa1020e0c4800501060db2073c023180a32a425785772cd6047454d4083800a020a02dc2532b1e041a01bc005031207f409d83b32922226c0a380e901ce03640558189000a016c01b808383120f6a02dc0d901560624002803703120db201bc1730cd61212002c03703120014159935926ca020c1dc4005831200dc002805b076903761e78f6a80d7100489383232245016e0218260800b00a401b942f27de01240b280050f0a081c6968194806f00dc09d88d700b6002ca91805f8056053a02dc13b11ae02d41f194a10bae172c0d2874b133100deafa8029827600a4035936d006e016ca4e81e080b700dc01480dd03120c6401480dd0312016c0da82530f921064093812b00be024652980799eae0f947af405f8222041a02dc05b04d200a40c4813b022a017c214842b01020fa47e1405f827601ac9b6805b04d200a406e818906fe044402f82e105b60cf4083833f04f6294c4bd840280d700a40c481fd00520374035942f041501aea4e802901ba06241dc94570222041c9dc835d2e25016e01480dd0312044401b805b077205a40839457293a632a02dc029006e04ec9b681e2806f044401480dd031204ec3e19837006e24549ab941b14a6016c02ec65d005d016e00593ef048a069409998d71a52199201bc7c9036a00a40c481fd01564fbc9ac81f5009200340ca841d090234a436b93d0805304ec03c81110332024401483d303a2016a014c13b00f202440888199005203740c4879d00d61f243e1891103a2)))) (q (q (ReplayFast.packedGroup 6 0x4d6489040e7891a0acc890992301cd054e0c49134826b44d40a994ad295e00fc890909307de44e40ec8135222d054e89a8f7307e60c948909139029f50bc11c414394d2210a0a0c10902ae4d64a0680390e9e6104103413d8192045e0eb84e28193009c043c1890119006e08483d10192006c08b829d0aa204545bf844104d205d41b1891903225fa408f8327010e050a08bc01b01920f4408483df027a045c29882c103a2075c1508067289e06ecc3486fb056104f600d82b30191006e06483d10212046c3a780672922010c00d40c987a20424064813d016a046c54c841d0df6117ca068006827b04f41e8810903f904f69ac80c881d715440da811481930f44084807302d902ce0a093aa815b0bec58240898ebe1da40af812729ad01ce000853080df007c0b2406387d604f2024c0010345007e0448111003e02dcc0e984d01664ff4bba814f049a0964024883b298e018c4588d292b9e01bc7038e6d024a3892037c47930b2080a031c2cd08b1007e088806f003e01cc0338833279a1b8c0314073803e11fc037845702d218a437d823b000201c200fc06f083a02d4088811b040e58ac064847900e64f7400780ad0bfe185423e801f051d02b605a806f08ae081c088811b083a58ac064847900e620cc9ee800f041e00ac00fc27308fa007c0da880280e70e04039821104324cc4031406f883a044408d8133050a0124056962b02220a140998049015a4f34037806702a603aca038e051cd60494721415384c6256a075c111050a04cc02480ad018a012414780010a62137ca068413268260dc9e940ad88f23bf42de820301d60312031c38106be02b49be8695304216f2022c26903b2018cb9a83810dae01120a7c111016e092cbba41478cba000415982c105c6096c2b189f90fa104ee45d837f043606fc1bc4137818e2a12098c22906c25a7a090c62d00e1045e00081090cba0b02078c253020d006610f801901d352bc021949103ea0aca00cc69b01d20d341f791f500da515485c81d7003103a688681292166515403682cf03ae127a072c37f256a5d82031c3350a7d01060ea8062805b00b4129800101ca01040888b6514ee041c07e90da81cb195413780c70bee1f9403d810916f60004072826b03aa06fc074846f08da11940d586af0cd2095419483370ffe5804285802301fa04748f2812b223903a600080c70bee27ac1e6834881cb01ec031c00102a500b603d810916f62e0c01680e5187a1ac40788117026204845e88bfb00c60ddcbff81c3061a2eac0b58bbb118a2daa031c10900f6039408b8131005a30f407886b10d5607c400089eb079a018c23780e91ef253e410f4131808204445b5411781e201ec0728655005a045c1878130822f2dec2bd810900f60394078802d187a19c432a829b0002048409882e703860c34183811704720f34031846f044225e416b8ba108222e7a08bceaf0ce2045c9ac8062822f11bc285822112f2035c16b8117174104c608486b11d5e1aac0f8829b000227ac10f83cd06924d7c28587d501ae1c049708cea8243000401096d92d3e047c3e2821e81e3042403d80e50d6200b461e867116f618fc5c1848d03aa095c13180e90af6000495d89eb043e1c941e687d526be0d22074c00102122e0c5d580e917f61afc9498137242d03a65e8800100425b642a8811f08562f0c1ef82ef222503960848b7b1706004433d8b86814302840728b39013630fa072c0a116723462035c06b24c9038600084b50a61037608389ea819f036454340c1ac3a3392055c9f5019e03447a140a9a69e03ca051c001033d02465818b60811b01ac93282d1245501ae165806a80ff0e9c1c7839305be40a203cc23f05d60bdc16f902e80ef0994387406b85924902030c023170e2ddc5318b84802f04742474013a4de4a141ce8fda801b000413b400985f60c6a000c18900021f343e387cf02761e7400486e9001a004c9b68017014601ac03b8091063201e419183f100c2462a03cc0c11f8501de2f785ed06220c8c91940618c2e191c9d6806080d7003400087cf2492002409d80010f9e06240098017006e00043e7805b83124a0200bc1d300da0eaa009c0010f9e00340c48026801b062400087cf0012004c1da800d00021f3c0c4800900261f343e3813b11ae0fec00b88d700d60c8c05580770876016a03bc3d91cbd01ae9b6806b0236235c702805a80d738046ee8de11bb2342c70181a72b69016e05a814f08a6548c206804b801e002c2d34017816a04ec02683cd2a46172c00b83e2801b00043e781890012004c09d800d26ca013405a95230e120234a508017a80e58ba009c1d32bda1c42006c18900021f3c09d800d078638d471980d911ae01e40a7400d8012004c0c480010f8e1f3c09d800d022a0244035805b11ae005c02583c6801b0624a91807700d600341ea8dee80d737c40928e58801b548c03b800b001e61fc497840d031200043e387cf0276003403581ef00b6169c0624077800204ec143406baa46002c007987f125e10340c480010f8e1f3c09d8111012202ac2a884530b4e016e1e2806b024a0f5a006c30d000100260c480010f9a1f3c09d80090fca031c26c876d00b60cbc00681f72a4618249d0807900ee0c1c0908ae880f3548c005800f0c124e8420683c30156169c229407780021f34ac782530315) (q (ReplayFast.packedGroup 6 0x401d80112d5227aa034c2e3019100ee0348001007604ec08880dc80d300ec3c080010fb2075c0e280e4807700040cf811b00d20dfc000806b0076042413b82690cba04540a3883d0d9a0f7c9b682ae80d70444c0280b6807760140348001022201ac03e86b10352063c01d407d822203c2035c06900021aea034c069000245bc4f540698766044405d4067853e09c202fc073033d014e00584b5048a014ca0680ff0769014e000820701fe05a4314841d01fe0a5c0b482ed00e101360d281f50c66107407f80b508be116ca5586ef295e0a6c70284b50185012e3ca804b0182013464d82f3243a0e8c8ef404d8f2a012c0608113194a04440898c03009a06d439280530af203e40a1831312ad013608881131806328cbe78c7d009a049c184921c809b328cbe78c7d259e216495b972f0272319a025c11f007900fe01f80ab13ea034c7a5403f81563f8201cc00f00024d64b0087da805b4fd435a400f800200e4007803f02da0b04021808500d200b201fc0010072003c01f804181d2023201fc0010072003c246822e801f00fc01c804100960c1c00080af295a003cb928010809700fc02080ff11ad0106000804b016a00e40208205041e00fc0268457088a046c5078245001e002cc3c404d807e012c02080390002083c102805e8097000401c8041041e00fc46b4041807e00e400094af00da096ca2794a1061e074c08d816110d2154400688ab07be0ec4169403f82ae0c3c01f8001015100fe01f935f002100fe01f803900021f4407f9601000209b201fc03900021f4407f846d08de0f74084830d03a6073402a94551d5e03b401f8ceb0fca2644008403f84460dd46668b8300fa164438b403983b2010201bc2fb072e22a445388cb10a620ac290808107d20bc409f80970f7500ce1ab8725028500a601b8028803313a400840139d5e05e2008c033005a004c008801903a600e40c48a24807300fca568086803300cc0168013002200f400c803f295a02fc097818900d50066016803d03120062019c02d031200440ec80330d75006600c8706806700440eb803f295a00b4009818909c500660978018805b004c008802d03ae00cca2a806d239a46e41a591c08067004401681d9002600f40198a170e0e00e4025812721a20d2c864404ba3ea0d2c8f5403983b2075c31f802b00da52a4a278eaf02c209cc516817f16f6049c109402d8022004c013806d28aa00b40c38a16805b004c01e8011004e01b4a2a802d024e00e41f291eb03a646e201cc0130022009c03694550a0e074c8eb402d805a4322019c12921920b7c86b402d87ca4382009c013002252bc01681d303b247048eb839b239900b600894af002600f401689110072087426d80328073434409391f4805b4d940088043295e0982009c01101fe0aca008c02d031200b401580110c7e0ed40098fc31c0a0f947d5803901b20004298987f150e1c2401740399c0a18fc01c83b48027000431f802b07e20c8c91b8f0f0026019a01cc0010056004e1fe8530802300f40088fd3002600b403980111fa600b4000807100721c0c7c5403980223f4c01c8fc3005a012c7db8e050056033c01680111fa600e40268fc3000201c40258fb7032e381438680b3090e1f8c0ea820a816700ac139404d9f86012c7db93591f5638140158f4303f209cc7a5404b87a24d64207403980223f4c0168e051f8600ac01c840f0c06020a01cc02d000200447e980711c0a00ac0258197000d004e317862d0c563df47db8013057e135c059401180224a0401c942f15d1012e05a80010c5a039c0cb8201288d00e601e812b082a07548e64011805a00f4026804b03fa0004316819702420f9c775802b024a04ac8648415039e03648b58201095a121c9278039002210c43f1903280731c0c8dc40078c5a02d4003841d0df600e41e4404b873a00b4015803d0c064d640258f010107000410380c506c203842e9404ba6b204940008197024202d4a17802b1c86039c02587030105039e0008121016a1bec041d40d292501361f38029009a019e9b2833a809b00b400085311e4a0ed401583fc805b00b401ac3a9072a00d4026806725020f847e94067864a0bdc7e1404d87520e5401a83c11f9500d601a815701e602d49ac4035833e00d2016c02d04da0424015803d0472515c026806707be03f41f5812d01d63f4c1338e051fb2055ca4e82dd2bbe17b47ba8fdb0fa213f40d8876d02de185c3898dcf1ba2162433982830e75019e13681091f964a341e5808124ca2e0caef81b10dd60fda016c02d07a2053c1a4402d821208d47e592650242020407f802c807b00f489980ff007a44cc0a9808322720fbc19280672241020e04181712242039c89a834d026a44a2073c03d031244ca041c03d226606247b9913507e60562033c2b31ee500f60af803d2242019c301808322520e749d08f728107019c01e91211cd639b4316961f1ee60f8489a80010246020c37d83c68107019c316803d224239b4735961f1ee60f8489a8001032e048c246913f00961c0c0e58011281a43ec2189002809702d43869523088a012c2b24067807a448489c832307363dcca579128807b019c05a8083076e123473582df07ce03dc89a8f730c5a000401e83a100e1019e073816a80cb019c032416b87ce3dca0afc0e71ee60c8c1f3913902b3) (ReplayFast.packedGroup 6 0x5bfc346403d803204440518cb080435b640104035844a009a010c021023e029c01e401982ca00ec01a8019021a0634b19824d0ce2002c6098cfb199e5eb463b40198016059401a835f0076304c67c97c7199e098c00c931d070660dc0cf9805074a0b9ca2480410182041200cc00b007633e460997c7199e06e495b80ff0086004400c875b120e60a403786e30129010e005803b19f633e460997c7199e06e495b8c772e3e010408a4019803207ec646981100450106131841d01fe02d40cf98051d623abc008893f2b2100d60b2800b0076304c62f809b006a217c01cc847064100d61ab9771004500ce0a2803880630eec08e8afa804f03f4018400b80662ddc0058111006a20140a5800b0076008c09b8026806b2e2401a800b021a04445c3815516b100d65bb8033804600d40058b7b0066000409b8040806700cc5c240278006002c5bd802f023a0e440134041823a03f492040358046010c0208b8706ee00d2021c033008600d41b98b752db22e12021c03317ee0004b6c802117862dfc08f82ef0a1a044c007911280832fec03080358006002c5bd8057170500ce001800b16f62e0c01980348073227400a403580d600d2019c7ed0066008a01acbed006725145c3800300161f042908b7b17060474123834480630474013c247246d006e020815a8017067c011800b071a00ac00d95f500e603fc20e80b50112522cac884b50172025cb9a80532799006e039802b083a02d400d814509ca004200dc00b071a006c5b7808725fe229442d8208803703fc15e400b80162ddc01d8b8500362dfc088802316b2539c5c39633036a00cc5b7401b833e00ac0c48011023213a427082e90189002e0058b7700362e24001811b170660dc9b58631007602d41788131083a067c36c802716fe5a9c08f842b1cba05f2013d837003b13ac008401b80762e12005cb7700762014005801100334fb400c83dd09de00ac0554019a7da07d449f802b0149004e00e8c8c801700c402540038006008a003c035076a50340fe40038006001c1348164800f004c005810903fa006400980070cb2000c01c8109033207640e8801b090a174c37d8027031a0f4c35a8a8b005b5aa400840278006059200dc007000601140b240198236004c00580070cb2000c01c810900e6006c13b819f047604540cc81d903a2110418282a100fe00b4024804500a9004e00386530212004c12d80348027001c084801303ae00d2009c0fd002213a48e9400b8236001c329800326b24fbca0680b50016017400c83e3013a107400980648033046c00393590ca6196414d801904d2068c75780828033001c9ac80b50ca657d40a0805e800f001c0218109004e01b400c804e80db03f4003804302120e1a02ac03901420b1c1cc85350109013e08d80070086000c01c810900e609dc064805500da096c0b08079294261b403b80a107321cb415b40438236042415994af0086013a003c109000e00d601a801109d201ca003c1090769000e08d8109000e3a7c13b958f2a8a000c303800580e600442748004800f0124003400583120012056c0c7021502ae05a8148814b02d41d6409781fe08f2048c0ff09d9023e01d8162809700ec025408d80760e22001c1450005022605a824280fb03fcb8b406581fe524a02ec6a104ca601a024c1090da64f9c08d9783015201f403984e7090a5b4c1948241044a4aa43c186e703820194047402580021f62003c08d004a020406b8049004603f402e8501012e0d9c04480070121025e6478a2b1919001e01280d70092008c052809725fe22a442388a511ba627c01580fd0102001c1db80ab035e03bc74484cb05ce02b40d682750b9102ae08d808101ae0514084809308ae035405e9015078e03ca003c11b004a035c0248023014a025c97f88a9108e229495c989f01fa02040a281090156024c06a80bd202a001c02a815c8157035c0248109035e117407786711d1224b406f40a58046009406b8049021209941b58089012221d4379949d0419025e62f8a2b18c102466688a2b199d02260848427023a0fb4112923680bb035c02481110056008c07e808d004a020408486e9196a32c45068cb3012e31fc1b3809118d2029464982ff04ea17240448c51102a017465440898222035c0248cb1028a55a41ac8ca9011203140998551096a0bb2052c5770e5a03f417980990ec2211449c893b29ae159c2a092b711ba4ae418a84c50e2a2024ba9811d077a2132048c111004603f406b80491962025c63f85770e5a00ac12f809119260bcc1488761014a043c053856701de31440f680f50da227943468aea812306841c28a6d068602449af8073003645bc7d740978aee0be407d88af25a604fa046c0d7009204441b88313063a008c07e802b011a32d46588cb306f60df4044872d29d2324c6348551129e223c0488aa118fd02460d0836706860bfc13a81f302022972046c0d700920ddc5548b15160233f417d85530a961d5c5368c908093046c084800101e5009608880250092021e5bb806186ee2e22024c11b0222035c08480f3000214c440d8060804b00e40888b87004a2dda01cc11b009200e200ec54b003900965c28a2b004900e6000800f0cba004401c87d926be0232042c71b01222dea03ed78302c901aeb458ed68077003c088806b283600ec992801080d7))) (q (ReplayFast.packedGroup 6 0x22dc12e973500f60134159401780d20b8c0fa9888801f000c0888003001e0d8cbf4802c801f004c00083eb004600340048199001e0b9c01a807103a261b41558015991e539c600400f80020fac011800d012a00240cc8003001e30041848036801f000401183eb00f6000c07c8eb5004a0d6c1ab8851191e318442d83090a66024c568400d800200f4a73804e8013004c00081990046000c14182f901f61ccc35a90bd03b20c0c86f82f1007a171c02440038002040c0068023000600240078015007a013c0108039028a0d9c515806f04ea0ddc04180410d52012a007c001008a003465980031952008c396809b2ea6254446a82330012040c60283670a42003c07781af0126047421c400f800232cc396809b2ea6253c46f8ca9023a132a004c0010006008c290800d001e32cc63f8ca901f604742664003801a000c0118009001f0054027854b00850026000800d0006008c2908cb318fe01142bb82f905e211d2001c001004600340818003001230540078c048013537c004800100461484831848d00760204015400980120d940184003800200241b2810305f63014a6f801700020bec0818c0529be000c02240098002008c006810300662ff460a8c05001200f2001c0010026008c2908081006a025400193ef027a00aa019c0010066008c290803f01023f2a01fd4df00774e3400840398002013c0228835009100ce1b38031a9be005e0c48073002213a49c681fd008e0ed200ac001012a02041f582fb006a00ac0ec8036801f61bcb21400d8046003c0b2801506d20034aa2958f0ce21c9400b8033007200ec0188c968077000417d958f0e4a008c290803b19a61d844a1403b8062008a01cc0010a4232a40228cb50aea08cc64982f30ec20dec1a8809929c603bc49d854303fd00ce009958f0e825514303814506d21f9459e8033012e0d0200bc00102ca563c39295450ce2008c290800f001a00e4654804518d232d411995070a86150400b4039800200540b2958f0e4a55140118521001e003417d8397114e214c41587bb0c7e00fc01c803b043217ac17f902701de00dc029813e80770bfc8d540398026563c3a095450076021c04b803923561d74246806700da0e7a01fd58f2a8a05141b487e5071600fc01d8085235619a49c4403fab1e55143038299000a482a007c00102ca00541b4800d2b1e08ac11380230e4a1d043a48521007e0bec4a18757001d00fe000954519520114649823305e600dc01c803b0432019c1cf4037856a480200ac16500020054011803f006e010a01fc001002a0bec011803f063a1a2201fc0010a420204280401580460034654836f0061003600680150206301200ac00105f60e5c4538853002900e68e981892399009600083eb004900d6000809505e2016c9464031805e00d2015c2ad1f85005600080150021009e75783a31d750096040813e803711e4ae54019a2de004200ac10f00c5004e3ce8000801f1b7cb4f400180320e340b2800f000200363f28145018a107405a958f033e01849d980108003000400c80131602003467c801500ea317a009c00119f2000400780190fce0514062801518be006ca1d809105aa146c009401b801a000400c8b1700e90056000800f003201f4028867100462c5c492400f8032003400780011942333c00a8c1306e6015c67c836f0035003e0008ccf002a304c0078367001a006e119803500450056000800d003201e418f818106e22c0462f824f19f1003e00d8001003200341c68ccf0466005467c816716020ae40078026802b000400c800d00ae060458b80151825006e000800d0032333c62f831f00de006c6098cf906e209fc580401b801a08cc00c92ff0cfe017c45288a911a2211c416843900ba0fc437c400f801a0254007808105663f0a007c01100320e342e88189028a035c0158081007211ac0a64001804a00442e880110002003c00d942f13d5009600c8025028a035c000838d0056027c01f8031007211ac008403f807e0d2204fc01b002100fe4888116804b251400c401b801e000400d935f0049002e01f800a806f00dc005406380c6002a001c003024102760a8800a80e3000c038409b8006076a017c003005d025e00180ac812b0fa400540818102002a047c003045102260018762810f000ca15408580062bd2041c003162501fec12800a80b301640054079ad7a002a03bc0cd001501be4a6800a80db046cb15406bad06002a032c003011d018608d938280bf027c005405d81b6002a02ac0d10015014e069800a809f000c67a404b800633da024c003193d01160018cae8087000c64540418006317201ec003182100ee001826a8043000c666400d80320034010403980160204008855122de0f7c1564031823600041c680a8801b028c1c681650236002c0018ccd0046003467a894d18ba00041c6836b0152123401a400d8236003424680428043000c679401980060064010803b19e500860b280030032044465740198016000c00c8111196228340108cb5007a32a424c8039008231a435f837d008632cc0ed857b0cf24b5ca83892112460c5c1aa8543256e221c0f588d1257208c440484350fde46940184039801632a424c803900871f04013c027004500e60058ca918a2027c659954300722542020c01506d6044412b89e501c606141869441054a) (q (ReplayFast.packedGroup 4 0xd7417e819304ea0054b6081b313ed0056001800d1ca6064c30782fd052609d41ae8111001206343a08217002a005c4f1801900b2062403b4019a0e2022c05840178012000c30880270312016200ac01306fe50cc00d9474800b001400a40118002004c17c8023000600340888c01002203e4131825d018e06340da83631c860194303875100c2107c571400580020be40118003001a04440048005180203e40408f62800b0b9c006800900060d7472990ef0c1e646c0468004802b0b9c001837f1de2003c008c00105f2008c00181110029003e45d8002801b00340838111000500360018111001e01cc006400f8026003c14f94570546003400480170e920224001800f28ae00340048011155613a4046834e802f004c040800930da01c401481891f85003e009800d0006003c00b808f00e218bc4fb8aab0021005e000801d0b61003e1848002801b000404083eb1f9600260098003001e098c0e981bd03ae00b41bf800926960b84c15916f0042003435a95b7031a1904032400d8002000c0da822d046e13a40c482e4801300b400781c90006098c04e80170f1e008c0cc8193003206d4004800d191e31340358c008033004c35a85cd06c6032a00bc0130032000c007825d2e6a075c2ef8016803300b49bd80188043000c007809d04c6) (ReplayFast.packedGroup 3 0x11800700021484002818900060034004808100163d72003c0050312003400489ea800b00340048005001e082a002c007000a00249f680811f860914017400f800e000c00483a300fd001e004800680170c2400a400580060dfc0068111000a003c00882fd032661dc009800d001227ac0c4800a80270854c6b40118002003c0118521000600340048011002a005c00783a300050016002800f801e008c00a8081001a00247b14005800a000c00983a30002008c00a8521001a002400180179eaa42dc0c490b500a601547f4801f209d0056001811107fd004e0008013000a008c2908003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37244 : (runProg 6 (evenMask 217) (s37244,get4 s37244 0) p37244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h100 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3208 u128 128),Z6927,(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),(R (R Z4202 u15 15) u79 79),(R (R Z7711 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1833,(R (R Z5060 u15 15) u79 79),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6020,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3531,(R (R Z7172 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1304,Z4364,(R (R Z7807 u64 64) u128 128),Z1304⟩,⟨(R u103 Z2024 103),(R (R (R Z5237 u15 15) u79 79) u100 100),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2751,Z6420,Z2751,Z2751⟩⟩,⟨⟨Z502,Z3767,(R Z7332 u24 24),Z502⟩,⟨Z1443,Z4602,Z1443,Z1443⟩,⟨Z2240,Z5430,Z2240,Z2240⟩,⟨Z2876,(R (R Z6598 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4010 u72 72) u100 100),(R Z7570 u24 24),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),(R Z5653 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,(R Z6819 u24 24),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z6984,(R u65 Z30 65)⟩,⟨Z1143,(R (R Z4220 u15 15) u79 79),Z7734,Z1143⟩,⟨(R u109 Z1906 109),Z5098,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6184,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3613,Z7224,Z267⟩,⟨Z1350,Z4462,(R (R Z7845 u64 64) u128 128),Z1350⟩,⟨Z2050,(R (R Z5255 u15 15) u79 79),Z2050,Z2050⟩,⟨Z2776,(R Z6469 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R Z562 u76 76),Z3826,(R (R Z7361 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R Z4660 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2258 12),(R Z5493 u106 106),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u113 Z2939 113),Z6656,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4039 u72 72),(R Z7636 u24 24),(R u84 Z967 84)⟩,⟨(R u80 Z1646 80),(R Z4815 u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2435,(R (R Z5754 u100 100) u106 106),Z2435,Z2435⟩,⟨Z3055,Z6842,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,Z7011,(R u65 Z64 65)⟩,⟨Z1184,(R (R Z4241 u15 15) u79 79),(R (R Z7753 u64 64) u128 128),Z1184⟩,⟨Z1951,Z5164,Z1951,Z1951⟩,⟨Z2633,(R (R Z6229 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3649,Z7248,(R (R Z322 u15 15) u39 39)⟩,⟨Z1382,(R Z4515 u100 100),Z1382,Z1382⟩,⟨Z2151,(R (R (R Z5274 u15 15) u79 79) u100 100),Z2151,Z2151⟩,⟨Z2802,Z6516,Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3863,(R (R Z7396 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z4712,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),(R Z5570 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,Z6723,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1023 84),Z4142,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u84 Z1023 84)⟩,⟨Z1735,(R Z4846 u72 72),Z1735,Z1735⟩,⟨(R u49 Z2492 49),(R Z5799 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3082,Z6861,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z7089,(R u1 Z102 1)⟩,⟨Z1236,Z4327,Z7776,Z1236⟩,⟨Z1975,(R (R Z5220 u15 15) u79 79),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6276,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3712,(R (R Z7282 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1410,(R (R Z4562 u100 100) u106 106),Z1410,Z1410⟩,⟨Z2219,(R (R Z5298 u15 15) u79 79),Z2219,Z2219⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨Z722,Z3886,Z7520,Z722⟩,⟨(R u93 Z1529 93),(R Z4757 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),(R Z5615 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3006,Z6760,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1039 84),Z4175,Z7688,(R u84 Z1039 84)⟩,⟨Z1811,(R (R Z4869 u72 72) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2517 113),Z5980,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3233 u64 64),Z6948,(R u1 Z18 1)⟩,⟨Z1122,(R (R Z4207 u15 15) u79 79),Z7716,Z1122⟩,⟨Z1837,(R (R Z5064 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6040,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,Z7179,(R u65 Z221 65)⟩,⟨Z1321,Z4414,Z7820,Z1321⟩,⟨(R u103 Z2028 103),(R (R Z5242 u15 15) u79 79),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3774,(R Z7337 u24 24),(R (R Z509 u76 76) u106 106)⟩,⟨(R u84 Z1450 84),Z4607,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2244,Z5455,Z2244,Z2244⟩,⟨(R Z2887 u128 128),Z6608,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4016 u72 72),(R (R Z7587 u64 64) u128 128),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),(R Z5668 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3042,(R Z6825 u24 24),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z35,Z3331,Z6992,Z35⟩,⟨Z1147,(R (R (R Z4228 u15 15) u79 79) u106 106),Z7739,Z1147⟩,⟨Z1930,(R Z5117 u100 100),Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z6192,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3617,(R Z7230 u24 24),Z290⟩,⟨Z1356,(R Z4476 u100 100),Z1356,Z1356⟩,⟨Z2070,(R (R Z5259 u15 15) u79 79),Z2070,Z2070⟩,⟨Z2780,(R Z6484 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z569 12),Z3830,(R (R Z7369 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),(R Z4666 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2262 12),(R Z5522 u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2950,Z6680,Z2950,Z2950⟩⟩,⟨⟨(R u84 Z971 84),(R Z4046 u72 72),(R Z7641 u24 24),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5768 u100 100) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3062,Z6846,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,(R (R Z7030 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1193,(R (R Z4246 u15 15) u79 79),(R (R Z7758 u64 64) u128 128),Z1193⟩,⟨Z1960,Z5182,Z1960,Z1960⟩,⟨(R Z2651 u20 20),Z6238,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z345 103),Z3654,(R (R Z7256 u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1391,Z4520,Z1391,Z1391⟩,⟨Z2159,(R (R Z5279 u15 15) u79 79),Z2159,Z2159⟩,⟨(R u103 Z2816 103),Z6528,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3873,Z7492,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z4718,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2310 45),Z5580,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2990,Z6738,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1027 84),Z4147,(R Z7663 u24 24),(R u84 Z1027 84)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z4850 u72 72),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2505 49),(R Z5839 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3092,Z6867,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R Z7107 u24 24),(R u65 Z116 65)⟩,⟨(R u84 Z1245 84),Z4334,(R (R Z7786 u64 64) u128 128),(R u84 Z1245 84)⟩,⟨(R u103 Z2007 103),(R (R Z5224 u15 15) u79 79),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2714 113),(R (R Z6289 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,Z7307,(R u65 Z447 65)⟩,⟨Z1414,(R Z4568 u100 100),Z1414,Z1414⟩,⟨Z2224,(R (R Z5302 u15 15) u79 79),Z2224,Z2224⟩,⟨Z2840,(R (R Z6565 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R (R Z3982 u15 15) u72 72) u79 79),Z7525,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1533 93),(R Z4765 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z5620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,Z6769,Z3016,Z3016⟩⟩,⟨⟨(R u29 Z1044 29),Z4182,Z7695,(R u29 Z1044 29)⟩,⟨Z1821,(R Z4875 u72 72),Z1821,Z1821⟩,⟨Z2522,Z5992,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6906,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3255,Z6957,(R u65 Z22 65)⟩,⟨Z1131,(R (R Z4211 u15 15) u79 79),(R (R Z7722 u64 64) u128 128),Z1131⟩,⟨Z1841,(R (R Z5069 u15 15) u79 79),Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3568,Z7185,Z244⟩,⟨Z1328,Z4434,(R (R Z7826 u64 64) u128 128),Z1328⟩,⟨Z2042,(R (R Z5246 u15 15) u79 79),Z2042,Z2042⟩,⟨Z2768,(R Z6449 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z515 12),Z3799,Z7345,(R u12 Z515 12)⟩,⟨(R Z1462 u76 76),Z4616,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2248,(R Z5472 u100 100),Z2248,Z2248⟩,⟨(R Z2892 u128 128),(R (R Z6628 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z926,(R Z4028 u72 72),(R (R Z7611 u64 64) u128 128),Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4803 u72 72) u100 100),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z5677,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3046,Z6831,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z6996,(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),(R (R Z4233 u15 15) u79 79),Z7743,(R Z1170 u24 24)⟩,⟨Z1940,Z5139,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z6200,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3632,(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1360,Z4499,Z1360,Z1360⟩,⟨(R u45 Z2089 45),(R (R Z5265 u15 15) u79 79),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2784,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z579 12),Z3852,Z7375,(R u12 Z579 12)⟩,⟨(R u93 Z1488 93),(R Z4671 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5531,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z2961,Z6704,Z2961,Z2961⟩⟩,⟨⟨Z988,(R (R Z4123 u15 15) u79 79),(R Z7645 u24 24),Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4827 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),(R Z5776 u100 100),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3072,Z6850,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z7044,Z88⟩,⟨Z1198,(R (R Z4251 u15 15) u79 79),(R (R Z7767 u64 64) u128 128),Z1198⟩,⟨Z1966,(R (R Z5211 u15 15) u79 79),Z1966,Z1966⟩,⟨Z2659,Z6253,Z2659,Z2659⟩⟩,⟨⟨Z360,Z3672,(R (R Z7264 u64 64) u128 128),Z360⟩,⟨Z1400,Z4539,Z1400,Z1400⟩,⟨Z2197,(R (R Z5283 u15 15) u79 79),Z2197,Z2197⟩,⟨Z2820,Z6534,Z2820,Z2820⟩⟩,⟨⟨(R Z694 u16 16),Z3877,(R Z7502 u24 24),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z4727,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5586,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2996 u106 106),Z6751,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4152 u100 100),(R Z7668 u24 24),(R u84 Z1031 84)⟩,⟨Z1765,(R Z4857 u72 72),Z1765,Z1765⟩,⟨(R u113 Z2509 113),(R Z5850 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3099 u128 128),Z6872,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7120,(R u65 Z126 65)⟩,⟨(R u29 Z1260 29),(R Z4343 u106 106),Z7797,(R u29 Z1260 29)⟩,⟨(R u103 Z2011 103),(R (R Z5229 u15 15) u79 79),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2734,(R Z6356 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z460 12),Z3758,Z7311,(R u12 Z460 12)⟩,⟨Z1420,(R Z4579 u100 100),Z1420,Z1420⟩,⟨Z2231,(R (R Z5306 u15 15) u79 79),Z2231,Z2231⟩,⟨Z2852,Z6572,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z3991 u72 72),(R (R Z7538 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z5633 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z6773,Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1077 93),Z4188,Z7699,(R u93 Z1077 93)⟩,⟨Z1825,(R Z4895 u72 72),Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6000,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),Z6910,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3261 u128 128),(R Z6974 u24 24),(R u65 Z26 65)⟩,⟨Z1137,(R (R (R Z4216 u15 15) u79 79) u100 100),Z7730,Z1137⟩,⟨(R u45 Z1879 45),Z5088,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2578 49),Z6170,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z259,Z3589,Z7206,Z259⟩,⟨Z1337,Z4451,(R (R Z7832 u64 64) u128 128),Z1337⟩,⟨Z2046,(R (R (R Z5251 u15 15) u79 79) u106 106),Z2046,Z2046⟩,⟨Z2772,(R Z6460 u24 24),Z2772,Z2772⟩⟩,⟨⟨Z558,Z3813,Z7353,Z558⟩,⟨(R u29 Z1471 29),(R Z4652 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,Z5479,Z2253,Z2253⟩,⟨(R u113 Z2927 113),Z6648,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4034 u72 72),(R (R Z7632 u64 64) u128 128),(R Z958 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4810 u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2411 109),Z5701,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,(R (R Z6838 u64 64) u128 128),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7004,(R u1 Z44 1)⟩,⟨Z1177,(R (R Z4237 u15 15) u79 79),Z7748,Z1177⟩,⟨Z1947,(R Z5158 u106 106),Z1947,Z1947⟩,⟨(R u113 Z2616 113),Z6210,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3639,Z7242,Z298⟩,⟨Z1369,Z4506,Z1369,Z1369⟩,⟨(R u109 Z2128 109),(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2791,Z6504,Z2791,Z2791⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3858,(R (R Z7387 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1492 93),Z4692,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),(R Z5549 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2966,Z6714,Z2966,Z2966⟩⟩,⟨⟨(R u84 Z1019 84),Z4136,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u84 Z1019 84)⟩,⟨Z1723,(R Z4835 u72 72),Z1723,Z1723⟩,⟨(R u80 Z2479 80),(R Z5785 u100 100),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3077 u64 64),Z6856,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R Z7083 u24 24),(R u1 Z92 1)⟩,⟨Z1229,Z4319,Z7771,Z1229⟩,⟨Z1971,(R (R Z5216 u15 15) u79 79),Z1971,Z1971⟩,⟨(R u84 Z2667 84),Z6264,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3679,Z7274,(R (R Z378 u16 16) u24 24)⟩,⟨Z1406,Z4547,Z1406,Z1406⟩,⟨Z2211,(R (R (R Z5294 u15 15) u79 79) u106 106),Z2211,Z2211⟩,⟨(R u103 Z2827 103),Z6541,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z709 80),Z3881,(R Z7509 u24 24),(R u80 Z709 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z5605,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,Z6755,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4162 u106 106),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u84 Z1035 84)⟩,⟨(R Z1791 u39 39),(R (R Z4864 u72 72) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z5964,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3103 u128 128),(R (R Z6882 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R (R Z7151 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z4356,(R (R Z7802 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R (R Z5233 u15 15) u79 79),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2745,(R Z6404 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u12 Z472 12),Z3762,Z7318,(R u12 Z472 12)⟩,⟨(R u12 Z1429 12),(R Z4587 u100 100),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2236,(R (R Z5310 u15 15) u79 79),Z2236,Z2236⟩,⟨(R (R Z2866 u24 24) u64 64),Z6580,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4000 u72 72),(R (R Z7560 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z4774 u15 15) u72 72) u79 79) u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z5642,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3031,Z6809,Z3031,Z3031⟩⟩,⟨⟨Z1095,(R (R Z4198 u15 15) u79 79),Z7706,Z1095⟩,⟨Z1829,(R Z4902 u72 72),Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6006,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3202,(R Z6920 u24 24),Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3209,(R (R Z6931 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z1119 u24 24),(R (R Z4203 u15 15) u79 79),Z7712,(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z5061 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6024,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3533,(R Z7176 u24 24),(R Z164 u20 20)⟩,⟨Z1307,Z4374,(R (R Z7811 u64 64) u128 128),Z1307⟩,⟨(R u103 Z2025 103),(R (R Z5238 u15 15) u79 79),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2752,Z6424,Z2752,Z2752⟩⟩,⟨⟨(R Z506 u76 76),Z3769,(R Z7333 u24 24),(R Z506 u76 76)⟩,⟨(R u84 Z1444 84),Z4603,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z5434,Z2241,Z2241⟩,⟨Z2879,(R (R Z6600 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4011 u72 72) u100 100),(R Z7573 u24 24),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z5660,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,(R Z6820 u24 24),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z6985,(R u65 Z31 65)⟩,⟨Z1144,(R (R (R Z4225 u15 15) u79 79) u106 106),Z7735,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5099,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2589 49),(R Z6186 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3614,(R Z7227 u24 24),Z281⟩,⟨Z1353,Z4463,(R (R Z7847 u64 64) u128 128),Z1353⟩,⟨(R u103 Z2058 103),(R (R Z5256 u15 15) u79 79),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2777,(R Z6472 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3827,Z7362,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),(R Z4662 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2259,Z5505,Z2259,Z2259⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z968 84),(R Z4040 u72 72),(R Z7637 u24 24),(R u84 Z968 84)⟩,⟨(R u80 Z1649 80),(R (R Z4816 u72 72) u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2456 u64 64),(R Z5757 u100 100),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3056,Z6843,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R (R Z7015 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1186,(R (R Z4242 u15 15) u79 79),Z7754,Z1186⟩,⟨Z1953,(R Z5172 u106 106),Z1953,Z1953⟩,⟨Z2645,(R (R Z6230 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R Z323 u39 39),Z3651,Z7249,(R Z323 u39 39)⟩,⟨Z1383,(R Z4516 u100 100),Z1383,Z1383⟩,⟨Z2156,(R (R (R Z5275 u15 15) u79 79) u100 100),Z2156,Z2156⟩,⟨Z2805,Z6517,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3864,(R (R Z7397 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z4714,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),(R Z5571 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2983,(R (R Z6730 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1024 84),Z4143,(R Z7660 u24 24),(R u84 Z1024 84)⟩,⟨Z1736,(R Z4847 u72 72),Z1736,Z1736⟩,⟨(R u49 Z2495 49),(R Z5800 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3086,(R (R Z6862 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7091,(R u1 Z103 1)⟩,⟨(R u84 Z1238 84),(R Z4330 u100 100),Z7779,(R u84 Z1238 84)⟩,⟨Z1976,(R (R Z5221 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2705,Z6280,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z440 65),Z3713,(R (R Z7289 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1411,(R (R Z4563 u100 100) u106 106),Z1411,Z1411⟩,⟨Z2220,(R (R Z5299 u15 15) u79 79),Z2220,Z2220⟩,⟨(R u103 Z2832 103),Z6556,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z819 80),(R Z3978 u72 72),(R (R Z7521 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),(R (R Z4758 u72 72) u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),(R Z5616 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3008,(R (R Z6763 u64 64) u128 128),Z3008,Z3008⟩⟩,⟨⟨(R u84 Z1040 84),Z4178,Z7689,(R u84 Z1040 84)⟩,⟨(R Z1815 u100 100),(R Z4872 u72 72),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2518 113),(R Z5984 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6903,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u64 64),Z6949,(R u65 Z19 65)⟩,⟨Z1125,(R (R Z4208 u15 15) u79 79),(R (R Z7717 u64 64) u128 128),Z1125⟩,⟨Z1838,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z6060,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,Z7180,(R u65 Z226 65)⟩,⟨Z1322,Z4418,Z7821,Z1322⟩,⟨(R u103 Z2029 103),(R (R Z5243 u15 15) u79 79),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2762,Z6444,Z2762,Z2762⟩⟩,⟨⟨(R Z510 u106 106),Z3793,(R (R (R Z7342 u24 24) u64 64) u128 128),(R Z510 u106 106)⟩,⟨Z1452,Z4608,Z1452,Z1452⟩,⟨Z2245,(R Z5464 u100 100),Z2245,Z2245⟩,⟨(R Z2888 u128 128),Z6612,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4022 u72 72) u106 106),Z7589,(R u84 Z923 84)⟩,⟨(R Z1604 u79 79),(R Z4799 u72 72),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2365 109),(R Z5669 u100 100),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3043,(R (R (R Z6828 u24 24) u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z6993,(R u1 Z36 1)⟩,⟨Z1148,(R (R Z4230 u15 15) u79 79),(R (R Z7740 u64 64) u128 128),Z1148⟩,⟨Z1931,Z5118,Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z6193,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,Z3618,(R Z7231 u24 24),Z291⟩,⟨Z1357,Z4492,Z1357,Z1357⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R (R Z5261 u15 15) u79 79) u106 106),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2781,(R Z6488 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z573 12),Z3835,Z7371,(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),(R Z4667 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2274,Z5526,Z2274,Z2274⟩,⟨Z2952,(R (R Z6686 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z972 84),(R Z4047 u72 72),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5770 u100 100) u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3066,(R (R Z6847 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,Z7039,(R u65 Z69 65)⟩,⟨Z1195,(R (R Z4247 u15 15) u79 79),Z7760,Z1195⟩,⟨Z1962,(R (R Z5208 u15 15) u79 79),Z1962,Z1962⟩,⟨(R Z2652 u20 20),Z6244,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3656,Z7257,(R (R Z347 u72 72) u79 79)⟩,⟨Z1394,(R Z4526 u106 106),Z1394,Z1394⟩,⟨Z2160,(R (R Z5280 u15 15) u79 79),Z2160,Z2160⟩,⟨Z2817,(R (R Z6530 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z671,Z3874,Z7495,Z671⟩,⟨(R u29 Z1502 29),Z4719,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),Z5582,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2993 u106 106),(R (R Z6747 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u84 Z1028 84),Z4148,(R Z7664 u24 24),(R u84 Z1028 84)⟩,⟨(R Z1761 u100 100),(R (R Z4852 u72 72) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2506 113),(R Z5840 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3093,(R (R Z6868 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R Z7108 u24 24),(R u65 Z117 65)⟩,⟨(R Z1251 u72 72),Z4335,Z7788,(R Z1251 u72 72)⟩,⟨(R u103 Z2008 103),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2719 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,(R Z7308 u24 24),(R u65 Z452 65)⟩,⟨(R u12 Z1416 12),(R Z4574 u100 100),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,(R (R Z5303 u15 15) u79 79),Z2225,Z2225⟩,⟨Z2841,(R (R Z6566 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R Z7530 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1534 93),(R Z4766 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z5621,Z2329,Z2329⟩,⟨Z3018,Z6770,Z3018,Z3018⟩⟩,⟨⟨(R u29 Z1057 29),Z4183,(R (R Z7696 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨Z1822,(R (R Z4886 u72 72) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z5994,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6907,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3258 u128 128),(R (R Z6958 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1132,(R (R (R Z4213 u15 15) u79 79) u100 100),Z7724,Z1132⟩,⟨Z1842,(R (R Z5070 u15 15) u79 79),Z1842,Z1842⟩,⟨Z2575,(R (R Z6100 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z247,Z3569,(R (R Z7187 u64 64) u128 128),Z247⟩,⟨Z1329,Z4436,(R (R Z7829 u64 64) u128 128),Z1329⟩,⟨Z2043,(R (R Z5247 u15 15) u79 79),Z2043,Z2043⟩,⟨Z2769,(R Z6451 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z522 12),Z3800,Z7346,(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z4618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2249 12),(R Z5474 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2895 49),Z6630,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z927,(R Z4030 u72 72),(R (R Z7617 u64 64) u128 128),Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4804 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z5694,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,Z6832,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,(R (R Z7000 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),(R (R Z4234 u15 15) u79 79),Z7745,(R Z1171 u24 24)⟩,⟨Z1943,(R Z5148 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6202,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3633,Z7238,(R Z295 u72 72)⟩,⟨Z1363,Z4502,Z1363,Z1363⟩,⟨(R u45 Z2090 45),(R (R Z5266 u15 15) u79 79),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2785,Z6496,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z580 12),Z3854,(R (R Z7376 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),(R Z4672 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5541,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z2962,(R (R Z6706 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4124 u15 15) u79 79),(R Z7646 u24 24),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4828 u72 72) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,(R Z5777 u100 100),Z2472,Z2472⟩,⟨(R Z3074 u64 64),Z6851,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z7054,(R u1 Z89 1)⟩,⟨Z1199,(R (R Z4252 u15 15) u79 79),(R (R Z7768 u64 64) u128 128),Z1199⟩,⟨Z1967,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1967,Z1967⟩,⟨(R u84 Z2661 84),Z6256,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z366,Z3674,Z7266,Z366⟩,⟨Z1401,Z4542,Z1401,Z1401⟩,⟨Z2198,(R (R Z5284 u15 15) u79 79),Z2198,Z2198⟩,⟨(R u103 Z2821 103),Z6536,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z695 u16 16),Z3878,(R Z7503 u24 24),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z4730,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z5587,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2997 u106 106),(R Z6752 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u84 Z1032 84),Z4154,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u84 Z1032 84)⟩,⟨(R Z1786 u39 39),(R (R Z4859 u72 72) u100 100),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2510 113),Z5861,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3100 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7121,(R u65 Z127 65)⟩,⟨(R u29 Z1266 29),(R Z4344 u106 106),Z7798,(R u29 Z1266 29)⟩,⟨(R u103 Z2012 103),(R (R Z5230 u15 15) u79 79),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2736,Z6360,Z2736,Z2736⟩⟩,⟨⟨(R u12 Z463 12),Z3759,Z7314,(R u12 Z463 12)⟩,⟨(R u12 Z1423 12),(R Z4580 u100 100),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2232,(R (R Z5307 u15 15) u79 79),Z2232,Z2232⟩,⟨(R (R Z2862 u24 24) u64 64),Z6573,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3992 u72 72),(R (R Z7545 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),(R Z5634 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3028,(R (R Z6778 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4194 u15 15) u79 79),Z7703,(R u93 Z1082 93)⟩,⟨Z1826,(R Z4899 u72 72),Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z6001,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),Z6911,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3263,(R Z6975 u24 24),(R u65 Z27 65)⟩,⟨Z1139,(R (R Z4217 u15 15) u79 79),(R (R Z7731 u64 64) u128 128),Z1139⟩,⟨(R u45 Z1880 45),Z5091,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2579 49),Z6172,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z3591,Z7209,Z261⟩,⟨Z1341,Z4452,Z7840,Z1341⟩,⟨Z2047,(R (R Z5252 u15 15) u79 79),Z2047,Z2047⟩,⟨Z2773,(R Z6462 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3821,Z7354,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1472 29),(R Z4655 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2254,Z5480,Z2254,Z2254⟩,⟨(R u113 Z2928 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4035 u72 72),(R Z7633 u24 24),(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),(R Z4811 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5714 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3051,Z6839,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R (R Z7008 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1181,(R (R Z4238 u15 15) u79 79),Z7749,Z1181⟩,⟨Z1948,Z5159,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3641,Z7244,(R Z299 u72 72)⟩,⟨Z1370,Z4510,Z1370,Z1370⟩,⟨(R Z2133 u106 106),(R (R (R Z5271 u15 15) u79 79) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2792,Z6506,Z2792,Z2792⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3859,Z7389,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1493 93),Z4704,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R Z5550 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2970,(R Z6719 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u84 Z1020 84),Z4138,(R Z7652 u24 24),(R u84 Z1020 84)⟩,⟨Z1724,(R Z4836 u72 72),Z1724,Z1724⟩,⟨(R Z2482 u128 128),(R Z5788 u100 100),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3078 u64 64),Z6857,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7084,(R u1 Z99 1)⟩,⟨Z1231,Z4322,Z7773,Z1231⟩,⟨Z1972,(R (R Z5217 u15 15) u79 79),Z1972,Z1972⟩,⟨(R u84 Z2669 84),Z6268,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3707,(R (R Z7277 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1407,Z4550,Z1407,Z1407⟩,⟨Z2212,(R (R (R Z5295 u15 15) u79 79) u106 106),Z2212,Z2212⟩,⟨Z2828,Z6544,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z710 80),Z3882,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u29 Z1510 29),(R Z4753 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),(R (R Z5610 u100 100) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3002,Z6756,Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4163 u106 106),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u84 Z1036 84)⟩,⟨(R u103 Z1808 103),(R (R Z4865 u72 72) u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2514 113),Z5966,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3104 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3527,(R (R Z7157 u64 64) u128 128),Z141⟩,⟨(R u93 Z1292 93),Z4358,Z7803,(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),(R (R Z5234 u15 15) u79 79),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2748,Z6408,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z475 12),Z3763,(R (R Z7319 u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R u12 Z1432 12),(R Z4588 u100 100),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2237,(R (R Z5311 u15 15) u79 79),Z2237,Z2237⟩,⟨Z2867,Z6584,Z2867,Z2867⟩⟩,⟨⟨Z883,(R Z4003 u72 72),(R (R Z7565 u64 64) u128 128),Z883⟩,⟨(R u29 Z1566 29),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z5644,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3032,Z6810,Z3032,Z3032⟩⟩,⟨⟨Z1101,(R (R Z4199 u15 15) u79 79),Z7708,Z1101⟩,⟨Z1830,(R Z4903 u72 72),Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z6008,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3205 u128 128),Z6922,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3211,Z6946,(R u1 Z11 1)⟩,⟨Z1120,(R (R Z4204 u15 15) u79 79),Z7714,Z1120⟩,⟨Z1835,(R (R Z5062 u15 15) u79 79),Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3534,Z7177,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1309,Z4378,(R (R Z7817 u64 64) u128 128),Z1309⟩,⟨(R u103 Z2026 103),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2754,Z6432,Z2754,Z2754⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3771,(R Z7334 u24 24),(R (R Z507 u76 76) u106 106)⟩,⟨Z1446,Z4604,Z1446,Z1446⟩,⟨Z2242,Z5439,Z2242,Z2242⟩,⟨Z2882,Z6602,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4012 u72 72) u100 100),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z4781 u15 15) u72 72) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z5662,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3038,(R Z6821 u24 24),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z6987,(R u65 Z32 65)⟩,⟨Z1145,(R (R (R Z4226 u15 15) u79 79) u106 106),Z7736,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5101,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2590 49),(R Z6188 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3615,(R Z7228 u24 24),Z282⟩,⟨Z1354,Z4466,(R (R Z7848 u64 64) u128 128),Z1354⟩,⟨(R u103 Z2059 103),(R (R Z5257 u15 15) u79 79),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2778,(R Z6476 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z567 12),Z3828,Z7363,(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R Z4663 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2260 12),Z5508,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2946,(R (R Z6670 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z969 84),(R Z4043 u72 72),(R Z7639 u24 24),(R u84 Z969 84)⟩,⟨(R Z1654 u128 128),(R Z4817 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2457 u16 16),(R Z5759 u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3060,Z6844,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,Z7016,(R u65 Z66 65)⟩,⟨Z1191,(R (R Z4243 u15 15) u79 79),Z7756,Z1191⟩,⟨Z1956,(R Z5174 u106 106),Z1956,Z1956⟩,⟨Z2649,(R (R Z6231 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3652,Z7251,(R (R Z326 u15 15) u39 39)⟩,⟨Z1388,Z4518,Z1388,Z1388⟩,⟨Z2157,(R (R (R Z5276 u15 15) u79 79) u100 100),Z2157,Z2157⟩,⟨(R Z2810 u39 39),Z6520,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3866,Z7490,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z4715,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2305 45),Z5576,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2985,(R Z6736 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1025 84),Z4144,(R Z7661 u24 24),(R u84 Z1025 84)⟩,⟨Z1737,(R Z4848 u72 72),Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z5805,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3087,Z6863,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z7092,(R u1 Z104 1)⟩,⟨(R u84 Z1240 84),(R Z4331 u100 100),(R (R Z7781 u64 64) u128 128),(R u84 Z1240 84)⟩,⟨(R u103 Z2004 103),(R (R Z5222 u15 15) u79 79),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3715,Z7290,(R u65 Z441 65)⟩,⟨Z1412,(R (R Z4564 u100 100) u106 106),Z1412,Z1412⟩,⟨Z2222,(R (R Z5300 u15 15) u79 79),Z2222,Z2222⟩,⟨(R u103 Z2833 103),Z6560,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z3979 u72 72),Z7522,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1531 93),(R (R Z4761 u72 72) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z5618 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3009,Z6766,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1041 84),Z4179,Z7690,(R u84 Z1041 84)⟩,⟨Z1819,(R Z4873 u72 72),Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z5988,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6904,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z6950,(R u65 Z20 65)⟩,⟨Z1127,(R (R Z4209 u15 15) u79 79),Z7720,Z1127⟩,⟨Z1839,(R (R Z5067 u15 15) u79 79),Z1839,Z1839⟩,⟨(R u113 Z2556 113),Z6068,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,Z7181,(R u65 Z232 65)⟩,⟨Z1323,Z4426,(R (R Z7822 u64 64) u128 128),Z1323⟩,⟨Z2030,(R (R Z5244 u15 15) u79 79),Z2030,Z2030⟩,⟨Z2763,(R (R Z6446 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3794,Z7343,(R (R Z511 u76 76) u106 106)⟩,⟨(R u84 Z1454 84),Z4610,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u12 Z2246 12),(R Z5467 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2890 u128 128),(R (R Z6625 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4023 u72 72) u106 106),(R (R Z7596 u64 64) u128 128),(R u84 Z924 84)⟩,⟨Z1606,(R Z4800 u72 72),Z1606,Z1606⟩,⟨Z2382,(R Z5670 u100 100),Z2382,Z2382⟩,⟨Z3044,Z6829,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z6994,(R u1 Z38 1)⟩,⟨Z1161,(R (R Z4231 u15 15) u79 79),Z7741,Z1161⟩,⟨Z1936,Z5121,Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z6196,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3619,(R Z7232 u24 24),Z292⟩,⟨Z1358,Z4494,Z1358,Z1358⟩,⟨Z2083,(R (R Z5262 u15 15) u79 79),Z2083,Z2083⟩,⟨Z2782,(R (R (R Z6489 u24 24) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z574 12),Z3847,Z7372,(R u12 Z574 12)⟩,⟨(R u93 Z1486 93),(R Z4668 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5527,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z2958,(R (R Z6688 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z979,(R Z4048 u72 72),(R Z7643 u24 24),Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5772 u100 100) u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3067,Z6848,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3403,(R Z7041 u24 24),(R u65 Z70 65)⟩,⟨Z1196,(R (R Z4248 u15 15) u79 79),(R (R Z7762 u64 64) u128 128),Z1196⟩,⟨Z1963,(R (R Z5209 u15 15) u79 79),Z1963,Z1963⟩,⟨(R Z2653 u20 20),(R Z6248 u24 24),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z354,Z3658,Z7258,Z354⟩,⟨Z1395,(R Z4527 u106 106),Z1395,Z1395⟩,⟨Z2162,(R (R Z5281 u15 15) u79 79),Z2162,Z2162⟩,⟨Z2818,(R (R Z6532 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z692 u16 16),Z3875,(R (R Z7500 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),Z4722,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),Z5584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z6748,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4150 u100 100),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u84 Z1029 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z4854 u72 72),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2507 113),(R Z5845 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3094,Z6869,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R Z7110 u24 24),(R u65 Z118 65)⟩,⟨Z1254,Z4336,(R (R Z7790 u64 64) u128 128),Z1254⟩,⟨(R u103 Z2009 103),(R (R Z5226 u15 15) u79 79),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2720 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3735,Z7309,Z455⟩,⟨Z1417,(R Z4575 u100 100),Z1417,Z1417⟩,⟨Z2229,(R (R Z5304 u15 15) u79 79),Z2229,Z2229⟩,⟨Z2843,(R (R Z6567 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z3984 u15 15) u72 72) u79 79),Z7532,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R Z4767 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z5623,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3023,Z6771,Z3023,Z3023⟩⟩,⟨⟨(R u93 Z1070 93),Z4184,Z7697,(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z4887 u72 72) u106 106),Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,Z6908,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3259 u128 128),(R Z6971 u24 24),(R u65 Z24 65)⟩,⟨Z1133,(R (R (R Z4214 u15 15) u79 79) u100 100),(R (R Z7726 u64 64) u128 128),Z1133⟩,⟨Z1844,(R (R Z5071 u15 15) u79 79),Z1844,Z1844⟩,⟨(R u49 Z2576 49),(R Z6124 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z249,Z3572,Z7202,Z249⟩,⟨Z1330,(R Z4442 u106 106),Z7830,Z1330⟩,⟨Z2044,(R (R (R Z5248 u15 15) u79 79) u100 100),Z2044,Z2044⟩,⟨Z2770,(R Z6452 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R Z538 u15 15),Z3801,Z7351,(R Z538 u15 15)⟩,⟨(R u29 Z1469 29),Z4619,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),Z5475,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2916,Z6632,Z2916,Z2916⟩⟩,⟨⟨Z934,(R Z4031 u72 72),(R (R Z7626 u64 64) u128 128),Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4806 u72 72) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z5697,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3048,Z6833,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7001,(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),(R (R Z4235 u15 15) u79 79),Z7746,(R Z1172 u24 24)⟩,⟨Z1945,(R (R Z5150 u100 100) u106 106),Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6204,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3635,Z7240,(R Z296 u72 72)⟩,⟨Z1364,Z4503,Z1364,Z1364⟩,⟨(R u109 Z2121 109),(R (R Z5267 u15 15) u79 79),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,Z6500,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z581 12),Z3855,(R (R Z7382 u64 64) u128 128),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),Z4680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R Z5544 u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z2963,(R (R Z6708 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u84 Z1017 84),Z4130,(R Z7647 u24 24),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4829 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),(R Z5783 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3075 u64 64),Z6854,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R (R Z7067 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1200,Z4316,Z7769,Z1200⟩,⟨Z1968,(R (R Z5213 u15 15) u79 79),Z1968,Z1968⟩,⟨(R u84 Z2663 84),Z6260,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3675,Z7267,(R (R Z374 u16 16) u24 24)⟩,⟨Z1404,Z4543,Z1404,Z1404⟩,⟨Z2199,(R (R (R Z5292 u15 15) u79 79) u106 106),Z2199,Z2199⟩,⟨Z2822,Z6538,Z2822,Z2822⟩⟩,⟨⟨Z696,Z3879,(R Z7505 u24 24),Z696⟩,⟨(R u29 Z1507 29),Z4731,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z5595,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2998 u106 106),Z6753,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u84 Z1033 84),Z4155,(R Z7673 u24 24),(R u84 Z1033 84)⟩,⟨(R Z1788 u39 39),(R (R (R Z4861 u72 72) u100 100) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z5867,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3101 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,(R (R Z7127 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z4354,Z7799,(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R (R Z5231 u15 15) u79 79),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2737,Z6392,Z2737,Z2737⟩⟩,⟨⟨(R u12 Z470 12),Z3760,Z7316,(R u12 Z470 12)⟩,⟨(R u12 Z1425 12),(R Z4583 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2234,(R (R Z5308 u15 15) u79 79),Z2234,Z2234⟩,⟨(R (R Z2864 u24 24) u64 64),Z6576,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3998 u72 72),Z7546,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),(R Z5635 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3029,(R (R Z6805 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4195 u15 15) u79 79),(R (R Z7704 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1827,(R Z4900 u72 72),Z1827,Z1827⟩,⟨(R u49 Z2528 49),Z6002,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),Z6914,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R Z6979 u24 24),(R u65 Z28 65)⟩,⟨Z1140,(R (R Z4218 u15 15) u79 79),(R (R Z7732 u64 64) u128 128),Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5092 u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),Z6180,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z262,Z3595,(R (R Z7214 u64 64) u128 128),Z262⟩,⟨Z1343,Z4454,(R (R Z7841 u64 64) u128 128),Z1343⟩,⟨Z2048,(R (R Z5253 u15 15) u79 79),Z2048,Z2048⟩,⟨Z2774,(R Z6464 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3823,Z7355,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R Z4656 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2255 12),(R Z5490 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2933 113),(R (R Z6651 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4036 u72 72),(R Z7634 u24 24),(R Z960 u20 20)⟩,⟨(R u80 Z1640 80),(R Z4812 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2420 109),Z5744,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z6840,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,Z7009,(R u65 Z62 65)⟩,⟨Z1182,(R (R Z4239 u15 15) u79 79),Z7751,Z1182⟩,⟨Z1949,Z5162,Z1949,Z1949⟩,⟨Z2626,Z6224,Z2626,Z2626⟩⟩,⟨⟨Z300,Z3642,Z7245,Z300⟩,⟨Z1375,Z4512,Z1375,Z1375⟩,⟨Z2147,(R (R (R Z5272 u15 15) u79 79) u100 100),Z2147,Z2147⟩,⟨Z2794,Z6508,Z2794,Z2794⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3860,(R (R Z7391 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1494 93),Z4710,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z5556,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2973,Z6720,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1021 84),Z4139,(R Z7653 u24 24),(R u84 Z1021 84)⟩,⟨Z1726,(R (R Z4839 u72 72) u100 100),Z1726,Z1726⟩,⟨(R u49 Z2490 49),(R Z5796 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,Z6858,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7085,(R u1 Z100 1)⟩,⟨(R u84 Z1232 84),Z4323,Z7774,(R u84 Z1232 84)⟩,⟨Z1973,(R (R Z5218 u15 15) u79 79),Z1973,Z1973⟩,⟨(R u84 Z2672 84),Z6270,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3708,Z7278,(R u1 Z408 1)⟩,⟨Z1408,(R Z4555 u100 100),Z1408,Z1408⟩,⟨Z2217,(R (R (R Z5296 u15 15) u79 79) u106 106),Z2217,Z2217⟩,⟨(R u103 Z2829 103),Z6546,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z711 80),Z3883,Z7513,(R u80 Z711 80)⟩,⟨(R u93 Z1527 93),(R Z4754 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),(R Z5611 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3003,Z6757,Z3003,Z3003⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4164 u106 106),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u84 Z1037 84)⟩,⟨(R u103 Z1809 103),(R (R Z4866 u72 72) u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2515 113),Z5968,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6889 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3528,(R (R Z7166 u64 64) u128 128),(R u12 Z146 12)⟩,⟨(R u93 Z1293 93),Z4362,Z7805,(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),(R (R Z5235 u15 15) u79 79),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2749,Z6412,Z2749,Z2749⟩⟩,⟨⟨Z478,Z3764,Z7323,Z478⟩,⟨Z1440,(R Z4595 u106 106),Z1440,Z1440⟩,⟨Z2238,(R (R Z5312 u15 15) u79 79),Z2238,Z2238⟩,⟨Z2870,Z6592,Z2870,Z2870⟩⟩,⟨⟨Z900,(R Z4006 u72 72),(R Z7567 u24 24),Z900⟩,⟨(R u29 Z1568 29),(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),Z5645,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3033,(R (R Z6817 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z1114,(R (R Z4200 u15 15) u79 79),Z7709,Z1114⟩,⟨Z1831,(R (R Z5058 u15 15) u79 79),Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6012,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3206 u128 128),Z6923,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3232 u64 64),(R Z6947 u24 24),(R u1 Z16 1)⟩,⟨(R Z1121 u24 24),(R (R Z4206 u15 15) u79 79),Z7715,(R Z1121 u24 24)⟩,⟨Z1836,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1836,Z1836⟩,⟨(R u113 Z2553 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,Z7178,(R u1 Z195 1)⟩,⟨Z1316,Z4380,Z7818,Z1316⟩,⟨(R u103 Z2027 103),(R (R Z5241 u15 15) u79 79),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2755,Z6436,Z2755,Z2755⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3773,(R Z7336 u24 24),(R (R Z508 u76 76) u106 106)⟩,⟨(R u84 Z1448 84),Z4606,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2243,Z5441,Z2243,Z2243⟩,⟨Z2885,Z6606,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z921 84),(R Z4015 u72 72),Z7580,(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),(R Z5666 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,(R Z6822 u24 24),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R (R Z6991 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1146,(R (R (R Z4227 u15 15) u79 79) u106 106),Z7738,Z1146⟩,⟨Z1924,Z5106,Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6189,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3616,(R Z7229 u24 24),Z283⟩,⟨Z1355,Z4470,(R (R Z7852 u64 64) u128 128),Z1355⟩,⟨(R u103 Z2064 103),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2779,(R Z6480 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z568 12),Z3829,Z7364,(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R Z4664 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2261 12),Z5521,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2947,(R (R Z6672 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z970 84),(R Z4044 u72 72),(R Z7640 u24 24),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4821 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5760 u100 100),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3061,Z6845,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,Z7017,(R u65 Z67 65)⟩,⟨Z1192,(R (R Z4244 u15 15) u79 79),Z7757,Z1192⟩,⟨Z1957,(R Z5176 u106 106),Z1957,Z1957⟩,⟨(R Z2650 u20 20),(R (R Z6232 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u103 Z342 103),Z3653,Z7255,(R u103 Z342 103)⟩,⟨Z1389,Z4519,Z1389,Z1389⟩,⟨Z2158,(R (R (R Z5278 u15 15) u79 79) u106 106),Z2158,Z2158⟩,⟨Z2815,Z6524,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3868,Z7491,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z4716,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z5578,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z6737,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1026 84),Z4146,(R Z7662 u24 24),(R u84 Z1026 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z4849 u72 72) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2502 49),Z5806,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3088,Z6865,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7093,(R u65 Z115 65)⟩,⟨Z1242,(R Z4332 u100 100),Z7784,Z1242⟩,⟨(R u103 Z2006 103),(R (R Z5223 u15 15) u79 79),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3716,(R (R Z7291 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1413,(R Z4566 u100 100),Z1413,Z1413⟩,⟨Z2223,(R (R Z5301 u15 15) u79 79),Z2223,Z2223⟩,⟨Z2835,Z6564,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z3980 u72 72),Z7524,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),(R Z4764 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z5619,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3011,Z6768,Z3011,Z3011⟩⟩,⟨⟨Z1042,Z4180,Z7691,Z1042⟩,⟨Z1820,(R Z4874 u72 72),Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z5990,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6905 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,Z6953,(R u65 Z21 65)⟩,⟨Z1128,(R (R Z4210 u15 15) u79 79),Z7721,Z1128⟩,⟨Z1840,(R (R Z5068 u15 15) u79 79),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6084,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,Z7182,(R u65 Z233 65)⟩,⟨Z1327,(R Z4430 u100 100),Z7824,Z1327⟩,⟨Z2041,(R (R Z5245 u15 15) u79 79),Z2041,Z2041⟩,⟨Z2764,(R (R Z6448 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z512,Z3797,Z7344,Z512⟩,⟨(R u84 Z1457 84),Z4615,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2247,(R Z5469 u100 100),Z2247,Z2247⟩,⟨(R Z2891 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4024 u72 72) u106 106),(R (R Z7604 u64 64) u128 128),(R u84 Z925 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4802 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2383 45),(R Z5671 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,Z6830,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z6995,(R u1 Z39 1)⟩,⟨Z1167,(R (R Z4232 u15 15) u79 79),Z7742,Z1167⟩,⟨Z1937,Z5125,Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z6198,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3620,(R Z7233 u24 24),Z293⟩,⟨Z1359,Z4498,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R Z5264 u15 15) u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z575 12),Z3848,Z7374,(R u12 Z575 12)⟩,⟨(R u93 Z1487 93),(R Z4670 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5529,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2959,(R (R Z6700 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z980,(R (R Z4122 u15 15) u79 79),(R Z7644 u24 24),Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4826 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2468 80),(R (R Z5773 u100 100) u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3068,Z6849,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,Z7042,(R u65 Z71 65)⟩,⟨Z1197,(R (R Z4250 u15 15) u79 79),(R (R Z7765 u64 64) u128 128),Z1197⟩,⟨Z1964,(R (R Z5210 u15 15) u79 79),Z1964,Z1964⟩,⟨(R Z2654 u20 20),Z6252,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z357,Z3660,Z7259,Z357⟩,⟨Z1396,Z4538,Z1396,Z1396⟩,⟨Z2189,(R (R Z5282 u15 15) u79 79),Z2189,Z2189⟩,⟨(R u103 Z2819 103),Z6533,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z693 u16 16),Z3876,(R Z7501 u24 24),(R Z693 u16 16)⟩,⟨(R u29 Z1504 29),Z4723,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z5585,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2995 u106 106),Z6750,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4151 u100 100),(R Z7667 u24 24),(R u84 Z1030 84)⟩,⟨(R Z1763 u106 106),(R Z4856 u72 72),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2508 113),(R Z5847 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3098,Z6871,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R Z4342 u106 106),(R (R Z7796 u64 64) u128 128),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2731,Z6350,Z2731,Z2731⟩⟩,⟨⟨Z459,Z3756,Z7310,Z459⟩,⟨(R u12 Z1419 12),(R Z4576 u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2230,(R (R Z5305 u15 15) u79 79),Z2230,Z2230⟩,⟨Z2846,(R (R Z6568 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z3990 u72 72),Z7533,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),(R Z5632 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3025,Z6772,Z3025,Z3025⟩⟩,⟨⟨(R u93 Z1076 93),Z4187,Z7698,(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z4888 u72 72) u106 106),Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z5998,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),Z6909,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3260 u128 128),(R Z6972 u24 24),(R u65 Z25 65)⟩,⟨Z1134,(R (R (R Z4215 u15 15) u79 79) u100 100),(R (R Z7729 u64 64) u128 128),Z1134⟩,⟨Z1871,(R (R Z5072 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z250,Z3575,Z7205,Z250⟩,⟨Z1333,(R Z4444 u106 106),(R (R Z7831 u64 64) u128 128),Z1333⟩,⟨Z2045,(R (R Z5249 u15 15) u79 79),Z2045,Z2045⟩,⟨Z2771,(R Z6456 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z554,Z3811,(R (R Z7352 u64 64) u128 128),Z554⟩,⟨(R u29 Z1470 29),(R Z4651 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2252 12),Z5478,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2921 113),Z6644,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,(R Z4032 u72 72),(R (R Z7631 u64 64) u128 128),Z936⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4809 u72 72),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5699,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3049,Z6835,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z7002,(R u1 Z43 1)⟩,⟨Z1175,(R (R Z4236 u15 15) u79 79),(R (R Z7747 u64 64) u128 128),Z1175⟩,⟨Z1946,(R Z5151 u100 100),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6208,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3637,Z7241,(R Z297 u72 72)⟩,⟨Z1368,Z4504,Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6502,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z585 12),Z3857,Z7383,(R u12 Z585 12)⟩,⟨(R u93 Z1491 93),Z4684,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R Z5547 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2965,(R (R Z6712 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1018 84),Z4131,(R Z7648 u24 24),(R u84 Z1018 84)⟩,⟨Z1712,(R (R Z4831 u72 72) u106 106),Z1712,Z1712⟩,⟨(R u80 Z2476 80),(R Z5784 u100 100),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3076,(R (R Z6855 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,Z7082,(R u1 Z91 1)⟩,⟨(R u84 Z1228 84),Z4318,Z7770,(R u84 Z1228 84)⟩,⟨Z1969,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1969,Z1969⟩,⟨Z2665,Z6262,Z2665,Z2665⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3677,(R (R Z7271 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1405,Z4546,Z1405,Z1405⟩,⟨Z2209,(R (R (R Z5293 u15 15) u79 79) u106 106),Z2209,Z2209⟩,⟨(R u103 Z2823 103),Z6540,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z708 80),Z3880,(R Z7506 u24 24),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),Z4732,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z5603,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z6754,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1034 84),Z4156,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u84 Z1034 84)⟩,⟨Z1789,(R (R Z4862 u72 72) u100 100),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z5871,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3102,(R (R Z6880 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3505,(R (R Z7144 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z4355,Z7800,(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),(R (R Z5232 u15 15) u79 79),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2743,(R (R Z6400 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z471 12),Z3761,Z7317,(R u12 Z471 12)⟩,⟨Z1426,(R Z4584 u100 100),Z1426,Z1426⟩,⟨Z2235,(R (R Z5309 u15 15) u79 79),Z2235,Z2235⟩,⟨(R (R Z2865 u24 24) u64 64),Z6578,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3999 u72 72),(R (R Z7551 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),(R Z5636 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3030,Z6808,Z3030,Z3030⟩⟩,⟨⟨Z1091,(R (R Z4196 u15 15) u79 79),Z7705,Z1091⟩,⟨Z1828,(R Z4901 u72 72),Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z6004,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3183,(R (R Z6916 u64 64) u128 128),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3321,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1142,(R (R Z4219 u15 15) u79 79),Z7733,Z1142⟩,⟨(R u109 Z1905 109),Z5096,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6182,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z263,Z3596,Z7221,Z263⟩,⟨Z1349,Z4458,(R (R Z7842 u64 64) u128 128),Z1349⟩,⟨Z2049,(R (R Z5254 u15 15) u79 79),Z2049,Z2049⟩,⟨Z2775,(R Z6468 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3825,Z7356,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),(R Z4659 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2257 12),(R Z5492 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2934 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z962,(R Z4038 u72 72),(R Z7635 u24 24),Z962⟩,⟨(R u80 Z1644 80),(R Z4813 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5752,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3054,Z6841,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,Z7010,(R u65 Z63 65)⟩,⟨Z1183,(R (R Z4240 u15 15) u79 79),Z7752,Z1183⟩,⟨Z1950,Z5163,Z1950,Z1950⟩,⟨Z2628,Z6228,Z2628,Z2628⟩⟩,⟨⟨Z306,Z3644,(R (R Z7247 u64 64) u128 128),Z306⟩,⟨Z1380,(R Z4514 u100 100),Z1380,Z1380⟩,⟨Z2150,(R (R (R Z5273 u15 15) u79 79) u100 100),Z2150,Z2150⟩,⟨Z2796,Z6512,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3861,(R (R Z7394 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1495 93),Z4711,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),(R Z5567 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2976,Z6721,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1022 84),Z4140,(R Z7654 u24 24),(R u84 Z1022 84)⟩,⟨Z1729,(R (R Z4842 u72 72) u106 106),Z1729,Z1729⟩,⟨(R u49 Z2491 49),(R Z5798 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3081,Z6860,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z7086,(R u1 Z101 1)⟩,⟨(R u84 Z1234 84),Z4326,(R (R Z7775 u64 64) u128 128),(R u84 Z1234 84)⟩,⟨Z1974,(R (R Z5219 u15 15) u79 79),Z1974,Z1974⟩,⟨(R Z2675 u100 100),Z6272,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨Z429,Z3710,Z7280,Z429⟩,⟨Z1409,(R Z4556 u100 100),Z1409,Z1409⟩,⟨Z2218,(R (R (R Z5297 u15 15) u79 79) u106 106),Z2218,Z2218⟩,⟨(R u103 Z2830 103),Z6548,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z712 80),Z3885,Z7516,(R u80 Z712 80)⟩,⟨(R u93 Z1528 93),(R Z4755 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R Z5614 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3005,Z6758,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1038 84),Z4171,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u84 Z1038 84)⟩,⟨(R u103 Z1810 103),(R (R Z4867 u72 72) u100 100),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2516 113),Z5976,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6890,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3530,(R (R Z7169 u64 64) u128 128),(R u12 Z152 12)⟩,⟨(R u93 Z1299 93),Z4363,Z7806,(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),(R (R Z5236 u15 15) u79 79),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2750,Z6416,Z2750,Z2750⟩⟩,⟨⟨Z491,Z3765,(R (R Z7331 u64 64) u128 128),Z491⟩,⟨(R u84 Z1441 84),(R Z4596 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2239,Z5428,Z2239,Z2239⟩,⟨Z2873,Z6596,Z2873,Z2873⟩⟩,⟨⟨(R Z905 u20 20),(R Z4007 u72 72),(R Z7568 u24 24),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),Z5648,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3034,(R Z6818 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4201 u15 15) u79 79),Z7710,(R Z1117 u24 24)⟩,⟨Z1832,(R (R Z5059 u15 15) u79 79),Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6016,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3207 u128 128),Z6924,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37244 ok37244)
